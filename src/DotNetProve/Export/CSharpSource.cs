using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.Operations;

namespace ProofExport;

static class CSharpSource
{
    static string Owner(SyntaxNode node) => string.Join(".", node.AncestorsAndSelf().Reverse()
        .Select(n => n switch
        {
            BaseNamespaceDeclarationSyntax ns => ns.Name.ToString(),
            BaseTypeDeclarationSyntax t => t.Identifier.ValueText,
            BaseMethodDeclarationSyntax m => (m is MethodDeclarationSyntax md ? md.Identifier.ValueText : ".ctor")
                + "(" + string.Join(",", m.ParameterList.Parameters.Select(p => p.Type?.ToString())) + ")",
            LocalFunctionStatementSyntax f => f.Identifier.ValueText,
            PropertyDeclarationSyntax p => p.Identifier.ValueText,
            _ => null
        }).Where(s => s != null));

    static string AttributeName(AttributeSyntax a)
    {
        string name = a.Name.ToString();
        if (name.StartsWith("System.Diagnostics.Contracts.", StringComparison.Ordinal))
            name = name["System.Diagnostics.Contracts.".Length..];
        return name.EndsWith("Attribute", StringComparison.Ordinal) ? name[..^9] : name;
    }

    static bool IsMark(AttributeSyntax a) => AttributeName(a) switch
    {
        "Trusted" or "NoAlloc" or "NoEscape" or "NoOverflow" or "NoThrow" or "MustThrow" or "Throws" or "EquivalentTo" or "Deterministic" or "OpaqueDeterministic" or "SeparateInputs" or "DefaultComparer" => true,
        "CheckOwnership" or "OwnedElements" or "Borrowed" or "BorrowedMut" or "BorrowedFrom" or "BorrowedMutFrom" => true,
        // An ORM uses the same name to mark an entity class.
        "Owned" => a.Parent?.Parent is not BaseTypeDeclarationSyntax,
        _ => false
    };

    static string Call(InvocationExpressionSyntax call)
    {
        if (call.Expression is not MemberAccessExpressionSyntax member) return "";
        string receiver = member.Expression.ToString();
        if (receiver == "global::System.Diagnostics.Contracts.Contract")
            receiver = "System.Diagnostics.Contracts.Contract";
        return receiver + "." + member.Name.Identifier.ValueText;
    }

    static bool PossibleEffect(SyntaxNode n, bool shadowedProve) => n switch
    {
        InvocationExpressionSyntax call when Call(call) is "Prove.LengthBetween" or "Prove.AllBetween" => shadowedProve,
        InvocationExpressionSyntax call => Call(call) is not
            ("Contract.Result" or "Contract.OldValue" or "Contract.ForAll" or "Contract.Exists"
            or "System.Diagnostics.Contracts.Contract.Result" or "System.Diagnostics.Contracts.Contract.OldValue"
            or "System.Diagnostics.Contracts.Contract.ForAll" or "System.Diagnostics.Contracts.Contract.Exists"),
        AssignmentExpressionSyntax or AwaitExpressionSyntax or ThrowExpressionSyntax or ThrowStatementSyntax
            or UsingStatementSyntax or LockStatementSyntax or CommonForEachStatementSyntax or YieldStatementSyntax
            or FixedStatementSyntax or BaseObjectCreationExpressionSyntax or ConditionalAccessExpressionSyntax => true,
        LocalDeclarationStatementSyntax local => local.UsingKeyword.IsKind(SyntaxKind.UsingKeyword),
        ArgumentSyntax arg => arg.RefKindKeyword.Kind() is SyntaxKind.RefKeyword or SyntaxKind.OutKeyword,
        _ => n.Kind() is SyntaxKind.PostIncrementExpression or SyntaxKind.PostDecrementExpression
            or SyntaxKind.PreIncrementExpression or SyntaxKind.PreDecrementExpression
    };

    // Even a bare identifier can invoke a getter. Bind call-check arguments
    // in this file and refuse to erase unknown or user-defined operations.
    static bool SafeCallArgument(IOperation? value) => value switch
    {
        { ConstantValue.HasValue: true } => true,
        IParameterReferenceOperation or ILocalReferenceOperation =>
            value.Type?.SpecialType is SpecialType.System_Int32 or SpecialType.System_Boolean,
        IUnaryOperation { OperatorMethod: null, IsChecked: false } unary => SafeCallArgument(unary.Operand),
        IBinaryOperation { OperatorMethod: null, IsChecked: false } binary
            when binary.OperatorKind is not (BinaryOperatorKind.Divide or BinaryOperatorKind.Remainder) =>
            SafeCallArgument(binary.LeftOperand) && SafeCallArgument(binary.RightOperand),
        IConditionalOperation choice => SafeCallArgument(choice.Condition) &&
            SafeCallArgument(choice.WhenTrue) && SafeCallArgument(choice.WhenFalse),
        _ => false
    };

    public static Part[] Scan(string text)
    {
        var root = CSharpSyntaxTree.ParseText(text, new CSharpParseOptions(LanguageVersion.Preview)).GetCompilationUnitRoot();
        if (root.GetDiagnostics().FirstOrDefault(d => d.Severity == DiagnosticSeverity.Error) is { } err)
            throw new InvalidDataException($"cannot parse C# source: {err}");
        var parts = new List<Part>();
        SemanticModel? model = null;
        // We scan a single file without its project settings. Assume
        // overflow checks are enabled unless the source opts out.
        SemanticModel Model() => model ??= CSharpCompilation.Create("Export", [root.SyntaxTree],
                [MetadataReference.CreateFromFile(typeof(object).Assembly.Location)],
                new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, checkOverflow: true))
                .GetSemanticModel(root.SyntaxTree);
        bool SafeArgument(ArgumentSyntax arg) => SafeCallArgument(Model().GetOperation(arg.Expression));
        bool SafeSequenceArgument(ArgumentSyntax arg)
        {
            if (arg.Expression is not InvocationExpressionSyntax step || Call(step) != "Prove.Call")
                return SafeArgument(arg);
            // An explicit type argument can introduce a user-defined conversion
            // even when the expression itself is just an integer parameter.
            if (step.Expression is MemberAccessExpressionSyntax { Name: GenericNameSyntax generic } &&
                generic.TypeArgumentList.Arguments.Any(t => Model().GetTypeInfo(t).Type?.SpecialType
                    is not (SpecialType.System_Int32 or SpecialType.System_Boolean)))
                return false;
            return step.ArgumentList.Arguments.All(SafeArgument);
        }
        var shadowed = root.DescendantNodes().Select(n => n switch
        {
            MethodDeclarationSyntax { Identifier.ValueText: "nameof" } => "nameof",
            LocalFunctionStatementSyntax { Identifier.ValueText: "nameof" } => "nameof",
            BaseTypeDeclarationSyntax t => t.Identifier.ValueText,
            TypeParameterSyntax t => t.Identifier.ValueText,
            UsingDirectiveSyntax u => u.Alias?.Name.Identifier.ValueText,
            ParameterSyntax p => p.Identifier.ValueText,
            PropertyDeclarationSyntax p => p.Identifier.ValueText,
            SingleVariableDesignationSyntax d => d.Identifier.ValueText,
            ForEachStatementSyntax f => f.Identifier.ValueText,
            CatchDeclarationSyntax c => c.Identifier.ValueText,
            VariableDeclaratorSyntax v => v.Identifier.ValueText,
            _ => null
        }).Where(s => s is "Contract" or "Prove" or "nameof").ToHashSet();
        bool shadowedProve = shadowed.Contains("Prove");
        bool MayHaveEffect(SyntaxNode node) => PossibleEffect(node, shadowedProve);
        bool imported = root.DescendantNodes().OfType<UsingDirectiveSyntax>()
            .Any(u => u.Alias == null && u.Name?.ToString() == "System.Diagnostics.Contracts");
        void Add(SyntaxNode node, string kind, string risk = "") =>
            parts.Add(new(node.SpanStart, node.Span.End, kind, Owner(node), risk));

        foreach (var node in root.DescendantNodes())
        {
            switch (node)
            {
                case ClassDeclarationSyntax c when c.Identifier.ValueText is "NoAllocAttribute" or "NoEscapeAttribute" or "NoOverflowAttribute" or "NoThrowAttribute" or "DeterministicAttribute" &&
                    c.Members.Count == 0 && c.AttributeLists.Count == 0 && c.ParameterList == null &&
                    c.BaseList?.Types.Count == 1 && c.BaseList.Types[0].Type.ToString() is "Attribute" or "System.Attribute":
                    Add(c, "helper");
                    break;
                case ClassDeclarationSyntax c:
                    bool container = !c.ContainsDirectives && c.Members.Count > 0 && c.Members.All(m => m is MethodDeclarationSyntax)
                        && c.AttributeLists.Count == 0 && c.BaseList == null && c.ParameterList == null
                        && c.Modifiers.Any(SyntaxKind.StaticKeyword) && !c.Modifiers.Any(SyntaxKind.PartialKeyword);
                    Add(c, container ? "container" : "type");
                    break;
                case UsingDirectiveSyntax { Alias: null } u when u.Name?.ToString() == "System.Diagnostics.Contracts":
                    Add(u, "import", u.GlobalKeyword.IsKind(SyntaxKind.GlobalKeyword) ? "global contracts import" : "");
                    break;
                case MethodDeclarationSyntax method:
                    Add(method, "member");
                    var attrs = method.AttributeLists.SelectMany(l => l.Attributes).Select(AttributeName).ToList();
                    if (attrs.Any(a => a is "Prove" or "ProveFails" or "DecisionTable" or "Aggregate" or "StateMachine" or "Reachable" or "ConcurrentProve" or "AssumeContract" or "ContractModel" or "StatefulModel" or "ContractInvariantMethod"))
                    {
                        string risk = "";
                        if (method.ContainsDirectives)
                            risk = "directives in a proof method";
                        else if (attrs.Any(a => a is not ("Prove" or "ProveFails" or "DecisionTable" or "Aggregate" or "StateMachine" or "Reachable" or "ConcurrentProve" or "AssumeContract" or "ContractModel" or "StatefulModel" or "ContractInvariantMethod"
                            or "Trusted" or "Invariant" or "NoAlloc" or "NoEscape" or "NoOverflow" or "NoThrow" or "MustThrow" or "Throws" or "EquivalentTo" or "Deterministic" or "OpaqueDeterministic" or "SeparateInputs")))
                            risk = "proof method also has non-proof attributes";
                        else if (attrs.Contains("ContractInvariantMethod"))
                        {
                            var statements = method.Body?.Statements;
                            bool onlyInvariants = statements is { Count: > 0 }
                                ? statements.Value.All(s => s is ExpressionStatementSyntax { Expression: InvocationExpressionSyntax c }
                                    && Call(c) is "Contract.Invariant" or "System.Diagnostics.Contracts.Contract.Invariant")
                                : method.ExpressionBody?.Expression is InvocationExpressionSyntax c
                                    && Call(c) is "Contract.Invariant" or "System.Diagnostics.Contracts.Contract.Invariant";
                            if (shadowed.Contains("Contract") || !onlyInvariants || method.DescendantNodes().OfType<InvocationExpressionSyntax>()
                                .Any(invocation => invocation.ArgumentList.DescendantNodes().Any(MayHaveEffect)))
                                risk = "invariant method may have side effects";
                        }
                        else if (!method.Modifiers.Any(SyntaxKind.StaticKeyword) || !attrs.Contains("AssumeContract") && !attrs.Contains("ContractModel") && !attrs.Contains("StatefulModel") &&
                                 method.ReturnType.ToString() is not ("bool" or "Boolean" or "System.Boolean") &&
                                 !(attrs.Contains("DecisionTable") && method.ReturnType.ToString() == "void" &&
                                   method.DescendantNodes().OfType<InvocationExpressionSyntax>().Any(c => Call(c) == "Prove.Rule")))
                            risk = "expected a static Boolean proof method";
                        Add(method, "spec", risk);
                    }
                    break;
                case AttributeListSyntax list when list.Parent is not MethodDeclarationSyntax &&
                    list.Attributes.Any(a => AttributeName(a) is "Prove" or "ProveFails" or "DecisionTable" or "Aggregate" or "StateMachine" or "Reachable" or "ConcurrentProve" or "AssumeContract" or "ContractModel" or "StatefulModel" or "ContractInvariantMethod"):
                    Add(list, "unsupported", "proof attribute outside a method");
                    break;
                case AttributeListSyntax list when list.Attributes.Any(IsMark):
                    Add(list, "mark", list.Attributes.All(IsMark) ? "" : "mixed C# attributes");
                    break;
                case InvocationExpressionSyntax call:
                    string full = Call(call);
                    const string prefix = "System.Diagnostics.Contracts.";
                    string name = full.StartsWith(prefix + "Contract.", StringComparison.Ordinal)
                        ? full[prefix.Length..] : full;
                    if (name is not ("Contract.Requires" or "Contract.Ensures" or "Contract.Invariant"
                        or "Contract.EndContractBlock" or "Contract.Assert" or "Contract.Assume"
                        or "Prove.Rule" or "Prove.Assume" or "Prove.UseContract" or "Prove.Invariant" or "Prove.Decreases" or "Prove.UpTo"
                        or "Prove.CalledExactlyOnce" or "Prove.CalledExactly" or "Prove.CalledBefore" or "Prove.NeverCalled" or "Prove.CalledInSequence"
                        or "Prove.CalledWith" or "Prove.AlwaysCalledWith" or "Prove.NeverCalledWith"
                        or "Prove.Modifies" or "Prove.ReadOnly" or "Prove.EnsuresPermutation")) break;
                    var statement = call.Parent as ExpressionStatementSyntax;
                    string reason = statement?.Parent is BlockSyntax or SwitchSectionSyntax or GlobalStatementSyntax
                        ? "" : "proof call is not a standalone statement in a block";
                    if (name is "Contract.Assert" or "Contract.Assume" ||
                        name == "Contract.Requires" && call.Expression is MemberAccessExpressionSyntax { Name: GenericNameSyntax })
                        reason = "possibly executable runtime contract";
                    bool modelName = name == "Prove.UseContract" && !shadowed.Contains("nameof") &&
                        call.ArgumentList.Arguments is [{ Expression: InvocationExpressionSyntax
                        {
                            Expression: IdentifierNameSyntax { Identifier.Text: "nameof" },
                            ArgumentList.Arguments: [{ Expression: IdentifierNameSyntax }]
                        } }];
                    bool sequence = name == "Prove.CalledInSequence";
                    if (!modelName && !sequence && call.ArgumentList.DescendantNodes().Any(MayHaveEffect))
                        reason = "proof argument may have side effects";
                    if (sequence && !call.ArgumentList.Arguments.All(SafeSequenceArgument) ||
                        name is "Prove.CalledWith" or "Prove.AlwaysCalledWith" or "Prove.NeverCalledWith" &&
                        !call.ArgumentList.Arguments.All(SafeArgument))
                        reason = "call check argument may have side effects. Store the value in a local before the check";
                    if (!imported && full.StartsWith("Contract.", StringComparison.Ordinal))
                        reason = "cannot identify Contract without a System.Diagnostics.Contracts import";
                    if (shadowed.Contains(full.Split('.')[0])) reason = "the proof name is also declared in this file";
                    Add((SyntaxNode?)statement ?? call, name.StartsWith("Contract.", StringComparison.Ordinal)
                        ? "contract" : "proof", reason);
                    break;
            }
        }
        foreach (var disabled in root.DescendantTrivia().Where(t => t.IsKind(SyntaxKind.DisabledTextTrivia)))
            if (Sources.MightContainProof(disabled.ToString()))
                parts.Add(new(disabled.SpanStart, disabled.Span.End, "disabled", "", "proof in conditional code"));
        return parts.ToArray();
    }

    public static bool UsesContracts(string text) =>
        CSharpSyntaxTree.ParseText(text).GetRoot().DescendantTokens()
            .Any(t => t.IsKind(SyntaxKind.IdentifierToken) && Sources.ContractType(t.ValueText));

    // An added file containing just a spec container has no declarations left to ship.
    public static bool Empty(string cleaned)
    {
        var root = CSharpSyntaxTree.ParseText(cleaned).GetCompilationUnitRoot();
        static bool EmptyMember(MemberDeclarationSyntax m) => m switch
        {
            BaseNamespaceDeclarationSyntax ns => ns.Members.All(EmptyMember),
            _ => false
        };
        return !root.ContainsDirectives && root.Members.All(EmptyMember) && root.AttributeLists.Count == 0
            && !root.Usings.Any(u => u.GlobalKeyword.IsKind(SyntaxKind.GlobalKeyword));
    }
}
