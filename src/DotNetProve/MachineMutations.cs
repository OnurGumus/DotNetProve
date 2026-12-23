using System.Reflection.Metadata;

sealed partial class Proof
{
    // Limit workflow edits to forward branches. Preserve argument evaluation
    // and stack effects even when forcing one successor of the guard.
    List<Mutation> GuardEdits(MethodRef step)
    {
        if (Contracts(step).Has) throw new Unsupported("workflow mutation needs a transition without contracts");
        var body = MutationBody(step, scanOnly: true);
        if (body.Any(i => i.Target >= 0 && i.Target <= i.Pc))
            throw new Unsupported("loop in workflow transition");
        // F# emits isinst/branch to select a union case. Forcing that
        // dispatch can manufacture an invalid cast instead of removing a guard.
        return body.Where((i, index) => (index == 0 || body[index - 1].Code != ILOpCode.Isinst) &&
            i.Code is >= ILOpCode.Brfalse_s and <= ILOpCode.Blt_un_s or >= ILOpCode.Brfalse and <= ILOpCode.Blt_un)
            .SelectMany(i => new[] { false, true }.Select(take => new Mutation(step, i.Pc,
                $"force {i.Code} {(take ? "taken" : "fallthrough")}", Branch: take))).ToList();
    }

    TrialResult WorkflowTrial(Options options, Solver solver, MethodRef step, MethodRef spec, int width, Mutation? edit)
    {
        try
        {
            solver.Budget.ThrowIfCancellationRequested();
            var proof = new Proof(world, width) { _mutation = edit };
            proof.RunSpec(spec.M, spec.H, solver);
            if (proof._machine?.Transition != step) return new("different transition overload");
            string result = proof.Check(options);
            if (edit != null && !proof._mutationApplied) return new("branch not executed symbolically");
            if (proof.InterfaceChecks.Count != 0 || proof.AssumesInitialized.Count != 0 ||
                proof.AssumesInvariant.Count != 0 || proof.Relies.Count != 0 || proof.OpaqueAssumptions.Count != 0)
                return new("unchecked workflow dependencies");
            return new(result, proof.Found.FirstOrDefault(f => f.Answer == "sat" && !f.UnderInvariant));
        }
        catch (OperationCanceledException) when (solver.Budget.IsCancellationRequested)
        {
            return BudgetEnded(options);
        }
        catch (Exception e) when (e is Unsupported or PossibleEscape)
        {
            return new("skipped: " + e.Message);
        }
    }

    IEnumerable<MutationRow> AnalyzeWorkflow(Options options, Solver solver, MethodRef step,
        int width, List<Mutation> edits, MethodRef[] specs)
    {
        var baseline = specs.ToDictionary(spec => spec, spec => WorkflowTrial(options, solver, step, spec, width, null));
        foreach (var edit in edits)
        {
            var killed = new List<string>();
            var unknown = new List<string>();
            Finding? first = null;
            foreach (var spec in specs)
            {
                if (!baseline[spec].Proved)
                {
                    unknown.Add($"{spec.Key} original: {baseline[spec].Message}");
                    continue;
                }
                var result = WorkflowTrial(options, solver, step, spec, width, edit);
                if (result.Failure != null)
                {
                    killed.Add(spec.Key);
                    first ??= result.Failure;
                }
                else if (!result.Proved) unknown.Add($"{spec.Key}: {result.Message}");
            }
            // Unchanged verdicts alone do not distinguish an equivalent
            // transition from a change that the rules failed to detect.
            string status = _partialMutations ? "inconclusive" : killed.Count != 0 ? "killed" : unknown.Count != 0 ? "inconclusive" : "undetected";
            yield return new(step.Key, width, $"IL_{edit.Pc:x4}", step.M.SpanAt(step.H, edit.Pc), edit.Change,
                status, first?.Text ?? (unknown.Count > 0 ? "workflow checks incomplete" : "all rules still prove, equivalence unknown"),
                first?.Inputs, specs.Select(s => s.Key).ToArray(), killed.FirstOrDefault(), first?.Failure, killed, unknown);
        }
    }
}
