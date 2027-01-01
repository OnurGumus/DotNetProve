#if SELF_PROOF
using static System.Reflection.Metadata.ILOpCode;

// Check properties needed by callers outside the self-proof assembly.
static partial class CallerProofs
{
    // DateOnly stores days. The other three scalar time types compare
    // ticks, including UTC ticks for DateTimeOffset.
    [Prove]
    public static bool TimeStorage(string name)
    {
        bool days = name == "System.DateOnly";
        bool ticks = name is "System.DateTime" or "System.DateTimeOffset" or "System.TimeSpan";
        return TimeRules.IsTimeType(name) == (days || ticks);
    }

    // Unknown names must reach the unsupported-operation path. Never
    // interpret them as equality or a three-way comparison.
    [Prove]
    public static bool TimeDispatch(string op)
    {
        string result = TimeRules.Comparison(op);
        if (op is "CompareTo" or "Compare") return result == "compare";
        if (op is "op_Equality" or "op_Inequality" or "Equals") return result == "=";
        return result == ScalarLayout.OrderOperator(op);
    }

    // A matching public key token cannot turn an arbitrary assembly into
    // a framework facade. In particular, a threading-only name is ineligible.
    [Prove]
    public static bool FrameworkFacade(string source, string token) =>
        !TypeNames.FrameworkReference(source, token) || PrimitiveRules.FrameworkAssembly(source, false);

    // Diagnostics strip parameters without altering the declaring type or
    // method. Check any character, including a candidate earlier delimiter.
    [Prove]
    public static bool MethodKey(string key, int candidate)
    {
        string name = TypeNames.Short(key);
        if (name.Length > key.Length || name.Length < key.Length && key[name.Length] != '(')
            return false;
        return candidate < 0 || candidate >= name.Length ||
            key[candidate] != '(' && name[candidate] == key[candidate];
    }

    // A symbolic operand can still be true or false. Folding must preserve
    // the conjunction for both choices, including a known false on either side.
    [Prove]
    public static bool AndValue(bool knownA, bool a, bool knownB, bool b)
    {
        var choice = SymbolicRules.FoldAnd(knownA && !a, knownB && !b, knownA && a, knownB && b);
        if (choice == BooleanFold.Symbolic) return !knownA && !knownB;
        if (choice == BooleanFold.Constant) return !(a && b);
        if (choice == BooleanFold.Left) return a == (a && b);
        return choice == BooleanFold.Right && b == (a && b);
    }

    // Unknown inputs can still take either value. Whatever values they
    // take, selecting one operand or returning true must agree with OR.
    [Prove]
    public static bool OrValue(bool knownA, bool a, bool knownB, bool b)
    {
        var choice = SymbolicRules.FoldOr(knownA && !a, knownB && !b, knownA && a, knownB && b);
        if (choice == BooleanFold.Symbolic) return !knownA && !knownB;
        if (choice == BooleanFold.Constant) return a || b;
        if (choice == BooleanFold.Left) return a == (a || b);
        return choice == BooleanFold.Right && b == (a || b);
    }

    // Even when the SMT terms coincide, an overflow check after the join
    // must see the same evidence as checking the two paths together.
    [Prove]
    public static bool JoinedViews(IntegerView left, IntegerView right, IntegerView destination)
    {
        Prove.Assume((uint)left <= 3 && (uint)right <= 3 && (uint)destination <= 3);
        var joined = SymbolicRules.JoinViews(left, right);
        var after = OverflowMath.Views(joined, IntegerView.Unknown, destination);
        return after == OverflowMath.Views(left, right, destination) &&
            (joined == IntegerView.Unknown) == (left == IntegerView.Unknown && right == IntegerView.Unknown);
    }

    // Two strings from distinct regions need an ID choice. A known ID on
    // either side covers the string/null case, where one span is absent.
    [Prove]
    public static bool StringIdentity(bool enabled, bool idA, bool idB, int bytesA, int bytesB, bool sameMemory)
    {
        bool join = SymbolicRules.JoinStringIds(enabled, idA || idB, bytesA, bytesB, sameMemory);
        if (!enabled || sameMemory) return !join;
        if (idA || idB) return join;
        return join == (bytesA == sizeof(char) && bytesB == sizeof(char));
    }

    // A previously joined object may denote several regions. Two direct
    // references only need an ID choice when their regions differ.
    [Prove]
    public static bool ObjectIdentity(bool objectA, bool objectB, bool refA, bool refB, int regionA, int regionB)
    {
        bool join = SymbolicRules.JoinObjectIds(objectA, objectB, refA, refB, regionA == regionB);
        if (objectA || objectB) return join;
        if (regionA == regionB) return !join;
        return join == (refA && refB);
    }

    // The equality dispatcher must handle a whole array on either side.
    // Two bare locations are left for the region and offset comparison.
    [Prove]
    public static bool IdentityComparison(bool objectA, bool objectB, bool refA, bool refB, bool arrayA, bool arrayB)
    {
        bool byId = SymbolicRules.CompareById(objectA, objectB, refA, refB, arrayA, arrayB);
        if (byId != SymbolicRules.CompareById(objectB, objectA, refB, refA, arrayB, arrayA)) return false;
        if (objectA && !refA || objectB && !refB) return byId;
        if (arrayA) return byId == (arrayB || refB);
        return byId == (arrayB && refA);
    }

    // Different spans or refs can share a placeholder term. An address
    // held in either path also rules out reusing a scalar.
    [Prove]
    public static bool ScalarReuse(bool sameTerm, bool span, bool reference, bool heldA, bool heldB)
    {
        bool reuse = SymbolicRules.ReuseScalar(sameTerm, span, reference, heldA, heldB);
        if (span || reference || heldA || heldB) return !reuse;
        return reuse == sameTerm;
    }

    // A mixed reference has neither a span nor a location. It must still
    // block scalar comparison on either side of the operator.
    [Prove]
    public static bool ScalarOperands(bool spanA, bool spanB, bool refA, bool refB, bool mixedA, bool mixedB)
    {
        bool compare = ExecutionRules.ScalarComparison(spanA, spanB, refA, refB, mixedA, mixedB);
        if (mixedA || mixedB) return !compare;
        bool left = SymbolicRules.ReuseScalar(true, spanA, refA, false, false);
        bool right = SymbolicRules.ReuseScalar(true, spanB, refB, false, false);
        return compare == (left && right);
    }

    // Different regions can only be compared as object locations. In one
    // region, logical field offsets give no physical order for non-null refs.
    [Prove]
    public static bool LocationComparison(int a, int b, bool objectA, bool objectB, bool equality,
        bool logical, bool nullA, bool nullB)
    {
        bool comparable = SymbolicRules.ComparableLocations(a, b, objectA, objectB);
        bool rejectOrder = SymbolicRules.LogicalOrdering(equality, a == b, logical, nullA, nullB);
        if (a != b) return !rejectOrder && comparable == (objectA && objectB);
        if (!comparable) return false;
        if (equality || nullA || nullB) return !rejectOrder;
        return rejectOrder == logical;
    }

    // Only a distance consumes two references. For the other supported
    // operations the selected base is a reference and the delta is a word.
    [Prove]
    public static bool PointerOperands(string op, bool refA, bool refB, int widthA, int widthB, bool sameMemory)
    {
        Prove.Assume(op != null && (refA || refB));
        var action = SymbolicRules.PointerArithmetic(op!, refA, refB, refA ? 0 : widthA, refB ? 0 : widthB, sameMemory);
        if (refA && refB)
            return action == (sameMemory && op == "bvsub" ? PointerOp.Distance : PointerOp.Unsupported);
        if ((refA ? widthB : widthA) <= 0) return action == PointerOp.Unsupported;
        if (op == "bvadd") return action == (refA ? PointerOp.AddLeft : PointerOp.AddRight);
        if (op == "bvsub" && refA) return action == PointerOp.Subtract;
        return action == PointerOp.Unsupported;
    }

    // Adding a delta and subtracting it again must preserve the native
    // address, including when the intermediate sum wraps.
    [Prove]
    public static bool OffsetRoundTrip(ulong offset, ulong delta, int width)
    {
        Prove.Assume(width is 16 or 32 or 64);
        ulong sum = WordOperations.AddOrSubtract(offset, delta, false);
        ulong moved = WordOperations.WrapOffset(sum, width);
        ulong original = WordOperations.AddOrSubtract(moved, delta, true);
        ulong mask = ConstantBits.Mask(width);
        return moved == (unchecked(offset + delta) & mask) &&
            WordOperations.WrapOffset(original, width) == (offset & mask);
    }

    // A conversion back to the original stack width can still lose bits.
    // The overflow check and the first resize must agree about that loss.
    [Prove]
    public static bool ConversionPlan(int source, int bits, int stack)
    {
        Prove.Assume(source > 0 && bits > 0 && stack >= bits);
        var plan = SymbolicRules.NarrowPlan(source, bits, stack);
        if (SymbolicRules.CheckTruncation(true, false, bits, source))
            return plan == Narrowing.TruncateFirst;
        return plan == (source == stack ? Narrowing.Identity : Narrowing.Resize);
    }

    // The constant folder must leave wider values symbolic. Between word
    // widths it must preserve the shared low bits and extend the sign only
    // for signed values, even when the input has garbage above its width.
    [Prove]
    public static bool WordResize(ulong value, int source, int target, bool signed)
    {
        if (!SymbolicRules.CanResizeWord(source, target))
            return source < 1 || source > 64 || target < 1 || target > 64;
        ulong result = ConstantBits.ResizeWord(value, source, target, signed);
        ulong mask = ConstantBits.Mask(source);
        bool extendSign = signed && (value & (1UL << (source - 1))) != 0;
        ulong expected = extendSign ? value | ~mask : value & mask;
        return result == (expected & ConstantBits.Mask(target));
    }

    // Validation starts at the switch opcode. The loop reader has already
    // consumed the opcode and count when it asks where the table ends.
    [Prove]
    public static bool SwitchTable(int start, uint count, int length)
    {
        Prove.Assume(start >= 0 && start + 5L <= length);
        int first = start + 5;
        int end = InstructionStream.TableEnd(first, count, length);
        if (end != InstructionStream.Next(start, (ushort)Switch, count, length)) return false;
        if (count > (length - first) / 4) return end == -1;
        return end >= first && end <= length && end - first == 4L * count;
    }

    // The fixed-width reader must advance to exactly the next validated
    // instruction. Switch is the only opcode that needs a separate reader.
    [Prove]
    public static bool OperandSpan(ushort op, int start, int length)
    {
        Prove.Assume(start >= 0 && start < length);
        int bytes = InstructionStream.Operand(op);
        if (op == (ushort)Switch) return bytes == -1;
        if (bytes is not (0 or 1 or 2 or 4 or 8)) return false;
        long next = (long)start + (op > byte.MaxValue ? 2 : 1) + bytes;
        int end = InstructionStream.Next(start, op, 0, length);
        return next > length ? end == -1 : end == next;
    }

    // A prefix needs a following instruction, even though the fallthrough
    // check defers that case to the final check on the whole body.
    [Prove]
    public static bool MethodEnd(int length, ushort op)
    {
        Prove.Assume(length >= 0);
        bool missing = InstructionStream.MissingEnd(length, IlRules.Prefix(op));
        bool fall = IlOperands.FallsOffEnd(length, length, op);
        if (length == 0) return missing;
        return (missing || fall) == IlRules.FallsThrough(op) && !(missing && fall);
    }

    // A loop branch is relative to the next instruction. Its short
    // displacement is a signed byte, even though the reader uses ReadByte.
    [Prove]
    public static bool LoopJump(ushort op, int end, int operand, int length)
    {
        Prove.Assume(end >= 0 && end <= length);
        int target = InstructionStream.Jump(op, end, operand, length);
        if (!IlRules.DirectBranch(op)) return target == -1;
        bool shortForm = op is >= (ushort)Br_s and <= (ushort)Blt_un_s or (ushort)Leave_s;
        int delta = shortForm ? (sbyte)operand : operand;
        long destination = (long)end + delta;
        return destination < 0 || destination >= length ? target == -1 : target == destination;
    }

    // A fold can only follow a switch edge at or beyond the end of the
    // table. A target equal to the method length has no instruction.
    [Prove]
    public static bool FoldEdge(int end, int delta, int length)
    {
        Prove.Assume(end >= 0 && end <= length);
        int target = InstructionStream.Target(end, delta, length);
        int fold = InstructionStream.FoldTarget(end, delta, length);
        return InstructionStream.ValidTarget(target, length) == (target != -1) &&
            fold == (target >= end ? target : -1);
    }

    // Slot operands are unsigned. Taking a local address identifies a
    // slot but cannot stand in for either a load or a store in a loop.
    [Prove]
    public static bool LoopLocal(ushort op, int operand)
    {
        int bytes = InstructionStream.LocalBytes(op);
        int index = InstructionStream.Local(op, operand);
        int action = InstructionStream.LocalAction(op);
        if (bytes < 0) return index == -1 && action == 0;
        if (bytes != InstructionStream.Operand(op)) return false;
        if (bytes == 0 && index != (action == 1 ? op - (int)Ldloc_0 : op - (int)Stloc_0)) return false;
        if (bytes != 0 && index != (bytes == 1 ? (byte)operand : (ushort)operand)) return false;
        if (InstructionEffects.SlotAddress(op)) return action == 0;
        bool store = op is >= (ushort)Stloc_0 and <= (ushort)Stloc_3 or (ushort)Stloc_s or (ushort)Stloc;
        return action == (store ? -1 : 1);
    }

    // Argument addresses and stores need slot validation but cannot
    // satisfy a pattern that requires a direct read of an argument.
    [Prove]
    public static bool LoopArgument(ushort op, int operand)
    {
        int index = InstructionStream.Argument(op, operand);
        bool argument = InstructionStream.IsArgument(op);
        bool changes = InstructionEffects.ChangesArgument(op);
        if (changes && !argument) return false;
        if (!argument) return index == -1;
        if (IlRules.PlainLoad(op) != (!changes && op != (ushort)Ldarg)) return false;
        if (changes) return index == -1;
        if (op == (ushort)Ldarg) return index == (ushort)operand;
        return index == (op == (ushort)Ldarg_s ? (byte)operand : op - (int)Ldarg_0);
    }

    // Check the exact diagnostic slot, including address-taking opcodes.
    [Prove]
    public static bool DeclaredSlot(ushort op, ushort operand, int arguments, int locals)
    {
        Prove.Assume(arguments >= 0 && locals >= 0);
        int bad = InstructionStream.BadSlot(op, operand, arguments, locals);
        int arg = IlOperands.ArgumentIndex(op, operand);
        int local = IlOperands.LocalIndex(op, operand);
        if (arg >= arguments) return bad == arg;
        if (local >= locals) return bad == local;
        return bad == -1;
    }

    // A valid method signature reserves slot zero for the receiver exactly
    // when the metadata and signature both describe an instance method.
    [Prove]
    public static bool ParameterSlot(bool method, bool hasThis, bool instance, int parameters, int p)
    {
        bool matches = IlOperands.SignatureMatches(method, hasThis, instance);
        if (!method || hasThis != instance) return !matches;
        if (!matches) return false;
        int count = InstructionStream.ArgumentCount(parameters, instance);
        if ((uint)parameters > 0x1fffffff) return count == -1;
        if (count - parameters != (hasThis ? 1 : 0)) return false;
        if (p < 0 || p >= parameters) return true;
        int index = ExecutionRules.ParameterIndex(p, hasThis, count);
        return index >= 0 && index < count && count - index == parameters - p;
    }

    // The scanned window includes this for instance calls. Newobj creates
    // its own receiver. A short stack must never be indexed below zero.
    [Prove]
    public static bool CallInputs(int op, int parameters, bool instance, int depth)
    {
        Prove.Assume(parameters >= 0 && parameters < int.MaxValue && depth >= 0);
        bool call = InstructionEffects.CallSite(op);
        if (op is not ((int)Call or (int)Callvirt or (int)Newobj)) return !call;
        if (!call) return false;
        int scanned = InstructionStream.ArgumentWindow(parameters, instance, op, depth);
        int consumed = parameters + (instance && op != (int)Newobj ? 1 : 0);
        if (scanned != (depth < consumed ? depth : consumed)) return false;
        if (op != (int)Callvirt) return true;
        int receiver = InstructionStream.Receiver(op, depth, instance ? parameters : -1);
        return instance && depth >= consumed ? receiver == depth - scanned : receiver == -1;
    }

    // An element store pops value and index above the array. A field
    // store only pops the value above its receiver.
    [Prove]
    public static bool StackReceiver(int op, int depth, int virtualDepth)
    {
        Prove.Assume(depth >= 0);
        int index = InstructionStream.Receiver(op, depth, virtualDepth);
        if (index != -1 && (index < 0 || index >= depth)) return false;
        if (op == (int)Ldfld) return index == depth - 1;
        if (op == (int)Stfld) return index == (depth < 2 ? -1 : depth - 2);
        if (op is >= (int)Stelem_i and <= (int)Stelem_ref or (int)Stelem)
            return index == (depth < 3 ? -1 : depth - 3);
        return true;
    }

    // The mutation pass and the interpreter must read the same integer,
    // including the sign of a one-byte literal.
    [Prove]
    public static bool MutationLiteral(int op, int operand)
    {
        int small = InstructionStream.ImplicitInt(op);
        if (op < (int)Ldc_i4_m1 || op > (int)Ldc_i4) return small == int.MinValue;
        if (op == (int)Ldc_i4_s) operand = (byte)operand;
        int literal = InstructionEffects.IntegerLiteral(op, operand);
        if (op == (int)Ldc_i4) return literal == operand;
        if (op == (int)Ldc_i4_s) return literal == (sbyte)operand;
        return small == literal && small == op - (int)Ldc_i4_0;
    }

    // Convert.ToDecimal accepts the same integer sources as the decimal
    // operator except Char. Negative values need signed interpretation.
    [Prove]
    public static bool DecimalSource(string type, bool instance, bool result)
    {
        int input = NumericCalls.DecimalInput(type);
        bool convert = NumericCalls.ConvertDecimal(instance, result, type, "System.Convert::ToDecimal");
        if (NumericCalls.DecimalBits(type) == 0) return input == 0 && !convert;
        if (convert != (!instance && result && type != "Char")) return false;
        return input == (PrimitiveRules.Signed(type) ? -1 : 1);
    }

    // Both conversions add one in BigInteger to form the exclusive bound.
    // Check the last accepted value without ever adding one to UInt64.MaxValue.
    [Prove]
    public static bool IntegerEndpoints(string type)
    {
        int bits = NumericCalls.DecimalBits(type);
        if (bits == 0) return true;
        bool signed = PrimitiveRules.Signed(type);
        ulong last = NumericCalls.DecimalMaximum(type);
        int magnitude = signed ? bits - 1 : bits;
        return last == ulong.MaxValue >> (64 - magnitude) &&
            NumericCalls.FloatLimit(bits, signed, false) == last;
    }

    // Only unchecked casts saturate. A narrow conversion must never
    // reach the lower-endpoint lookup, which accepts only 32 or 64 bits.
    [Prove]
    public static bool FloatCastRange(int bits, bool check, bool signed)
    {
        int width = NumericCalls.ConversionWidth(bits, check);
        if (width == 0) return bits is not (32 or 64) && (!check || bits is not (8 or 16));
        if (width != bits) return false;
        ulong max = NumericCalls.FloatLimit(bits, signed, false);
        if (check) return max == IntegerConversions.Maximum(bits, signed);
        ulong min = NumericCalls.FloatLimit(bits, signed, true);
        return signed ? min == max + 1 && min != 0 : min == 0 && max == ConstantBits.Mask(bits);
    }

    // Round(x) means zero digits. A rounding-mode overload must never
    // treat its enum as a digit count, even when the value is small.
    [Prove]
    public static bool RoundDigits(string name, bool binary, string second, ulong digits)
    {
        bool round = NumericCalls.RoundOverload(name, binary, second);
        if (name != "Round" || binary && second != "Int32") return !round;
        if (!round) return false;
        int power = NumericModel.DecimalPower(binary ? digits : 0);
        if (!binary) return power == 28;
        if (digits > 28) return power < 0;
        return power >= 0 && power <= 28 && (ulong)power + digits == 28;
    }

    // Decimal witnesses store the power of ten in the low five bits
    // of the high word. A negative sign must not change the scale.
    [Prove]
    public static bool WitnessScale(uint high)
    {
        int power = NumericModel.PackedPower(high);
        if (power != NumericModel.PackedPower(high ^ 0x80000000U)) return false;
        uint encoded = high & 31;
        if (encoded > 28) return power == 28;
        return NumericModel.DecimalPower(28 - encoded) == power;
    }

    // The signed integer path in NumericCall must reject lookalikes and
    // guard the unique input whose magnitude will not fit its result type.
    [Prove]
    public static bool AbsoluteMagnitude(string key, string assembly, long value)
    {
        bool narrow = key == "System.Math::Abs(Int32)Int32";
        bool wide = key == "System.Math::Abs(Int64)Int64";
        bool framework = PrimitiveRules.FrameworkAssembly(assembly, false);
        if (!ScalarLayout.AbsoluteInteger(key, assembly)) return !framework || !(narrow || wide);
        if (!framework || !(narrow || wide)) return false;
        ulong sign = NumericModel.SignMask(narrow ? 32 : 64);
        if (narrow)
        {
            int x = unchecked((int)value);
            if (unchecked((uint)x) == sign) return x == int.MinValue;
            return (x < 0 ? checked(-x) : x) >= 0;
        }
        if (unchecked((ulong)value) == sign) return value == long.MinValue;
        return (value < 0 ? checked(-value) : value) >= 0;
    }

    // A math call needs a numeric owner, a recognized first argument
    // and at most two unboxed operands, counting an instance receiver.
    [Prove]
    public static bool MathOperands(string owner, string first, int count, bool instance, bool boxed)
    {
        Prove.Assume(count >= 0);
        bool math = owner is "System.Math" or "System.MathF";
        if (!NumericCalls.NumericType(owner))
            return !math && owner is not ("System.Decimal" or "System.Half" or "System.Single" or "System.Double");
        string target = math ? NumericCalls.MathTarget(owner, first) : owner;
        bool accepts = (!math || count > 0) && target != "" && NumericCalls.Arguments(count, instance, boxed);
        if (!math && owner is not ("System.Decimal" or "System.Half" or "System.Single" or "System.Double")) return false;
        if (boxed || (long)count + (instance ? 1 : 0) > 2 || math && count == 0) return !accepts;
        if (!math) return accepts;
        if (first == "Single") return accepts && target == "System.Single";
        if (first == "Double") return accepts && target == "System.Double";
        if (first == "System.Decimal") return accepts && target == first;
        return !accepts;
    }

    // Decimal comparisons and floating-point predicates have different
    // signatures. Neither can be authorized by a method name alone.
    [Prove]
    public static bool NumericPredicates(string name, string assembly, bool instance, bool pair,
        bool boolean, bool owner, string argument)
    {
        bool compare = NumericCalls.DecimalTest(instance, assembly, pair, boolean, name);
        bool test = NumericCalls.FloatTest(boolean, argument, owner, name);
        if (compare && test) return false;
        if (!boolean) return !compare && !test;
        bool floating = argument is "Single" or "Double" or "System.Half";
        if (test != (owner && floating && FloatRules.PredicateName(name))) return false;
        if (instance || !pair || assembly is not ("System.Runtime" or "System.Private.CoreLib" or "netstandard"))
            return !compare;
        return compare == ScalarLayout.DecimalOperator(name);
    }

    // Promotion must stabilize before the recursive arithmetic call.
    // Reject mismatched operands before promotion can hide the mismatch.
    [Prove]
    public static bool FloatOperands(string left, string right)
    {
        int a = NumericCalls.FloatWidth(left);
        int b = NumericCalls.FloatWidth(right);
        bool valid = FloatRules.ValidOperands(a != 0, a, true, b != 0, b);
        if (left is not ("Half" or "Single" or "Double") || left != right) return !valid;
        if (!valid || a != (left == "Half" ? 16 : left == "Single" ? 32 : 64)) return false;
        int width = NumericCalls.Promote(a);
        return width == (left == "Double" ? 64 : 32) && NumericCalls.Promote(width) == width;
    }

    // Half conversions pass through Single for integer inputs. The
    // second conversion consumes a float even when the source was unsigned.
    [Prove]
    public static bool HalfConversion(string name, bool unsigned)
    {
        if (!FloatRules.ConversionOperator(name))
            return name is not ("op_Explicit" or "op_CheckedExplicit" or "op_Implicit");
        if (name is not ("op_Explicit" or "op_CheckedExplicit" or "op_Implicit")) return false;
        string first = FloatRules.ConversionOpcode(false, unsigned);
        string second = FloatRules.ConversionOpcode(true, unsigned);
        return second == "to_fp" && first == (unsigned ? "to_fp_unsigned" : second);
    }

    // Negation changes only the sign. Absolute value must preserve the
    // payload, including all bits required for a quiet NaN.
    [Prove]
    public static bool FloatSign(int width, ulong raw)
    {
        Prove.Assume(width is 16 or 32 or 64);
        ulong sign = NumericCalls.FloatMask(width, true);
        ulong magnitude = NumericCalls.FloatMask(width, false);
        ulong quiet = NumericModel.QuietNaNMask(width);
        ulong value = raw & ConstantBits.Mask(width);
        ulong negative = value ^ sign;
        return (negative & sign) != (value & sign) && (negative & magnitude) == (value & magnitude) &&
            (value & magnitude) == (value & ~sign) && (sign | magnitude) == ConstantBits.Mask(width) &&
            sign == 1UL << (width - 1) && (quiet & magnitude) == quiet &&
            quiet == (width == 16 ? 0x7e00UL : width == 32 ? 0x7fc00000UL : 0x7ff8000000000000UL);
    }

    // Remainder has its own floating-point implementation. Like division,
    // it also needs the decimal zero-divisor check.
    [Prove]
    public static bool BinaryDispatch(string name)
    {
        string op = NumericCalls.FloatBinary(name);
        bool arithmetic = NumericCalls.Arithmetic(op);
        bool guard = NumericModel.DecimalDivisor(name);
        if (guard != (name is "Divide" or "Remainder" || op is "bvsdiv" or "bvsrem")) return false;
        if (name == "op_Modulus") return arithmetic && op == "bvsrem";
        if (name == "op_Division") return arithmetic && op == "bvsdiv";
        if (name == "op_Addition") return arithmetic && op == "bvadd";
        if (name == "op_Subtraction") return arithmetic && op == "bvsub";
        if (name == "op_Multiply") return arithmetic && op == "bvmul";
        return !arithmetic && op == ScalarLayout.OrderOperator(name);
    }

    // An ordered relation is false when either operand is NaN. Its .un
    // counterpart must negate the opposite relation to include that case.
    [Prove]
    public static bool UnorderedPair(bool less, bool inclusive)
    {
        string op = less ? (inclusive ? "bvule" : "bvult") : (inclusive ? "bvuge" : "bvugt");
        string opposite = less ? (inclusive ? "bvsgt" : "bvsge") : (inclusive ? "bvslt" : "bvsle");
        string relation = NumericModel.FloatRelation(op);
        string expected = less ? (inclusive ? "gt" : "geq") : (inclusive ? "lt" : "leq");
        return relation == expected && relation == NumericModel.FloatRelation(opposite) &&
            NumericCalls.NegateRelation(op, relation) && !NumericCalls.NegateRelation(opposite, relation);
    }

    // The scalar dispatch, sizeof and the integer slot must agree on
    // storage. Small fixed-width integers alone need stack promotion.
    [Prove]
    public static bool IntegerSlot(string type, int width)
    {
        Prove.Assume(width == 16 || width == 32 || width == 64);
        bool scalar = PrimitiveRules.Scalar(type);
        int bytes = ScalarLayout.Size(type, false, false, width);
        if (type == "Single") return scalar && bytes == 4;
        if (type == "Double") return scalar && bytes == 8;
        if (type == "Half") return !scalar && bytes == 2;
        if (!scalar) return bytes == 0;
        bool native = ScalarLayout.Native(type, false);
        int bits = ScalarLayout.IntegerBits(type, native, width);
        if (bits == 0 || bits != 8L * bytes) return false;
        int stack = ScalarLayout.StackBits(bits, native);
        if (type is "IntPtr" or "UIntPtr") return bits == width && stack == width;
        return stack == (bytes == 8 ? 64 : 32);
    }

    // Each column in the ldind and ldelem families reads the same bits.
    // The i8 and native encodings supply no signedness for overflow checks.
    [Prove]
    public static bool IntegerLoad(int column, bool array, int width)
    {
        Prove.Assume(column >= 0 && column <= 7);
        Prove.Assume(width == 16 || width == 32 || width == 64);
        int op = (int)(array ? Ldelem_i1 : Ldind_i1) + column;
        int bits = ScalarLayout.LoadBits(op, width);
        int stack = ScalarLayout.LoadWidth(op, width);
        bool signed = IlRules.SignedLoad(op);
        bool typed = IlRules.TypedLoad(op);
        if (column >= 6) return !typed && bits == stack && stack == (column == 6 ? 64 : width);
        if (!typed || signed != (column % 2 == 0) || stack != 32 || bits != (8 << (column / 2))) return false;
        var view = OverflowMath.StackView(bits, stack, signed);
        return view == (column == 5 ? IntegerView.Unsigned : IntegerView.Signed);
    }

    // Match each integer store to a load of the same element. A byte or
    // short must consume only its storage bytes even after promotion.
    [Prove]
    public static bool StoreFootprint(int kind, bool array, int width)
    {
        Prove.Assume(kind >= 0 && kind <= 4);
        Prove.Assume(width == 16 || width == 32 || width == 64);
        int store = kind == 4 ? (int)(array ? Stelem_i : Stind_i) : (int)(array ? Stelem_i1 : Stind_i1) + kind;
        int load = (int)(array ? Ldelem_i1 : Ldind_i1) + (kind == 4 ? 7 : 2 * kind);
        int bytes = IlRules.StoreBytes(store, width, 0);
        int bits = ScalarLayout.LoadBits(load, width);
        int stack = ScalarLayout.LoadWidth(load, width);
        return 8L * bytes == bits && (bits < stack) == (kind < 2);
    }

    // Store permits integer resizing but cannot reinterpret other number
    // kinds. A narrower destination cannot decide an operation's signedness.
    [Prove]
    public static bool StoreEvidence(bool sameKind, bool integer, int bits, int source, bool signed)
    {
        Prove.Assume(bits is 8 or 16 or 32 or 64);
        Prove.Assume(source is 16 or 32 or 64);
        int stack = integer ? ScalarLayout.StackBits(bits, false) : bits;
        bool allowed = ScalarLayout.CompatibleStore(sameKind, integer, source, stack);
        if (!sameKind || !integer && source != bits) return !allowed;
        if (!allowed) return false;
        var view = OverflowMath.StoreView(integer, bits, signed);
        if (!integer || bits < stack) return view == IntegerView.Unknown;
        return view == ScalarLayout.ViewOf(signed);
    }

    // An operand and a return type can disagree. A literal cannot resolve
    // the conflict, and negation always needs the signed check.
    [Prove]
    public static bool ArithmeticChecks(bool negate, bool signed, bool literal, bool returns, bool resultSigned)
    {
        var operand = ScalarLayout.ViewOf(signed);
        var destination = returns ? ScalarLayout.ViewOf(resultSigned) : IntegerView.Unknown;
        var views = OverflowMath.ArithmeticViews(negate, operand, literal, IntegerView.Unsigned, true, destination);
        if (negate) return views == IntegerView.Signed;
        if (literal && !returns || !literal && returns && signed != resultSigned)
            return views == IntegerView.Both;
        return views == ((literal ? resultSigned : signed) ? IntegerView.Signed : IntegerView.Unsigned);
    }

    // The checked .un variant changes the source interpretation only.
    // Pair the ten signed-source opcodes with their unsigned-source forms.
    [Prove]
    public static bool CheckedCastPair(int size, bool toUnsigned, int width)
    {
        Prove.Assume(size >= 0 && size <= 4);
        Prove.Assume(width == 16 || width == 32 || width == 64);
        int normal = (size == 4 ? (int)Conv_ovf_i : (int)Conv_ovf_i1 + 2 * size) + (toUnsigned ? 1 : 0);
        int unsigned = size == 4 ? (int)(toUnsigned ? Conv_ovf_u_un : Conv_ovf_i_un) :
            (int)(toUnsigned ? Conv_ovf_u1_un : Conv_ovf_i1_un) + size;
        if (IntegerConversions.CheckedUnsignedSource(normal) || !IntegerConversions.CheckedUnsignedSource(unsigned))
            return false;
        if (IntegerConversions.SignedTarget(normal) == toUnsigned || IntegerConversions.SignedTarget(unsigned) == toUnsigned)
            return false;
        int target = IntegerConversions.TargetBits(normal, width);
        int stack = IntegerConversions.StackBits(normal, width);
        return target == (size == 4 ? width : 8 << size) && target == IntegerConversions.TargetBits(unsigned, width) &&
            stack == IntegerConversions.StackBits(unsigned, width) &&
            stack == ScalarLayout.StackBits(target, size == 4);
    }

    // Checked conversions compare both mathematical values at a common
    // width. There must be room for the sign even for UInt64 -> Int64.
    [Prove]
    public static bool ComparisonWidth(int source, int target)
    {
        Prove.Assume(source >= 1 && source <= 64 && target >= 1 && target <= 64);
        int wide = OverflowMath.ComparisonBits(source, target);
        return wide == OverflowMath.ComparisonBits(target, source) &&
            wide == (source >= target ? source : target) + 1;
    }

    // Narrowing to byte and promoting back to Int32 can discard bits
    // even when the original and final stack widths are identical.
    [Prove]
    public static bool NarrowingCheck(bool enabled, bool floating, int op, int source, int width)
    {
        Prove.Assume(op is (int)Conv_i1 or (int)Conv_u1 or (int)Conv_i2 or (int)Conv_u2 or
            (int)Conv_i4 or (int)Conv_u4 or (int)Conv_i8 or (int)Conv_u8 or (int)Conv_i or (int)Conv_u);
        Prove.Assume(source is 16 or 32 or 64);
        Prove.Assume(width == 16 || width == 32 || width == 64);
        int target = IntegerConversions.TargetBits(op, width);
        int stack = IntegerConversions.StackBits(op, width);
        bool check = SymbolicRules.CheckTruncation(enabled, floating, target, source);
        if (!enabled || floating) return !check;
        if (op is (int)Conv_i1 or (int)Conv_u1) return check && stack == 32;
        if (op is (int)Conv_i2 or (int)Conv_u2) return check == (source > 16) && stack == 32;
        return check == (stack < source);
    }

    // The presence flag belongs to the symbolic row. A class array slot
    // stores one pointer, just like a string slot with a four-byte ID.
    [Prove]
    public static bool RecordStorage(int size, bool valueType, int width)
    {
        Prove.Assume(width == 16 || width == 32 || width == 64);
        int row = StorageLayout.RowBytes(size, valueType);
        long bits = 8L * size + (valueType ? 0 : 8);
        if (size < 0 || bits > int.MaxValue) return row == -1;
        if (ByteRanges.Bits(row) != bits) return false;
        if (valueType) return row == size;
        int stride = StorageLayout.SequenceStride(width, 'r', row);
        return stride == width / 8 && stride == StorageLayout.SequenceStride(width, 't', sizeof(int));
    }

    // Only the simple sequential struct case can use its packed size for
    // allocation. Even then it cannot use the scalar array-copy path.
    [Prove]
    public static bool PackedRows(bool sequential, int declaredSize, bool inline, int bits, bool mixed)
    {
        bool packed = NumericModel.PackedArray(sequential, declaredSize, inline, bits, mixed);
        if (!sequential || declaredSize != 0 || inline || mixed) return !packed;
        if (bits is not (8 or 16 or 32 or 64)) return !packed;
        return packed && !StorageLayout.ArrayCopyElement(true, true, bits, bits / 8);
    }

    // BoundArrayLength emits a 32-bit limit for any positive stride. For
    // references, check both inclusion and exclusion at the payload limit.
    [Prove]
    public static bool ArrayCapacity(int width, bool zeroCore, int count, int candidate, bool reference, int size)
    {
        Prove.Assume(width == 16 || width == 32 || width == 64);
        Prove.Assume(count >= 0 && candidate >= 0 && size > 0);
        int stride = StorageLayout.SequenceStride(width, reference ? 'r' : 's', size);
        ulong limit = StorageLayout.ArrayLimit(width, zeroCore, (ulong)count, stride);
        if (limit > (ulong)count) return false;
        if (width == 64) return limit == (ulong)count;
        if (!reference) return true;
        long bytes = (long)candidate * (width / 8);
        bool fits = width == 16 ? bytes <= ushort.MaxValue : bytes + (zeroCore ? 0 : 12) <= uint.MaxValue;
        return ((ulong)candidate <= limit) == (candidate <= count && fits);
    }

    // CheckInputGrowth omits a guard when the ordinary count limit suffices.
    // Otherwise an insertion into a full list needs both buffers at once.
    [Prove]
    public static bool ReferenceGrowth(int width, bool zeroCore, int maximum, int count)
    {
        Prove.Assume(width == 16 || width == 32 || width == 64);
        Prove.Assume(count >= 0 && count < maximum);
        int stride = StorageLayout.SequenceStride(width, 't', sizeof(int));
        ulong limit = StorageLayout.InputGrowthLimit(width, zeroCore, stride, (ulong)maximum);
        if (width != 32 || zeroCore) return limit == (ulong)maximum;
        long next = 2L * count < maximum ? 2L * count : maximum;
        bool allowed = limit == (ulong)maximum || (ulong)count <= limit;
        return limit <= (ulong)maximum && allowed == (24 + 4 * (count + next) <= uint.MaxValue);
    }

    // A symbolic length may be empty. Keep both the sharing possibility
    // and the potential allocation until the path fixes its length.
    [Prove]
    public static bool ArrayTracking(int width, bool share, bool known, ulong length)
    {
        Prove.Assume(width == 16 || width == 32 || width == 64);
        bool tracked = StorageLayout.TrackAllocation(width, known && length == 0);
        bool shared = StorageLayout.SharedEmpty(share, known, length);
        if (known && length == 0) return !tracked && shared == share;
        return tracked == (width < 64) && shared == (!known && share);
    }

    // A loop read can add a live array only at a later allocation that
    // has not already counted it.
    [Prove]
    public static bool LiveRead(int count, bool impossible, bool tracked, int region, int other, bool seen)
    {
        Prove.Assume(count >= 0);
        bool record = StorageLayout.TrackUse(count, impossible, tracked) &&
            StorageLayout.LaterAllocation(other, region, seen);
        if (count < 2 || impossible || !tracked || seen) return !record;
        return record == (other > region);
    }

    // A scalar copy must preserve the physical byte stride. Matching
    // widths alone cannot make a reference or a struct a scalar.
    [Prove]
    public static bool ScalarCopy(int width, int size, int sourceBytes, bool scalar, bool structure)
    {
        Prove.Assume(width == 16 || width == 32 || width == 64);
        Prove.Assume(size > 0 && size <= int.MaxValue / 8 && sourceBytes > 0);
        int bits = ByteRanges.Bits(size);
        bool copy = StorageLayout.ArrayCopyElement(scalar, structure, bits, sourceBytes);
        if (!scalar || structure) return !copy;
        return copy == (sourceBytes == StorageLayout.SequenceStride(width, 's', size));
    }

    // A primitive initializer field has to contain exactly the bytes copied.
    // In particular, an unsupported signature cannot authorize an empty copy.
    [Prove]
    public static bool IntegerInitializer(byte code, int remaining, int count, int stride)
    {
        Prove.Assume(count >= 0 && stride is 1 or 2 or 4 or 8);
        int bytes = InitializerRules.IntegerBytes(code, remaining);
        bool copy = bytes > 0 && StorageLayout.CopyFits((ulong)count, stride, bytes);
        if (remaining != 0 || code is not (6 or 8 or 10)) return !copy;
        long total = (long)count * stride;
        return copy == (total == (code == 6 ? 2 : code == 8 ? 4 : 8));
    }

    // For a byte array backed by a metadata blob, an exact size match
    // cannot excuse an invalid field or packing value.
    [Prove]
    public static bool BlobInitializer(int flags, bool fsharp, int packing, int size, int count)
    {
        Prove.Assume(count >= 0);
        int bytes = InitializerRules.PackedSize(packing, size);
        bool copy = InitializerRules.DataField(flags, fsharp) && bytes > 0 &&
            StorageLayout.CopyFits((ulong)count, 1, bytes);
        if (size != count || count == 0) return !copy;
        if (packing is not (0 or 1 or 2 or 4 or 8 or 16 or 32 or 64 or 128)) return !copy;
        return copy == (flags == 0x133 || fsharp && flags == 0x113);
    }

    // LiteralString starts from zero-filled memory and can omit a zero
    // high byte. StringId supplies both bytes to the witness reader.
    [Prove]
    public static bool LiteralUnit(char code)
    {
        byte low = TextMemory.Octet(code, false);
        byte high = TextMemory.Octet(code, true);
        if (low != (byte)code || high != code >> 8) return false;
        byte storedHigh = code > 0xff ? high : (byte)0;
        return TextMemory.Decode(low, storedHigh) == code;
    }

    // Check the witness reader's byte order over the entire literal region,
    // including byte positions beyond Int32.MaxValue.
    [Prove]
    public static bool LiteralPosition(int length, int index)
    {
        Prove.Assume(index >= 0 && index < length);
        uint low = TextMemory.Offset(index, false);
        uint high = TextMemory.Offset(index, true);
        ulong end = TextMemory.Bytes(length);
        return low == 2L * index && high == 2L * index + 1 && high < end &&
            (index != length - 1 || (ulong)high + 1 == end);
    }

    // Bytes known for a literal cover every code unit shown in its witness.
    [Prove]
    public static bool WitnessPrefix(int length, int index)
    {
        Prove.Assume(length >= 0 && index >= 0);
        int known = TextMemory.Prefix(length, 256);
        int shown = TextMemory.Prefix(length, 16);
        return 0 <= shown && shown <= known && (index < shown) == (index < length && index < 16) &&
            (index < known) == (index < length && index < 256);
    }

    // StringId enumerates all bytes of a short constructed string and
    // records only the length for longer ones.
    [Prove]
    public static bool ConstructedStringBytes(ulong length)
    {
        ulong end = TextMemory.StoredBytes(length);
        if (length > 64 || length == 0) return end == 0;
        uint last = TextMemory.Offset((int)length - 1, true);
        return end == (ulong)last + 1 && end <= 128;
    }

    // The span preview shows 16 bytes, enough for eight UTF-16 code units.
    [Prove]
    public static bool CharSpanPreview(int count)
    {
        Prove.Assume(count >= 0);
        long total = TextMemory.DisplayBytes(count, sizeof(char));
        long shown = total < 16 ? total : 16;
        return shown == 2L * TextMemory.Prefix(count, 8) && (total > 16) == (count > 8);
    }

    // Round-trip the 24-bit heap offset in an ldstr metadata token.
    [Prove]
    public static bool LiteralHandle(int offset)
    {
        Prove.Assume(offset >= 0 && offset < 1 << 24);
        int token = 0x70000000 + offset;
        return TextMemory.UserString(token) == offset;
    }

    // Rechecking a recursive group must preserve both kinds of evidence.
    // Keep the original failure when the second pass already failed.
    [Prove]
    public static bool RecursiveEvidence(string result, bool sameContracts, bool sameBoundaries, int width)
    {
        bool changed = OutcomePolicy.ChangedDependencies(result, sameContracts, sameBoundaries);
        string final = changed ? "skipped: recursive contract dependencies changed" : result;
        if (result != "proved") return final == result && !changed;
        bool usable = OutcomePolicy.VerifiedAt(width, width, final);
        bool blocked = ProofRules.BlocksCaller(width, width, final, true, false);
        return usable == (sameContracts && sameBoundaries) && blocked != usable;
    }

    // Swapping two alias cases cannot change the reported bound.
    [Prove]
    public static bool CaseBounds(int a, int b)
    {
        int ab = OutcomePolicy.Bound(OutcomePolicy.Bound(0, false, a), true, b);
        int ba = OutcomePolicy.Bound(OutcomePolicy.Bound(0, false, b), true, a);
        if (ab != ba) return false;
        if (a < 0 || b < 0) return ab == -1;
        return (ab == a || ab == b) && ab <= a && ab <= b;
    }

    // Compare an ordinary run with a discovery trial for contracts.
    [Prove]
    public static bool InferenceMode(bool requested, bool contractTrial, bool mustFail, bool target,
        bool editor, bool json, string result, bool refuted, bool unknown)
    {
        bool infer = OutcomePolicy.Infer(requested, contractTrial, mustFail, target);
        bool explain = OutcomePolicy.Explain(contractTrial, editor, json, mustFail, target);
        bool suggest = ProofRules.CanInfer(infer, result, refuted, unknown);
        if (mustFail || !target) return !suggest && !explain;
        if (explain != (!contractTrial && (editor || json))) return false;
        if (result != "proved" && (unknown || !refuted)) return !suggest;
        return suggest == (contractTrial || requested);
    }

    // Only a single, unbounded case without loop abstractions can supply
    // the return paths used to search for contracts.
    [Prove]
    public static bool InferencePaths(int returns, bool bounded, int aliases, int obligations,
        int quantifiers, bool mixed, int values, int memories)
    {
        Prove.Assume(returns >= 0 && obligations >= 0);
        bool search = SuggestionRules.Eligible(returns, bounded, aliases, obligations) &&
            SuggestionRules.SimpleTheory(quantifiers, mixed, values, memories);
        if (bounded || aliases != 1 || mixed || quantifiers != 0 || values != 0 || memories != 0)
            return !search;
        return search == (returns > 0 && returns <= 24 && obligations <= 100);
    }

    // An emitted result expression must have a value and its identifiers
    // must mean the same thing after inserting the contract into source.
    [Prove]
    public static bool ResultExpression(string name, bool fsharp, bool existing, string type)
    {
        bool emit = !SuggestionRules.Reserved(name, fsharp) && SuggestionRules.CanPost(existing, type);
        if (existing || type is "Void" or "UInt32" or "UInt64" || name == "Contract") return !emit;
        if (fsharp && name is "System" or "not" or "isNull" or "int64") return !emit;
        return emit;
    }

    // A strict length guard needs a representable length above the cutoff.
    [Prove]
    public static bool LengthGuard(long cutoff)
    {
        bool fits = SuggestionRules.SignedConstant(cutoff, 32);
        bool guard = SuggestionRules.LengthThreshold(cutoff);
        if (guard) return fits && (int)cutoff >= 0 && (int)cutoff + 1 > cutoff;
        return !fits || cutoff < 0 || cutoff == int.MaxValue;
    }

    // Division and remainder have separate checks for a zero divisor
    // and signed overflow. They must never use the widening rewrite.
    [Prove]
    public static bool WidenedExpression(string op, bool constantLeft, bool constantRight, int bits)
    {
        string symbol = SuggestionRules.ArithmeticSymbol(op);
        if (op == "bvsdiv") return symbol == "/";
        if (op == "bvsrem") return symbol == "%";
        bool emit = symbol != "" && SuggestionRules.WideGuard(constantLeft, constantRight, bits);
        if (constantLeft || constantRight || bits != 32) return !emit;
        if (op == "bvadd") return emit && symbol == "+";
        if (op == "bvsub") return emit && symbol == "-";
        if (op == "bvmul") return emit && symbol == "*";
        return !emit;
    }

    // Removing a redundant guard can leave only null checks. Recheck the
    // reduced set before accepting solver evidence for the proposed domain.
    [Prove]
    public static bool MinimizedGuard(int initial, int kept, bool includeNull, bool onlyNull,
        string witness, string violation)
    {
        Prove.Assume(kept >= 0 && kept <= initial);
        bool accepted = SuggestionRules.GuardSet(initial, false, includeNull, false) &&
            SuggestionRules.GuardSet(kept, true, includeNull, onlyNull) &&
            SuggestionRules.ValidDomain(witness, violation);
        if (initial > 32 || kept == 0 || kept > 4 || onlyNull && !includeNull) return !accepted;
        return accepted == (witness == "sat" && violation == "unsat");
    }

    // The two domain answers precede a distinct answer for each candidate.
    [Prove]
    public static bool CandidateAnswers(int i, int j, int count)
    {
        Prove.Assume(0 <= i && i <= j && j < count && count <= int.MaxValue - 2);
        int first = SuggestionRules.PostIndex(i, count);
        int last = SuggestionRules.PostIndex(j, count);
        return first >= 2 && last < count + 2 && last - first == j - i &&
            (i != 0 || first == 2) && (j != count - 1 || last == count + 1);
    }

    // Consider one known caller of a proposed precondition.
    [Prove]
    public static bool GuardCaller(bool existing, bool dispatch, bool indirect, bool obligations,
        bool expectedFailure, bool noEscape, bool initializer, string result, int relies, int boundaries, int diagnostics)
    {
        bool allow = !SuggestionRules.WithholdGuard(existing, dispatch, indirect, 1, obligations) &&
            !SuggestionRules.ExcludedCaller(expectedFailure, noEscape, initializer) &&
            SuggestionRules.Verified(result, relies, boundaries, diagnostics);
        if (existing || dispatch || indirect || obligations || expectedFailure || noEscape || initializer)
            return !allow;
        if (relies != 0 || boundaries != 0 || diagnostics != 0) return !allow;
        return allow == (result == "proved");
    }

    // Two widths, with a first suggestion and no contract dependencies.
    // A last-width success alone must not suppress fallback hints.
    [Prove]
    public static bool FinalWidth(bool earlierProved, bool lastProved, bool exists, int boundaries,
        int diagnostics, bool conflict, bool blocked, bool callerFailed)
    {
        bool common = SuggestionRules.SameSuggestion(exists, boundaries, diagnostics, conflict);
        int verified = (earlierProved ? 1 : 0) + (lastProved ? 1 : 0);
        bool hints = SuggestionRules.NeedsHints(false, verified, 2, callerFailed, blocked, common && !blocked);
        if (blocked || callerFailed || earlierProved && lastProved) return !hints;
        return hints == (!exists || conflict || boundaries != 0 || diagnostics != 0);
    }

    // Every change counted by the CLI must also appear in the JSON report.
    [Prove]
    public static bool SuggestionReport(bool blocked, int lines, int advice, bool suggested)
    {
        Prove.Assume(lines >= 0 && advice >= 0 && (!suggested || advice > 0));
        bool report = SuggestionRules.ReportMethod(blocked, lines, advice);
        bool change = SuggestionRules.Change(lines, suggested);
        if (lines > 0 || suggested) return report && change;
        return !change && report == (blocked || advice > 0);
    }

    // A discovery run can succeed without checking an annotated method.
    // A filter still has to match, and discovery cannot excuse a failure.
    [Prove]
    public static bool RunOutcome(int ran, bool suggest, int discovered, bool filtered, int failures)
    {
        bool matched = !OutcomePolicy.Missing(ran, suggest, discovered, filtered);
        bool success = OutcomePolicy.Success(matched, failures);
        if (ran < 0 || discovered < 0) return !matched && !success;
        if (failures != 0) return !success;
        if (ran > 0) return success;
        if (!suggest) return !success;
        return success == (!filtered || discovered > 0);
    }

    // One alternative for one problem. The two Boolean summaries cover
    // the remaining alternatives for it and all other reported problems.
    [Prove]
    public static bool FailureExpectation(bool refuted, bool dependency, bool unknown, bool hasReason,
        int length, bool contains, bool anotherMatch, bool otherProblemsMatch)
    {
        Prove.Assume(length >= 0);
        bool matches = anotherMatch || OutcomePolicy.ReasonMatches(length, contains);
        bool accepted = OutcomePolicy.Expected(refuted, dependency, unknown, hasReason,
            hasReason && matches && otherProblemsMatch);
        if (unknown) return !accepted;
        if (!hasReason) return accepted == refuted;
        if (!otherProblemsMatch || !anotherMatch && (length == 0 || !contains)) return !accepted;
        return accepted == (refuted || dependency);
    }

    // Model the last potential mismatch in CheckObligations. The caller
    // checks only whether the list of recorded problems is empty.
    [Prove]
    public static bool ObligationOutcome(int problems, bool invariant, bool comparison,
        int contracts, int values, int memory)
    {
        Prove.Assume(problems >= 0 && contracts >= 0 && values >= 0 && memory >= 0);
        bool uncertain = OutcomePolicy.UncertainComparison(comparison, contracts, values, memory);
        int count = problems == 0 && comparison && !uncertain ? 1 : problems;
        var action = OutcomePolicy.Inconclusive(count, invariant, uncertain);
        bool skip = action == OutcomePolicy.Resolution.SkipInvariant || action == OutcomePolicy.Resolution.SkipComparison;
        if (problems > 0 || comparison && contracts == 0 && values == 0 && memory == 0)
            return !skip && count > 0;
        if (invariant) return action == OutcomePolicy.Resolution.SkipInvariant && count == 0;
        if (comparison) return action == OutcomePolicy.Resolution.SkipComparison && count == 0;
        return !skip && count == 0;
    }

    // With --require-unconditional no accepted proof may still be conditional.
    // An expected refutation is unaffected.
    [Prove]
    public static bool UnconditionalPolicy(string result, int assumptions, bool required, bool ok, bool expectedFailure)
    {
        string status = OutcomePolicy.Status(result == "proved", assumptions != 0, false, false, false, false, false);
        bool rejected = OutcomePolicy.NeedsUnconditional(required, ok, assumptions != 0, expectedFailure);
        if (rejected && (!required || !ok || expectedFailure || assumptions == 0)) return false;
        return !required || !ok || rejected || expectedFailure || status != "conditional";
    }

    // JSON reports what happened. The editor also checks whether the
    // method was expected to fail before displaying a successful proof.
    [Prove]
    public static bool ReportedOutcome(string result, int shims, bool ok, bool expectedFailure,
        bool bounded, bool skipped, bool dependency, bool unknown, bool refuted)
    {
        string status = OutcomePolicy.Status(result == "proved", shims != 0, bounded, skipped,
            dependency, unknown, refuted);
        bool badge = OutcomePolicy.EditorProof(shims, ok, expectedFailure, result);
        if (badge != (status == "proved" && ok && !expectedFailure)) return false;
        return status == "proved" || status == "conditional" || status == "bounded" ||
            status == "skipped" || status == "dependency_unproved" || status == "unknown" ||
            status == "refuted" || status == "error";
    }

    // An approved assumption can earn a badge, but coverage stays
    // conditional. Bounded evidence never counts as an exact proof.
    [Prove]
    public static bool CoverageEvidence(string result, bool assumptions, bool approved, bool shim)
    {
        bool conditional = assumptions || shim;
        string status = OutcomePolicy.Status(result == "proved", conditional, result != "proved",
            false, false, false, false);
        bool limited = OutcomePolicy.ConditionalCoverage(result, conditional);
        bool badge = OutcomePolicy.EditorProof(shim || assumptions && !approved ? 1 : 0, true, false, result);
        if (status == "bounded") return !limited && !badge;
        if (status == "conditional") return limited && badge == (approved && !shim);
        return status == "proved" && !limited && badge;
    }

    // The recursive pass and inference look for positive evidence. The
    // dependency pass propagates failures. Neither can use another width.
    [Prove]
    public static bool DependencyEvidence(int required, int actual, string result, bool contract, bool boundary)
    {
        bool verified = OutcomePolicy.VerifiedAt(required, actual, result);
        bool blocked = ProofRules.BlocksCaller(required, actual, result, contract, boundary);
        if (actual != required) return !verified && !blocked;
        if (verified != (result == "proved")) return false;
        return blocked == ((contract || boundary) && !verified);
    }

    [Prove]
    public static bool KnownOperation(string signature)
    {
        var op = WorkerRules.AtomicOperation(signature);
        return op is "" or "Increment" or "Decrement" or "Add" or "Exchange" or "CompareExchange" or "And" or "Or" or "Read";
    }

    [Prove]
    public static bool KnownWitnessPart(int index, int initial, int steps, bool edge)
    {
        Prove.Assume(initial >= 0 && initial <= steps);
        var part = MachineRules.WitnessKind(index, initial, steps, edge);
        return part is WitnessPart.Initial or WitnessPart.Transition or WitnessPart.Edge or WitnessPart.State;
    }

    [Prove]
    public static bool KnownReachability(string answer)
    {
        var kind = SolverProtocol.Coverage(answer);
        return kind is Reachability.Impossible or Reachability.Possible or Reachability.Unknown;
    }

    // Solve must reject a bad batch even if all the answers read so far
    // match. Complete but inconclusive results belong to this request only.
    [Prove]
    public static bool BatchDisposition(int asked, int received, int matching, bool clean, bool error)
    {
        var result = QueryPlan.Complete(asked, received, matching, clean, error);
        if (!clean || error || received != asked || matching < 0 || matching > received)
            return result == BatchResult.Reject;
        return result == (matching > 0 && matching == received ? BatchResult.Cache : BatchResult.Accept);
    }

    // Pick one answer from a nonempty batch. Count all other matches
    // separately so that a single disagreement can prevent reuse at any size.
    [Prove]
    public static bool CacheEvidence(string expected, string answer, int count, int otherMatches, bool disk)
    {
        Prove.Assume(count > 0 && otherMatches >= 0 && otherMatches < count);
        var actual = SolverRules.ParseAnswer(answer);
        bool match = SolverRules.CacheMatch(SolverRules.ParseAnswer(expected), actual);
        int matching = match ? otherMatches + 1 : otherMatches;
        var result = QueryPlan.Complete(count, count, matching, true, false);
        bool proof = expected == "unsat" && answer == "unsat";
        bool witness = expected == "sat" && answer == "sat";
        bool unanimous = otherMatches == count - 1;
        if ((result == BatchResult.Cache) != (unanimous && (proof || witness))) return false;
        // Solve only creates worker keys for proofs. Disk lookups take
        // precedence even if that worker has already seen the script.
        bool memoryKey = QueryPlan.Match(expected, SolverAnswer.Unsat);
        if ((memoryKey && result == BatchResult.Cache) != (unanimous && proof)) return false;
        return QueryPlan.TryMemory(expected, disk) == (!disk && expected == "unsat");
    }

    // TryReuse may answer from either set, even when the live set is
    // full. Only a previous hit with room left can grow the live set.
    [Prove]
    public static bool CacheLookup(bool previous, bool current, int count, int capacity)
    {
        Prove.Assume(count >= 0 && count <= capacity && (!current || count > 0));
        int action = QueryPlan.Reuse(previous, current, count, capacity);
        if ((action != 0) != (previous || current)) return false;
        bool promote = action == 2;
        int next = promote ? checked(count + 1) : count;
        if (next > capacity || promote != (previous && !current && count < capacity)) return false;

        // Repeating the same lookup cannot insert a second copy.
        int again = QueryPlan.Reuse(previous, current || promote, next, capacity);
        return (again != 0) == (previous || current) && again != 2;
    }

    // CheckObligations splits a batch in seconds. Ask sends milliseconds
    // to Z3, where a zero timeout would mean unlimited time.
    [Prove]
    public static bool ObligationRetry(string answer, int seconds, int questions)
    {
        Prove.Assume(seconds >= 0 && questions > 0);
        int first = SolverProtocol.QuantifiedSeconds(seconds, questions);
        int retry = first < seconds ? QueryPlan.RetryBudget(answer, seconds, first) : 0;
        bool expected = answer == "unknown" && questions > 1 && seconds > 5;
        if (retry == 0) return !expected;
        int timeout = SolverTimeout.Milliseconds(retry);
        long remaining = retry * 1000L;
        return expected && retry + 5L == seconds && timeout > 0
            && timeout == (remaining > int.MaxValue ? int.MaxValue : remaining);
    }

    // CheckCoverage already works in milliseconds. A decimal sample can
    // shorten an unquantified pass without making it eligible for a retry.
    [Prove]
    public static bool CoverageRetry(string answer, int budget, bool quantified, bool sampled)
    {
        Prove.Assume(budget >= 0);
        int first = QueryPlan.CoverageBudget(budget, quantified, sampled);
        int retry = quantified ? QueryPlan.RetryBudget(answer, budget, first) : 0;
        bool expected = quantified && answer == "unknown" && budget > 1000;
        return expected ? retry > 0 && retry + 1000L == budget : retry == 0;
    }

    // Pick an arbitrary iteration of StoreMem or Span.Fill. The SMT extract
    // has inclusive endpoints, so even the highest bit must be below width.
    [Prove]
    public static bool StoreByteFits(int valueBits, int bytes, int index)
    {
        Prove.Assume(valueBits >= 0 && bytes >= 0 && bytes <= int.MaxValue / 8);
        int width = NumericModel.StoreWidth(valueBits, bytes);
        if (index >= 0 && index < bytes)
        {
            int low = ByteRanges.ByteLow(index);
            int high = ByteRanges.ByteHigh(index);
            if (low != 8L * index || high != low + 7L || high >= width) return false;
        }
        // Preserve the whole source and extend only as far as the store needs.
        long required = 8L * bytes;
        return width == (required > valueBits ? required : valueBits);
    }
}

sealed partial class World
{
    // A caller can slice off the open name without losing a nested type
    // or mistaking a compiler-generated name for a type argument.
    [Prove]
    static bool OpenTypeBoundary(string type, int candidate)
    {
        int lt = GenericArgsAt(type);
        if (lt != -1)
        {
            if (lt <= 0 || lt >= type.Length || type[lt] != '<') return false;
            if (type[lt - 1] is '/' or '.' or '<' or ',') return false;
        }
        if (candidate <= 0 || candidate >= type.Length || type[candidate] != '<') return true;
        if (type[candidate - 1] is '/' or '.' or '<' or ',') return true;
        return lt > 0 && lt <= candidate;
    }

    // Even an empty argument list yields a first slot. Each additional
    // slot consumes at least one separator in the input.
    [Prove]
    static bool TypeArgumentSlots(string list)
    {
        string[] args = SplitArgs(list);
        return args != null && args.Length > 0 && args.Length - 1 <= list.Length;
    }

    // SplitArgs advances past end. A leading comma must yield an empty part.
    [Prove]
    static bool ArgumentBoundary(string list, int start)
    {
        Prove.Assume(start >= 0 && start <= list.Length);
        int end = ArgumentEnd(list, start);
        if (end < start) return false;
        if (start < list.Length && list[start] == ',') return end == start;
        return end == list.Length || list[end] == ',';
    }
}
#endif
