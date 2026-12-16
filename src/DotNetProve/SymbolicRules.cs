using System.Diagnostics.Contracts;

enum BooleanFold { Symbolic, Left, Right, Constant }
enum PointerOp { Unsupported, AddLeft, AddRight, Subtract, Distance }
enum Narrowing { Identity, Resize, TruncateFirst }

// Decisions made before emitting terms. A symbolic condition has neither
// a known true nor a known false value. A short circuit can still settle it.
[Pure]
static class SymbolicRules
{
    public static BooleanFold FoldAnd(bool leftFalse, bool rightFalse, bool leftTrue, bool rightTrue)
    {
        Contract.Requires(!(leftFalse && leftTrue) && !(rightFalse && rightTrue));
        Contract.Ensures((Contract.Result<BooleanFold>() == BooleanFold.Constant) == (leftFalse || rightFalse));
        Contract.Ensures((Contract.Result<BooleanFold>() == BooleanFold.Right) == (leftTrue && !rightFalse));
        Contract.Ensures((Contract.Result<BooleanFold>() == BooleanFold.Left) == (rightTrue && !leftFalse && !leftTrue));
        Contract.Ensures((Contract.Result<BooleanFold>() == BooleanFold.Symbolic) == !(leftFalse || rightFalse || leftTrue || rightTrue));
        if (leftFalse || rightFalse) return BooleanFold.Constant;
        return leftTrue ? BooleanFold.Right : rightTrue ? BooleanFold.Left : BooleanFold.Symbolic;
    }

    public static BooleanFold FoldOr(bool leftFalse, bool rightFalse, bool leftTrue, bool rightTrue)
    {
        Contract.Requires(!(leftFalse && leftTrue) && !(rightFalse && rightTrue));
        Contract.Ensures((Contract.Result<BooleanFold>() == BooleanFold.Constant) == (leftTrue || rightTrue));
        Contract.Ensures((Contract.Result<BooleanFold>() == BooleanFold.Right) == (leftFalse && !rightTrue));
        Contract.Ensures((Contract.Result<BooleanFold>() == BooleanFold.Left) == (rightFalse && !leftTrue && !leftFalse));
        Contract.Ensures((Contract.Result<BooleanFold>() == BooleanFold.Symbolic) == !(leftFalse || rightFalse || leftTrue || rightTrue));
        return FoldAnd(leftTrue, rightTrue, leftFalse, rightFalse);
    }

    public static bool CanResizeWord(int source, int target)
    {
        Contract.Ensures(!Contract.Result<bool>() == (source <= 0 || source > 64 || target <= 0 || target > 64));
        return source is >= 1 and <= 64 && target is >= 1 and <= 64;
    }

    public static Narrowing NarrowPlan(int source, int bits, int stack)
    {
        Contract.Ensures((Contract.Result<Narrowing>() == Narrowing.Identity) == (source == stack && source <= bits));
        Contract.Ensures((Contract.Result<Narrowing>() == Narrowing.Resize) == (source != stack && source <= bits));
        Contract.Ensures((Contract.Result<Narrowing>() == Narrowing.TruncateFirst) == (bits < source));
        if (bits < source) return Narrowing.TruncateFirst;
        return source == stack ? Narrowing.Identity : Narrowing.Resize;
    }

    // Joining paths preserves every signed and unsigned interpretation.
    public static IntegerView JoinViews(IntegerView left, IntegerView right)
    {
        Contract.Requires((uint)left <= 3 && (uint)right <= 3);
        Contract.Ensures((uint)Contract.Result<IntegerView>() <= 3);
        Contract.Ensures(((Contract.Result<IntegerView>() & IntegerView.Signed) != 0) ==
            ((left & IntegerView.Signed) != 0 || (right & IntegerView.Signed) != 0));
        Contract.Ensures(((Contract.Result<IntegerView>() & IntegerView.Unsigned) != 0) ==
            ((left & IntegerView.Unsigned) != 0 || (right & IntegerView.Unsigned) != 0));
        return left | right;
    }

    public static bool JoinStringIds(bool enabled, bool hasId, int leftBytes, int rightBytes, bool sameMemory)
    {
        Contract.Ensures(!Contract.Result<bool>() ==
            (!enabled || sameMemory || !hasId && (leftBytes != 2 || rightBytes != 2)));
        return enabled && (hasId || leftBytes == 2 && rightBytes == 2) && !sameMemory;
    }

    public static bool JoinObjectIds(bool objectA, bool objectB, bool refA, bool refB, bool sameMemory)
    {
        Contract.Ensures(!Contract.Result<bool>() ==
            (!objectA && !objectB && (!refA || !refB || sameMemory)));
        return objectA || objectB || refA && refB && !sameMemory;
    }

    public static bool ReuseScalar(bool sameTerm, bool span, bool reference, bool heldA, bool heldB)
    {
        Contract.Ensures(!Contract.Result<bool>() == (!sameTerm || span || reference || heldA || heldB));
        return sameTerm && !span && !reference && !heldA && !heldB;
    }

    public static bool CompareById(bool objectA, bool objectB, bool refA, bool refB, bool arrayA, bool arrayB)
    {
        Contract.Ensures(Contract.Result<bool>() == (objectA && !refA || objectB && !refB ||
            arrayA && arrayB || arrayA && refB || arrayB && refA));
        return objectA && !refA || objectB && !refB || arrayA && (arrayB || refB) || arrayB && refA;
    }

    public static bool ComparableLocations(int regionA, int regionB, bool objectA, bool objectB)
    {
        Contract.Ensures(!Contract.Result<bool>() == (regionA != regionB && (!objectA || !objectB)));
        return regionA == regionB || objectA && objectB;
    }

    public static bool LogicalOrdering(bool equality, bool sameRegion, bool logical, bool nullA, bool nullB)
    {
        Contract.Ensures(!Contract.Result<bool>() == (equality || !sameRegion || !logical || nullA || nullB));
        return !equality && sameRegion && logical && !(nullA || nullB);
    }

    // A pointer difference is meaningful only within one memory region.
    public static PointerOp PointerArithmetic(string op, bool refA, bool refB, int widthA, int widthB, bool sameMemory)
    {
        Contract.Requires(op != null);
        Contract.Requires(!refA || widthA == 0);
        Contract.Requires(!refB || widthB == 0);
        Contract.Ensures((Contract.Result<PointerOp>() == PointerOp.AddLeft) == (op == "bvadd" && refA && widthB > 0));
        Contract.Ensures((Contract.Result<PointerOp>() == PointerOp.AddRight) == (op == "bvadd" && refB && widthA > 0));
        Contract.Ensures((Contract.Result<PointerOp>() == PointerOp.Subtract) == (op == "bvsub" && refA && widthB > 0));
        Contract.Ensures((Contract.Result<PointerOp>() == PointerOp.Distance) == (op == "bvsub" && refA && refB && sameMemory));
        Contract.Ensures((uint)Contract.Result<PointerOp>() <= 4);
        if (op == "bvadd")
        {
            if (refA && widthB > 0) return PointerOp.AddLeft;
            if (refB && widthA > 0) return PointerOp.AddRight;
        }
        if (op == "bvsub" && refA)
        {
            if (widthB > 0) return PointerOp.Subtract;
            if (refB && sameMemory) return PointerOp.Distance;
        }
        return PointerOp.Unsupported;
    }

    public static bool CheckTruncation(bool overflowChecks, bool floating, int bits, int source)
    {
        Contract.Ensures(!Contract.Result<bool>() == (!overflowChecks || floating || bits >= source));
        return overflowChecks && !floating && bits < source;
    }
}
