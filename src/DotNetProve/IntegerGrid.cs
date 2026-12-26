sealed partial class Proof
{
    sealed record IntegerGrid(Val Size)
    {
        public readonly Val Input = new("integer grid", 0, null, Bool: Cond.True);
    }
    IntegerGrid? _integerGrid;

    // A jagged input has no implicit shape. Rows can be null, empty or
    // different lengths. A read-only view also covers shared row arrays.
    void PrepareIntegerGrid(MethodRef method)
    {
        if (nativeWidth == 16) throw new Unsupported("integer grids require a 32- or 64-bit target");
        var m = method.M;
        Val size = _gridSide == 0 ? _s.Fresh("grid_size", 32) : Smt.Const((uint)_gridSide, 32);
        _integerGrid = new(size);
        _s.Defs.Append($"(assert (bvule {size.Smt} (_ bv{MaxElements(MaxArrayLength, nativeWidth / 8)} 32)))\n");
        _s.Defs.Append("(declare-fun grid_null ((_ BitVec 32)) Bool)\n");
        _s.Defs.Append("(declare-fun grid_length ((_ BitVec 32)) (_ BitVec 32))\n");
        _s.Defs.Append("(declare-fun grid_cell ((_ BitVec 32) (_ BitVec 32)) (_ BitVec 32))\n");
        if (_gridSide != 0)
        {
            string input = ParameterNames(m, m.R.GetMethodDefinition(method.H))[0];
            for (int r = 0; r < _gridSide; r++)
            for (int c = 0; c < _gridSide; c++)
            {
                var cell = ScalarInput("in_" + SmtName($"{input}[{r}][{c}]"), ScalarSlot("Int32"));
                _s.Defs.Append($"(assert (= {cell.Smt} (grid_cell (_ bv{r} 32) (_ bv{c} 32))))\n");
            }
        }
    }

    bool IsGridOrRow(Val array) => ReferenceEquals(array, _integerGrid?.Input) || array.GridRow != null;

    Val GridLength(Val array)
    {
        if (array.GridRow is not { } row || _gridSide != 0) return _integerGrid!.Size;
        Val length = _s.Name($"(grid_length {row.Smt})", 32);
        Val limit = Smt.Const(MaxElements(MaxArrayLength, sizeof(int)), 32);
        return _s.Ite(_s.Compare("bvule", length, limit), length, ZeroIndex);
    }

    Val ReadGrid(State st, Frame f, int pc, Val array, Val index)
    {
        // Check the full native index before narrowing it to the function domain.
        Cond valid = _s.Compare("bvult", _s.Resize(index, 64, true), _s.Resize(GridLength(array), 64, false));
        ExceptionCheck(st, valid, "System.IndexOutOfRangeException", "reads a grid out of range", f, pc);
        st.Path = _s.And(st.Path, valid);
        Val i = _s.Resize(index, 32, false);
        if (_indices.Count == 0) _s.NoteAccess(i.Smt);
        else if (_indices.Count == 1) _predicateIndices.Add(i.Smt);
        // Repeated reads of a coordinate agree. Equal rows (even aliases)
        // need no special case because only their contents are observable.
        return array.GridRow is { } row
            ? _s.Name($"(grid_cell {row.Smt} {i.Smt})", 32) with { View = IntegerView.Signed }
            : new Val("grid row", 0, null, Null: _gridSide == 0 ? _s.Name($"(grid_null {i.Smt})") : Cond.False) { GridRow = i };
    }
}
