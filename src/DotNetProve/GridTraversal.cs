using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string BinaryGrid = "Prove::BinaryGrid(Char[][],Int32,Int32)Boolean";
    const string GridCells = "Prove::Cells(Char[][],Char)Prove/CellSet";
    const string ComponentCount = "Prove::ComponentCount(Prove/CellSet,Adjacency)Int32";
    const string Components4 = "Prove::Components4(Char[][],Char)Int32";
    sealed record GridDomain(int Rows, int Cols, Cond Valid, Val Components)
    {
        public readonly Val Input = new("binary grid", 0, null);
        public readonly Val Selection = new("selected cells", 0, null);
        public int? Land;
        public bool? Diagonals;
        public (int From, int End)? Induction;
    }
    GridDomain? _grid;

    // A grid is an opaque, read-only input. In particular, it cannot be
    // converted to an ordinary flat array or passed to a mutating helper.
    void PrepareGrid(MethodRef method)
    {
        var m = method.M;
        var body = m.Pe.GetMethodBody(m.R.GetMethodDefinition(method.H).RelativeVirtualAddress);
        var frame = new Frame { Method = method, Il = body.GetILReader() };
        string Call(Instruction x) => x.Code == ILOpCode.Call
            ? world.Resolve(m, MetadataTokens.EntityHandle(x.Operand)).Key : "";
        if (Instructions(frame, false) is not { Count: >= 6 } code || code[0].Argument != 0 ||
            IntLiteral(code[1]) is not int rows || IntLiteral(code[2]) is not int cols ||
            Call(code[3]) != BinaryGrid || Call(code[4]) != "Prove::Assume(Boolean)Void")
            throw new Unsupported("a Char[][] spec must start with Prove.Assume(Prove.BinaryGrid(grid, maxRows, maxColumns))");
        // Allow for capacity doubling and two 32-bit coordinates per entry
        // even on a 32-bit target. As elsewhere, assume allocation succeeds.
        if (rows < 1 || cols < 1 || (long)rows * cols > int.MaxValue / (2 * 2 * sizeof(int)))
            throw new Unsupported("binary grid dimensions must be positive and the worklist must fit in memory");
        if (code.Any(x => x.Code.IsBranch() || x.Code is Starg or Starg_s or Ldarga or Ldarga_s))
            throw new Unsupported("control flow or a reassigned input in a binary grid spec");
        // No other uses of the opaque reference (including writes to
        // individual rows). The normal interpreter still runs the caller.
        for (int i = 5; i < code.Count; i++)
        {
            if (code[i].Argument != 0) continue;
            if (i + 2 < code.Count && IntLiteral(code[i + 1]) != null && Call(code[i + 2]) is GridCells or Components4) continue;
            if (i + 1 < code.Count && code[i + 1].Code is ILOpCode.Call or Callvirt &&
                world.Resolve(m, MetadataTokens.EntityHandle(code[i + 1].Operand)).Sig is
                    { ParameterTypes: ["Char[][]"], ReturnType: "Int32" }) continue;
            throw new Unsupported("a grid can only be passed to Cells, Components4 and the traversal");
        }
        _grid = new(rows, cols, _s.NonZero(_s.Fresh("valid_grid", 1)), _s.Fresh("components", 32));
    }

    bool GridMarker(string key, State st, Frame f, int pc)
    {
        if (key is not (BinaryGrid or GridCells or ComponentCount or Components4)) return false;
        var grid = _grid!;
        var stack = st.Stack;
        int start = stack.Count - (key == BinaryGrid ? 3 : 2);
        var input = key == ComponentCount ? grid.Selection : grid.Input;
        if (f.Method != _self || start < 0 || !ReferenceEquals(stack[start], input))
            throw new Unsupported("a grid marker outside its input spec");
        if (key == BinaryGrid)
        {
            if (stack[^2].K != (ulong)grid.Rows || stack[^1].K != (ulong)grid.Cols)
                throw new Unsupported("different grid dimensions");
            stack.RemoveRange(start, 3);
            stack.Add(_s.FromCond(grid.Valid));
            return true;
        }

        if (key is GridCells or Components4)
        {
            if (stack[^1].K is not (48 or 49) || grid.Land != null)
                throw new Unsupported("select cells once with '0' or '1' before the traversal");
            Oblige(st, grid.Valid, "requires a binary grid", f.Method, pc);
            grid.Land = (int)stack[^1].K!.Value;
            if (key == GridCells)
            {
                stack.RemoveRange(start, 2);
                stack.Add(grid.Selection);
                return true;
            }
        }

        if (grid.Diagonals != null)
            throw new Unsupported("query the component count only once before the traversal");
        bool diagonals = key != Components4 && stack[^1].K switch
        {
            0 => false,
            1 => true,
            _ => throw new Unsupported("expected Adjacency.Orthogonal or Adjacency.EightWay")
        };
        grid.Diagonals = diagonals;
        // With diagonals, each 2x2 tile (including partial tiles) is a clique.
        // Otherwise a snake through all cells has at most ceil(area/2) land runs.
        // Taking alternate rows and columns, or a checkerboard respectively,
        // realizes the bound. Any subset realizes a smaller component count.
        int maximum = diagonals
            ? ((grid.Rows + 1) / 2) * ((grid.Cols + 1) / 2)
            : (grid.Rows * grid.Cols + 1) / 2;
        st.Path = _s.And(st.Path, _s.Compare("bvule", grid.Components, Smt.Const((uint)maximum, 32)));
        stack.RemoveRange(start, 2);
        stack.Add(grid.Components);
        return true;
    }

    enum GridRead { Coordinate, Cell, Visited }
    sealed record GridGuard(GridRead Read, int Local, int? Limit, int Literal, ILOpCode Branch, int Pc);
    sealed record FloodPlan(int Rows, int Cols, int Row, int Col, int NextRow, int NextCol,
        List<(int R, int C)> Directions, List<GridGuard> Seed, List<GridGuard> Neighbour,
        int Initial, int Increment, int ReturnOffset, int TestPc, int QueuePc);

    // Lower the structured loops to a raster scan, a queue drain and a
    // scan of an immutable displacement array. Consume every instruction,
    // including the skip destinations and the four back edges. A local
    // cannot double as a cursor, the counter or a reference to the queue.
    sealed partial class FloodReader(Proof proof, Frame frame, List<Instruction> code, int input, string kind = "grid")
    {
        const string Pair = "System.ValueTuple`2<Int32,Int32>";
        const string Queue = "System.Collections.Generic.Queue`1";
        const string Stack = "System.Collections.Generic.Stack`1";
        string worklist = Queue;
        int? flatStride;
        readonly HashSet<int> bindings = new();
        Module Module => frame.Method.M;
        int pos;
        Instruction Here => pos < code.Count ? code[pos] : throw Bad("unexpected end");
        Unsupported Bad(string why) => new($"unsupported {kind} traversal at IL_{(pos < code.Count ? code[pos].Pc : code[^1].End):x4}: {why}");
        Instruction Take()
        {
            var x = Here;
            pos++;
            return x;
        }
        void Op(ILOpCode op)
        {
            if (Here.Code != op) throw Bad($"expected {op}, saw {Here.Code}");
            pos++;
        }
        int Constant()
        {
            int c = IntLiteral(Here) ?? throw Bad("an integer literal is required");
            pos++;
            return c;
        }
        void Literal(int value)
        {
            if (Constant() != value) throw Bad($"expected {value}");
        }
        void Load(int slot)
        {
            if (!Here.LoadsLocal || Here.Local != slot) throw Bad($"expected local {slot}");
            pos++;
        }
        void Input()
        {
            if (Here.Argument != input) throw Bad($"expected {kind} input");
            pos++;
        }
        int Bind()
        {
            if (!Here.StoresLocal || !bindings.Add(Here.Local)) throw Bad($"reused {kind} local");
            return Take().Local;
        }
        int Jump(ILOpCode full, ILOpCode compact)
        {
            if (Here.Code != full && Here.Code != compact) throw Bad($"expected {full}");
            return Take().Target;
        }
        void Target(int target)
        {
            if (Here.Pc != target) throw Bad("unexpected branch destination");
        }
        void Back(int header, ILOpCode full, ILOpCode compact)
        {
            if (Jump(full, compact) != header) throw Bad("unexpected back edge");
        }
        void Member(ILOpCode op, string key)
        {
            if (Here.Code != op) throw Bad($"expected {key}");
            var callee = proof.world.Resolve(Module, MetadataTokens.EntityHandle(Here.Operand));
            if (!callee.HasThis || callee.Key != key) throw Bad($"expected {key}, saw {callee.Key}");
            if (key.StartsWith(worklist, StringComparison.Ordinal) || key.StartsWith("System.ValueTuple", StringComparison.Ordinal))
            {
                proof.RequireFrameworkMember(callee);
                if (key.StartsWith(worklist, StringComparison.Ordinal) ? callee.TypeArgs is not [Pair] :
                    callee.TypeArgs is not ["Int32", "Int32"]) throw Bad("expected integer coordinate pairs");
            }
            pos++;
        }
        void PairOp(ILOpCode op)
        {
            if (Here.Code != op || Module.TypeName(MetadataTokens.EntityHandle(Here.Operand)) != Pair)
                throw Bad($"expected {op} of coordinate pairs");
            pos++;
        }
        void PairCtor() => Member(Newobj, "System.ValueTuple`2::.ctor(!0,!1)Void");
        (int, int) Unpack()
        {
            int Item(string field)
            {
                if (Here.Code != Ldfld || FieldName(Module, Here.Operand) != Pair + "::" + field)
                    throw Bad("expected coordinate field " + field);
                pos++;
                return Bind();
            }
            Op(Dup);
            return (Item("Item1"), Item("Item2"));
        }
        int AddTo(int slot)
        {
            Load(slot);
            int delta = Constant();
            Op(Add);
            if (!Here.StoresLocal || Here.Local != slot) throw Bad("unexpected counter assignment");
            pos++;
            return delta;
        }
        void Advance(int slot)
        {
            if (AddTo(slot) != 1) throw Bad("non-unit scan step");
        }
        int Offset(int axis, int delta)
        {
            Load(axis); Load(delta); Op(Add);
            return Bind();
        }
        // The dimension cap in PrepareGrid bounds rows * cols. For an
        // in-bounds coordinate, r * cols + c is unique and below that
        // product. Require the same stride and coordinates at every use.
        void VisitedAddress(int visited, int r, int c)
        {
            Load(visited); Load(r);
            if (flatStride is int cols) { Load(cols); Op(Mul); }
            Load(c);
            if (flatStride != null) Op(Add);
        }
        void Discover(int visited, int queue, int r, int c)
        {
            VisitedAddress(visited, r, c); Literal(1);
            if (flatStride != null) Op(Stelem_i1);
            else Member(ILOpCode.Call, "Boolean[,]::Set(Int32,Int32,Boolean)Void");
            Load(queue); Load(r); Load(c); PairCtor();
            Member(Callvirt, worklist + (worklist == Queue ? "::Enqueue(!0)Void" : "::Push(!0)Void"));
        }

        // Keep the actual comparisons and their order. The proof checks
        // both short-circuit safety and equivalence to a discovery step.
        List<GridGuard> Guards(int visited, int r, int c, out int skip)
        {
            var guards = new List<GridGuard>();
            skip = -1;
            while (true)
            {
                int start = pos, pc = Here.Pc;
                GridRead read;
                int local = -1, literal = 0;
                int? limit = null;
                if (Here.Argument == input)
                {
                    Input(); Load(r); Op(Ldelem_ref); Load(c); Op(Ldelem_u2);
                    literal = Constant();
                    read = GridRead.Cell;
                }
                else if (Here.LoadsLocal && Here.Local == visited)
                {
                    VisitedAddress(visited, r, c);
                    if (IntLiteral(Here) == 1) { pos = start; break; } // marking a neighbour
                    if (flatStride != null) Op(Ldelem_u1);
                    else Member(ILOpCode.Call, "Boolean[,]::Get(Int32,Int32)Boolean");
                    read = GridRead.Visited;
                }
                else if (Here.LoadsLocal)
                {
                    local = Take().Local;
                    if (Here.LoadsLocal) limit = Take().Local;
                    else literal = Constant();
                    read = GridRead.Coordinate;
                }
                else break;
                if (!Here.Code.IsBranch()) { pos = start; break; }
                var branch = Take();
                if (skip < 0) skip = branch.Target;
                if (branch.Target != skip) throw Bad("guards must skip to the same destination");
                guards.Add(new(read, local, limit, literal, branch.Code, pc));
            }
            if (guards.Count == 0) throw Bad("missing discovery guard");
            return guards;
        }

        public FloodPlan Read()
        {
            Input(); Op(Ldlen); Op(Conv_i4); int rows = Bind();
            Input(); Literal(0); Op(Ldelem_ref); Op(Ldlen); Op(Conv_i4); int cols = Bind();
            Load(rows); Load(cols);
            if (Here.Code == Mul)
            {
                Op(Mul);
                if (Here.Code != Newarr || Module.TypeName(MetadataTokens.EntityHandle(Here.Operand)) != "System.Boolean")
                    throw Bad("expected a flat Boolean array");
                Op(Newarr);
                flatStride = cols;
            }
            else Member(Newobj, "Boolean[,]::.ctor(Int32,Int32)Void");
            int visited = Bind();
            if (Here.Code == Newobj && proof.world.Resolve(Module, MetadataTokens.EntityHandle(Here.Operand)).Key == Stack + "::.ctor()Void")
                worklist = Stack;
            Member(Newobj, worklist + "::.ctor()Void"); int queue = Bind();
            int length = Constant();
            if (length is < 1 or > 16) throw Bad("expected a small displacement list");
            PairOp(Newarr);
            var directions = new List<(int, int)>();
            for (int d = 0; d < length; d++)
            {
                Op(Dup); Literal(d);
                directions.Add((Constant(), Constant()));
                PairCtor(); PairOp(Stelem);
            }
            int offsets = Bind();
            int initial = Constant(), count = Bind();
            Literal(0); int row = Bind(), rowTest = Jump(Br, Br_s), rowBody = Here.Pc;
            Literal(0); int col = Bind(), colTest = Jump(Br, Br_s), colBody = Here.Pc;
            var seed = Guards(visited, row, col, out int nextCell);
            int increment = AddTo(count);
            Discover(visited, queue, row, col);
            int queueTest = Jump(Br, Br_s), pop = Here.Pc;
            Load(queue); Member(Callvirt, worklist + (worklist == Queue ? "::Dequeue()!0" : "::Pop()!0"));
            var (x, y) = Unpack();
            Load(offsets); int list = Bind();
            Literal(0); int dIndex = Bind(), dirTest = Jump(Br, Br_s), dirBody = Here.Pc;
            Load(list); Load(dIndex); PairOp(Ldelem);
            var (dr, dc) = Unpack();
            int nr = Offset(x, dr), nc = Offset(y, dc);
            var neighbour = Guards(visited, nr, nc, out int nextDirection);
            Discover(visited, queue, nr, nc);
            Target(nextDirection); Advance(dIndex);
            Target(dirTest); Load(dIndex); Load(list); Op(Ldlen); Op(Conv_i4); Back(dirBody, Blt, Blt_s);
            Target(queueTest); Load(queue); Member(Callvirt, worklist + "::get_Count()Int32");
            Literal(0); Back(pop, Bgt, Bgt_s);
            Target(nextCell); Advance(col);
            Target(colTest); Load(col); Load(cols); Back(colBody, Blt, Blt_s);
            Advance(row); Target(rowTest); Load(row); Load(rows); Back(rowBody, Blt, Blt_s);
            Load(count);
            int offset = 0;
            if (Here.Code != Ret) { offset = Constant(); Op(Add); }
            Op(Ret);
            if (pos != code.Count) throw Bad("unexpected trailing instructions");
            return new(rows, cols, row, col, nr, nc, directions, seed, neighbour, initial, increment, offset, colBody, pop);
        }
    }
}
