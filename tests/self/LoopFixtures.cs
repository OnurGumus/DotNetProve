using System;
using System.IO;
using System.Reflection;
using System.Reflection.Emit;

// Roslyn emits the isolated case. Vary just the uses of the Boolean
// temporary or the incoming edges, keeping the IL stack balanced.
static class LoopFixtures
{
    public static void Write(string destination)
    {
        var assembly = new PersistedAssemblyBuilder(new AssemblyName("LoopCases"), typeof(object).Assembly);
        var module = assembly.DefineDynamicModule("LoopCases");
        var attribute = module.DefineType("ProveAttribute", TypeAttributes.Public, typeof(Attribute));
        var ctor = attribute.DefineDefaultConstructor(MethodAttributes.Public);
        attribute.CreateType();

        const MethodAttributes flags = MethodAttributes.Public | MethodAttributes.Static;
        var markers = module.DefineType("Prove", TypeAttributes.Public);
        var invariant = markers.DefineMethod("Invariant", flags, typeof(void), [typeof(bool)]);
        var decreases = markers.DefineMethod("Decreases", flags, typeof(void), [typeof(long)]);
        invariant.GetILGenerator().Emit(OpCodes.Ret);
        decreases.GetILGenerator().Emit(OpCodes.Ret);
        markers.CreateType();

        var cases = module.DefineType("Conditions", TypeAttributes.Public);
        foreach (string name in new[] { "Isolated", "Read", "Store", "Address", "IntoLoad", "IntoBranch" })
        {
            var method = cases.DefineMethod(name, flags, typeof(bool), [typeof(bool)]);
            method.SetCustomAttribute(new CustomAttributeBuilder(ctor, []));
            var il = method.GetILGenerator();
            var condition = il.DeclareLocal(typeof(bool));
            var body = il.DefineLabel();
            var test = il.DefineLabel();
            var load = il.DefineLabel();
            var branch = il.DefineLabel();

            // while (flag) { Invariant(true); Decreases(flag ? 1 : 0); flag = false; }
            il.Emit(OpCodes.Br_S, test);
            il.MarkLabel(body);
            il.Emit(OpCodes.Ldc_I4_1);
            il.Emit(OpCodes.Call, invariant);
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Conv_I8);
            il.Emit(OpCodes.Call, decreases);
            il.Emit(OpCodes.Ldc_I4_0);
            il.Emit(OpCodes.Starg_S, (byte)0);

            il.MarkLabel(test);
            il.Emit(OpCodes.Ldarg_0);
            if (name == "IntoLoad")
            {
                // On the next iteration a false flag skips the store and
                // reloads the old true. Do not execute IntoLoad(true).
                il.Emit(OpCodes.Brfalse_S, load);
                il.Emit(OpCodes.Ldarg_0);
            }
            if (name == "IntoBranch")
            {
                il.Emit(OpCodes.Dup);
                il.Emit(OpCodes.Brfalse_S, branch);
            }
            il.Emit(OpCodes.Stloc_0);
            il.MarkLabel(load);
            il.Emit(OpCodes.Ldloc_0);
            il.MarkLabel(branch);
            il.Emit(OpCodes.Brtrue_S, body);

            // Extra uses after the loop cannot independently trigger
            // the read-only check on the condition.
            switch (name)
            {
                case "Read": il.Emit(OpCodes.Ldloc_0); il.Emit(OpCodes.Pop); break;
                case "Store": il.Emit(OpCodes.Ldc_I4_0); il.Emit(OpCodes.Stloc_0); break;
                case "Address": il.Emit(OpCodes.Ldloca_S, condition); il.Emit(OpCodes.Pop); break;
            }
            il.Emit(OpCodes.Ldc_I4_1);
            il.Emit(OpCodes.Ret);
        }
        // Keep the body and the two-part condition fixed. A continue
        // reaches the first test, a break reaches the exit. Redirecting
        // an edge into the body or past the first test must stop induction.
        foreach (string name in new[] { "Continue", "Break", "IntoBody", "PastTest", "RepeatBody", "PastInvariant" })
        {
            var method = cases.DefineMethod(name, flags, typeof(bool), [typeof(bool)]);
            method.SetCustomAttribute(new CustomAttributeBuilder(ctor, []));
            var il = method.GetILGenerator();
            var header = il.DefineLabel();
            var measure = il.DefineLabel();
            var body = il.DefineLabel();
            var test = il.DefineLabel();
            var second = il.DefineLabel();
            var exit = il.DefineLabel();

            if (name == "IntoBody")
            {
                il.Emit(OpCodes.Ldarg_0);
                il.Emit(OpCodes.Brtrue_S, body);
            }
            il.Emit(OpCodes.Br_S, test);
            il.MarkLabel(header);
            if (name == "PastInvariant")
            {
                il.Emit(OpCodes.Ldarg_0);
                il.Emit(OpCodes.Brfalse_S, measure);
            }
            il.Emit(OpCodes.Ldc_I4_1);
            il.Emit(OpCodes.Call, invariant);
            il.MarkLabel(measure);
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Conv_I8);
            il.Emit(OpCodes.Call, decreases);
            il.MarkLabel(body);
            il.Emit(OpCodes.Ldc_I4_0);
            il.Emit(OpCodes.Starg_S, (byte)0);
            if (name == "RepeatBody")
            {
                il.Emit(OpCodes.Ldarg_0);
                il.Emit(OpCodes.Brtrue_S, body);
            }
            il.Emit(OpCodes.Br_S, name == "Break" ? exit : name == "PastTest" ? second : test);
            il.MarkLabel(test);
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Brfalse_S, exit);
            il.MarkLabel(second);
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Brtrue_S, header);
            il.MarkLabel(exit);
            il.Emit(OpCodes.Ldc_I4_1);
            il.Emit(OpCodes.Ret);
        }
        cases.CreateType();
        assembly.Save(Path.ChangeExtension(destination, "loops.dll"));
    }
}
