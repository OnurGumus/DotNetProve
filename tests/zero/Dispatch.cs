sealed class ProveAttribute : System.Attribute { }
sealed class ProveFailsAttribute : System.Attribute
{
    public ProveFailsAttribute(string reason) { }
}

interface IStep { int Step(); }
abstract class StepA : IStep { public virtual int Step() => 1; }
class StepB : StepA { public new virtual int Step() => 2; }
sealed class StepC : StepA { public override int Step() => 3; }

public interface IOpen { int Step(); }
sealed class Known : IOpen { public int Step() => 1; }

interface IExtensible { int Step(); }
public class Base : IExtensible { public virtual int Step() => 1; }

interface IBoxed { int Step(); }
struct Value : IBoxed { public int Step() => 2; }
sealed class Reference : IBoxed { public int Step() => 1; }

static class Dispatch
{
    [Prove]
    static bool StepThrough(IStep s) => s == null || s.Step() == 1 || s.Step() == 3;

    // Both implementations must be considered, and StepB hides the slot.
    [ProveFails("returns false")]
    static bool MissesHidden(IStep s) => s == null || s.Step() != 1;

    [ProveFails("returns false")]
    static bool MissesOverride(IStep s) => s == null || s.Step() != 3;

    [ProveFails("skipped: a virtual call to IOpen::Step")]
    static bool OpenInterface(IOpen s) => s == null || s.Step() == 1;

    // Another assembly can override the method through the public base.
    [ProveFails("skipped: a virtual call to IExtensible::Step")]
    static bool OpenImplementation(IExtensible s) => s == null || s.Step() == 1;

    // Enumerating only classes would falsely prove this for a boxed Value.
    [ProveFails("skipped: a virtual call to IBoxed::Step")]
    static bool BoxedImplementation(IBoxed s) => s == null || s.Step() == 1;
}
