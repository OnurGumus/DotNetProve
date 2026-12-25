// Only Parent.dll records that Get implements the borrowed receiver slot.
public sealed class CachingSettings : Settings
{
    int cached;
    public override int Get() => ++cached;
}
