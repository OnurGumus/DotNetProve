// The checker reads this class, but not its base, whose Dispose runs.
public sealed class Handle : Resource;

// Built with the Old that still had this class.
public class Options : Settings;
public class Worker : Lost;

// using calls the Dispose of Device's own that isn't public, not this one.
public sealed class Screen : Device { public override void Dispose() { } }
