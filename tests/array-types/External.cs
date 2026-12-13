// An external enum can have the same full name as a CLR primitive.
namespace System;

public enum UInt32 : byte { Zero }
public enum Int16 : long { Zero }
