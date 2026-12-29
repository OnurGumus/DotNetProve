using System;
using System.Runtime.CompilerServices;

public static class Helpers
{
    static int ToInt<T>(T value) where T : struct, Enum => Unsafe.As<T, int>(ref value);
    public static int Day(DayOfWeek d) => ToInt(d);

    public static int EnumBits<T>(T value) where T : struct, Enum => Unsafe.As<T, int>(ref value);

    static uint Bits<T>(T value) => Unsafe.As<T, uint>(ref value);
    public static uint Number(int x) => Bits(x);

#if OPEN_CAST
    public static uint Any<T>(T value) => Bits(value);
#endif
#if RECORD_CAST
    public static uint Order(Stable.Order order) => Bits(order);
#endif
}

public static class NativeValues
{
    public static unsafe bool Same<T>(T value) where T : unmanaged { T* p = &value; return p != null; }
    static int Sum(ReadOnlySpan<int> items) { int sum = 0; foreach (int n in items) sum += n; return sum; }
    public static int Total(int a, int b, int c) => Sum([a, b, c]);
#if OPEN_POINTER
    public static unsafe bool Open<T>(T* value) => value != null;
#endif
}

public unsafe class Handle<T> where T : unmanaged
{
    public T* Value { get; set; }
}
