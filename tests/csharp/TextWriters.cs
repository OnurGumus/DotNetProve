using System.Diagnostics.Contracts;
using System.IO;
using System.Text;

public class RecordingWriter : TextWriter
{
    public override Encoding Encoding => Encoding.UTF8;
    public int Last;
    public sealed override void Write(int value) => Last = value;
    public override void WriteLine(int value) => Last = value;
}

public sealed class IncrementingWriter : RecordingWriter
{
    public override void WriteLine(int value) => Last = unchecked(value + 1);
}

public sealed class WriterHolder
{
    public TextWriter Output;
    public RecordingWriter Recorder;
}

public static class WriterChecks
{
    [Prove]
    static bool SealedWrite(TextWriter writer, RecordingWriter recorder, int value)
    {
        if (recorder == null || !ReferenceEquals(writer, recorder)) return true;
        writer.Write(value);
        return recorder.Last == value;
    }

    [ProveFails("recorder = new IncrementingWriter()")]
    static bool OpenWriteLine(RecordingWriter recorder, int value)
    {
        if (recorder == null) return true;
        TextWriter writer = recorder;
        writer.WriteLine(value);
        return recorder.Last == value;
    }

    // Ruling out the known counterexample leaves unknown subclasses.
    // A passing run with a plain RecordingWriter proves nothing about them.
    [ProveFails("skipped: a virtual call to System.IO.TextWriter::WriteLine")]
    static bool OtherRecorder(RecordingWriter recorder, int value)
    {
        if (recorder == null || recorder is IncrementingWriter) return true;
        recorder.WriteLine(value);
        return recorder.Last == value;
    }

    [Prove]
    static bool CheckedWriterType(TextWriter writer, int value)
    {
        if (writer is not IncrementingWriter recorder) return true;
        writer.WriteLine(value);
        return recorder.Last == unchecked(value + 1);
    }

    static TextWriter CreateIncrementingWriter()
    {
        Contract.Ensures(Contract.Result<TextWriter>() is IncrementingWriter);
        return new IncrementingWriter();
    }

    [Prove]
    static bool WriteThroughContract(int value)
    {
        TextWriter writer = CreateIncrementingWriter();
        writer.WriteLine(value);
        return ((IncrementingWriter)writer).Last == unchecked(value + 1);
    }

    [ProveFails("returns false")]
    static bool WrongContractWrite()
    {
        TextWriter writer = CreateIncrementingWriter();
        writer.WriteLine(10);
        return ((IncrementingWriter)writer).Last == 10;
    }

    // The type tests occur inside a helper. The first write is sealed,
    // while the second depends on the more specific subclass.
    static bool Record(TextWriter writer, int value)
    {
        if (writer is not RecordingWriter recorder) return true;
        writer.Write(value);
        if (writer is not IncrementingWriter) return recorder.Last == value;
        writer.WriteLine(value);
        return recorder.Last == unchecked(value + 1);
    }

    [Prove]
    static bool WriteThroughHelper(TextWriter writer, int value) => Record(writer, value);

    [Prove]
    static bool WriteThroughField(WriterHolder holder, int value) =>
        holder == null || Record(holder.Output, value);

    [Prove]
    static bool NarrowRecorder(RecordingWriter writer, int value) => Record(writer, value);

    [ProveFails("writer = RecordingWriter")]
    static bool EveryRecorderIncrements(RecordingWriter writer) =>
        writer == null || writer is IncrementingWriter;

    [Prove]
    static bool NarrowRecorderField(WriterHolder holder, int value) =>
        holder == null || Record(holder.Recorder, value);

    [Prove]
    static bool SharedRecorder(RecordingWriter writer, TextWriter other)
    {
        if (other is not IncrementingWriter || !ReferenceEquals(writer, other)) return true;
        writer.WriteLine(5);
        return writer.Last == 6;
    }

    static RecordingWriter CreateRecorder()
    {
        Contract.Ensures(Contract.Result<RecordingWriter>() is IncrementingWriter);
        return new IncrementingWriter();
    }

    [Prove]
    static bool NarrowRecorderResult(int value)
    {
        var writer = CreateRecorder();
        writer.WriteLine(value);
        return writer.Last == unchecked(value + 1);
    }

    [ProveFails("writer = RecordingWriter")]
    static bool OnlyIncrementing(TextWriter writer) =>
        writer is not RecordingWriter || writer is IncrementingWriter;

    [ProveFails("writer = new IncrementingWriter()")]
    static bool OpenAfterTypeTest(TextWriter writer, int value)
    {
        if (writer is not RecordingWriter recorder) return true;
        writer.WriteLine(value);
        return recorder.Last == value;
    }

    [ProveFails("writer = IncrementingWriter")]
    static bool WrongWriteLine(TextWriter writer)
    {
        if (writer is not IncrementingWriter recorder) return true;
        writer.WriteLine(10);
        return recorder.Last == 10;
    }

    [ProveFails("writer = another TextWriter")]
    static bool OnlyKnownWriters(TextWriter writer) =>
        writer == null || ReferenceEquals(writer, TextWriter.Null) || writer is IncrementingWriter;

    [Prove]
    static bool WriterAliases(TextWriter a, TextWriter b)
    {
        if (a is not IncrementingWriter first || b is not IncrementingWriter second) return true;
        a.WriteLine(1);
        b.WriteLine(2);
        return first.Last == (ReferenceEquals(a, b) ? 3 : 2) && second.Last == 3;
    }
}
