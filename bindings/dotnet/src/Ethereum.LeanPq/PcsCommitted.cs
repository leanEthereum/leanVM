namespace Ethereum.PostQuantum;

/// <summary>
/// A leanPCS commitment, ready to open once. It holds the words and their encoding until it is opened or disposed.
/// leanPCS is not zero knowledge: an opening reveals linear functions of the words.
/// </summary>
public sealed unsafe class PcsCommitted : IDisposable
{
    private readonly PcsCommittedHandle _handle;

    private PcsCommitted(PcsCommittedHandle handle) => _handle = handle;

    /// <summary>
    /// Commits to <c>2^n</c> words, <c>16 &lt;= n &lt;= 30</c> as a span holds at most <c>2^30</c> words, which are
    /// copied. Bit <c>i</c> of a word is its coefficient of <c>x^i</c>. It runs on the prover's threads, one prover call at a time, as an aggregation does:
    /// call <see cref="LeanPq.Setup"/> first to choose the thread count.
    /// </summary>
    /// <exception cref="LeanPqException">
    /// The number of words is not <c>2^16</c> to <c>2^30</c>, the most a span holds, or the prover cannot run, as in a forked process.
    /// </exception>
    /// <remarks>The words are read in place: keep them readable and unchanged, by every thread, until the call returns, or pass a copy the call alone owns.</remarks>
    public static PcsCommitted Commit(ReadOnlySpan<ulong> words)
    {
        fixed (ulong* data = words)
        {
            return new(Native.Created(Native.PcsCommit(data, (nuint)words.Length, out PcsCommittedHandle handle), handle));
        }
    }

    /// <summary>Returns the 64-byte commitment: its root (40 bytes), then its out-of-domain value (24). It stays available once opened.</summary>
    public byte[] GetCommitment() => Native.Take(Native.PcsCommittedCommitment(_handle, out Native.Buffer buffer), buffer);

    /// <summary>
    /// Opens the committed polynomial at <paramref name="point"/>, <c>n</c> elements of 24 bytes. Returns the claim,
    /// which ends with the value there, and the opening that proves it. A commitment opens once.
    /// </summary>
    /// <exception cref="LeanPqException">
    /// The point is not <c>24 n</c> bytes, which leaves the commitment to open, or the commitment is already opened.
    /// </exception>
    public (byte[] Claim, byte[] Opening) Open(ReadOnlySpan<byte> point)
    {
        fixed (byte* data = point)
        {
            int status = Native.PcsCommittedOpen(_handle, data, (nuint)point.Length, out Native.Buffer claim, out Native.Buffer opening);
            // A refused call writes neither buffer, and the first Take throws.
            return (Native.Take(status, claim), Native.Take(status, opening));
        }
    }

    /// <inheritdoc/>
    public void Dispose() => _handle.Dispose();
}
