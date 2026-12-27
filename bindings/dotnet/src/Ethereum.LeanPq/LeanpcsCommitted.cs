namespace Ethereum.PostQuantum;

/// <summary>
/// A leanPCS commitment, ready to open once. It holds the words and their encoding until it is opened or disposed.
/// leanPCS is not zero knowledge: an opening proof reveals linear functions of the words.
/// </summary>
public sealed unsafe class LeanpcsCommitted : IDisposable
{
    private readonly LeanpcsCommittedHandle _handle;

    internal LeanpcsCommitted(LeanpcsCommittedHandle handle) => _handle = handle;

    /// <summary>Returns the 64-byte commitment: its root (40 bytes), then its out-of-domain value (24). It stays available once opened.</summary>
    public byte[] GetCommitment() => Native.Take(Native.LeanpcsCommittedCommitment(_handle, out Native.Buffer buffer), buffer);

    /// <summary>
    /// Opens the committed polynomial at <paramref name="point"/>, <c>n</c> elements of 24 bytes. Returns the claim,
    /// which ends with the value there, and the opening proof that proves it. A commitment opens once.
    /// </summary>
    /// <exception cref="LeanPqException">
    /// The point is not <c>24 n</c> bytes, which leaves the commitment to open, or the commitment is already opened.
    /// </exception>
    public (byte[] Claim, byte[] OpeningProof) Open(ReadOnlySpan<byte> point)
    {
        fixed (byte* data = point)
        {
            int status = Native.LeanpcsCommittedOpen(_handle, data, (nuint)point.Length, out Native.Buffer claim, out Native.Buffer openingProof);
            // A refused call writes neither buffer, and the first Take throws.
            return (Native.Take(status, claim), Native.Take(status, openingProof));
        }
    }

    /// <inheritdoc/>
    public void Dispose() => _handle.Dispose();
}
