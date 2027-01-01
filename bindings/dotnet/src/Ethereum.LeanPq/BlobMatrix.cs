namespace Ethereum.PostQuantum;

/// <summary>
/// 1 to <see cref="LeanPq.MaxBlobs"/> data-availability blobs, encoded and committed to. An aggregation that takes it
/// proves them; it does not consume it.
/// </summary>
public sealed unsafe class BlobMatrix : IDisposable
{
    private BlobMatrix(BlobMatrixHandle handle) => Handle = handle;

    internal BlobMatrixHandle Handle { get; }

    /// <summary>Encodes the blobs, each <see cref="LeanPq.BlobLength"/> bytes, and commits to them.</summary>
    /// <exception cref="ArgumentException">A blob is not <see cref="LeanPq.BlobLength"/> bytes.</exception>
    /// <exception cref="LeanPqException">There are not 1 to <see cref="LeanPq.MaxBlobs"/> blobs.</exception>
    public static BlobMatrix Build(IReadOnlyList<byte[]> blobs)
    {
        ArgumentNullException.ThrowIfNull(blobs);
        byte[][] copy = [.. blobs];
        // The native side rejects these counts too; checking first bounds the allocation.
        if (copy.Length is < 1 or > LeanPq.MaxBlobs)
        {
            throw new LeanPqException($"a blob matrix takes 1 to {LeanPq.MaxBlobs} blobs, got {copy.Length}");
        }
        byte[] records = new byte[copy.Length * LeanPq.BlobLength];
        for (int index = 0; index < copy.Length; index++)
        {
            byte[] blob = copy[index] ?? throw new ArgumentNullException(nameof(blobs), "a blob is null");
            Native.RequireLength(blob, LeanPq.BlobLength, "blob");
            blob.CopyTo(records.AsSpan(index * LeanPq.BlobLength));
        }
        fixed (byte* data = records)
        {
            return new(Native.Created(Native.BlobMatrixCreate(data, (nuint)copy.Length, out BlobMatrixHandle handle), handle));
        }
    }

    /// <summary>Returns the 40-byte DA commitment an aggregation of these blobs carries.</summary>
    public byte[] GetCommitment() => Native.Take(Native.BlobMatrixCommitment(Handle, out Native.Buffer buffer), buffer);

    /// <inheritdoc/>
    public void Dispose() => Handle.Dispose();
}
