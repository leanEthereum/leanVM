namespace Ethereum.PostQuantum;

/// <summary>
/// A VRF key: a 32-byte seed and its slots, the whole tree unless pruned. Dispose it to free its native memory.
/// </summary>
public sealed unsafe class VrfKey : IDisposable
{
    private readonly VrfKeyHandle _handle;

    private VrfKey(VrfKeyHandle handle) => _handle = handle;

    /// <summary>
    /// Builds the key over the full tree. It hashes all 2^32 slots, which is slow:
    /// keep its cache (<see cref="CacheToBytes"/>) to rebuild it with <see cref="FromCacheBytes"/>.
    /// </summary>
    /// <exception cref="ArgumentException">The seed is not 32 bytes.</exception>
    public static VrfKey FromSeed(ReadOnlySpan<byte> seed)
    {
        Native.RequireLength(seed, LeanPq.SeedLength, nameof(seed));
        fixed (byte* data = seed)
        {
            return new(Native.Created(Native.VrfKeyFromSeed(data, (nuint)seed.Length, out VrfKeyHandle handle), handle));
        }
    }

    /// <summary>
    /// Builds a key over the slots <c>first</c> to <c>last</c> only, both included, for testnets: its
    /// root is not the full tree's, so keep the range with the seed. Hashes every slot of the range,
    /// which must be nonempty.
    /// </summary>
    /// <exception cref="ArgumentException">The seed is not 32 bytes.</exception>
    /// <exception cref="LeanPqException">The range is empty.</exception>
    public static VrfKey FromSeedPruned(ReadOnlySpan<byte> seed, uint first, uint last)
    {
        Native.RequireLength(seed, LeanPq.SeedLength, nameof(seed));
        fixed (byte* data = seed)
        {
            return new(Native.Created(Native.VrfKeyFromSeedPruned(data, (nuint)seed.Length, first, last, out VrfKeyHandle handle), handle));
        }
    }

    /// <summary>
    /// Rebuilds a key from its seed, its root and a cache from <see cref="CacheToBytes"/>, without
    /// hashing the range.
    /// </summary>
    /// <exception cref="ArgumentException">The seed is not 32 bytes or the root not 40.</exception>
    /// <exception cref="LeanPqException">The cache is malformed or does not lead to the root.</exception>
    public static VrfKey FromCacheBytes(ReadOnlySpan<byte> seed, ReadOnlySpan<byte> root, ReadOnlySpan<byte> cache)
    {
        Native.RequireLength(seed, LeanPq.SeedLength, nameof(seed));
        Native.RequireLength(root, LeanPq.VrfRootLength, nameof(root));
        fixed (byte* seedPointer = seed)
        fixed (byte* rootPointer = root)
        fixed (byte* cachePointer = cache)
        {
            int status = Native.VrfKeyFromCacheBytes(
                seedPointer, (nuint)seed.Length,
                rootPointer, (nuint)root.Length,
                cachePointer, (nuint)cache.Length,
                out VrfKeyHandle handle);
            return new(Native.Created(status, handle));
        }
    }

    /// <summary>Encodes the key's cache: its ERC-8519 header, range and cached layer, no secret.</summary>
    public byte[] CacheToBytes() => Native.Take(Native.VrfKeyCacheToBytes(_handle, out Native.Buffer buffer), buffer);

    /// <summary>Returns the 40-byte root of the key's tree.</summary>
    public byte[] GetRoot() => Native.Take(Native.VrfKeyRoot(_handle, out Native.Buffer buffer), buffer);

    /// <summary>
    /// Returns the 1320-byte proof of a slot of the range: its 40-byte secret, then its leaf's 32 40-byte siblings.
    /// </summary>
    /// <exception cref="LeanPqException">The slot is outside the range.</exception>
    public byte[] GetProof(uint slot) => Native.Take(Native.VrfKeyProof(_handle, slot, out Native.Buffer buffer), buffer);

    /// <inheritdoc/>
    public void Dispose() => _handle.Dispose();
}
