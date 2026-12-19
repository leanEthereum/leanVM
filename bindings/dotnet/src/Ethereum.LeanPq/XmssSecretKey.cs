namespace Ethereum.PostQuantum;

/// <summary>
/// A stateful leanXMSS secret key that signs at unsigned 32-bit leaf indices. Never sign two
/// different messages at the same leaf index. Dispose it promptly to release its native allocation.
/// </summary>
public sealed unsafe class XmssSecretKey : IDisposable
{
    private readonly XmssKeyHandle _handle;

    private XmssSecretKey(XmssKeyHandle handle) => _handle = handle;

    /// <summary>
    /// Generates a key from fresh randomness. Hashes all 2^32 one-time keys, about 266 * 2^32 Keccak
    /// permutations: keep its cache (<see cref="CacheToBytes"/>) to load it with <see cref="FromCacheBytes"/>.
    /// </summary>
    public static XmssSecretKey Generate() =>
        new(Native.Created(Native.XmssGenerate(out XmssKeyHandle handle), handle));

    /// <summary>
    /// Derives a key from a 32-byte seed; the seed is the key's entire secret material. As slow as
    /// <see cref="Generate"/>.
    /// </summary>
    /// <exception cref="ArgumentException">The seed is not 32 bytes.</exception>
    public static XmssSecretKey FromSeed(ReadOnlySpan<byte> seed)
    {
        Native.RequireLength(seed, LeanPq.SeedLength, nameof(seed));
        return FromBytes(seed);
    }

    /// <summary>
    /// Derives a key over the leaf indices <paramref name="first"/> to <paramref name="last"/> only,
    /// both included, for testnets and custom setups: over <c>0..2^b - 1</c> it is the specification's
    /// key pruned at <c>b</c>, and any other range is outside the specification. Keep the range with the
    /// seed, and never derive two keys from one seed.
    /// </summary>
    /// <exception cref="ArgumentException">The seed is not 32 bytes.</exception>
    /// <exception cref="LeanPqException">The range is empty.</exception>
    public static XmssSecretKey FromSeedPruned(ReadOnlySpan<byte> seed, uint first, uint last)
    {
        Native.RequireLength(seed, LeanPq.SeedLength, nameof(seed));
        fixed (byte* data = seed)
        {
            return new(Native.Created(Native.XmssFromSeedPruned(data, (nuint)seed.Length, first, last, out XmssKeyHandle handle), handle));
        }
    }

    /// <summary>
    /// Builds the specification's key from its 32-byte seed, which is all <see cref="ToBytes"/> holds: a
    /// pruned key is restored by <see cref="FromSeedPruned"/> with its range, or from its cache. As slow
    /// as <see cref="Generate"/>.
    /// </summary>
    /// <exception cref="LeanPqException">The bytes are not a key.</exception>
    public static XmssSecretKey FromBytes(ReadOnlySpan<byte> bytes)
    {
        fixed (byte* data = bytes)
        {
            return new(Native.Created(Native.XmssFromBytes(data, (nuint)bytes.Length, out XmssKeyHandle handle), handle));
        }
    }

    /// <summary>
    /// Loads a key, pruned or not, from its 32-byte seed, its 40-byte public key and the bytes of
    /// <see cref="CacheToBytes"/>, building no tree. The cache is checked against the public key.
    /// </summary>
    /// <exception cref="ArgumentException">The seed is not 32 bytes or the public key is not 40 bytes.</exception>
    /// <exception cref="LeanPqException">The cache is not this key's.</exception>
    public static XmssSecretKey FromCacheBytes(ReadOnlySpan<byte> seed, ReadOnlySpan<byte> publicKey, ReadOnlySpan<byte> cache)
    {
        Native.RequireLength(seed, LeanPq.SeedLength, nameof(seed));
        Native.RequireLength(publicKey, LeanPq.PublicKeyLength, nameof(publicKey));
        fixed (byte* seedPointer = seed)
        fixed (byte* publicKeyPointer = publicKey)
        fixed (byte* cachePointer = cache)
        {
            int status = Native.XmssFromCacheBytes(
                seedPointer, (nuint)seed.Length,
                publicKeyPointer, (nuint)publicKey.Length,
                cachePointer, (nuint)cache.Length,
                out XmssKeyHandle handle);
            return new(Native.Created(status, handle));
        }
    }

    /// <summary>Returns the 32-byte secret seed.</summary>
    public byte[] ToBytes() => Native.Take(Native.XmssToBytes(_handle, out Native.Buffer buffer), buffer);

    /// <summary>
    /// Returns the key's cache, without any secret: its range, then the lowest level of its tree it
    /// stores (80 MiB for the specification's key).
    /// </summary>
    public byte[] CacheToBytes() => Native.Take(Native.XmssCacheToBytes(_handle, out Native.Buffer buffer), buffer);

    /// <summary>Returns the 40-byte public key.</summary>
    public byte[] GetPublicKey() => Native.Take(Native.XmssPublicKey(_handle, out Native.Buffer buffer), buffer);

    /// <summary>Returns the first and the last leaf index the key signs at: every one unless pruned.</summary>
    public (uint First, uint Last) GetLeafIndices()
    {
        Native.Check(Native.XmssLeafIndices(_handle, out uint first, out uint last));
        return (first, last);
    }

    /// <summary>Signs a 40-byte message at a leaf index, returning a 2264-byte signature that starts with the leaf index.</summary>
    /// <exception cref="ArgumentException">The message is not 40 bytes.</exception>
    /// <exception cref="LeanPqException">The leaf index is outside the key's range.</exception>
    public byte[] Sign(ReadOnlySpan<byte> message, uint leafIndex)
    {
        Native.RequireLength(message, LeanPq.MessageLength, nameof(message));
        fixed (byte* data = message)
        {
            return Native.Take(Native.XmssSign(_handle, data, (nuint)message.Length, leafIndex, out Native.Buffer buffer), buffer);
        }
    }

    /// <inheritdoc/>
    public void Dispose() => _handle.Dispose();
}
