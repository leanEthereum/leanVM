using System.Buffers.Binary;

namespace Ethereum.PostQuantum;

/// <summary>
/// A raw leanXMSS signature with the 40-byte public key and 40-byte message it signs, and the leaf index it was made
/// at, which its bytes do not hold.
/// </summary>
public sealed class XmssSignedMessage : IEquatable<XmssSignedMessage>
{
    /// <summary>The native record: public key, message, leaf index (4 bytes, little-endian), signature.</summary>
    internal const int RecordLength = Native.ClaimLength + sizeof(uint) + LeanPq.XmssSignatureLength;

    private readonly byte[] _publicKey;
    private readonly byte[] _message;
    private readonly byte[] _signature;

    /// <summary>Creates a signed message from a copy of the public key, message and signature, and the leaf index.</summary>
    /// <exception cref="ArgumentException">The public key is not 40 bytes or the message is not 40 bytes.</exception>
    public XmssSignedMessage(ReadOnlySpan<byte> publicKey, ReadOnlySpan<byte> message, uint leafIndex, ReadOnlySpan<byte> signature)
    {
        Native.RequireLength(publicKey, LeanPq.PublicKeyLength, nameof(publicKey));
        Native.RequireLength(message, LeanPq.MessageLength, nameof(message));
        _publicKey = publicKey.ToArray();
        _message = message.ToArray();
        LeafIndex = leafIndex;
        _signature = signature.ToArray();
    }

    /// <summary>The 40-byte public key.</summary>
    public ReadOnlySpan<byte> PublicKey => _publicKey;

    /// <summary>The 40-byte message.</summary>
    public ReadOnlySpan<byte> Message => _message;

    /// <summary>The leaf index the signature was made at.</summary>
    public uint LeafIndex { get; }

    /// <summary>The signature's 2260 bytes.</summary>
    public ReadOnlySpan<byte> Signature => _signature;

    /// <summary>Writes this entry's <c>pk|msg|leaf index|sig</c> record, requiring a 2260-byte signature.</summary>
    internal void WriteRecord(Span<byte> record)
    {
        if (_signature.Length != LeanPq.XmssSignatureLength)
        {
            throw new ArgumentException($"leanXMSS signature must be exactly {LeanPq.XmssSignatureLength} bytes, got {_signature.Length}");
        }
        _publicKey.CopyTo(record);
        _message.CopyTo(record[LeanPq.PublicKeyLength..]);
        BinaryPrimitives.WriteUInt32LittleEndian(record[Native.ClaimLength..], LeafIndex);
        _signature.CopyTo(record[(Native.ClaimLength + sizeof(uint))..]);
    }

    /// <inheritdoc/>
    public bool Equals(XmssSignedMessage? other) =>
        other is not null
        && _publicKey.AsSpan().SequenceEqual(other._publicKey)
        && _message.AsSpan().SequenceEqual(other._message)
        && LeafIndex == other.LeafIndex
        && _signature.AsSpan().SequenceEqual(other._signature);

    /// <inheritdoc/>
    public override bool Equals(object? obj) => Equals(obj as XmssSignedMessage);

    /// <inheritdoc/>
    public override int GetHashCode()
    {
        HashCode hash = new();
        hash.AddBytes(_publicKey);
        hash.AddBytes(_message);
        hash.Add(LeafIndex);
        hash.AddBytes(_signature);
        return hash.ToHashCode();
    }

    /// <inheritdoc/>
    public override string ToString() =>
        $"XmssSignedMessage[PublicKey={Convert.ToHexStringLower(_publicKey)}, Message={Convert.ToHexStringLower(_message)}, LeafIndex={LeafIndex}]";
}
