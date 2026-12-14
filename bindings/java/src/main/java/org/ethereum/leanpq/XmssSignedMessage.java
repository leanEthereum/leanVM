package org.ethereum.leanpq;

import java.util.Arrays;
import java.util.HexFormat;
import java.util.Objects;

/**
 * A raw leanXMSS signature with the 40-byte public key and 40-byte message it signs, and the
 * unsigned 32-bit leaf index it was made at, which its bytes do not hold.
 */
public final class XmssSignedMessage {
    /** The native record: public key, message, leaf index (4 bytes, little-endian), signature. */
    static final int RECORD_LENGTH = Native.CLAIM_LENGTH + Native.LEAF_INDEX_LENGTH + Native.XMSS_SIGNATURE_LENGTH;

    private final byte[] publicKey;
    private final byte[] message;
    private final long leafIndex;
    private final byte[] signature;

    /**
     * Throws {@link IllegalArgumentException} if the public key or the message is not 40 bytes, or
     * the leaf index does not fit an unsigned 32-bit integer.
     */
    public XmssSignedMessage(byte[] publicKey, byte[] message, long leafIndex, byte[] signature) {
        this.publicKey = Native.requireLength(publicKey, Native.PUBLIC_KEY_LENGTH, "publicKey").clone();
        this.message = Native.requireLength(message, Native.MESSAGE_LENGTH, "message").clone();
        Native.u32(leafIndex, "leafIndex");
        this.leafIndex = leafIndex;
        this.signature = Objects.requireNonNull(signature, "signature").clone();
    }

    public byte[] publicKey() {
        return publicKey.clone();
    }

    public byte[] message() {
        return message.clone();
    }

    /** The leaf index the signature was made at. */
    public long leafIndex() {
        return leafIndex;
    }

    public byte[] signature() {
        return signature.clone();
    }

    /** Writes this entry's {@code pk|msg|leaf index|sig} record, requiring a 2260-byte signature. */
    void writeRecord(byte[] records, int offset) {
        if (signature.length != Native.XMSS_SIGNATURE_LENGTH) {
            throw new IllegalArgumentException("leanXMSS signature must be exactly " + Native.XMSS_SIGNATURE_LENGTH + " bytes, got " + signature.length);
        }
        System.arraycopy(publicKey, 0, records, offset, publicKey.length);
        offset += publicKey.length;
        System.arraycopy(message, 0, records, offset, message.length);
        offset += message.length;
        for (int shift = 0; shift < Native.LEAF_INDEX_LENGTH; shift++) {
            records[offset + shift] = (byte) (leafIndex >>> (8 * shift));
        }
        offset += Native.LEAF_INDEX_LENGTH;
        System.arraycopy(signature, 0, records, offset, signature.length);
    }

    @Override
    public boolean equals(Object other) {
        return other instanceof XmssSignedMessage that
            && Arrays.equals(publicKey, that.publicKey)
            && Arrays.equals(message, that.message)
            && leafIndex == that.leafIndex
            && Arrays.equals(signature, that.signature);
    }

    @Override
    public int hashCode() {
        return 31 * (31 * (31 * Arrays.hashCode(publicKey) + Arrays.hashCode(message)) + Long.hashCode(leafIndex)) + Arrays.hashCode(signature);
    }

    @Override
    public String toString() {
        HexFormat hex = HexFormat.of();
        return "XmssSignedMessage[publicKey=" + hex.formatHex(publicKey) + ", message=" + hex.formatHex(message) + ", leafIndex=" + leafIndex + "]";
    }
}
