package org.ethereum.leanpq;

import java.util.Arrays;
import java.util.HexFormat;
import java.util.Objects;

/** A raw leanSPHINCS signature with the 40-byte public key and 40-byte message it signs. */
public final class SphincsSignedMessage {
    private final byte[] publicKey;
    private final byte[] message;
    private final byte[] signature;

    public SphincsSignedMessage(byte[] publicKey, byte[] message, byte[] signature) {
        this.publicKey = Native.requireLength(publicKey, Native.PUBLIC_KEY_LENGTH, "publicKey").clone();
        this.message = Native.requireLength(message, Native.MESSAGE_LENGTH, "message").clone();
        this.signature = Objects.requireNonNull(signature, "signature").clone();
    }

    public byte[] publicKey() {
        return publicKey.clone();
    }

    public byte[] message() {
        return message.clone();
    }

    public byte[] signature() {
        return signature.clone();
    }

    /** Appends this entry's {@code pk|msg|sig} record. */
    void writeRecord(byte[] records, int offset) {
        if (signature.length != Native.SPHINCS_SIGNATURE_LENGTH) {
            throw new IllegalArgumentException(
                "leanSPHINCS signature must be exactly " + Native.SPHINCS_SIGNATURE_LENGTH + " bytes, got " + signature.length);
        }
        System.arraycopy(publicKey, 0, records, offset, publicKey.length);
        System.arraycopy(message, 0, records, offset + publicKey.length, message.length);
        System.arraycopy(signature, 0, records, offset + publicKey.length + message.length, signature.length);
    }

    @Override
    public boolean equals(Object other) {
        return other instanceof SphincsSignedMessage that
            && Arrays.equals(publicKey, that.publicKey)
            && Arrays.equals(message, that.message)
            && Arrays.equals(signature, that.signature);
    }

    @Override
    public int hashCode() {
        return 31 * (31 * Arrays.hashCode(publicKey) + Arrays.hashCode(message)) + Arrays.hashCode(signature);
    }

    @Override
    public String toString() {
        HexFormat hex = HexFormat.of();
        return "SphincsSignedMessage[publicKey=" + hex.formatHex(publicKey) + ", message=" + hex.formatHex(message) + "]";
    }
}
