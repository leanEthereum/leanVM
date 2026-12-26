package org.ethereum.leanpq;

import java.util.Arrays;
import java.util.HexFormat;
import java.util.Objects;

/**
 * A leanPCS claim with the opening that proves it. The claim is {@code 90 + 24 n} bytes: version 1,
 * {@code n}, the commitment (64), the point ({@code 24 n}) and the value (24).
 */
public final class PcsOpenedClaim {
    private final byte[] claim;
    private final byte[] opening;

    public PcsOpenedClaim(byte[] claim, byte[] opening) {
        this.claim = Objects.requireNonNull(claim, "claim").clone();
        this.opening = Objects.requireNonNull(opening, "opening").clone();
    }

    public byte[] claim() {
        return claim.clone();
    }

    public byte[] opening() {
        return opening.clone();
    }

    @Override
    public boolean equals(Object other) {
        return other instanceof PcsOpenedClaim that
            && Arrays.equals(claim, that.claim)
            && Arrays.equals(opening, that.opening);
    }

    @Override
    public int hashCode() {
        return 31 * Arrays.hashCode(claim) + Arrays.hashCode(opening);
    }

    @Override
    public String toString() {
        return "PcsOpenedClaim[claim=" + HexFormat.of().formatHex(claim) + ", opening=" + opening.length + " bytes]";
    }
}
