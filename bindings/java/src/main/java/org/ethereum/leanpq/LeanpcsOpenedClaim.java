package org.ethereum.leanpq;

import java.util.Arrays;
import java.util.HexFormat;
import java.util.Objects;

/**
 * A leanPCS claim with the opening proof that proves it. The claim is {@code 66 + 24 n} bytes: version 1,
 * {@code n}, the commitment (40), the point ({@code 24 n}) and the value (24).
 */
public final class LeanpcsOpenedClaim {
    private final byte[] claim;
    private final byte[] openingProof;

    public LeanpcsOpenedClaim(byte[] claim, byte[] openingProof) {
        this.claim = Objects.requireNonNull(claim, "claim").clone();
        this.openingProof = Objects.requireNonNull(openingProof, "openingProof").clone();
    }

    public byte[] claim() {
        return claim.clone();
    }

    public byte[] openingProof() {
        return openingProof.clone();
    }

    @Override
    public boolean equals(Object other) {
        return other instanceof LeanpcsOpenedClaim that
            && Arrays.equals(claim, that.claim)
            && Arrays.equals(openingProof, that.openingProof);
    }

    @Override
    public int hashCode() {
        return 31 * Arrays.hashCode(claim) + Arrays.hashCode(openingProof);
    }

    @Override
    public String toString() {
        return "LeanpcsOpenedClaim[claim=" + HexFormat.of().formatHex(claim) + ", openingProof=" + openingProof.length + " bytes]";
    }
}
