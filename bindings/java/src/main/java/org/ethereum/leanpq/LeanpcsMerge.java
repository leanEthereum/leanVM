package org.ethereum.leanpq;

import java.util.List;

/**
 * Two statements that the children of an aggregation prove, each by its claims' 40-byte hashes
 * ({@link LeanPq#leanpcsClaimHash}), the same one twice if wanted, at most
 * {@link LeanPq#LEANPCS_MAX_CLAIMS_PER_STATEMENT} together. The result also proves the statement
 * ({@link LeanPq#leanpcsStatementOfHashes}) of the first's then the second's.
 */
public record LeanpcsMerge(List<byte[]> first, List<byte[]> second) {
    public LeanpcsMerge {
        first = List.copyOf(first);
        second = List.copyOf(second);
    }
}
