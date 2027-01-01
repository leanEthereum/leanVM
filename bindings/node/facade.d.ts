/** A `(publicKey, message)` pair an aggregate proves. A public key and a message are 40 bytes each. */
export interface Claim {
  publicKey: Buffer
  message: Buffer
}

/** A raw signature to aggregate: a 40-byte public key, a 40-byte message, and its signature. */
export interface SignedMessage {
  publicKey: Buffer
  message: Buffer
  signature: Buffer
}

/** A leanPCS claim and the opening proof that proves it. A claim on `2^n` words is `66 + 24 n` bytes. */
export interface LeanpcsOpenedClaim {
  claim: Buffer
  openingProof: Buffer
}

/** The bounds of `logInvRate`. */
export declare const MIN_LOG_INV_RATE: number
export declare const MAX_LOG_INV_RATE: number

/** The fewest variables `n` of a leanPCS commitment: at least `2^16` words. */
export declare const LEANPCS_MIN_VARIABLES: number
/** The most variables `n` of a leanPCS commitment: at most `2^32` words. */
export declare const LEANPCS_MAX_VARIABLES: number
/** The most claims in a leanPCS statement. */
export declare const LEANPCS_MAX_CLAIMS_PER_STATEMENT: number
/** Byte length of a leanPCS element: a coordinate of a point, a value. */
export declare const LEANPCS_ELEMENT_LEN: number
/** Byte length of a leanPCS commitment. */
export declare const LEANPCS_COMMITMENT_LEN: number
/** Byte length of a leanPCS statement. */
export declare const LEANPCS_STATEMENT_LEN: number
/** Byte length of a blob. */
export declare const BLOB_LEN: number
/** The most blobs in a `BlobMatrix`. */
export declare const MAX_BLOBS: number
/** Byte length of a DA commitment. */
export declare const DA_COMMITMENT_LEN: number

/** Proofs and signatures are compatible only between builds with the same protocol version. */
export declare const PROTOCOL_VERSION: number

/**
 * Starts the prover with `threads` threads (0, the default: one per physical core). Rejects when it
 * already runs with another count.
 */
export declare function setup(threads?: number): Promise<void>

/** When `on`, lower peak memory, slower proving. Off by default. */
export declare function setLowMemory(on: boolean): void

/**
 * Prepares `bytes` of memory so that the next aggregation runs faster. The memory stays until 12
 * seconds after that aggregation ends. Call `setup` first to choose the thread count. Does nothing
 * on Windows.
 */
export declare function warmMemory(bytes: number): Promise<void>

/**
 * A stateful leanXMSS secret key with `2^32` leaf indices. Never sign two different messages at
 * the same leaf index.
 */
export declare class XmssSecretKey {
  private constructor()
  /**
   * Builds the full key, as `fromSeed` and `fromBytes` do. It hashes all `2^32`
   * one-time keys, about `266 * 2^32` Keccak permutations: keep its cache (`cacheToBytes`) to load
   * it with `fromCacheBytes`.
   */
  static generate(): Promise<XmssSecretKey>
  static fromSeed(seed: Buffer): Promise<XmssSecretKey>
  /**
   * Builds a key with the leaf indices `0` to `2^b - 1` only, for testnets. Never use one seed
   * with two values of `b`. Rejects if `b > 32`.
   */
  static fromSeedPruned(seed: Buffer, b: number): Promise<XmssSecretKey>
  /**
   * Builds the full key from its 32-byte seed. Restore a pruned key with `fromSeedPruned` or
   * from its cache.
   */
  static fromBytes(data: Buffer): Promise<XmssSecretKey>
  /**
   * Loads a key, pruned or not, from its 32-byte seed, its 40-byte public key and the bytes of `cacheToBytes()`,
   * building no tree. The cache is checked against the public key; any other bytes reject.
   */
  static fromCacheBytes(seed: Buffer, publicKey: Buffer, cache: Buffer): Promise<XmssSecretKey>
  /** SECRET KEY MATERIAL: the 32-byte seed. */
  toBytes(): Buffer
  /**
   * The key's cache, without any secret: its ERC-8519 header and range, then the lowest level of
   * its tree it stores (10 MiB for the full key).
   */
  cacheToBytes(): Buffer
  get publicKey(): Buffer
  /** The first leaf index the key signs at: always 0. */
  get firstLeafIndex(): number
  /** The last leaf index the key signs at: `2^b - 1`. */
  get lastLeafIndex(): number
  /** Resolves to a 2264-byte signature, which starts with `leafIndex`. Rejects if `leafIndex` is outside the key's range. */
  sign(message: Buffer, leafIndex: number): Promise<Buffer>
}

/** Throws if `signature` is not a valid leanXMSS signature of `message` under `publicKey`. */
export declare function xmssVerify(publicKey: Buffer, message: Buffer, signature: Buffer): void

/**
 * A stateless leanSPHINCS secret key. It signs at most 130,687 messages, deterministically. Building
 * a key hashes the first `2^10` one-time keys of the top tree, about 629 thousand Keccak
 * permutations, and the key keeps them for signing.
 */
export declare class SphincsSecretKey {
  private constructor()
  static generate(): Promise<SphincsSecretKey>
  static fromSeed(seed: Buffer): Promise<SphincsSecretKey>
  static fromBytes(data: Buffer): Promise<SphincsSecretKey>
  /** SECRET KEY MATERIAL: the 32-byte seed. */
  toBytes(): Buffer
  get publicKey(): Buffer
  /** Resolves to a 6772-byte signature. */
  sign(message: Buffer): Promise<Buffer>
}

/** Throws if `signature` is not a valid leanSPHINCS signature of `message` under `publicKey`. */
export declare function sphincsVerify(publicKey: Buffer, message: Buffer, signature: Buffer): void

/** A VRF key: a seed and its slots, the whole tree unless pruned. */
export declare class VrfKey {
  private constructor()
  /**
   * Builds the key over the full tree. It hashes all `2^32` slots, which is slow: keep its
   * cache (`cacheToBytes()`) to rebuild it with `fromCacheBytes`. Rejects a bad seed or a range.
   */
  static fromSeed(seed: Buffer): Promise<VrfKey>
  /**
   * Builds a key over the slots `first` to `last` only, both included, for testnets: its root is not the full
   * tree's, so keep the range with the seed. Hashes every slot of the range. Rejects a bad seed or an empty range.
   */
  static fromSeedPruned(seed: Buffer, first: number, last: number): Promise<VrfKey>
  /**
   * Rebuilds a key from its seed and a cache from `cacheToBytes()`, without hashing the range.
   * Rejects a malformed cache or one that does not lead to `root`.
   */
  static fromCacheBytes(seed: Buffer, root: Buffer, cache: Buffer): Promise<VrfKey>
  /** The 40-byte root of the key's tree. */
  root(): Buffer
  /** Encodes the key's cache: its ERC-8519 header, range and cached layer, no secret. */
  cacheToBytes(): Buffer
  /**
   * The 1320-byte proof of `slot`: its 40-byte secret, then its leaf's 32 40-byte siblings. Throws outside the
   * range.
   */
  proof(slot: number): Buffer
}

/**
 * Throws if `proof` does not open `slot` under `root`. `slot` is an integer up to
 * `Number.MAX_SAFE_INTEGER`.
 */
export declare function vrfVerify(root: Buffer, slot: number, proof: Buffer): void

/** A commitment to `2^n` words of 64 bits under leanPCS, built by `leanpcsCommit`, which opens once. */
export declare class LeanpcsCommitted {
  private constructor()
  /** The 40-byte commitment, the Merkle root. */
  commitment(): Buffer
  /**
   * Opens the committed polynomial at `point`, `n` elements of 24 bytes each, and resolves to the
   * claim and its opening proof. A commitment opens once. A point of another length rejects and
   * leaves it to open.
   */
  open(point: Buffer): Promise<LeanpcsOpenedClaim>
}

/**
 * Commits to `2^n` words, `16 <= n <= 32`, on the prover's threads. Call `setup` first to choose the
 * thread count. Rejects any other number of words.
 */
export declare function leanpcsCommit(words: BigUint64Array): Promise<LeanpcsCommitted>

/** Throws if `claim` is not a leanPCS claim or `openingProof` does not prove it. */
export declare function leanpcsVerify(claim: Buffer, openingProof: Buffer): void

/**
 * The 40-byte statement of an ordered list of 1 to `LEANPCS_MAX_CLAIMS_PER_STATEMENT` claims, which an aggregate
 * proves. It does not check any opening proof. Throws for another number of claims or for bytes that are not a claim.
 */
export declare function leanpcsStatement(claims: Array<Buffer>): Buffer

/** 1 to `MAX_BLOBS` data-availability blobs, encoded and committed to, built by `blobMatrix`. */
export declare class BlobMatrix {
  private constructor()
  /** The 40-byte DA commitment an aggregation of these blobs carries. */
  commitment(): Buffer
}

/**
 * Encodes and commits to 1 to `MAX_BLOBS` blobs of `BLOB_LEN` bytes each. Rejects any other count or
 * length.
 */
export declare function blobMatrix(blobs: Array<Buffer>): Promise<BlobMatrix>

/**
 * A recursive proof that each listed public key signed its message, and that the opening proofs of
 * each listed leanPCS statement's claims verified, and, with a DA commitment, that it commits to blobs
 * proven encoded. Every instance has been proven by `aggregate` or verified by `Aggregate.fromBytes`.
 * Its encoding is the proof alone: send the claims, statements and DA commitment alongside it, or let
 * the receiver rebuild them.
 */
export declare class Aggregate {
  private constructor()
  /**
   * Verifies that a proof proves exactly the given claims, leanPCS statements and DA commitment. The
   * lists may come in any order; a repeat counts once. An omitted list or commitment means none.
   * Rejects when the bytes are not a proof of exactly these.
   */
  static fromBytes(
    data: Buffer,
    claims?: {
      xmss?: Array<Claim>
      sphincs?: Array<Claim>
      leanpcsStatements?: Array<Buffer>
      daCommitment?: Buffer
    },
  ): Promise<Aggregate>
  /** The proof alone, without its claims, statements and DA commitment. */
  toBytes(): Buffer
  /** Strictly sorted. */
  get xmssClaims(): Array<Claim>
  /** Strictly sorted. */
  get sphincsClaims(): Array<Claim>
  /** The 40-byte leanPCS statements, strictly sorted by their bytes. */
  get leanpcsStatements(): Array<Buffer>
  /** The 40-byte DA commitment, if the proof carries one. */
  get daCommitment(): Buffer | null
}

/**
 * Proves every raw signature, every raw leanPCS opening proof and every child's claims and statements in
 * one aggregate that proves their union, or exactly `only`'s claims and statements, in any order, each
 * one the inputs cover (an omitted list means none). `leanpcsOpeningProofs` holds the claims of at most
 * one statement, in order, each with its opening proof: the result proves their `leanpcsStatement`.
 * With `blobs`, the result proves them encoded and carries their DA commitment. Without, it carries the
 * first child's that has one. With `only`, it carries exactly `only.daCommitment`: the blobs' when there
 * are blobs, otherwise a child's or none.
 * Raw signatures and opening proofs are verified first; at most 32 children, within the size budget.
 * `logInvRate` (1 to 4) sets the proof's rate to `2^-logInvRate`: higher gives a smaller proof but
 * slower proving and more memory.
 */
export declare function aggregate(input: {
  children?: Array<Aggregate>
  xmss?: Array<SignedMessage>
  sphincs?: Array<SignedMessage>
  leanpcsOpeningProofs?: Array<LeanpcsOpenedClaim>
  blobs?: BlobMatrix
  only?: { xmss?: Array<Claim>; sphincs?: Array<Claim>; leanpcsStatements?: Array<Buffer>; daCommitment?: Buffer }
  logInvRate: number
}): Promise<Aggregate>
