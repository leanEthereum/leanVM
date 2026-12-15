/** A `(publicKey, message)` pair an aggregate proves. A public key and a message are 40 bytes each. */
export interface Claim {
  publicKey: Buffer
  message: Buffer
}

/** A raw leanSPHINCS signature to aggregate: a 40-byte public key, a 40-byte message, and its signature. */
export interface SphincsSignedMessage {
  publicKey: Buffer
  message: Buffer
  signature: Buffer
}

/** A raw leanXMSS signature to aggregate, with the leaf index its bytes do not hold. */
export interface XmssSignedMessage {
  publicKey: Buffer
  message: Buffer
  leafIndex: number
  signature: Buffer
}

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
   * Builds the specification's key, as `fromSeed` and `fromBytes` do. It hashes all `2^32` one-time
   * keys, about `266 * 2^32` Keccak permutations: keep its cache (`cacheToBytes`) to load it with
   * `fromCacheBytes`.
   */
  static generate(): Promise<XmssSecretKey>
  static fromSeed(seed: Buffer): Promise<XmssSecretKey>
  /**
   * Builds a key over the leaf indices `first` to `last` only, both included, for testnets and
   * custom setups: its public key is not the specification's, so keep the range with the seed.
   * Rejects if `first > last`.
   */
  static fromSeedPruned(seed: Buffer, first: number, last: number): Promise<XmssSecretKey>
  /**
   * Builds the specification's key from its 32-byte seed, which is all `toBytes()` holds: a pruned
   * key is restored by `fromSeedPruned` with its range, or from its cache.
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
   * The key's cache, without any secret: its range, then the lowest level of its tree it stores
   * (80 MiB for the specification's key).
   */
  cacheToBytes(): Buffer
  get publicKey(): Buffer
  /** The first leaf index the key signs at: 0 unless pruned. */
  get firstLeafIndex(): number
  /** The last leaf index the key signs at: `2^32 - 1` unless pruned. */
  get lastLeafIndex(): number
  /**
   * Resolves to the signature's 2260 bytes, which do not hold `leafIndex`. Rejects if `leafIndex` is outside the
   * key's range.
   */
  sign(message: Buffer, leafIndex: number): Promise<Buffer>
}

/**
 * Throws if `signature` is not a valid leanXMSS signature of `message` under `publicKey` at `leafIndex`, an integer
 * in `[0, 2^32 - 1]`.
 */
export declare function xmssVerify(publicKey: Buffer, message: Buffer, leafIndex: number, signature: Buffer): void

/**
 * A stateless leanSPHINCS secret key. It signs at most 130,687 messages, deterministically. Building
 * a key, and each signature, hashes the first `2^10` one-time keys of the top tree, about 629
 * thousand Keccak permutations.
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
  /** The 36-byte root of the key's tree. */
  root(): Buffer
  /** Encodes the key's cache: its range and cached layer, no secret. */
  cacheToBytes(): Buffer
  /**
   * The 1188-byte proof of `slot`: its 36-byte secret, then its leaf's 32 36-byte siblings. Throws outside the
   * range.
   */
  proof(slot: number): Buffer
}

/**
 * Throws if `proof` does not open `slot` under `root`. `slot` is an integer up to
 * `Number.MAX_SAFE_INTEGER`.
 */
export declare function vrfVerify(root: Buffer, slot: number, proof: Buffer): void

/**
 * A recursive proof that each listed public key signed its message. Every instance has been
 * proven by `aggregate` or verified by `Aggregate.fromBytes`. Its encoding is the proof alone:
 * send the claims alongside it, or let the receiver rebuild them.
 */
export declare class Aggregate {
  private constructor()
  /**
   * Verifies that a proof proves exactly the given claims, which may come in any order; a repeated
   * claim counts once. An omitted list means no claims of that scheme. Rejects when the bytes are
   * not a proof of exactly these claims.
   */
  static fromBytes(data: Buffer, claims?: { xmss?: Array<Claim>; sphincs?: Array<Claim> }): Promise<Aggregate>
  /** The proof alone, without its claims. */
  toBytes(): Buffer
  /** Strictly sorted. */
  get xmssClaims(): Array<Claim>
  /** Strictly sorted. */
  get sphincsClaims(): Array<Claim>
}

/**
 * Proves every raw signature and every child's claims in one aggregate whose claims are their
 * union, or exactly `only`'s claims, in any order, each one the inputs cover (an omitted list means
 * none). Raw signatures are verified first; at most 16 children; empty input is rejected.
 */
export declare function aggregate(input?: {
  children?: Array<Aggregate>
  xmss?: Array<XmssSignedMessage>
  sphincs?: Array<SphincsSignedMessage>
  only?: { xmss?: Array<Claim>; sphincs?: Array<Claim> }
}): Promise<Aggregate>
