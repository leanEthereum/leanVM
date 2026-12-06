/-
  LeanVM.Guest.B1.Sig.XmssScheme

  leanXMSS verification with Keccak-256 (`LeanXmss.verifyWithKeccak`) as pure functions of the guest's cells.
-/

module

public import LeanVM.Guest.B1.Sig.Bytes
public import LeanVM.Guest.B1.Sig.Shapes
public import Common.WithHash
import LeanVM.Guest.WithHashBridge
public import LeanVM.Guest.WithHash
import Common.SequenceFin
public import LeanXmss.Compat
import LeanXmss.Scheme
import Common.SchemeSums

/-!
# leanXMSS over cells

`LeanXmss.verifyWithKeccak` runs `LeanXmss.Verification.verify` in `Id` with Keccak-256 as the oracle. The
lemmas
here are stated for any oracle instance on `Id` with the hypothesis `XQ` that it is Keccak-256: the
kernel then never compares the instance with another term, which would unfold the hash. Each
routine is a pure function in `Id` (`*_id`, `*_succ`), and a hash of cells' bytes is the first cell
of their `hcell`, the digest's two cells (`tweakableHash_cells`).

* `verify_iff`, `xmssVerify_iff`: the root the path reaches from the one-time leaf is the key's;
* `otsLeaf_id`, `chainWalk_succ`, `chainWalk_shift`: the routines in `Id`;
* `chainStep_cells`, `recoverChain_cells` (over `xChain`), `leafHash_cells`, `messageDigest_cells`,
  `treeFold_cells` (over `xFold`): the routines on cells whose addresses' bytes are the tweaks';
* `decode_lit`, `decode_some`: a codeword is the literal of its base-4 digits, summing to `133`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Guest LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanXmss HashSig LeanXmss.Verification HashSig.OverPermutation

@[expose] public section

/-- The digest cells of the Keccak-256 hash of cells. -/
def hcell (cs : List E) : E × E := digestHalves (keccak256 (cs.flatMap cellBytes))

theorem cellsBytes_eq_flatMap (cs : List E) : cellsBytes cs = cs.flatMap cellBytes := rfl

/-- The oracle is Keccak-256. -/
def XQ (inst : HasQuery LeanXmss.HashSpec Id) : Prop :=
  ∀ x, (inst.query (spec := LeanXmss.HashSpec) x : Id HashOutput) = Node.keccakBits x

theorem xq_keccak : XQ ⟨Node.keccakBits⟩ := fun _ => rfl

variable {inst : HasQuery LeanXmss.HashSpec Id}

/-- **A hash of cells**: a tweakable hash whose input is the bytes of cells is the value of the
first cell of their `hcell`. -/
theorem tweakableHash_cells (hq : XQ inst) {P : PublicParameter} {dom : HashDomain}
    {payload : HashInput} {cs : List E} (h : tweakableHashInput P dom payload = cs.flatMap cellBytes) :
    @tweakableHashWithHash Id _ inst P dom payload = cellVal (hcell cs).1 := by
  unfold tweakableHashWithHash thWithHash
  simp only [bind, pure, oracleHashWithHash]
  rw [hq, show thInput P (hashDomainFields dom) payload = cs.flatMap cellBytes from h,
    truncateHash_keccakBits]
  rfl

theorem sequenceFin_id {α : Type} : ∀ {n : Nat} (f : Fin n → Id α), sequenceFin f = f
  | 0, f => funext fun i => i.elim0
  | n + 1, f => by
      simp only [Common.sequenceFin_succ]
      have := sequenceFin_id (fun i : Fin n => f i.succ)
      rw [this]
      funext i
      refine Fin.cases rfl (fun j => rfl) i

/-- **Verification**: the root the path reaches from the leaf the one-time signature recovers is
the key's. -/
theorem verify_iff (pk : PublicKeyFields) (msg : Message) (σ : SignatureFields) :
    @LeanXmss.Verification.verifyWithHash Id _ inst pk msg σ = true ↔
      (@otsLeafWithHash Id _ inst pk.parameter σ.leafIndex msg σ.randomizer σ.chainValues).map
        (fun leaf => @treeFoldWithHash Id _ inst pk.parameter σ.leafIndex σ.authenticationPath
          logLifetime leaf) = some pk.root := by
  rw [LeanXmss.Verification.verifyWithHash.eq_def]
  simp only [bind, pure]
  split
  next leaf h =>
    rw [decide_eq_true_iff, h]
    exact ⟨fun e => congrArg some e, fun e => Option.some.inj e⟩
  next h =>
    refine ⟨fun h' => absurd h' Bool.false_ne_true, fun h' => ?_⟩
    cases hl : @otsLeafWithHash Id _ inst pk.parameter σ.leafIndex msg σ.randomizer σ.chainValues with
    | none => rw [hl] at h'; cases h'
    | some leaf => exact absurd hl (h leaf)

theorem idRun {α : Type} (x : Id α) : Id.run x = x := rfl

theorem xmssVerify_iff (pk : PublicKeyFields) (msg : Message) (σ : SignatureFields) :
    LeanXmss.verifyWithKeccak pk.toPublicKey msg σ.toSignature = true ↔
      (@otsLeafWithHash Id _ ⟨Node.keccakBits⟩ pk.parameter σ.leafIndex msg σ.randomizer
          σ.chainValues).map
        (fun leaf => @treeFoldWithHash Id _ ⟨Node.keccakBits⟩ pk.parameter σ.leafIndex
          σ.authenticationPath logLifetime leaf) = some pk.root := by
  rw [Node.xmssVerify_eq_withHash, idRun]
  exact verify_iff pk msg σ

/-! ## The routines in `Id` -/

theorem otsLeaf_id (P : PublicParameter) (key : LeafIndex) (msg : Message)
    (R : Randomizer) (vals : ChainIndex → HashSig.Digest) :
    @otsLeafWithHash Id _ inst P key msg R vals =
      (Codeword.decode (@messageDigestWithHash Id _ inst P key msg R)).map fun enc =>
        @leafHashWithHash Id _ inst P key fun i => @recoverChainWithHash Id _ inst P key i (enc i) (vals i) := by
  rw [otsLeafWithHash.eq_def]
  simp only [bind, pure]
  split
  next enc h => rw [h, sequenceFin_id]; rfl
  next h =>
    cases h' : Codeword.decode (@messageDigestWithHash Id _ inst P key msg R) with
    | none => rfl
    | some enc => exact absurd h' (h enc)

theorem dite_of {c : Prop} [Decidable c] (h : c) {α : Sort*} (t : c → α) (e : ¬c → α) :
    dite c t e = t h := by simp [h]

theorem chainWalk_succ (P : PublicParameter) (key : LeafIndex) (i : ChainIndex)
    (start n : Nat) (v : HashSig.Digest) :
    @chainWalkWithHash Id _ inst P key i start (n + 1) v =
      if hstep : start + n < chainLength - 1 then
        @tweakableHashWithHash Id _ inst P (.chain key ⟨start + n, hstep⟩)
          (chainPayload i (@chainWalkWithHash Id _ inst P key i start n v))
      else 0 := by
  rw [chainWalk_eq_succ]
  simp only [bind]
  split <;> rfl

/-- The first step of a walk taken first. -/
theorem chainWalk_shift (P : PublicParameter) (key : LeafIndex) (i : ChainIndex) :
    ∀ (n start : Nat) (v : HashSig.Digest) (hs : start < chainLength - 1),
      start + n + 1 ≤ chainLength - 1 →
      @chainWalkWithHash Id _ inst P key i start (n + 1) v =
        @chainWalkWithHash Id _ inst P key i (start + 1) n
          (@tweakableHashWithHash Id _ inst P (.chain key ⟨start, hs⟩) (chainPayload i v))
  | 0, start, v, hs, _ => by
      rw [chainWalk_succ, dite_of (by omega), chainWalk_eq_zero, chainWalk_eq_zero]
      rfl
  | n + 1, start, v, hs, h => by
      have h1 : start + (n + 1) < chainLength - 1 := by omega
      have h2 : start + 1 + n < chainLength - 1 := by omega
      rw [chainWalk_succ, dite_of h1, chainWalk_shift P key i n start v hs (by omega),
        chainWalk_succ, dite_of h2]
      have : (⟨start + (n + 1), h1⟩ : ChainStep) = ⟨start + 1 + n, h2⟩ := Fin.ext (by simp only; omega)
      rw [this]

theorem treeFold_succ (P : PublicParameter) (key : LeafIndex)
    (path : Fin logLifetime → HashSig.Digest) (m : Nat) (v : HashSig.Digest) :
    @treeFoldWithHash Id _ inst P key path (m + 1) v =
      let current := @treeFoldWithHash Id _ inst P key path m v
      let sibling := if hlevel : m < logLifetime then path ⟨m, hlevel⟩ else 0
      if key.val.testBit m then
        @tweakableHashWithHash Id _ inst P (.node (m + 1) (key.val / 2 ^ (m + 1))) (nodePayload sibling current)
      else
        @tweakableHashWithHash Id _ inst P (.node (m + 1) (key.val / 2 ^ (m + 1))) (nodePayload current sibling) := by
  rw [treeFold_eq_succ]
  simp only [bind]

/-! ## Hashes of cells -/

/-- A cell as a leanXMSS digest. -/
def xv (x : E) : HashSig.Digest := cellVal x

/-- A cell as a leanXMSS public parameter. -/
def xpp (x : E) : PublicParameter := cellVal x

theorem bytesLE_xv (x : E) : littleEndianBytes 16 (xv x) = cellBytes x := bytesLE_cellVal x

theorem bytesLE_xpp (x : E) : littleEndianBytes 16 (xpp x) = cellBytes x := bytesLE_cellVal x

theorem bytesLE_ofNat_cell {i : Nat} (hi : i < 2 ^ 64) :
    littleEndianBytes 16 (BitVec.ofNat 128 i) = cellBytes (eOfNat i) := by
  rw [bytesLE_eq, cellBytes_eOfNat hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- A hash of cells, as a digest. -/
theorem tweakableHash_xv (hq : XQ inst) {P : PublicParameter} {dom : HashDomain}
    {payload : HashInput} {cs : List E} (h : tweakableHashInput P dom payload = cs.flatMap cellBytes) :
    @tweakableHashWithHash Id _ inst P dom payload = xv (hcell cs).1 := tweakableHash_cells hq h

/-- **A chain step over cells**, its address's bytes those of the step's tweak. -/
theorem chainStep_cells (hq : XQ inst) {pp a x : E} {key : LeafIndex} {i : ChainIndex}
    {s : ChainStep} (ha : cellBytes a = tweakBytes (.chain key s)) :
    @tweakableHashWithHash Id _ inst (xpp pp) (.chain key s) (chainPayload i (xv x)) =
      xv (hcell [pp, a, x, eOfNat i.val]).1 := by
  apply tweakableHash_xv hq
  show littleEndianBytes 16 (xpp pp) ++ tweakBytes _ ++ (littleEndianBytes 16 (xv x) ++ littleEndianBytes 16 (BitVec.ofNat 128 i.val)) = _
  rw [bytesLE_xpp, bytesLE_xv, ← ha,
    bytesLE_ofNat_cell (by have := i.isLt; simp [chainCount] at this; omega)]
  simp

/-- `n` chain steps from position `s` on cells: the step leaving position `s` hashes `P`, its
address `adr s`, the value and the chain index. -/
def xChain (pp : E) (adr : Nat → E) (i : Nat) : Nat → Nat → E → E
  | 0, _, x => x
  | n + 1, s, x => xChain pp adr i n (s + 1) (hcell [pp, adr s, x, eOfNat i]).1

/-- **A chain walked from digit `d` over cells.** -/
theorem recoverChain_cells (hq : XQ inst) {pp : E} {adr : Nat → E} {key : LeafIndex}
    {i : ChainIndex} (hadr : ∀ (s : ChainStep), cellBytes (adr s) = tweakBytes (.chain key s)) :
    ∀ (d : WinternitzDigit) (x : E), @recoverChainWithHash Id _ inst (xpp pp) key i d (xv x) =
      xv (xChain pp adr i.val (3 - d.val) d.val x) := by
  have hwalk : ∀ (n start : Nat) (x : E), start + n ≤ chainLength - 1 →
      @chainWalkWithHash Id _ inst (xpp pp) key i start n (xv x) = xv (xChain pp adr i.val n start x) := by
    intro n
    induction n with
    | zero => intro start x _; rw [chainWalk_eq_zero]; rfl
    | succ n ih =>
        intro start x h
        rw [chainWalk_shift _ _ _ _ _ _ (by omega) h, chainStep_cells hq (hadr ⟨start, by omega⟩),
          ih (start + 1) _ (by omega)]
        rfl
  intro d x
  have hd := d.isLt
  simp only [chainLength, winternitzBits] at hd
  rw [recoverChainWithHash, show chainLength - 1 - d.val = 3 - d.val by simp [chainLength, winternitzBits]]
  exact hwalk _ _ _ (by simp [chainLength, winternitzBits]; omega)

theorem ofFn_val_eq {α : Type} (n : Nat) (g : Nat → α) :
    (List.ofFn fun i : Fin n => g i.val) = (List.range n).map g := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

theorem flatMap_bytesLE_xv : ∀ (l : List E), List.flatMap (littleEndianBytes 16) (l.map xv) = l.flatMap cellBytes
  | [] => rfl
  | x :: l => by
      show littleEndianBytes 16 (xv x) ++ List.flatMap (littleEndianBytes 16) (l.map xv) = cellBytes x ++ l.flatMap cellBytes
      rw [bytesLE_xv, flatMap_bytesLE_xv l]

/-- **The one-time leaf over cells.** -/
theorem leafHash_cells (hq : XQ inst) {pp a : E} {key : LeafIndex} (tips : Nat → E)
    (ha : cellBytes a = tweakBytes (.leaf key)) :
    @leafHashWithHash Id _ inst (xpp pp) key (fun i => xv (tips i.val)) =
      xv (hcell (pp :: a :: (List.range chainCount).map tips)).1 := by
  apply tweakableHash_xv hq
  show littleEndianBytes 16 (xpp pp) ++ tweakBytes _ ++
    (List.ofFn fun i : ChainIndex => xv (tips i.val)).flatMap (littleEndianBytes 16) = _
  rw [bytesLE_xpp, ← ha, show (List.ofFn fun i : ChainIndex => xv (tips i.val)) =
      ((List.range chainCount).map tips).map xv
    from (ofFn_val_eq chainCount (fun i => xv (tips i))).trans (List.map_map.symm)]
  exact (congrArg (fun t => cellBytes pp ++ cellBytes a ++ t) (flatMap_bytesLE_xv _)).trans (by simp)

/-- **The message digest over cells**, the message's bytes those of the cells `cs`. -/
theorem messageDigest_cells (hq : XQ inst) {pp a rho : E} {key : LeafIndex}
    {M : Message} {cs : List E} (ha : cellBytes a = tweakBytes (.message key))
    (hM : M.bytes.toList = cs.flatMap cellBytes) :
    @messageDigestWithHash Id _ inst (xpp pp) key M (xv rho) = xv (hcell (pp :: a :: cs ++ [rho])).1 := by
  apply tweakableHash_xv hq
  show littleEndianBytes 16 (xpp pp) ++ tweakBytes _ ++
    (M.bytes.toList ++ littleEndianBytes 16 (xv rho)) = _
  rw [bytesLE_xpp, bytesLE_xv, ← ha, hM]
  simp

/-- `m` levels of a Merkle path on cells, the last level taken last: level `l` hashes `P`, its
address `A l` and the pair in the order of bit `l`. -/
def xFold (pp : E) (A : Nat → E) (bits : Nat → Bool) (sibs : Nat → E) : Nat → E → E
  | 0, x => x
  | m + 1, x =>
      let y := xFold pp A bits sibs m x
      (hcell [pp, A m, if bits m then sibs m else y, if bits m then y else sibs m]).1

/-- **The tree over cells**: the fold of a path whose addresses' bytes are the nodes' tweaks, its
bits the key's. -/
theorem treeFold_cells (hq : XQ inst) {pp : E} {A : Nat → E} {key : LeafIndex}
    (hA : ∀ l < logLifetime, cellBytes (A l) = tweakBytes (.node (l + 1) (key.val / 2 ^ (l + 1))))
    (sibs : Nat → E) :
    ∀ m ≤ logLifetime, ∀ x : E,
      @treeFoldWithHash Id _ inst (xpp pp) key (fun l => xv (sibs l.val)) m (xv x) =
        xv (xFold pp A (fun l => key.val.testBit l) sibs m x)
  | 0, _, x => by rw [treeFold_eq_zero]; rfl
  | m + 1, hm, x => by
      rw [treeFold_succ]
      simp only [xFold]
      rw [treeFold_cells hq hA sibs m (by omega) x, dite_of (by omega)]
      split
      · apply tweakableHash_xv hq
        show littleEndianBytes 16 (xpp pp) ++ tweakBytes _ ++ (littleEndianBytes 16 (xv (sibs m)) ++ littleEndianBytes 16 (xv _)) = _
        rw [bytesLE_xpp, bytesLE_xv, bytesLE_xv, ← hA m (by omega)]
        simp_all
      · apply tweakableHash_xv hq
        show littleEndianBytes 16 (xpp pp) ++ tweakBytes _ ++ (littleEndianBytes 16 (xv _) ++ littleEndianBytes 16 (xv (sibs m))) = _
        rw [bytesLE_xpp, bytesLE_xv, bytesLE_xv, ← hA m (by omega)]
        simp_all

/-! ## The codeword -/

theorem base4_lt {dig : Nat → Nat} (hd : ∀ j, dig j < 4) :
    ∀ n, ∑ j ∈ Finset.range n, dig j * 4 ^ j < 4 ^ n
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, pow_succ]
      have := base4_lt hd n
      have h3 : dig n * 4 ^ n ≤ 3 * 4 ^ n := Nat.mul_le_mul_right _ (by have := hd n; omega)
      omega

theorem base4_digit {dig : Nat → Nat} (hd : ∀ j, dig j < 4) :
    ∀ n i, i < n → (∑ j ∈ Finset.range n, dig j * 4 ^ j) / 4 ^ i % 4 = dig i
  | 0, _, h => absurd h (by omega)
  | n + 1, i, h => by
      rw [Finset.sum_range_succ]
      by_cases hi : i = n
      · subst hi
        rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (base4_lt hd i), Nat.zero_add,
          Nat.mod_eq_of_lt (hd i)]
      · have hlt : i < n := by omega
        rw [show dig n * 4 ^ n = 4 ^ i * (4 * (dig n * 4 ^ (n - i - 1))) by
          rw [show 4 ^ n = 4 ^ i * 4 * 4 ^ (n - i - 1) by
            rw [mul_assoc, ← pow_succ', ← pow_add]; congr 1; omega]; ring,
          Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left, base4_digit hd n i hlt]

theorem cellNat_lit (N : Nat) : cellNat (lit N) = N % 2 ^ 128 := by
  simp only [cellNat, lit, word, ofLimbs_limb0, ofLimbs_limb1, kToNat_ofBits, Nat.mod_mod]
  have h1 := Nat.mod_mul_right_div_self N (2 ^ 64) (2 ^ 64)
  have h2 : N % 2 ^ 128 % 2 ^ 64 = N % 2 ^ 64 := Nat.mod_mod_of_dvd _ (by norm_num)
  have h3 := Nat.mod_add_div (N % 2 ^ 128) (2 ^ 64)
  rw [show (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 by norm_num] at h1
  omega

theorem cellVal_lit (N : Nat) : cellVal (lit N) = BitVec.ofNat 128 N := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_cellVal, cellNat_lit, BitVec.toNat_ofNat]

theorem xv_lit (N : Nat) : xv (lit N) = BitVec.ofNat 128 N := cellVal_lit N

theorem digit_ofNat {n : Nat} (N : Nat) (i : Fin n) :
    (digestDigits (BitVec.ofNat 128 N) i).val = N % 2 ^ 128 / 4 ^ i.val % 4 := by
  show (BitVec.extractLsb' (2 * i.val) 2 (BitVec.ofNat 128 N)).toNat = _
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, pow_mul]
  norm_num

theorem digit_val {n : Nat} (d : HashSig.Digest) (i : Fin n) :
    (digestDigits d i).val = d.toNat / 4 ^ i.val % 4 := by
  show (BitVec.extractLsb' (2 * i.val) 2 d).toNat = _
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_mul]
  norm_num

/-- **A codeword's digits**: the digest holding the literal of `64` digits below 4 summing to
133 decodes to them. -/
theorem decode_lit {dig : Nat → Nat} (hd : ∀ j, dig j < 4)
    (hs : ∑ i ∈ Finset.range chainCount, dig i = targetSum) :
    Codeword.decode (xv (lit (∑ j ∈ Finset.range chainCount, dig j * 4 ^ j))) =
      some fun i => ⟨dig i.val, hd _⟩ := by
  have hlt : ∑ j ∈ Finset.range chainCount, dig j * 4 ^ j < 2 ^ 128 := by
    have := base4_lt hd chainCount
    have : (4 : Nat) ^ chainCount = 2 ^ 128 := by norm_num [chainCount]
    omega
  rw [xv_lit]
  have henc : (digestDigits (BitVec.ofNat 128 (∑ j ∈ Finset.range chainCount, dig j * 4 ^ j)) :
      Encoding) = fun i => ⟨dig i.val, hd _⟩ := by
    funext i
    apply Fin.ext
    rw [digit_ofNat, Nat.mod_eq_of_lt hlt]
    exact base4_digit hd _ _ i.isLt
  have hv : Codeword.Valid (BitVec.ofNat 128 (∑ j ∈ Finset.range chainCount, dig j * 4 ^ j)) := by
    show HashSig.digitSum (digestDigits _ : Encoding) = targetSum
    rw [henc, HashSig.digitSum_eq_sum, ← hs, ← Fin.sum_univ_eq_sum_range]
  simp only [Codeword.decode]
  split_ifs
  rw [henc]

theorem base4_expand : ∀ n N, N < 4 ^ n → ∑ j ∈ Finset.range n, N / 4 ^ j % 4 * 4 ^ j = N
  | 0, N, h => by simp only [pow_zero, Nat.lt_one_iff] at h; simp [h]
  | n + 1, N, h => by
      rw [Finset.sum_range_succ']
      have ih := base4_expand n (N / 4) (by rw [pow_succ] at h; omega)
      have hs : ∑ j ∈ Finset.range n, N / 4 ^ (j + 1) % 4 * 4 ^ (j + 1) =
          4 * ∑ j ∈ Finset.range n, N / 4 / 4 ^ j % 4 * 4 ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ', Nat.div_div_eq_div_mul]
        ring
      rw [hs, ih]
      simp only [pow_zero, Nat.div_one, Nat.mul_one]
      omega

/-- **A codeword's digits, read back**: a digest that decodes holds the literal of its base-4
digits, which sum to 133. -/
theorem decode_some {d : HashSig.Digest} {enc : Encoding} (h : Codeword.decode d = some enc) :
    (∀ i : ChainIndex, (enc i).val = d.toNat / 4 ^ i.val % 4) ∧
      ∑ i ∈ Finset.range chainCount, d.toNat / 4 ^ i % 4 = targetSum ∧
      d.toNat = ∑ j ∈ Finset.range chainCount, d.toNat / 4 ^ j % 4 * 4 ^ j := by
  simp only [Codeword.decode] at h
  split at h
  next hv =>
    cases h
    refine ⟨fun i => digit_val d i, ?_, ?_⟩
    · have hv' : HashSig.digitSum (digestDigits d : Encoding) = targetSum := hv
      rw [← hv', HashSig.digitSum_eq_sum, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ => (digit_val d i).symm
    · have hlt : d.toNat < 4 ^ chainCount := by
        have h128 : d.toNat < 2 ^ 128 := d.isLt
        have : (4 : Nat) ^ chainCount = 2 ^ 128 := by norm_num [chainCount]
        omega
      exact (base4_expand _ _ hlt).symm
  next => cases h

end
end LeanVM.Guest.B1.Sig
