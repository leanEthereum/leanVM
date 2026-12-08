/-
  LeanVM.Guest.B1.Sig.XmssHonest

  The honest valuation of `verify_lean_xmss`'s names, for a claim and a signature leanXMSS
  verifies, and its prologue and codeword commands holding under it.
-/

module

public import LeanVM.Guest.B1.Sig.XmssVerify
import LeanVM.Guest.B1.Sig.SpWotsSem
import LeanVM.Guest.Value.Bits
import Common.Codec

/-!
# `verify_lean_xmss`, honestly

For a public key `pk`, a message `m` and a signature `sig` (`LxInput`), `LxInput.val rd pre X` is
the valuation of `verify_lean_xmss`'s names the honest prover computes: `P`'s and the message's
cells, the shifts `his[w]` of the leaf index `L`, the address cells, the message digest `D` and the
arms `D / 64^p mod 64` of its digit groups, the chains walked from the signature's values, the leaf
sponge's states, the nodes of the path folded from the leaf and the windows that hold them, the
path's arms and every range check's words (`rcW`, the memory's words at `g^a` and `g^(B - 1 - a)`).

* `LxInput.facts`: when leanXMSS verifies, the guest's digest is the scheme's, its 72 digits sum to
  `147`, the tips are the scheme's chain ends, the leaf the scheme's and the node at height `32`
  the key's root;
* `lxHonest_prologue`, `lxHonest_codeword`: the prologue's and the codeword's commands hold.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open HashSig HashSig.OverPermutation LeanXmss LeanXmss.Verification

@[expose] public section

/-! ## Range checks' words -/

/-- The memory's word at `g^i`. -/
noncomputable def memW (rd : Reader) (i : ℕ) : E := (rd (addressOfIndex i)).getD 0

/-- The memory's word at `g^i` is read there. -/
theorem load_memW {rd : Reader} (hm : MemOK rd 256) {i : ℕ} (hi : i < 256) :
    LoadHolds rd (ofK (addressOfIndex i)) 0 (memW rd i) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hm i hi)
  have e : memW rd i = w := by rw [memW, hw, Option.getD_some]
  rw [e]
  refine ⟨(isInK_iff _).mpr ⟨_, rfl⟩, ?_⟩
  simp only [limb_ofK, Fin.isValue, addressOfIndex, pow_zero, mul_one]
  simpa [addressOfIndex] using hw

/-- Word `c` of the range check of `g^a` below `B`: its complement `g^(B - 1 - a)`, then the
memory's words at `g^a` and at the complement. -/
noncomputable def rcW (rd : Reader) (B a c : ℕ) : E :=
  if c = 0 then ofK (addressOfIndex (B - 1 - a)) else if c = 1 then memW rd a else memW rd (B - 1 - a)

/-- **A range check of `g^a` below `B ≤ 256`** holds with its words `rcW`. -/
theorem sat_range_rcW {rd : Reader} {ρ : LxName → E} (hm : MemOK rd 256) {x y t1 t2 k : Tm LxName}
    {a B : ℕ} (hB : B ≤ 256) (ha : a < B) (hx : x.eval ρ = ofK (addressOfIndex a))
    (hy : y.eval ρ = rcW rd B a 0) (h1 : t1.eval ρ = rcW rd B a 1) (h2 : t2.eval ρ = rcW rd B a 2)
    (hk : k.eval ρ = ofK (addressOfIndex (B - 1))) : Cmd.Sat rd ρ (.range x y t1 t2 k) := by
  simp only [rcW, ite_true, one_ne_zero, ite_false, show (2 : ℕ) ≠ 0 by decide,
    show (2 : ℕ) ≠ 1 by decide] at hy h1 h2
  refine ⟨by rw [hx, h1]; exact load_memW hm (by omega), ?_, by rw [hy, h2]; exact load_memW hm (by omega)⟩
  rw [hk, hx, hy, ← ofK_mul, addressOfIndex, addressOfIndex, addressOfIndex, ← pow_add]
  congr 2
  omega

/-! ## Cells of values -/

private theorem cellNat_e128' (n : ℕ) : cellNat (eOfNat128 n) = n % 2 ^ 128 := eToNat_eOfNat128 n

private theorem div_two_pow_128_lt (v : BitVec 144) : v.toNat / 2 ^ 128 < 2 ^ 16 := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact v.isLt

/-- A value's first cell: its low 128 bits. -/
theorem cellNat_valueCellsOf_fst (v : BitVec 144) : cellNat (valueCellsOf v).1 = v.toNat % 2 ^ 128 := by
  show cellNat (cellOf128 _) = _
  rw [cellNat_cellOf128, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

/-- A value's tail cell: its last two bytes. -/
theorem cellNat_valueCellsOf_snd (v : BitVec 144) : cellNat (valueCellsOf v).2 = v.toNat / 2 ^ 128 := by
  show cellNat (cellOf128 _) = _
  rw [cellNat_cellOf128, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (div_two_pow_128_lt v), Nat.mod_eq_of_lt (lt_trans (div_two_pow_128_lt v) (by norm_num))]

/-- A value's cells hold it. -/
theorem valueOf_valueCellsOf' (v : BitVec 144) : valueOf (valueCellsOf v).1 (valueCellsOf v).2 = v := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_valueOf, cellNat_valueCellsOf_fst, cellNat_valueCellsOf_snd,
    Nat.mod_eq_of_lt (div_two_pow_128_lt v)]
  exact Nat.mod_add_div _ _

/-- A value's tail cell is canonical. -/
theorem cellNat_valueCellsOf_tail (v : BitVec 144) : cellNat (valueCellsOf v).2 < 2 ^ 16 := by
  rw [cellNat_valueCellsOf_snd]; exact div_two_pow_128_lt v

private theorem eOfNat128_mod'' (n : ℕ) : eOfNat128 (n % 2 ^ 128) = eOfNat128 n := by
  rw [← cellNat_e128', eOfNat128_cellNat]

/-- **A value's cells are its window at byte `0`.** -/
theorem valueCellsOf_eq_wcell (v : BitVec 144) :
    (valueCellsOf v).1 = wcell 0 v.toNat 0 ∧ (valueCellsOf v).2 = wcell 0 v.toNat 1 := by
  simp only [wcell, Nat.mul_zero, pow_zero, Nat.mul_one, Nat.div_one]
  refine ⟨?_, ?_⟩
  · rw [← eOfNat128_cellNat (valueCellsOf v).1, cellNat_valueCellsOf_fst, eOfNat128_mod'']
  · rw [← eOfNat128_cellNat (valueCellsOf v).2, cellNat_valueCellsOf_snd]

/-- A message's two cells hold its value. -/
theorem cellPairVal_msgLo' (m : Message) : cellPairVal (msgLo m) (msgHi m) = m.value := by
  apply BitVec.eq_of_toNat_eq
  have hm : m.value.toNat < 2 ^ 256 := m.value.isLt
  rw [cellPairVal, msgLo, msgHi, BitVec.toNat_append, cellVal_cellOf128, cellVal_cellOf128,
    BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq, mul_comm,
    two_pow_mul_or (Nat.mod_lt _ (by positivity)), Nat.shiftRight_eq_div_pow, Nat.shiftRight_zero,
    Nat.mod_eq_of_lt (a := m.value.toNat / 2 ^ 128) (by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; simpa using hm)]
  exact Nat.div_add_mod _ _

/-- `g^255`. -/
theorem lxBound255_eq : lxBound255 = ofK (addressOfIndex 255) := by
  rw [lxBound255, word, K.ofBits_zero, ← ofK_eq_ofLimbs]
  exact congrArg ofK (by decide +kernel)

/-! ## The honest valuation -/

/-- The bound of window `w`'s range check (`w = 5`: the leaf's side). -/
def lxBnd (w : ℕ) : ℕ := if w = 5 then 2 else if w = 4 then 16 else 256

/-- A claim and a signature: the public key, the message and the signature. -/
structure LxInput where
  pk : PublicKeyFields
  m : Message
  sig : SignatureFields

namespace LxInput

variable (X : LxInput)

/-- `P`'s first cell. -/
def plo : E := (valueCellsOf X.pk.parameter).1
/-- `P`'s tail cell. -/
def ptail : E := (valueCellsOf X.pk.parameter).2
/-- The leaf index. -/
def L : ℕ := X.sig.leafIndex.val
/-- `his[w]`: the leaf index shifted by `7 w` bits. -/
def his (w : ℕ) : E := eOfNat (X.L / 2 ^ (7 * w))
/-- `keyed`. -/
def keyed : E := X.his 0 * word lxLoMul 0 + X.ptail
/-- `steps[s]`. -/
def step (s : ℕ) : E := X.keyed + lit (lxTwChain + s * lxStepMul)
/-- The message digest the check computes. -/
noncomputable def D : ℕ :=
  lxMsgH X.plo (X.keyed + lit lxTwMsg) (cellNat (msgLo X.m)) (cellNat (msgHi X.m)) X.sig.randomizer.toNat
/-- The arm of digit group `p`: base-64 digit `p` of the digest. -/
noncomputable def arm (p : ℕ) : ℕ := X.D / 64 ^ p % 64
/-- Chain `i`'s value in the signature. -/
def start (i : ℕ) : Digest := if h : i < 72 then X.sig.chainValues ⟨i, h⟩ else 0
/-- Chain `i`'s value at position `s` in arm `k` of its group, from the arm's digit. -/
def run (i k s : ℕ) : ℕ :=
  lxChainN X.plo (lxStepAt X.step i) (s - k / 4 ^ (i % 3) % 4) (k / 4 ^ (i % 3) % 4) (X.start i).toNat
/-- Chain `i`'s end. -/
noncomputable def tip (i : ℕ) : ℕ := X.run i (X.arm (i / 3)) 3
/-- The leaf's input cells. -/
noncomputable def leafCells : List E := lxLeafCells X.plo (X.keyed + lit lxTwLeaf) X.tip
/-- The one-time leaf. -/
noncomputable def leaf : ℕ := lxLeafV X.plo (X.keyed + lit lxTwLeaf) X.tip
/-- The node at height `z`: the path folded from the leaf. -/
noncomputable def node (z : ℕ) : ℕ :=
  (Id.run (treeFold (m := Id) keccakF1600 X.pk.parameter X.sig.leafIndex X.sig.authenticationPath z
    (BitVec.ofNat digestBits X.leaf))).toNat
/-- The window at which the node at height `z` is held: `1 + ` bit `z` of the index, the root's `0`. -/
def winZ (z : ℕ) : ℕ := if z < 32 then 1 + X.L / 2 ^ z % 2 else 0
/-- The arm of window `w` (`w = 5`: the leaf's side). -/
def K (w : ℕ) : ℕ := if w < 4 then X.L / 2 ^ (7 * w) % 2 ^ 8 else if w = 4 then X.L / 2 ^ 28 else X.L % 2
/-- The sibling at level `r` of window `w`. -/
def sib (w r : ℕ) : Digest := if h : 7 * w + r < 32 then X.sig.authenticationPath ⟨7 * w + r, h⟩ else 0
/-- `encoded_lo` and `encoded_hi` after the first `n` groups. -/
noncomputable def enc (n : ℕ) : E :=
  if n ≤ 16 then ∑ q ∈ Finset.range n, lit (lxDigitsC q (X.arm q))
  else ∑ q ∈ Finset.range (n - 16), lit (lxDigitsC (16 + q) (X.arm (16 + q)))

/-- **The honest valuation of `verify_lean_xmss`'s names.** -/
noncomputable def val (rd : Reader) (pre : ℕ → E) : LxName → E
  | .pre k => pre k
  | .plo => X.plo
  | .ptail => X.ptail
  | .his w => X.his w
  | .win w => ofK (addressOfIndex (X.K w))
  | .wrc w c => rcW rd (lxBnd w) (X.K w) c
  | .keyed => X.keyed
  | .msg j => if j = 0 then msgLo X.m else msgHi X.m
  | .mw j => wcell 1 (cellNat (if j < 2 then msgLo X.m else msgHi X.m)) (j % 2)
  | .rho j => if j = 0 then (valueCellsOf X.sig.randomizer).1 else (valueCellsOf X.sig.randomizer).2
  | .rw j => wcell 1 X.sig.randomizer.toNat j
  | .dig j => wcell 2 X.D j
  | .step s => X.step s
  | .grp p => ofK (addressOfIndex (X.arm p))
  | .grc p c => rcW rd 64 (X.arm p) c
  | .prod p => gen ^ ∑ q ∈ Finset.range p, digitSum (X.arm q) 3
  | .enc p => X.enc p
  | .side w => word (X.K w % 2) 0
  | .node z c => wcell (X.winZ z) (X.node z) c
  | .tip i c => wcell ((1 + i) % 8) (X.tip i) c
  | .start i _ c => if c = 0 then (valueCellsOf (X.start i)).1 else (valueCellsOf (X.start i)).2
  | .run i k s c => wcell 1 (X.run i k s) c
  | .lst _ blk c =>
      if h : c < 13 then spongeSt (padCells X.leafCells lxLeafLen) (lxLeafLen / rate + 1) blk ⟨c, h⟩ else 0
  | .sib w _ r c => if c = 0 then (valueCellsOf (X.sib w r)).1 else (valueCellsOf (X.sib w r)).2
  | .sw w k r c => wcell (if k / 2 ^ r % 2 = 0 then 2 else 1) (X.sib w r).toNat c

end LxInput

/-- **The honest valuation** for the public key `pk`, the message `m` and the signature `sig`, the
names before the check `pre`. -/
noncomputable def lxHonest (rd : Reader) (pre : ℕ → E) (pk : PublicKeyFields) (m : Message)
    (sig : SignatureFields) : LxName → E :=
  LxInput.val ⟨pk, m, sig⟩ rd pre

/-! ## The scheme's side -/

namespace LxInput

variable (X : LxInput)

theorem L_lt : X.L < 2 ^ 32 := X.sig.leafIndex.isLt

theorem ptail_lt : cellNat X.ptail < 2 ^ 16 := cellNat_valueCellsOf_tail _

theorem valueOf_p : valueOf X.plo X.ptail = X.pk.parameter := valueOf_valueCellsOf' _

theorem cellNat_keyed' : cellNat X.keyed = cellNat X.ptail + 2 ^ 16 * X.sig.leafIndex.val :=
  cellNat_keyed X.L_lt (by simp [his, L]) X.ptail_lt

theorem D_lt : X.D < 2 ^ 144 := hashV_lt _ _

theorem start_lt (i : ℕ) : (X.start i).toNat < 2 ^ 144 := (X.start i).isLt

theorem run_lt (i k s : ℕ) : X.run i k s < 2 ^ 144 := lxChainN_lt _ _ _ _ _ (X.start_lt i)

theorem tip_lt (i : ℕ) : X.tip i < 2 ^ 144 := X.run_lt _ _ _

theorem leaf_lt : X.leaf < 2 ^ 144 := hashV_lt _ _

/-- **The guest's message digest is the scheme's.** -/
theorem D_eq : X.D = (Id.run (messageDigest (m := Id) keccakF1600 X.pk.parameter X.sig.leafIndex X.m
    X.sig.randomizer)).toNat := by
  have h := lxMsgH_eq (plo := X.plo) (ptail := X.ptail) (m0 := msgLo X.m) (m1 := msgHi X.m)
    X.sig.leafIndex (R := X.sig.randomizer.toNat) X.sig.randomizer.isLt X.ptail_lt
    (cellNat_lxMsgAddr X.sig.leafIndex X.ptail_lt X.cellNat_keyed')
  have hR : (BitVec.ofNat digestBits X.sig.randomizer.toNat : Digest) = X.sig.randomizer :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt X.sig.randomizer.isLt])
  rw [X.valueOf_p, cellPairVal_msgLo', Message.ofValue_value, hR] at h
  exact h

/-- **A chain end is the scheme's**: chain `i` walked from the digest's digit `i`. -/
theorem tip_eq (i : ChainIndex) :
    (BitVec.ofNat digestBits (X.tip i.val) : Digest) =
      Id.run (recoverChain (m := Id) keccakF1600 X.pk.parameter X.sig.leafIndex i
        (digestDigits (Id.run (messageDigest (m := Id) keccakF1600 X.pk.parameter X.sig.leafIndex X.m
          X.sig.randomizer)) i) (X.sig.chainValues i)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show X.tip i.val < 2 ^ digestBits from X.tip_lt _),
    recoverChain_eq, digestDigits_val, ← X.D_eq]
  have hd : X.D / 4 ^ i.val % 4 = X.arm (i.val / 3) / 4 ^ (i.val % 3) % 4 := base4_of_base64 _ _
  have hd3 : X.arm (i.val / 3) / 4 ^ (i.val % 3) % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hc := lxChainN_eq (plo := X.plo) (st := X.step) X.sig.leafIndex i.isLt X.ptail_lt
    (fun s hs => cellNat_lxStepAt X.sig.leafIndex X.ptail_lt X.cellNat_keyed' (fun _ _ => rfl) i.isLt hs)
    (chainLength - 1 - X.arm (i.val / 3) / 4 ^ (i.val % 3) % 4) (X.arm (i.val / 3) / 4 ^ (i.val % 3) % 4)
    (X.sig.chainValues i) (by simp [chainLength, winternitzBits]; omega)
  rw [X.valueOf_p] at hc
  simp only [hd]
  rw [hc, tip, run, show (X.start i.val) = X.sig.chainValues i from dite_eq_left i.isLt]
  rfl

/-- **The leaf is the scheme's**: the leaf hash of the chain ends. -/
theorem leaf_eq : (BitVec.ofNat digestBits X.leaf : Digest) =
    Id.run (leafHash (m := Id) keccakF1600 X.pk.parameter X.sig.leafIndex fun i =>
      Id.run (recoverChain (m := Id) keccakF1600 X.pk.parameter X.sig.leafIndex i
        (digestDigits (Id.run (messageDigest (m := Id) keccakF1600 X.pk.parameter X.sig.leafIndex X.m
          X.sig.randomizer)) i) (X.sig.chainValues i))) := by
  have h := lxLeafV_eq (plo := X.plo) X.sig.leafIndex X.tip X.tip_lt X.ptail_lt
    (cellNat_lxLeafAddr X.sig.leafIndex X.ptail_lt X.cellNat_keyed')
  rw [X.valueOf_p] at h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show X.leaf < 2 ^ digestBits from X.leaf_lt)]
  refine h.trans ?_
  exact congrArg (fun f => (Id.run (leafHash (m := Id) keccakF1600 X.pk.parameter X.sig.leafIndex f)).toNat)
    (funext X.tip_eq)

/-- **What verification gives**: the digest's 72 base-4 digits sum to `147`, and the node at height
`32` is the key's root. -/
theorem facts (hv : verifyWithKeccak X.pk.toPublicKey X.m X.sig.toSignature = true) :
    ∑ i ∈ Finset.range 72, X.D / 4 ^ i % 4 = 147 ∧ X.node 32 = X.pk.root.toNat := by
  obtain ⟨leaf, hots, hroot⟩ :=
    (verifyFields_iff X.pk X.m X.sig).mp ((verifyWithKeccak_fields X.pk X.m X.sig).symm.trans hv)
  rw [otsLeaf_eq, Option.map_eq_some_iff] at hots
  obtain ⟨enc, hdec, hleaf⟩ := hots
  obtain ⟨hsum, henc⟩ := (decode_eq_some_iff _ _).mp hdec
  subst henc
  refine ⟨?_, ?_⟩
  · rw [X.D_eq, ← Fin.sum_univ_eq_sum_range (fun i => _ / 4 ^ i % 4) 72]
    exact hsum
  · rw [node, X.leaf_eq, hleaf]
    exact congrArg BitVec.toNat hroot

end LxInput

/-! ## The commands, from the values -/

section Commands

variable {rd : Reader} {ρ : LxName → E}

private theorem eval_tz3 : tz.eval ρ = 0 := by simp [tz, Tm.eval, word_zero]

/-- **A single cell placed**: the window of the cell's number. -/
theorem sat_place_one_of {a : Tm LxName} {o : ℕ → LxName} {kw : Fin 8}
    (h0 : ρ (o 0) = wcell kw.val (cellNat (a.eval ρ)) 0) (h1 : ρ (o 1) = wcell kw.val (cellNat (a.eval ρ)) 1) :
    Cmd.Sat rd ρ (lxPlace [a] o kw) := by
  have e : lxPlace [a] o kw = lxPlace [a, tz] o kw := rfl
  have hv : (valueOf (a.eval ρ) (tz.eval ρ)).toNat = cellNat (a.eval ρ) := by
    rw [toNat_valueOf, eval_tz3, show cellNat (0 : E) = 0 from rfl]
    simp
  rw [e, sat_lxPlace_iff, hv, h0, h1]

private theorem byteCell_msg3 : byteCell 84 1 = word (2 ^ 32) 0 := by simp [byteCell]

private theorem byteCell_last3 : byteCell 135 0x80 = lit lxPadLast := by
  simp [byteCell, lit, lxPadLast]

/-- **The message digest's `KECCAK`** holds exactly when the digest's cells are the window at byte
`4` of `D`. -/
theorem sat_digest_iff {M0 M1 R : ℕ} (hR : R < 2 ^ 144)
    (hm : ρ (.mw 0) = wcell 1 M0 0 ∧ ρ (.mw 1) = wcell 1 M0 1)
    (hm' : ρ (.mw 2) = wcell 1 M1 0 ∧ ρ (.mw 3) = wcell 1 M1 1)
    (hr : ρ (.rw 0) = wcell 1 R 0 ∧ ρ (.rw 1) = wcell 1 R 1) :
    Cmd.Sat rd ρ (.keccakM ([.v .plo, .add (.v .keyed) (tl lxTwMsg), .v (.mw 0),
        .add (.v (.mw 1)) (.v (.mw 2)), .add (.v (.mw 3)) (.v (.rw 0)),
        .add (.v (.rw 1)) (.const (word (2 ^ 32) 0)), tz, tz] ++ lxCap)
      [.v (.dig 0), .v (.dig 1)] (.window false ⟨lxEncAt / 2, by decide⟩)) ↔
    ρ (.dig 0) = wcell 2 (lxMsgH (ρ .plo) (ρ .keyed + lit lxTwMsg) M0 M1 R) 0 ∧
      ρ (.dig 1) = wcell 2 (lxMsgH (ρ .plo) (ρ .keyed + lit lxTwMsg) M0 M1 R) 1 := by
  have e : ([.v .plo, .add (.v .keyed) (tl lxTwMsg), .v (.mw 0),
        .add (.v (.mw 1)) (.v (.mw 2)), .add (.v (.mw 3)) (.v (.rw 0)),
        .add (.v (.rw 1)) (.const (word (2 ^ 32) 0)), tz, tz] ++ lxCap).map (Tm.eval ρ) =
      lxMsgCells (ρ .plo) (ρ .keyed + lit lxTwMsg) M0 M1 R ++
        [wcell 1 R 1 + byteCell (16 * (lxMsgCells (ρ .plo) (ρ .keyed + lit lxTwMsg) M0 M1 R).length + 4) 1] ++
        List.replicate (7 - (lxMsgCells (ρ .plo) (ρ .keyed + lit lxTwMsg) M0 M1 R).length) 0 ++
        [byteCell 135 0x80, 0, 0, 0, 0] := by
    rw [byteCell_last3]
    simp [lxMsgCells, lxCap, Tm.eval, tl, hm.1, hm.2, hm'.1, hm'.2, hr.1, hr.2, byteCell_msg3, tz,
      word_zero]
  have hl : (lxMsgCells (ρ .plo) (ρ .keyed + lit lxTwMsg) M0 M1 R).length = 5 := rfl
  rw [Cmd.Sat, e, keccakWordsM_short _ _ 4 _ (by simp [lxMsgCells]) (by norm_num)
    (lt_of_lt_of_le (wcell_lt hR (by norm_num)) (by norm_num)), hl]
  simp only [List.map_cons, List.map_nil, Tm.eval, List.cons.injEq, and_true]
  exact Iff.rfl

/-- **A walk completes**: chain `i` in arm `k` from position `d`, its start holding `v`, each
position's cells the walk's window at byte `2`, the tip the walk's end in the tip's window. -/
theorem satList_lxWalk_of {i d k v : ℕ} (hd : d ≤ 3) (hv : v < 2 ^ 144)
    (hs : (valueOf (ρ (.start i k 0)) (ρ (.start i k 1))).toNat = v)
    (hrun : ∀ s c, d ≤ s → s < 3 →
      ρ (.run i k s c) = wcell 1 (lxChainN (ρ .plo) (lxStepAt (fun s => ρ (.step s)) i) (s - d) d v) c)
    (htip : ∀ c, ρ (.tip i c) =
      wcell ((1 + i) % 8) (lxChainN (ρ .plo) (lxStepAt (fun s => ρ (.step s)) i) (3 - d) d v) c) :
    Cmd.SatList rd ρ (lxWalk i d k) := by
  unfold lxWalk
  rw [Cmd.satList_cons, Cmd.satList_unroll]
  refine ⟨?_, fun s hds hs3 => ?_⟩
  · rw [sat_lxPlace_iff]
    simp only [Tm.eval, hs]
    by_cases h3 : d = 3
    · subst h3
      simp only [lxRunAt, ite_true, htip, lxTipWin, Nat.sub_self, lxChainN]
    · simp only [lxRunAt, h3, ite_false, hrun d _ le_rfl (by omega), Nat.sub_self, Fin.val_one, lxChainN]
  · have hlt := lxChainN_lt (ρ .plo) (lxStepAt (fun s => ρ (.step s)) i) (s - d) d v hv
    have h0 : ρ (lxRunAt i k s 0) =
        wcell 1 (lxChainN (ρ .plo) (lxStepAt (fun s => ρ (.step s)) i) (s - d) d v) 0 := by
      rw [lxRunAt, ite_eq_right (by omega)]; exact hrun s 0 hds hs3
    have h1 : ρ (lxRunAt i k s 1) =
        wcell 1 (lxChainN (ρ .plo) (lxStepAt (fun s => ρ (.step s)) i) (s - d) d v) 1 := by
      rw [lxRunAt, ite_eq_right (by omega)]; exact hrun s 1 hds hs3
    have e : lxChainN (ρ .plo) (lxStepAt (fun s => ρ (.step s)) i) (s + 1 - d) d v =
        lxStep (ρ .plo) (lxStepAt (fun s => ρ (.step s)) i s)
          (lxChainN (ρ .plo) (lxStepAt (fun s => ρ (.step s)) i) (s - d) d v) := by
      rw [show s + 1 - d = s - d + 1 by omega, lxChainN_succ, show d + (s - d) = s by omega]
    simp only [Cmd.satList_cons, Cmd.satList_nil, and_true]
    rw [sat_lxStep_iff hlt h0 h1, ← e]
    by_cases h2 : s = 2
    · subst h2
      simp only [Tm.eval, lxRunAt, ite_true, htip, lxTipWin]
    · simp only [Tm.eval, lxRunAt, ite_eq_right (show ¬ s + 1 = 3 by omega), h2, ite_false,
        hrun (s + 1) _ (by omega) (by omega), Fin.val_one]

private theorem byteCell_node3 : byteCell 70 1 = lit lxNodePad := by simp [byteCell, lit, lxNodePad]

/-- The parent's `KECCAK`, the node and its sibling in the cells it reads. -/
private theorem sat_pair_iff3 {kw : Fin 8} {at_ : Tm LxName} {l0 l1 r0 r1 : Tm LxName} {o0 o1 : Tm LxName}
    {L R : ℕ} (hR : R < 2 ^ 144) (hl0 : l0.eval ρ = wcell 1 L 0) (hl1 : l1.eval ρ = wcell 1 L 1)
    (hr0 : r0.eval ρ = wcell 2 R 0) (hr1 : r1.eval ρ = wcell 2 R 1) :
    Cmd.Sat rd ρ (.keccakM ([.v .plo, at_, l0, .add l1 r0, .add r1 (tl lxNodePad), tz, tz, tz] ++ lxCap)
      [o0, o1] (.window false kw)) ↔
    [o0.eval ρ, o1.eval ρ] =
      [wcell kw.val (lxPair (ρ .plo) (at_.eval ρ) L R) 0, wcell kw.val (lxPair (ρ .plo) (at_.eval ρ) L R) 1] := by
  have e : ([.v .plo, at_, l0, .add l1 r0, .add r1 (tl lxNodePad), tz, tz, tz] ++ lxCap).map (Tm.eval ρ) =
      lxPairCells (ρ .plo) (at_.eval ρ) L R ++
        [wcell 2 R 1 + byteCell (16 * (lxPairCells (ρ .plo) (at_.eval ρ) L R).length + 6) 1] ++
        List.replicate (7 - (lxPairCells (ρ .plo) (at_.eval ρ) L R).length) 0 ++
        [byteCell 135 0x80, 0, 0, 0, 0] := by
    rw [byteCell_last3]
    simp [lxPairCells, lxCap, Tm.eval, tl, hl0, hl1, hr0, hr1, byteCell_node3, eval_tz3]
  have hl : (lxPairCells (ρ .plo) (at_.eval ρ) L R).length = 4 := rfl
  rw [Cmd.Sat, e, keccakWordsM_short _ _ 6 _ (by simp [lxPairCells]) (by norm_num)
    (lt_of_lt_of_le (wcell_lt hR (by norm_num)) (by norm_num)), hl]
  simp only [lxPair, List.map_cons, List.map_nil]

/-- **A level completes**: from the node at height `z` in the window `1 + b` holding `V`, the placed
sibling `S` in the other window, the parent's cells the window `s2` of `lxParent` of them. -/
theorem satList_lxNode_of {w k r z b : ℕ} {at_ : Tm LxName} {s2 : Fin 8} {V S : ℕ} (hV : V < 2 ^ 144)
    (hS : S < 2 ^ 144) (hb : b < 2)
    (h0 : ρ (.node z 0) = wcell (1 + b) V 0) (h1 : ρ (.node z 1) = wcell (1 + b) V 1)
    (hsib : (valueOf (ρ (.sib w k r 0)) (ρ (.sib w k r 1))).toNat = S)
    (hsw : ∀ c, ρ (.sw w k r c) = wcell (2 - b) S c)
    (hp : ∀ c, ρ (.node (z + 1) c) = wcell s2.val (lxParent (ρ .plo) (at_.eval ρ) b V S) c) :
    Cmd.SatList rd ρ (lxNode w k r z b at_ s2) := by
  unfold lxNode
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · simp only [ite_true, Cmd.satList_cons, Cmd.satList_nil, and_true]
    refine ⟨?_, ?_⟩
    · rw [sat_lxPlace_iff]
      simp only [Tm.eval, hsib, hsw]
      rfl
    · rw [sat_pair_iff3 (L := V) (R := S) hS (by simp [Tm.eval, h0]) (by simp [Tm.eval, h1])
        (by simp [Tm.eval, hsw]) (by simp [Tm.eval, hsw])]
      simp only [Tm.eval, hp, lxParent, ite_true]
  · simp only [show (1 : ℕ) ≠ 0 from by decide, ite_false, Cmd.satList_cons, Cmd.satList_nil, and_true]
    refine ⟨?_, ?_⟩
    · rw [sat_lxPlace_iff]
      simp only [Tm.eval, hsib, hsw]
      rfl
    · rw [sat_pair_iff3 (L := S) (R := V) hV (by simp [Tm.eval, hsw]) (by simp [Tm.eval, hsw])
        (by simp [Tm.eval, h0]) (by simp [Tm.eval, h1])]
      simp only [Tm.eval, hp, lxParent, show (1 : ℕ) ≠ 0 from by decide, ite_false]

end Commands

/-! ## The prologue and the codeword, honestly -/

namespace LxInput

variable (X : LxInput) {rd : Reader} {pre : ℕ → E}

private theorem word_pow_ofK {a : ℕ} (h : a < 64) : word (2 ^ a) 0 = ofK (addressOfIndex a) := by
  rw [word_two_pow h, gen_pow_eq_ofK]

theorem arm_lt (p : ℕ) : X.arm p < 64 := Nat.mod_lt _ (by norm_num)

/-- **The prologue holds**: the claim's cells, the address cells, the message's and the
randomizer's windows, the digest, the digit words' range checks. -/
theorem prologue_sat (hm : MemOK rd 256)
    (hclaim : ClaimAt rd (pre lxSignerV) X.plo X.ptail (valueCellsOf X.pk.root).1 (valueCellsOf X.pk.root).2
      (msgLo X.m) (msgHi X.m)) :
    Cmd.SatList rd (X.val rd pre) lxPrologue := by
  obtain ⟨c0, c1, -, -, c4, c5⟩ := hclaim
  rw [lxPrologue, Cmd.satList_append, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_unroll]
  simp only [Cmd.satList_cons, Cmd.satList_nil, and_true]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun s _ _ => ?_⟩, fun p _ hp => ?_⟩
  · simpa [Cmd.Sat, Tm.eval, val] using c0
  · simpa [Cmd.Sat, Tm.eval, val] using c1
  · simp [Cmd.Sat, Tm.eval, val, keyed]
  · simpa [Cmd.Sat, Tm.eval, val] using c4
  · exact sat_place_one_of (by simp [Tm.eval, val]) (by simp [Tm.eval, val])
  · simpa [Cmd.Sat, Tm.eval, val] using c5
  · exact sat_place_one_of (by simp [Tm.eval, val]) (by simp [Tm.eval, val])
  · rw [sat_lxPlace_iff]
    simp only [Tm.eval, val, ite_true, one_ne_zero, ite_false]
    rw [show (valueOf (valueCellsOf X.sig.randomizer).1 (valueCellsOf X.sig.randomizer).2).toNat =
      X.sig.randomizer.toNat from congrArg BitVec.toNat (valueOf_valueCellsOf' _)]
    rfl
  · exact (sat_digest_iff (M0 := cellNat (msgLo X.m)) (M1 := cellNat (msgHi X.m))
      (R := X.sig.randomizer.toNat) X.sig.randomizer.isLt (by simp [val]) (by simp [val])
      (by simp [val])).mpr ⟨rfl, rfl⟩
  · simp [Cmd.Sat, Tm.eval, val, step, tl]
  · exact sat_range_rcW hm (B := 64) (by norm_num) (X.arm_lt p) (by simp [Tm.eval, val])
      (by simp [Tm.eval, val]) (by simp [Tm.eval, val]) (by simp [Tm.eval, val])
      (by simp only [Tm.eval, tpow]; exact word_pow_ofK (by norm_num))

/-- **Group `p`'s arm holds**: its three walks from the signature's values, the product and the
encoding so far. -/
theorem group_sat {p : ℕ} : Cmd.SatList rd (X.val rd pre) (lxGroup p (X.arm p)) := by
  rw [satList_lxGroup_iff]
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · have hi3 : (3 * p + r) % 3 = r := by omega
    have hi3' : (3 * p + r) / 3 = p := by omega
    refine satList_lxWalk_of (Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))) (X.start_lt (3 * p + r))
      ?_ (fun s c _ _ => ?_) (fun c => ?_)
    · simp only [val, ite_true, one_ne_zero, ite_false]
      exact congrArg BitVec.toNat (valueOf_valueCellsOf' _)
    · simp only [val, run, hi3]
    · simp only [val, tip, run, hi3, hi3']
  · have hds : digitSum (X.arm p) 3 < 64 := by
      have := X.arm_lt p
      rw [digitSum_three]; omega
    simp only [val, Finset.sum_range_succ, pow_add, word_two_pow hds]
    split_ifs with h0
    · subst h0; simp
    · rfl
  · simp only [val, enc]
    rcases (show p < 16 ∨ p = 16 ∨ 16 < p by omega) with h | h | h
    · rw [ite_eq_left (show p + 1 ≤ 16 by omega), Finset.sum_range_succ]
      by_cases h0 : p = 0
      · subst h0; simp
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    · subst h
      rw [ite_eq_right (by omega), ite_eq_left (Or.inr rfl)]
      simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        show p + 1 - 16 = p - 16 + 1 by omega, Finset.sum_range_succ, show 16 + (p - 16) = p by omega]

/-- **The codeword holds**: each group's arm, the digest's cells the digits' literals, the digits'
sum `147`. -/
theorem codeword_sat (hsum : ∑ i ∈ Finset.range 72, X.D / 4 ^ i % 4 = 147) :
    Cmd.SatList rd (X.val rd pre) lxCodeword := by
  rw [lxCodeword, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨fun p _ _ => ?_, ?_⟩
  · simp only [Cmd.satList_cons, Cmd.satList_nil, and_true]
    rw [Cmd.Sat, Cmd.satArms_iff]
    refine ⟨X.arm p, by simpa using X.arm_lt p, by simp [Tm.eval, val], ?_⟩
    simp only [List.getElem_map, List.getElem_range]
    exact X.group_sat
  · have hds : ∑ q ∈ Finset.range 24, digitSum (X.arm q) 3 = 147 := by
      rw [← hsum, show (72 : ℕ) = 3 * 24 from rfl, sum_range_three_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [digitSum_three, base4_of_base64 X.D (3 * q), base4_of_base64 X.D (3 * q + 1),
        base4_of_base64 X.D (3 * q + 2), show 3 * q / 3 = q by omega, show (3 * q + 1) / 3 = q by omega,
        show (3 * q + 2) / 3 = q by omega, show 3 * q % 3 = 0 by omega, show (3 * q + 1) % 3 = 1 by omega,
        show (3 * q + 2) % 3 = 2 by omega]
      simp [arm]
    obtain ⟨w0, w1⟩ := wcell_digest X.D_lt
    simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval, val, enc]
    refine ⟨?_, ?_, ?_⟩
    · rw [ite_eq_left le_rfl, w0]; rfl
    · rw [ite_eq_right (by omega), w1]; rfl
    · rw [hds, lxTarget_eq]

end LxInput

end
end LeanVM.Guest.B1.Sig
