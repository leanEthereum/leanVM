module

public import ProverAsm.Commit.X64.LeafHash.Copy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.LeafHash.Basic
public meta import Bridge.ProverX64V3Clmul.Code.Commit.LeafHasherHash

/-!
# `LeafHasher::hash`: the `Staged` arm's loop, to a tile's slots filled

The walks of the outer loop's head (`cutL`, its rows' `div`) and of the copies into the tile, the
substitutions of their edges and the edges' checks. From `cutX` (tile `t`, its `nr t` rows counted) to
`cutC` (the tile's slots filled, `PF`): one slot copied through `cutR` when `nr t` is `1` (`stepX`);
else the inner loop copies the slots in pairs, `cutI` to `cutM1` to `cutM2` (`stepI`, `stepM1`), then
on to the next pair, to `cutC` with an even count or through the last slot's copy and `cutR` with an
odd one (`stepM2`, `stepR`); `inner` by induction on the pairs left.

The values the code computes are stated over naturals (`dst_eval`, `src_eval`, `slot_eval`), as the
`Call` abbreviations drive `simp` and `omega` into the kernel's memory.
-/

namespace ProverAsm.Commit.X64.LeafHash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Commit.LeafHasherHash (code)

set_option Elab.async false

sym_walk wL := run code (jumpTable code) (180 :: panics) cutL.i cutL.S
sym_walk wLa := run code (jumpTable code) [180] 179 (dvS wL.S0 57 46)
sym_walk wLb := run code (jumpTable code) [180] 173 (dvS wL.S1 57 46)
sym_walk wX := run code (jumpTable code) (207 :: 257 :: panics) cutX.i cutX.S
sym_walk wI := run code (jumpTable code) [] cutI.i cutI.S
sym_walk wM1 := run code (jumpTable code) [] cutM1.i cutM1.S
sym_walk wM2 := run code (jumpTable code) (207 :: 257 :: panics) cutM2.i cutM2.S
sym_walk wR := run code (jumpTable code) (257 :: panics) cutR.i cutR.S

@[expose] public section

/-- The rows' bytes of tile `t` (ghost 53), `min cb (rows - t * cb)`. -/
def xLSym : Sym :=
  .ite (.cmp .ult .W64 cbSym (.bin .sub .W64 (.var 3) (.bin .mul .W64 (.var 53) cbSym))) cbSym
    (.bin .sub .W64 (.var 3) (.bin .mul .W64 (.var 53) cbSym))

/-- The tile's slots, `min (rows of the tile) per_tile` as the code computes it. -/
def mSym : Sym :=
  .ite (.cmp .ult .W64 (.var 58) (.un .trunc .W32 (.var 40))) (.var 58) (.un .trunc .W32 (.var 40))

/-- Into the inner loop: slot 0, the slots and the slots in pairs. -/
def σXI : List (Nat × Sym) :=
  [(59, .bin .sub .W64 (.ptr 0 208) (.var 51)), (60, .lit 0), (61, .lit 0), (63, mSym),
    (64, .bin .and .W32 mSym (.lit 32766))]

/-- The inner loop's next pair. -/
def σMI : List (Nat × Sym) :=
  [(59, .bin .add .W64 (.bin .add .W64 (.var 48) (.var 48)) (.var 59)),
    (60, .bin .add .W64 (.bin .add .W64 (.var 49) (.var 49)) (.var 60)),
    (61, .bin .add .W64 (.lit 2) (.var 61))]

/-- The outer loop's next tile. -/
def σHL : List (Nat × Sym) :=
  [(53, .bin .add .W64 (.var 53) (.lit 1)), (54, .bin .add .W64 cbSym (.var 54)),
    (55, .bin .add .W64 cbSym (.var 55)), (57, nrSym (.bin .add .W64 (.var 53) (.lit 1)))]

/-- The tile's rows' count from the `div`, in 32 bits or in 64. -/
def σLX (q : Sym) : List (Nat × Sym) := [(58, q), (62, nrSym (.var 53))]

end

/-! ## The loop's edges -/

public section

theorem okLa : edgeOk2 (σLX (.un .trunc .W32 (.var 57))) cutL cutX 4 wLa.S0 wLim = true := by
  decide +kernel
theorem okLb : edgeOk2 (σLX (.var 57)) cutL cutX 4 wLb.S0 wLim = true := by decide +kernel
theorem okXI : edgeOk2 σXI cutX cutI 4 wX.S1 wLim = true := by decide +kernel
theorem okXR : callOk2 [] [] [] cutX cutR 4 wX.S2 wLim tileLim [] = true := by decide +kernel
theorem okXRw : writesWithin wX.S2 wLim = true := by decide +kernel
theorem okI : callOk2 [] [] [] cutI cutM1 4 wI.S0 wLim tileLim [] = true := by decide +kernel
theorem okIw : writesWithin wI.S0 wLim = true := by decide +kernel
theorem okM1 : callOk2 [] [] [] cutM1 cutM2 4 wM1.S0 wLim tileLim [] = true := by decide +kernel
theorem okM1w : writesWithin wM1.S0 wLim = true := by decide +kernel
theorem okMI : edgeOk2 σMI cutM2 cutI 4 wM2.S0 wLim = true := by decide +kernel
theorem okMC : edgeOk2 [] cutM2 cutC 4 wM2.S1 wLim = true := by decide +kernel
theorem okMR : callOk2 [] [] [] cutM2 cutR 4 wM2.S2 wLim tileLim [] = true := by decide +kernel
theorem okMRw : writesWithin wM2.S2 wLim = true := by decide +kernel
theorem okRC : edgeOk2 [] cutR cutC 4 wR.S0 wLim = true := by decide +kernel

end

public section

/-! ## Words over naturals -/

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · intro h; rw [h]

theorem add_ofNat' (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem sub_ofNat {a b : Nat} (h : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have e : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b := by
    rw [add_ofNat', Nat.sub_add_cancel h]
  rw [e, BitVec.add_sub_cancel]

/-- `y - c + a` with `c ≤ a`. -/
theorem sub_add_ofNat (y : BitVec 64) {a c : Nat} (h : c ≤ a) :
    y - BitVec.ofNat 64 c + BitVec.ofNat 64 a = y + BitVec.ofNat 64 (a - c) := by
  have e : BitVec.ofNat 64 a = BitVec.ofNat 64 c + BitVec.ofNat 64 (a - c) := by
    rw [add_ofNat', Nat.add_sub_cancel' h]
  rw [e, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- A slot's destination from its destination less `image`. -/
theorem dst_eval (x : BitVec 64) {a b c : Nat} (h : c ≤ a) :
    BitVec.ofNat 64 a + (x + BitVec.ofNat 64 b - BitVec.ofNat 64 c) =
      x + BitVec.ofNat 64 (b + (a - c)) := by
  rw [BitVec.add_comm, sub_add_ofNat _ h, addr_add]

/-- The next slot's destination. -/
theorem dst_eval1 (x : BitVec 64) {a b c : Nat} (h : c ≤ a) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 a + (x + BitVec.ofNat 64 b - BitVec.ofNat 64 c) =
      x + BitVec.ofNat 64 (b + a + (a - c)) := by
  rw [add_ofNat', BitVec.add_comm, sub_add_ofNat _ (by omega), addr_add]
  congr 2
  omega

/-- A slot's destination, `image` on. -/
theorem dst_eval2 (x : BitVec 64) (a b c : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 a + (x + BitVec.ofNat 64 b - BitVec.ofNat 64 c) =
      x + BitVec.ofNat 64 (b + 2 * a) - BitVec.ofNat 64 c := by
  rw [add_ofNat', BitVec.add_comm, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.add_comm (-_), ← BitVec.add_assoc, addr_add, show b + (a + a) = b + 2 * a by omega]

/-- The offsets of a pair's rows. -/
theorem src_off {rb kept t pt s : Nat} :
    rb - kept + t * (pt * rb) + s * rb = (t * pt + s) * rb + (rb - kept) := by
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

theorem src_off1 {rb kept t pt j : Nat} (h : kept ≤ rb) :
    2 * rb - kept + t * (pt * rb) + 2 * j * rb = (t * pt + (2 * j + 1)) * rb + (rb - kept) := by
  rw [show 2 * rb - kept = rb + (rb - kept) by omega, Nat.add_mul, Nat.add_mul, Nat.one_mul,
    Nat.mul_assoc t pt rb]
  omega

/-- Slot `s`'s tail as the code computes it, from the frame's base `b`. -/
theorem slot_eval (b : BitVec 64) {s img kept : Nat} (h : kept ≤ img) :
    BitVec.ofNat 64 200 + (b + BitVec.ofInt 64 8 + (BitVec.ofNat 64 img - BitVec.ofNat 64 kept)) +
      BitVec.ofNat 64 s * BitVec.ofNat 64 img =
      b + BitVec.ofNat 64 208 + BitVec.ofNat 64 (s * img + (img - kept)) := by
  rw [mul_ofNat, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, sub_ofNat h, addr_add,
    BitVec.add_comm (BitVec.ofNat 64 200), addr_add, addr_add, addr_add]
  rw [show 8 + (img - kept) + (200 + s * img) = 208 + (s * img + (img - kept)) by omega]

/-- Row `t * pt + s`'s tail as the code computes it. -/
theorem src_eval (r : BitVec 64) {rb kept t pt s : Nat} (h : kept ≤ rb) :
    r + (BitVec.ofNat 64 rb - BitVec.ofNat 64 kept) +
      BitVec.ofNat 64 t * (BitVec.ofNat 64 pt * BitVec.ofNat 64 rb) +
      BitVec.ofNat 64 s * BitVec.ofNat 64 rb =
      r + BitVec.ofNat 64 ((t * pt + s) * rb + (rb - kept)) := by
  rw [mul_ofNat, mul_ofNat, mul_ofNat, sub_ofNat h, addr_add, addr_add, ← Nat.add_assoc, src_off]

section
variable [Kraken.Labels]

/-- A `min` the code computes, `cmp; cmov`. -/
theorem ite_min_eval {env : Env} {A B : Sym} {a b : Nat} (hA : A.eval env = BitVec.ofNat 64 a)
    (hB : B.eval env = BitVec.ofNat 64 b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (Sym.ite (.cmp .ult .W64 A B) A B).eval env = BitVec.ofNat 64 (min a b) := by
  simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, hA, hB, BitVec.ult_eq_decide,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases h : a < b
  · simp [h, Nat.min_eq_left (Nat.le_of_lt h)]
  · simp [h, Nat.min_eq_right (by omega : b ≤ a)]

omit [Kraken.Labels] in
theorem trunc32_ofNat {v : Nat} (h : v < 2 ^ 32) :
    UnOp.apply .trunc .W32 (BitVec.ofNat 64 v) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  omega

/-- A walk's condition `x ≠ y`. -/
theorem cond_ne {env : Env} {x y : Sym} {b : Bool}
    (h : (SBool.not (SBool.cmp .eq .W64 x y)).eval env = b) :
    x.eval env = y.eval env ↔ b = false := by
  rw [← h]
  simp [SBool.eval, CmpOp.apply]

end

/-- The slots in pairs: the mask `32766` of a count up to the tile. -/
theorem and_32766 {v : Nat} (hv : v < 16385) :
    BinOp.apply .and .W32 (BitVec.ofNat 64 v) (BitVec.ofNat 64 32766) = BitVec.ofNat 64 (v / 2 * 2) := by
  have hm : v &&& 32766 = v / 2 * 2 := mask_eq (n := 15) (m := 1) (by omega) (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
    show Width.W32.bits = 32 from rfl]
  rw [Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show v < 2 ^ 32 by omega), hm]

/-- The low bit of a count, `test $1, %r8b`. -/
theorem even_8 {v : Nat} (hv : v < 2 ^ 64) : CmpOp.apply .eq .W8 (BinOp.apply .and .W8
    (UnOp.apply (.bytes 0 1) .W64 (BitVec.ofNat 64 v)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) =
      decide (v % 2 = 0) := by
  have hb : (Sym.bytesOf (BitVec.ofNat 64 v) 0 1).toNat = v % 256 := by
    simp only [Sym.bytesOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
    omega
  have e : (low .W8 (BinOp.apply .and .W8 (UnOp.apply (.bytes 0 1) .W64 (BitVec.ofNat 64 v))
      (BitVec.ofNat 64 1))).toNat = v % 2 := by
    simp only [BinOp.apply, UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_and,
      BitVec.toNat_ofNat, hb, show Width.W8.bits = 8 from rfl, Nat.reducePow, Nat.reduceMod]
    rw [Nat.and_one_is_mod]
    omega
  simp only [CmpOp.apply]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, e]
  simp [low]

/-- A leaf at `cutC` through an edge: `edgeOk2` checks the leaf's writes. -/
theorem edgeOk2_writes {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOk2 σ A B p S lim = true) : writesWithin S lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

section
variable [Host] {k : Nat} {c : Call} {tr : MachineState → (MachineState → Prop) → Prop}

/-! ## The ghosts and memory through the loop -/

theorem GL.of {g g' : Nat → BitVec 64} {t : Nat} (h : GL c g t)
    (e : ∀ i, 40 ≤ i → i < 58 → g' i = g i) : GL c g' t :=
  ⟨fun j h1 h2 => (e j h1 (by omega)).trans (h.low j h1 h2), (e 48 (by decide) (by decide)).trans h.img,
    (e 49 (by decide) (by decide)).trans h.rb, (e 50 (by decide) (by decide)).trans h.pt,
    (e 51 (by decide) (by decide)).trans h.kept, (e 52 (by decide) (by decide)).trans h.nt,
    (e 53 (by decide) (by decide)).trans h.tt, (e 54 (by decide) (by decide)).trans h.src0,
    (e 55 (by decide) (by decide)).trans h.src1, (e 57 (by decide) (by decide)).trans h.nr⟩

theorem GX.of {g g' : Nat → BitVec 64} {t : Nat} (h : GX c g t)
    (e : ∀ i, 40 ≤ i → i ≤ 58 ∨ i = 62 → g' i = g i) : GX c g' t :=
  ⟨h.1, h.2.1.of fun i h1 h2 => e i h1 (.inl (by omega)), (e 58 (by decide) (.inl (by decide))).trans h.2.2.1,
    (e 62 (by decide) (.inr rfl)).trans h.2.2.2⟩

/-- **Memory through a walk** that writes only the words below the tile. -/
theorem Mem.keep (hpre : Pre c) {E : Env} (hb : E.regions[0]? = some (c.base, fsz + 8))
    {d d' : MachineData} {done t f : Nat} (h : Mem c d done t f) (hdone : done ≤ c.count)
    (hf : f ≤ c.perTile) (hdf : d'.df = d.df) (hs : SameOutside d.dmem d'.dmem (InLim E wLim)) : Mem c d' done t f := by
  obtain ⟨hbN, htN, hstN, hSn, hnR, hR8⟩ := hpre.nums
  have hfs : fsz = 16640 := rfl
  have hpm := c.perTile_mul
  have hkI := c.kept_le_img
  have hslot : ∀ s < c.perTile, ∀ b < c.img, s * c.img + b < 16384 := fun s hs b hb => by
    have := Nat.mul_le_mul_right c.img (show s + 1 ≤ c.perTile by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  refine ⟨hdf.trans h.df, hpre.fr_walk hb h.fr (lim := wLim) (fun q hq => by
    rw [List.mem_singleton] at hq; subst hq; exact ⟨rfl, by decide⟩) hs, fun s hs' b hb' => ?_,
    fun s hs' b hb' => ?_, fun j hj => ?_⟩
  · rw [hs _ (tile_not_wLim hpre hb (hslot s hs' b (by omega)))]
    exact h.zero s hs' b hb'
  · rw [Nat.add_assoc, hs _ (tile_not_wLim hpre hb (hslot s (by omega) (c.img - c.kept + b) (by omega))),
      ← Nat.add_assoc]
    exact h.fill s hs' b hb'
  · have hj' : j < 32 * c.count := by
      rw [length_leafDigests] at hj
      have := Nat.mul_le_mul_left 32 hdone
      omega
    have ho := hpre.buf_toNat hpre.bufOut hj'
    rw [hs (c.out + BitVec.ofNat 64 j) fun h' => by have := wLim_toNat hb h'; omega]
    exact h.out j hj


/-! ## The steps -/

theorem envAt_vars {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} :
    (A.envAt k g d).vars = g := rfl

omit [Host] in
theorem gOf_keep [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j : Nat} (h : ∀ q ∈ σ, q.1 ≠ j) :
    gOf σ env j = env.vars j :=
  gOf_not (lookup_none h)

/-- The frame's dirty range covers a walk's writes below the tile. -/
theorem cov_frame (A B : Cut2) (hAr : A.rs = entry.rs) (hBr : B.rs = entry.rs)
    (hAd : A.dirty = [(0, 0, fsz)]) (hBd : B.dirty = [(0, 0, fsz)]) {g g' : Nat → BitVec 64}
    (h17 : g 17 = c.base) (h17' : g' 17 = c.base) {d d' : MachineData}
    {lim : List (Nat × Nat × Nat)} (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ fsz) (a : BitVec 64)
    (h : InLim (A.envAt k g d) (A.dirty ++ lim) a ∨ NoH g a) :
    InLim (B.envAt k g' d') B.dirty a ∨ NoH g' a := by
  refine h.elim (fun h => .inl ?_) False.elim
  rw [hBd]
  refine inLim_frame (by rw [region0 hAr h17, region0 hBr h17']) (fun q hq => ?_) h
  rw [hAd] at hq
  rcases List.mem_append.mp hq with hq | hq
  · rw [List.mem_singleton] at hq; subst hq; exact ⟨rfl, Nat.le_refl _⟩
  · exact hl q hq

omit [Host] in
theorem wLim_frame : ∀ q ∈ wLim, q.1 = 0 ∧ q.2.2 ≤ fsz := fun q hq => by
  rw [List.mem_singleton] at hq; subst hq; exact ⟨rfl, by decide⟩

/-- The tile's slots, `min (nr t) per_tile`, as the code computes them. -/
theorem mSym_eval {env : Env} {t : Nat} (h58 : env.vars 58 = BitVec.ofNat 64 (c.nr t))
    (h40 : env.vars 40 = BitVec.ofNat 64 c.perTile) : mSym.eval env = BitVec.ofNat 64 (c.nr t) := by
  have h1 : c.nr t ≤ c.pt := c.nr_le
  have h2 := c.pt_le
  have h3 := c.perTile_le
  have := ite_min_eval (env := env) (A := .var 58) (B := .un .trunc .W32 (.var 40)) h58
    (by show UnOp.apply .trunc .W32 (env.vars 40) = _; rw [h40, trunc32_ofNat (by omega)])
    (by omega) (by omega)
  rw [Nat.min_eq_left (by omega)] at this
  exact this

/-- **`cutR` to `cutC`**: the walk to the call of `hash_many_from_state_uninit`. -/
theorem stepR (hp : Placed code k) (hpre : Pre c) (hs : Stg c) (hr : Run c tr) {t : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out NoH cutR (PF c t) g st) :
    Eventually tr (fun st' => ∃ g', At2 k c.m0 fsz c.Out NoH cutC (PF c t) g' st') st := by
  obtain ⟨hx, hmem⟩ := hA.p
  have h17 := base17 hA
  have hb0 := region0 (A := cutR) (k := k) (d := st.data) rfl h17
  refine At2.walkR hr.lift hp hA (hpre.cut_in hA rfl rfl rfl) wR (by simp [AllOf, Stop.RetOk])
    ⟨fun st1 hl => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  exact .done _ ⟨_, hA.next (B := cutC) (P' := PF c t) (H' := NoH) hm hpc (σ := []) (p := 4)
    (lim := wLim) okRC (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (cov_frame cutR cutC rfl rfl rfl rfl h17 h17 wLim_frame)
    ⟨hx, hmem.keep hpre hb0 (Nat.le_of_lt (hs.lt_count hx.1)) (Nat.le_trans c.nr_le c.pt_le) hm.df
      (hm.sameOutside_within hA.wf (edgeOk2_writes okRC))⟩⟩

/-- **`cutI` to `cutM1`**: slot `2j` copied. -/
theorem stepI (hp : Placed code k) (hpre : Pre c) (hs : Stg c) (hr : Run c tr) {t j : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out NoH cutI (PI c t j (2 * j)) g st) :
    Eventually tr (fun st' => At2 k c.m0 fsz c.Out NoH cutM1 (PI c t j (2 * j + 1)) g st') st := by
  obtain ⟨hx, hi, hmem⟩ := hA.p
  have hgl := hx.2.1
  have hkI := c.kept_le_img
  refine At2.walkR hr.lift hp hA (hpre.cut_in hA rfl rfl rfl) wI (by simp [AllOf, Stop.RetOk] <;> rfl)
    ⟨fun st1 hl => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  refine copy_call (A := cutI) (B := cutM1) hpre hs hr rfl rfl rfl rfl rfl rfl rfl hA hm hpc rfl okI okIw (by decide +kernel) hmem
    (Nat.le_of_lt (hs.lt_count hx.1)) hx.1 (by have := hi.lt; omega) ?_ ?_ ?_ fun d hd => ⟨hx, hi, hd⟩
  · refine (hm.regs .rdi (.bin .add .W64 (.var 48) (.var 59)) rfl).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, envAt_vars, hgl.img, hi.dst]
    exact dst_eval _ hkI
  · refine (hm.regs .rsi (.bin .add .W64 (.var 54) (.var 60)) rfl).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, envAt_vars, hgl.src0, hi.src, addr_add]
    exact congrArg (c.rows + BitVec.ofNat 64 ·) src_off
  · exact (hm.regs .rdx (.var 51) rfl).trans hgl.kept

/-- **`cutM1` to `cutM2`**: slot `2j + 1` copied. -/
theorem stepM1 (hp : Placed code k) (hpre : Pre c) (hs : Stg c) (hr : Run c tr) {t j : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out NoH cutM1 (PI c t j (2 * j + 1)) g st) :
    Eventually tr (fun st' => At2 k c.m0 fsz c.Out NoH cutM2 (PI c t j (2 * j + 2)) g st') st := by
  obtain ⟨hx, hi, hmem⟩ := hA.p
  have hgl := hx.2.1
  have hkI := c.kept_le_img
  have hkR := c.kept_le_rb
  refine At2.walkR hr.lift hp hA (hpre.cut_in hA rfl rfl rfl) wM1 (by simp [AllOf, Stop.RetOk] <;> rfl)
    ⟨fun st1 hl => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  refine copy_call (A := cutM1) (B := cutM2) hpre hs hr rfl rfl rfl rfl rfl rfl rfl hA hm hpc rfl okM1 okM1w (by decide +kernel) hmem
    (Nat.le_of_lt (hs.lt_count hx.1)) hx.1 (by have := hi.lt; omega) ?_ ?_ ?_ fun d hd => ⟨hx, hi, hd⟩
  · refine (hm.regs .rdi (.bin .add .W64 (.bin .add .W64 (.var 48) (.var 48)) (.var 59)) rfl).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, envAt_vars, hgl.img, hi.dst]
    rw [dst_eval1 _ hkI, Nat.add_mul, Nat.one_mul]
  · refine (hm.regs .rsi (.bin .add .W64 (.var 55) (.var 60)) rfl).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, envAt_vars, hgl.src1, hi.src, addr_add]
    exact congrArg (c.rows + BitVec.ofNat 64 ·) (src_off1 hkR)
  · exact (hm.regs .rdx (.var 51) rfl).trans hgl.kept

/-- **`cutM2`**: on to the next pair; or the slots filled, through the last slot's copy when their
count is odd. -/
theorem stepM2 (hp : Placed code k) (hpre : Pre c) (hs : Stg c) (hr : Run c tr) {t j : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out NoH cutM2 (PI c t j (2 * j + 2)) g st) :
    Eventually tr
      (fun st' => (∃ g', At2 k c.m0 fsz c.Out NoH cutI (PI c t (j + 1) (2 * (j + 1))) g' st') ∨
        ∃ g', At2 k c.m0 fsz c.Out NoH cutC (PF c t) g' st') st := by
  obtain ⟨hx, hi, hmem⟩ := hA.p
  have hgl := hx.2.1
  have hkI := c.kept_le_img
  have hkR := c.kept_le_rb
  have hnr : c.nr t ≤ c.pt := c.nr_le
  have hpt := c.pt_le
  have hptl := c.perTile_le
  have hlt := hi.lt
  have h17 := base17 hA
  have hb0 := region0 (A := cutM2) (k := k) (d := st.data) rfl h17
  have hdone := Nat.le_of_lt (hs.lt_count hx.1)
  have h4 : g 4 = c.rows := hA.fixed.regs .rsi
  -- The pair's end, `2 + 2j`, against the slots in pairs.
  have hend : ∀ b, (SBool.not (SBool.cmp .eq .W64 (.var 64) (.bin .add .W64 (.lit 2) (.var 61)))).eval
      (cutM2.envAt k g st.data) = b → (c.nr t / 2 * 2 = 2 * j + 2 ↔ b = false) := fun b hb => by
    rw [← cond_ne hb]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, envAt_vars, hi.n64, hi.slot, add_ofNat']
    rw [ofNat_inj (by omega) (by omega)]
    omega
  have hev : ∀ b, (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.bytes 0 1) .W64 (.var 63)) (.lit 1))
      (.lit 0)).eval (cutM2.envAt k g st.data) = b → (c.nr t % 2 = 0 ↔ b = true) := fun b hb => by
    rw [← hb]
    show _ ↔ CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.bytes 0 1) .W64 (g 63))
      (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = true
    rw [hi.n63, even_8 (by omega)]
    simp
  refine At2.walkR hr.lift hp hA (hpre.cut_in hA rfl rfl rfl) wM2 (by simp [AllOf, Stop.RetOk] <;> rfl)
    ⟨fun st1 hl => ?_, fun st1 hl => ?_, fun st1 hl => ?_, trivial⟩ <;>
    obtain ⟨hm, hc, hpc⟩ := hl <;> simp only [CondsOk, AllOf] at hc
  · -- The next pair.
    have hne : c.nr t / 2 * 2 ≠ 2 * j + 2 := fun h => absurd ((hend _ hc.1).mp h) (by decide)
    have hkeep : ∀ i, 40 ≤ i → i ≤ 58 ∨ i = 62 ∨ i = 63 ∨ i = 64 →
        gOf σMI (cutM2.envAt k g st.data) i = g i := fun i h1 h2 =>
      gOf_keep (by simp only [σMI, List.mem_cons, List.not_mem_nil, or_false]; rintro q (rfl | rfl | rfl) <;> simp <;> omega)
    refine .done _ (.inl ⟨_, hA.next (B := cutI) (P' := PI c t (j + 1) (2 * (j + 1))) (H' := NoH) hm hpc
      (σ := σMI) (p := 4) (lim := wLim) okMI (fresh2_none (by decide)) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      (cov_frame cutM2 cutI rfl rfl rfl rfl h17 ((gOf_keep (by simp [σMI])).trans h17) wLim_frame)
      ⟨hx.of fun i h1 h2 => hkeep i h1 (by omega),
        ⟨(hkeep 63 (by decide) (by decide)).trans hi.n63, (hkeep 64 (by decide) (by decide)).trans hi.n64,
          by omega, ?_, ?_, ?_⟩,
        (by
          rw [show 2 * (j + 1) = 2 * j + 2 by omega]
          exact hmem.keep hpre hb0 hdone (by omega) hm.df
            (hm.sameOutside_within hA.wf (edgeOk2_writes okMI)))⟩⟩)
    · rw [gOf_some (by rfl)]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, envAt_vars, hi.slot, add_ofNat']
      rw [show 2 + 2 * j = 2 * (j + 1) by omega]
    · rw [gOf_some (by rfl)]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, envAt_vars, hgl.img, hi.dst]
      rw [dst_eval2, show 2 * (j + 1) * c.img = 2 * j * c.img + 2 * c.img by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]]
    · rw [gOf_some (by rfl)]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, envAt_vars, hgl.rb, hi.src, add_ofNat']
      rw [show 2 * (j + 1) * c.rb = c.rb + c.rb + 2 * j * c.rb by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]; omega]
  · -- An even count: the slots filled.
    have h1 := (hend _ hc.2.1).mpr rfl
    have h2 := (hev _ hc.1).mpr rfl
    have hn : c.nr t = 2 * j + 2 := by omega
    refine .done _ (.inr ⟨_, hA.next (B := cutC) (P' := PF c t) (H' := NoH) hm hpc (σ := []) (p := 4)
      (lim := wLim) okMC (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (cov_frame cutM2 cutC rfl rfl rfl rfl h17 h17 wLim_frame)
      ⟨hx, by
        rw [hn]
        exact hmem.keep hpre hb0 hdone (by omega) hm.df
          (hm.sameOutside_within hA.wf (edgeOk2_writes okMC))⟩⟩)
  · -- An odd count: the last slot copied, then `cutC`.
    have h1 := (hend _ hc.2.1).mpr rfl
    have h2 : ¬c.nr t % 2 = 0 := fun h => absurd ((hev _ hc.1).mp h) (by decide)
    have hn : c.nr t = 2 * j + 3 := by omega
    have hb0' : (cutM2.envAt k g st.data).base 0 = c.base := Env.base_eq hb0
    refine (copy_call (A := cutM2) (B := cutR) (s := 2 * j + 2) hpre hs hr rfl rfl rfl rfl rfl rfl rfl hA hm hpc rfl okMR okMRw (by decide +kernel)
      hmem hdone hx.1 (by omega) ?_ ?_ ?_ (P' := PF c t) fun d hd => ⟨hx, by rw [hn]; exact hd⟩).bindR
      fun st2 h => (stepR hp hpre hs hr h).monoR fun _ h => .inr h
    · refine (hm.regs .rdi (.bin .add .W64 (.bin .add .W64 (.lit 200) (.bin .add .W64 (.ptr 0 8)
        (.bin .sub .W64 (.var 48) (.var 51)))) (.bin .mul .W64 (.bin .add .W64 (.lit 2) (.var 61))
        (.var 48))) rfl).trans ?_
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, envAt_vars, hb0', hgl.img, hgl.kept, hi.slot,
        add_ofNat']
      rw [slot_eval _ hkI, Nat.add_comm 2 (2 * j)]
    · refine (hm.regs .rsi (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.var 4)
        (.bin .sub .W64 (.var 49) (.var 51))) (.bin .mul .W64 (.var 53) (.bin .mul .W64 (.var 50)
        (.var 49)))) (.bin .mul .W64 (.bin .add .W64 (.lit 2) (.var 61)) (.var 49))) rfl).trans ?_
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, envAt_vars, h4, hgl.rb, hgl.kept, hgl.tt,
        hgl.pt, hi.slot, add_ofNat']
      rw [src_eval _ hkR, Nat.add_comm 2 (2 * j)]
    · exact (hm.regs .rdx (.var 51) rfl).trans hgl.kept

/-- **The inner loop**: from pair `j`, the slots filled. -/
theorem inner (hp : Placed code k) (hpre : Pre c) (hs : Stg c) (hr : Run c tr) {t : Nat} :
    ∀ n j (g : Nat → BitVec 64) (st : MachineState), c.nr t / 2 - j = n →
      At2 k c.m0 fsz c.Out NoH cutI (PI c t j (2 * j)) g st →
      Eventually tr (fun st' => ∃ g', At2 k c.m0 fsz c.Out NoH cutC (PF c t) g' st') st := by
  intro n
  induction n with
  | zero =>
    intro j g st hn hA
    have := hA.p.2.1.lt
    omega
  | succ n ih =>
    intro j g st hn hA
    refine (stepI hp hpre hs hr hA).bindR fun st1 h1 => (stepM1 hp hpre hs hr h1).bindR
      fun st2 h2 => (stepM2 hp hpre hs hr h2).bindR fun st3 h3 => ?_
    rcases h3 with ⟨g', h3⟩ | h3
    · exact ih (j + 1) g' st3 (by omega) h3
    · exact .done _ h3

/-- **`cutX` to `cutC`**: one slot, or the inner loop. -/
theorem stepX (hp : Placed code k) (hpre : Pre c) (hs : Stg c) (hr : Run c tr) {t : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out NoH cutX (PX c t) g st) :
    Eventually tr (fun st' => ∃ g', At2 k c.m0 fsz c.Out NoH cutC (PF c t) g' st') st := by
  obtain ⟨hx, hmem⟩ := hA.p
  have hgl := hx.2.1
  have hkI := c.kept_le_img
  have hkR := c.kept_le_rb
  have hnr : c.nr t ≤ c.pt := c.nr_le
  have hpt := c.pt_le
  have hptl := c.perTile_le
  have hn1 := hs.nr_pos hx.1
  have h17 := base17 hA
  have hb0 := region0 (A := cutX) (k := k) (d := st.data) rfl h17
  have hdone := Nat.le_of_lt (hs.lt_count hx.1)
  have h4 : g 4 = c.rows := hA.fixed.regs .rsi
  have hM : mSym.eval (cutX.envAt k g st.data) = BitVec.ofNat 64 (c.nr t) :=
    mSym_eval hx.2.2.1 (by
      show g 40 = _
      rw [hgl.low 40 (by decide) (by decide), gE_quot (by decide)]
      rfl)
  have hM1 : ∀ b, (SBool.not (SBool.cmp .eq .W64 mSym (.lit 1))).eval (cutX.envAt k g st.data) = b →
      (c.nr t = 1 ↔ b = false) := fun b hb => by
    rw [← cond_ne hb, hM]
    show _ ↔ BitVec.ofNat 64 (c.nr t) = BitVec.ofNat 64 1
    rw [ofNat_inj (by omega) (by decide)]
  refine At2.walkR hr.lift hp hA (hpre.cut_in hA rfl rfl rfl) wX (by simp [AllOf, Stop.RetOk] <;> rfl)
    ⟨fun st1 hl => ?_, fun st1 hl => ?_, fun st1 hl => ?_, trivial⟩ <;>
    obtain ⟨hm, hc, hpc⟩ := hl <;> simp only [CondsOk, AllOf] at hc
  · -- No slots: ruled out.
    exfalso
    have h := (cond_zero (x := mSym) hc.1).mpr rfl
    rw [hM] at h
    have := (ofNat_inj (by omega) (by decide)).mp (h.trans (by rfl : (0#64) = BitVec.ofNat 64 0))
    omega
  · -- Two slots or more: the inner loop.
    have h1 : c.nr t ≠ 1 := fun h => absurd ((hM1 _ hc.1).mp h) (by decide)
    have hkeep : ∀ i, 40 ≤ i → i ≤ 58 ∨ i = 62 → gOf σXI (cutX.envAt k g st.data) i = g i :=
      fun i h1 h2 => gOf_keep (by
        simp only [σXI, List.mem_cons, List.not_mem_nil, or_false]
        rintro q (rfl | rfl | rfl | rfl | rfl) <;> simp <;> omega)
    refine inner hp hpre hs hr _ 0 _ _ rfl (hA.next (B := cutI) (P' := PI c t 0 (2 * 0)) (H' := NoH)
      hm hpc (σ := σXI) (p := 4) (lim := wLim) okXI (fresh2_none (by decide)) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      (cov_frame cutX cutI rfl rfl rfl rfl h17 ((gOf_keep (by simp [σXI])).trans h17) wLim_frame)
      ⟨hx.of hkeep, ⟨?_, ?_, by omega, ?_, ?_, ?_⟩,
        hmem.keep hpre hb0 hdone (by omega) hm.df (hm.sameOutside_within hA.wf (edgeOk2_writes okXI))⟩)
    · rw [gOf_some (by rfl)]; exact hM
    · rw [gOf_some (by rfl)]
      show BinOp.apply .and .W32 (mSym.eval _) (BitVec.ofNat 64 32766) = _
      rw [hM, and_32766 (by omega)]
    · rw [gOf_some (by rfl)]; rfl
    · rw [gOf_some (by rfl)]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, envAt_vars, Env.base_eq hb0, hgl.kept]
      rw [show 2 * 0 * c.img = 0 by simp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
    · rw [gOf_some (by rfl)]
      show BitVec.ofNat 64 0 = _
      rw [Nat.mul_zero, Nat.zero_mul]
  · -- One slot: its copy, then `cutC`.
    have h1 : c.nr t = 1 := (hM1 _ hc.1).mpr rfl
    have hb0' : (cutX.envAt k g st.data).base 0 = c.base := Env.base_eq hb0
    refine (copy_call (A := cutX) (B := cutR) (s := 0) hpre hs hr rfl rfl rfl rfl rfl rfl rfl hA hm hpc rfl okXR okXRw (by decide +kernel)
      hmem hdone hx.1 (by omega) ?_ ?_ ?_ (P' := PF c t) fun d hd => ⟨hx, by rw [h1]; exact hd⟩).bindR
      fun st2 h => stepR hp hpre hs hr h
    · refine (hm.regs .rdi (.bin .add .W64 (.bin .add .W64 (.lit 200) (.bin .add .W64 (.ptr 0 8)
        (.bin .sub .W64 (.var 48) (.var 51)))) (.bin .mul .W64 (.lit 0) (.var 48))) rfl).trans ?_
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, envAt_vars, hb0', hgl.img, hgl.kept]
      rw [slot_eval _ hkI]
    · refine (hm.regs .rsi (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.var 4)
        (.bin .sub .W64 (.var 49) (.var 51))) (.bin .mul .W64 (.var 53) (.bin .mul .W64 (.var 50)
        (.var 49)))) (.bin .mul .W64 (.lit 0) (.var 49))) rfl).trans ?_
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, envAt_vars, h4, hgl.rb, hgl.kept, hgl.tt,
        hgl.pt]
      rw [src_eval _ hkR]
    · exact (hm.regs .rdx (.var 51) rfl).trans hgl.kept


/-! ## The outer loop's head to the tile's rows counted -/

/-- The rows' bytes of a tile, `min cb (rows - t * cb)`, as the code computes them. -/
theorem xL_eval {env : Env} {p rb t L : Nat} (h50 : env.vars 50 = BitVec.ofNat 64 p)
    (h49 : env.vars 49 = BitVec.ofNat 64 rb) (h53 : env.vars 53 = BitVec.ofNat 64 t)
    (h3 : env.vars 3 = BitVec.ofNat 64 L) (hcb : p * rb < 2 ^ 64) (hL : L < 2 ^ 64)
    (htl : t * (p * rb) ≤ L) : xLSym.eval env = BitVec.ofNat 64 (min (p * rb) (L - t * (p * rb))) := by
  refine ite_min_eval ?_ ?_ hcb (by omega)
  · show BinOp.apply .mul .W64 (env.vars 50) (env.vars 49) = _
    simp only [BinOp.apply, low_W64, ext_W64, h50, h49, mul_ofNat]
  · show BinOp.apply .sub .W64 (env.vars 3) (BinOp.apply .mul .W64 (env.vars 53)
      (BinOp.apply .mul .W64 (env.vars 50) (env.vars 49))) = _
    simp only [BinOp.apply, low_W64, ext_W64, h50, h49, h53, h3, mul_ofNat]
    exact sub_ofNat htl

/-- **The edge to `cutX`**, after the tile's rows' `div`: their count. -/
theorem toX (hpre : Pre c) (hs : Stg c) {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out NoH cutL (PL c t) g st) {S : SState} {st' : MachineState}
    (hm : Match (cutL.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + 180))
    {q : Sym} (hok : edgeOk2 (σLX q) cutL cutX 4 S wLim = true)
    (hq : q.eval (cutL.envAt k g st.data) = BitVec.ofNat 64 (c.nr t)) :
    At2 k c.m0 fsz c.Out NoH cutX (PX c t) (gOf (σLX q) (cutL.envAt k g st.data)) st' := by
  obtain ⟨ht, hgl, hmem⟩ := hA.p
  have h17 := base17 hA
  have hb0 := region0 (A := cutL) (k := k) (d := st.data) rfl h17
  have hdone := Nat.le_of_lt (hs.lt_count ht)
  have h8 : g 8 = BitVec.ofNat 64 c.count := by
    rw [show g 8 = reg c.m0 .r8 from hA.fixed.regs .r8]; apply BitVec.eq_of_toNat_eq; simp
  have hkeep : ∀ i, i < 58 → gOf (σLX q) (cutL.envAt k g st.data) i = g i := fun i hi =>
    gOf_keep (by simp only [σLX, List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl) <;> simp <;> omega)
  refine hA.next (B := cutX) (P' := PX c t) (H' := NoH) hm hpc (σ := σLX q) (p := 4) (lim := wLim) hok
    (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (cov_frame cutL cutX rfl rfl rfl rfl h17 ((hkeep 17 (by decide)).trans h17) wLim_frame)
    ⟨⟨ht, hgl.of fun i _ h2 => hkeep i h2, ?_, ?_⟩,
      hmem.keep hpre hb0 hdone (Nat.zero_le _) hm.df (hm.sameOutside_within hA.wf (edgeOk2_writes hok))⟩
  · rw [gOf_some (by rfl)]; exact hq
  · rw [gOf_some (by rfl)]
    exact nrSym_eval hs (ts := .var 53) hgl.tt h8 hgl.pt hdone

/-- **From the outer loop's head**: the tile's rows' `div` (32 or 64 bits), then `cutX`. -/
theorem stepL (hp : Placed code k) (hpre : Pre c) (hs : Stg c) (hr : Run c tr) {t : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out NoH cutL (PL c t) g st) :
    Eventually tr (fun st' => ∃ g', At2 k c.m0 fsz c.Out NoH cutX (PX c t) g' st') st := by
  have hin := hpre.cut_in hA rfl rfl rfl
  obtain ⟨ht, hgl, -⟩ := hA.p
  have hdone := Nat.le_of_lt (hs.lt_count ht)
  have hcb := hs.cb_lt
  have hrb := hs.rb
  have hrb64 : c.rb < 2 ^ 64 := wordOf_lt _ _ (by decide)
  have hnr : c.nr t ≤ c.pt := c.nr_le
  have hpt := c.pt_le
  have hptl := c.perTile_le
  have hrl := hs.rowsLt
  have h3 : g 3 = BitVec.ofNat 64 c.rowsLen := by
    rw [show g 3 = reg c.m0 .rdx from hA.fixed.regs .rdx]; apply BitVec.eq_of_toNat_eq; simp
  have htl : t * (c.pt * c.rb) ≤ c.rowsLen := by
    rw [← Nat.mul_assoc, hs.rows]; exact Nat.mul_le_mul_right _ hdone
  have hX : xLSym.eval (cutL.envAt k g st.data) = BitVec.ofNat 64 (c.nr t * c.rb) := by
    rw [xL_eval hgl.pt hgl.rb hgl.tt h3 hcb (by omega) htl, Nat.min_comm]
    exact congrArg (BitVec.ofNat 64) hs.rowsT
  have hnrb : c.nr t * c.rb < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hnr) hcb
  have h57 : (cutL.envAt k g st.data).vars 57 = BitVec.ofNat 64 (c.nr t * c.rb / c.rb) := by
    rw [Nat.mul_div_cancel _ hrb]; exact hgl.nr
  have h46 : (cutL.envAt k g st.data).vars 46 = BitVec.ofNat 64 (c.nr t * c.rb % c.rb) := by
    rw [Nat.mul_mod_left]
    show g 46 = _
    rw [hgl.low 46 (by decide) (by decide), gE_quot (by decide)]
    rfl
  refine At2.walkR hr.lift hp hA hin wL (by simp [AllOf, Stop.RetOk])
    ⟨fun st1 hl => ?_, fun st1 hl => ?_, trivial⟩ <;>
    obtain ⟨hm, hc, hpc⟩ := hl <;> simp only [CondsOk, AllOf] at hc <;>
    obtain ⟨d1, pc1⟩ := st1 <;> simp only [Stop.Ok] at hpc <;> subst hpc
  · -- The `div` in 32 bits.
    have hor := (cond_shr (x := .bin .or .W64 xLSym (.var 49)) hc.1).mpr rfl
    have hor' : (c.nr t * c.rb ||| c.rb) < 2 ^ 32 := by
      have e : (Sym.bin .or .W64 xLSym (.var 49)).eval (cutL.envAt k g st.data) =
          BitVec.ofNat 64 (c.nr t * c.rb) ||| BitVec.ofNat 64 c.rb := by
        rw [← hX, ← hgl.rb]; rfl
      rw [e, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnrb,
        Nat.mod_eq_of_lt hrb64] at hor
      exact hor
    have hx32 : c.nr t * c.rb < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.left_le_or hor'
    have hr32 : c.rb < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.right_le_or hor'
    have hx : d1.regs.get64 .rax = BitVec.ofNat 64 (c.nr t * c.rb) := by
      rw [hm.regs .rax (.un .trunc .W32 xLSym) rfl]
      show UnOp.apply .trunc .W32 (xLSym.eval _) = _
      rw [hX, trunc32_ofNat hx32]
    refine Eventually.thenR hr.lift (div_step hp (d := 178) (w := .W32) (Or.inl rfl) (r := .rsi) rfl hm hx
      ((hm.regs .rsi (.var 49) rfl).trans hgl.rb) (hm.regs .rdx (.lit 0) rfl) hx32 hr32 hrb
      (i := 57) (j := 46) h57 h46) fun st2 h2 => ?_
    refine walk_thenR hr.lift hp wLa hA.wf (by simp [AllOf, Stop.RetOk]) (hin.rd _ _) (hin.wr _ _)
      (h2.1.trans rfl) h2.2
      ⟨fun st3 hl3 => ?_, trivial⟩
    obtain ⟨hm3, -, hpc3⟩ := hl3
    exact .done _ ⟨_, toX hpre hs hA hm3 hpc3 okLa (by
      show UnOp.apply .trunc .W32 (g 57) = _
      rw [hgl.nr, trunc32_ofNat (by omega)])⟩
  · -- The `div` in 64 bits.
    have hx : d1.regs.get64 .rax = BitVec.ofNat 64 (c.nr t * c.rb) :=
      (hm.regs .rax xLSym rfl).trans hX
    refine Eventually.thenR hr.lift (div_step hp (d := 172) (w := .W64) (Or.inr rfl) (r := .rsi) rfl hm hx
      ((hm.regs .rsi (.var 49) rfl).trans hgl.rb) (hm.regs .rdx (.lit 0) rfl) hnrb hrb64 hrb
      (i := 57) (j := 46) h57 h46) fun st2 h2 => ?_
    refine walk_thenR hr.lift hp wLb hA.wf (by simp [AllOf, Stop.RetOk]) (hin.rd _ _) (hin.wr _ _)
      (h2.1.trans rfl) h2.2
      ⟨fun st3 hl3 => ?_, trivial⟩
    obtain ⟨hm3, -, hpc3⟩ := hl3
    exact .done _ ⟨_, toX hpre hs hA hm3 hpc3 okLb hgl.nr⟩

end

end

end ProverAsm.Commit.X64.LeafHash
