module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanCuts
public import ProverX64V3Clmul.KeccakGkr.Prove.Steps
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanState

/-!
# `Witness::prove`'s slot scans: the steps' kit (x86-64)

What the steps of both tables' scans (`ScanSteps0`, `ScanSteps1`) share.

## The new regions

A scan's cut (`scanCut`) adds two regions to the entry's: `realloc`'s GOT slot (region `8`, read
only) and region `9`, which is one of:

- a slot of `committed_weights` (a block of the run, so born; read only);
- a slot of the output's `block_weights` (read bytes at the entry; read only);
- `malloc`'s block or a pushed entry (a block of the run; born, written).

`fresh_scan` proves an edge's `Fresh2` from these facts. `RunAt.sub_owned` gives the facts of a
range inside a block of the run, and `slice_rd` those of a range inside a slice of read bytes.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

public section

variable [Kraken.Labels] {c : Call}

/-- **A range the run owns** (each byte outer memory, or not data memory at the entry) is apart
from a clean range. -/
theorem apart_owned_clean {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n) (hn2 : 0 < n2)
    (hb : ∀ i < n, Out c (b + BitVec.ofNat 64 i) ∨ c.m0.dmem.get? (b + BitVec.ofNat 64 i) = none)
    (hc : Clean c b2 n2) : Apart b n b2 n2 :=
  apart_of_bytes hn hn2 fun i hi hin ↦ by
    obtain ⟨j, hj, hje⟩ := eq_add_of_inRange hin
    rcases hb j hj with h | h
    · exact hc.2.2 i hi (by rw [hje]; exact h)
    · have hm := hc.2.1 i hi
      rw [hje, h] at hm
      exact absurd hm (by decide)

/-- An entry region's size is positive. -/
theorem entry_pos {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (entryC.regions (gE c))[r]? = some (b, n)) : 0 < n := by
  rw [entry_regions] at h
  match r, h with
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h => cases h; decide
  | _ + 8, h => simp at h

/-- **Read bytes are apart from the entry's written regions** (the frame, the opening, the
transcript). -/
theorem rd_apart_entry (he : Entry c) {b : BitVec 64} {n : Nat} (hn : 0 < n)
    (hrd : ∀ i < n, c.Rd (b + BitVec.ofNat 64 i)) {r : Nat} (hro : r ∉ entryC.ro)
    {b2 : BitVec 64} {n2 : Nat} (h2 : (entryC.regions (gE c))[r]? = some (b2, n2)) :
    Apart b n b2 n2 := by
  have hn2 := entry_pos h2
  have hro' : r ∉ ([2, 4, 5, 6, 7] : List Nat) := hro
  have key : ∀ i < n2, ¬c.Rd (b2 + BitVec.ofNat 64 i) := by
    rw [entry_regions] at h2
    match r, h2 with
    | 0, h2 => cases h2; exact fun i hi hr ↦ (he.rd _ hr).2.1 (he.frame_stack hi)
    | 1, h2 => cases h2; exact fun i hi hr ↦ (he.rd _ hr).2.2.1 (inRange_of_lt _ hi)
    | 3, h2 => cases h2; exact fun i hi hr ↦ (he.rd _ hr).2.2.2.1 (inRange_of_lt _ hi)
    | 2, _ | 4, _ | 5, _ | 6, _ | 7, _ => exact absurd (by decide) hro'
    | _ + 8, h2 => simp at h2
  refine apart_of_bytes hn hn2 fun i hi hin ↦ ?_
  obtain ⟨j, hj, hje⟩ := eq_add_of_inRange hin
  exact key i hi (by rw [hje]; exact hrd j hj)

/-- **A runtime symbol's GOT slot is apart from the entry's written regions.** -/
theorem got_apart_entry (he : Entry c) {l : Label} (hl : l ∈ runtimeSyms) {r : Nat}
    (hro : r ∉ entryC.ro) {b2 : BitVec 64} {n2 : Nat}
    (h2 : (entryC.regions (gE c))[r]? = some (b2, n2)) : Apart (gotAddr l) 8 b2 n2 := by
  have hro' : r ∉ ([2, 4, 5, 6, 7] : List Nat) := hro
  rw [entry_regions] at h2
  refine Apart.symm' ?_
  match r, h2 with
  | 0, h2 =>
    cases h2
    exact apart_of_bytes (by decide) (by decide) fun i hi h ↦
      he.rt.2.2.2.2.2 l hl i hi (he.stack_of_frame h)
  | 1, h2 =>
    cases h2
    exact apart_of_bytes (by decide) (by decide) fun i hi h ↦ he.gotApart.1 l hl i hi h
  | 3, h2 =>
    cases h2
    exact apart_of_bytes (by decide) (by decide) fun i hi h ↦ he.gotApart.2 l hl i hi h
  | 2, _ | 4, _ | 5, _ | 6, _ | 7, _ => exact absurd (by decide) hro'
  | _ + 8, h2 => simp at h2

/-- **A scan's new regions** (`8`, `realloc`'s GOT slot, and `9`), from `p ≥ 8` on: `Fresh2`. The
regions below `8` are the entry's, region `8` is read only and not born; region `9` is born and
owned by the run, or read only, not born and read bytes. -/
theorem fresh_scan (he : Entry c) {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData} {p : Nat}
    (hp : 8 ≤ p) (hk : KeptRel (rtRel (RelC c)) c.m0.dmem d.dmem)
    (hE : ∀ r < 8, (B.regions g')[r]? = (entryC.regions (gE c))[r]?)
    (hro : ∀ r ∈ entryC.ro, r ∈ B.ro) (hlen : (B.regions g').length = 10)
    (h8 : (B.regions g')[8]? = some (gotAddr "realloc", 8)) (h8ro : 8 ∈ B.ro) (h8b : 8 ∉ B.born)
    {b9 : BitVec 64} {n9 : Nat} (h9 : (B.regions g')[9]? = some (b9, n9)) (hn9 : 0 < n9)
    (hm9 : Mapped d.dmem b9 n9) (hnw9 : NoWrap b9 n9)
    (hk9 : (9 ∈ B.born ∧ ∀ i < n9, Out c (b9 + BitVec.ofNat 64 i) ∨
        c.m0.dmem.get? (b9 + BitVec.ofNat 64 i) = none) ∨
      (9 ∉ B.born ∧ 9 ∈ B.ro ∧ ∀ i < n9, c.Rd (b9 + BitVec.ofNat 64 i))) :
    Fresh2 c.m0 d (Out c) B g' p := by
  have hgot : Clean c (gotAddr "realloc") 8 := he.got_clean (by simp [runtimeSyms])
  -- The regions below `8`: the entry's, clean.
  have hold : ∀ r b n, r < 8 → (B.regions g')[r]? = some (b, n) →
      (entryC.regions (gE c))[r]? = some (b, n) := fun r b n hr h ↦ by rw [← hE r hr]; exact h
  have hnot : ∀ r, r ∈ B.ro → r ∉ B.ro → False := fun _ h h' ↦ h' h
  intro r hr b n hb
  have hr89 : r = 8 ∨ r = 9 := by
    by_contra hne
    rw [List.getElem?_eq_none (by omega)] at hb
    cases hb
  rcases hr89 with rfl | rfl
  · rw [h8] at hb
    cases hb
    refine ⟨fun i hi ↦ hk.getRt (he.got_not_rel (by simp [runtimeSyms]) hi) (hgot.2.1 i hi), hgot.1, fun r2 b2 n2 hne hb2 hro2 ↦ ?_,
      fun _ ↦ hgot.2.2, fun h ↦ absurd h h8b⟩
    have hr2 : r2 < 8 ∨ r2 = 9 := by
      by_contra h
      rw [List.getElem?_eq_none (by omega)] at hb2
      cases hb2
    rcases hr2 with hr2 | rfl
    · have hro2' : r2 ∉ entryC.ro := fun h ↦ hro2.elim (hnot _ h8ro) (hnot _ (hro _ h))
      exact got_apart_entry he (by simp [runtimeSyms]) hro2' (hold _ _ _ hr2 hb2)
    · rw [h9] at hb2
      cases hb2
      rcases hk9 with ⟨-, hown⟩ | ⟨-, h9ro, -⟩
      · exact Apart.symm' (apart_owned_clean hn9 (by decide) hown hgot)
      · exact hro2.elim (hnot _ h8ro) (hnot _ h9ro) |>.elim
  · rw [h9] at hb
    cases hb
    refine ⟨hm9, hnw9, fun r2 b2 n2 hne hb2 hro2 ↦ ?_, fun hnb i hi ↦ ?_, fun hb9 i hi ↦ ?_⟩
    · have hr2 : r2 < 8 ∨ r2 = 8 := by
        by_contra h
        rw [List.getElem?_eq_none (by omega)] at hb2
        cases hb2
      rcases hr2 with hr2 | rfl
      · have he2 := hold _ _ _ hr2 hb2
        rcases hk9 with ⟨-, hown⟩ | ⟨-, h9ro, hrd⟩
        · exact apart_owned_clean hn9 (entry_pos he2) hown (he.regions_clean he2)
        · have hro2' : r2 ∉ entryC.ro := fun h ↦ hro2.elim (hnot _ h9ro) (hnot _ (hro _ h))
          exact rd_apart_entry he hn9 hrd hro2' he2
      · rw [h8] at hb2
        cases hb2
        rcases hk9 with ⟨-, hown⟩ | ⟨-, h9ro, -⟩
        · exact apart_owned_clean hn9 (by decide) hown hgot
        · exact hro2.elim (hnot _ h9ro) (hnot _ h8ro) |>.elim
    · rcases hk9 with ⟨h9b, -⟩ | ⟨-, -, hrd⟩
      · exact absurd h9b hnb
      · have h := hrd i hi
        exact he.notOut_of (he.rd _ h).2.1 (he.rd _ h).1 (he.rdX _ h).1
    · rcases hk9 with ⟨-, hown⟩ | ⟨h9b, -, -⟩
      · exact hown i hi
      · exact absurd hb9 h9b

/-- **A range inside a block of the run**: data memory, not wrapping, each byte outer memory or not
data memory at the entry. -/
theorem RunAt.sub_owned {lines : Nat → BitVec 64 × Nat} {bl : List Region}
    {sp : LeanVM.Protocol.Compile.Sponge} {σc : RtState} {d : MachineData}
    (h : RunAt c lines bl sp σc d) {b0 : BitVec 64} {n0 : Nat} (hb : (b0, n0) ∈ bl) {o n : Nat}
    (hon : o + n ≤ n0) :
    Mapped d.dmem (b0 + BitVec.ofNat 64 o) n ∧ NoWrap (b0 + BitVec.ofNat 64 o) n ∧
      ∀ i < n, Out c (b0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨
        c.m0.dmem.get? (b0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = none := by
  have hnw : b0.toNat + n0 ≤ 2 ^ 64 := h.blockNw hb
  refine ⟨fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · rw [add_add_ofNat]
    exact (h.block_off hb (inRange_of_lt b0 (show o + i < n0 by omega))).2
  · show _ ≤ _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Nat.le_of_lt (by simpa using (b0 + BitVec.ofNat 64 o).isLt)
    · rw [toNat_add_ofNat _ _ (by omega)]
      omega
  · rw [add_add_ofNat]
    rcases (h.blocks _ hb).2 _ (inRange_of_lt b0 (show o + i < n0 by omega)) with h' | h' | h'
    · exact .inl (.inl h')
    · exact .inr (Option.isNone_iff_eq_none.mp h')
    · exact .inl (.inr (.inr (.inr (.inr h'))))

/-- **A range inside a slice of read bytes** at the entry: data memory (kept), not wrapping, read
bytes. -/
theorem slice_rd (he : Entry c) {d : MachineData} (hk : KeptRel (rtRel (RelC c)) c.m0.dmem d.dmem) {ptr : Nat}
    {xs : List LeanVM.Parameters.E}
    (h : ProverAsm.Statement.SliceAt 24 8 (ProverAsm.Statement.F192At c.Rd) c.m0.dmem ptr xs)
    {o n : Nat} (hon : o + n ≤ 24 * xs.length) :
    Mapped d.dmem (BitVec.ofNat 64 ptr + BitVec.ofNat 64 o) n ∧
      NoWrap (BitVec.ofNat 64 ptr + BitVec.ofNat 64 o) n ∧
      ∀ i < n, c.Rd (BitVec.ofNat 64 ptr + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have hnw : ptr + 24 * xs.length ≤ 2 ^ 64 := h.2.2.1
  refine ⟨fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · rw [add_add_ofNat]
    exact hk.getRt (he.rd_not_rel (sliceE_byte h (show o + i < 24 * xs.length by omega)).2)
      (sliceE_byte h (show o + i < 24 * xs.length by omega)).1
  · show _ ≤ _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Nat.le_of_lt (by simpa using (BitVec.ofNat 64 ptr + BitVec.ofNat 64 o).isLt)
    · rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
  · rw [add_add_ofNat]
    exact (sliceE_byte h (show o + i < 24 * xs.length by omega)).2

end

/-! ## The code's arithmetic and tests -/

public section

variable [Kraken.Labels] {env : Env}

theorem lit_eval (n : Nat) : (Sym.lit n).eval env = BitVec.ofNat 64 n := rfl

theorem add_eval {x : Sym} {a : Nat} (n : Nat) (hx : x.eval env = BitVec.ofNat 64 a) :
    (Sym.bin .add .W64 x (.lit n)).eval env = BitVec.ofNat 64 (a + n) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx]
  rw [BitVec.ofNat_add]

/-- `x >> 6`, the code's count of slots of `64` weights. -/
theorem shr6_eval {x : Sym} {a : Nat} (hx : x.eval env = BitVec.ofNat 64 a) (ha : a < 2 ^ 64) :
    (Sym.bin .shr .W64 x (.lit 6)).eval env = BitVec.ofNat 64 (a / 64) := by
  have h6 : shiftCount .W64 (BitVec.ofNat 64 6) = 6 := by decide
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx, h6]
  apply BitVec.eq_of_toNat_eq
  show ((BitVec.ofNat 64 a) >>> 6).toNat = a / 64 % 2 ^ 64
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega)]

/-- The code's `x = y`. -/
theorem eq_cond {x y : Sym} {a b : Nat} (hx : x.eval env = BitVec.ofNat 64 a)
    (hy : y.eval env = BitVec.ofNat 64 b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (SBool.cmp .eq .W64 x y).eval env = decide (a = b) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, hx, hy]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · rintro rfl
    rfl

/-- The code's `x < y`, unsigned. -/
theorem ult_cond {x y : Sym} {a b : Nat} (hx : x.eval env = BitVec.ofNat 64 a)
    (hy : y.eval env = BitVec.ofNat 64 b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (SBool.cmp .ult .W64 x y).eval env = decide (a < b) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, hx, hy, BitVec.ult, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

omit [Kraken.Labels] in
theorem ofNat_lane_eq_zero (u : UInt64) : BitVec.ofNat 64 u.toNat = 0 ↔ u = 0 := by
  constructor
  · intro h
    apply UInt64.toNat_inj.mp
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show u.toNat < 2 ^ 64 from u.toBitVec.isLt)] at this
    simpa using this
  · rintro rfl
    rfl

end

/-! ## The weights in memory -/

public section

variable [Kraken.Labels] {c : Call} {g : Nat → BitVec 64} {d : MachineData} {ex : List Region}

/-- The words of an `E` at `a`. -/
def LimbsAt (dm : DataMem) (a : BitVec 64) (x : LeanVM.Parameters.E) : Prop :=
  wordOf dm a 8 = x.c0.lane.toNat ∧ wordOf dm (a + BitVec.ofNat 64 8) 8 = x.c1.lane.toNat ∧
    wordOf dm (a + BitVec.ofNat 64 16) 8 = x.c2.lane.toNat

omit [Kraken.Labels] in
theorem limbsAt_of_f192At {R : BitVec 64 → Prop} {dm : DataMem} {a : BitVec 64}
    {x : LeanVM.Parameters.E} (h : ProverAsm.Statement.F192At R dm a x) : LimbsAt dm a x :=
  ⟨(wordAt_of_natAt h.1).2, (wordAt_of_natAt h.2.1).2, (wordAt_of_natAt h.2.2).2⟩

/-- **Table `k`'s weights at the cut's memory**: weight `i` at `24 i` from the table's buffer. -/
theorem ScanK.limbs (he : Entry c) (h : ScanK c ex g d) {k : Nat} (hk : k < 2) {i : Nat}
    (hi : i < (wM c k).size) :
    LimbsAt d.dmem (wBuf g k + BitVec.ofNat 64 (24 * i)) ((wM c k).getD i 0) := by
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · have hi0 : i < (cwM c).size := hi
    have hi' : i < (cwM c).toList.length := by simpa using hi0
    have := h.cw.2.2.2 i hi'
    rw [BitVec.ofNat_add, toNat_ofNat_eq, Array.getElem_toList] at this
    show LimbsAt _ _ ((cwM c).getD i 0)
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi0]
    exact limbsAt_of_f192At this
  · have hi0 : i < c.output.blockWeights.size := hi
    have hi' : i < c.output.blockWeights.toList.length := by simpa using hi0
    have := h.bw.2.2.2 i hi'
    rw [BitVec.ofNat_add, toNat_ofNat_eq, Array.getElem_toList] at this
    obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := h.run
    have hF := f192At_agree (d' := d.dmem) this fun j hj ↦ by
      obtain ⟨hs, hR⟩ := f192At_byte this hj
      exact hr.rd_get he hR hs
    show LimbsAt _ _ (c.output.blockWeights.getD i 0)
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi0]
    exact limbsAt_of_f192At hF

/-- **The inner loops' test** of a weight's limbs (`(c1 | c0) | c2 = 0`, two weights a step: `o`
the one in the pair) at offset `48 t` into the slot `s`, region `9`. -/
theorem w_cond {env : Env} {k s t o b0 b1 b2 : Nat} {x : LeanVM.Parameters.E}
    (hmem : env.mem0 = d.dmem) (h9 : env.base 9 = wBuf g k + BitVec.ofNat 64 (1536 * s))
    (h66 : env.vars 66 = BitVec.ofNat 64 (48 * t)) (ht : t < 32)
    (hl : LimbsAt d.dmem (wBuf g k + BitVec.ofNat 64 (24 * (64 * s + 2 * t + o))) x)
    (hb1 : b1 = 24 * o) (hb0 : b0 = 24 * o + 8) (hb2 : b2 = 24 * o + 16) :
    (SBool.cmp .eq .W64 (.bin .or .W64 (.bin .or .W64 (.loadx 9 b0 (.var 66) 8)
      (.loadx 9 b1 (.var 66) 8)) (.loadx 9 b2 (.var 66) 8)) (.lit 0)).eval env =
      decide (x = 0) := by
  have h66' : (env.vars 66).toNat = 48 * t := by
    rw [h66, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hld : ∀ b j, b = 24 * o + j →
      (Sym.loadx 9 b (.var 66) 8).eval env =
        BitVec.ofNat 64 (wordOf d.dmem (wBuf g k + BitVec.ofNat 64 (24 * (64 * s + 2 * t + o)) +
          BitVec.ofNat 64 j) 8) := fun b j hb ↦ by
    show env.load 9 (b + ((Sym.var 66).eval env).toNat) 8 = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hmem, h9]
    show BitVec.ofNat 64 (wordOf d.dmem (wBuf g k + BitVec.ofNat 64 (1536 * s) +
      BitVec.ofNat 64 (b + (env.vars 66).toNat)) 8) = _
    rw [h66', add_add_ofNat, add_add_ofNat,
      show 1536 * s + (b + 48 * t) = 24 * (64 * s + 2 * t + o) + j by subst hb; ring]
  have e0 := hld b0 8 hb0
  have e1 := hld b1 0 (by omega)
  have e2 := hld b2 16 hb2
  rw [show (BitVec.ofNat 64 0 : BitVec 64) = 0 from rfl, add_zero] at e1
  rw [hl.1] at e1
  rw [hl.2.1] at e0
  rw [hl.2.2] at e2
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64] at e0 e1 e2 ⊢
  rw [e0, e1, e2]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, show (BitVec.ofNat 64 0 : BitVec 64) = 0 from rfl,
    ProverAsm.Model.KeccakGkr.or3_eq_zero_iff, ofNat_lane_eq_zero, ofNat_lane_eq_zero, ofNat_lane_eq_zero,
    ProverAsm.Model.KeccakGkr.e_eq_zero_iff]
  tauto

end

/-! ## The predicates across the function's writes and other ghosts -/

public section

variable [Kraken.Labels] {c : Call} {g g' : Nat → BitVec 64} {d d' : MachineData} {k : Nat}

omit [Kraken.Labels] in
/-- The tables before `k ≤ 1` are among `preBl g k`. -/
theorem prior_mem (hk : k ≤ 1) {j : Nat} (hj : j < k) : ∀ b ∈ tblBl g j, b ∈ preBl g k := by
  obtain rfl : k = 1 := by omega
  obtain rfl : j = 0 := by omega
  intro b hb
  simpa [preBl] using hb

/-- The table ghosts: the slots' `Vec`s and counts. -/
abbrev TblG (g' g : Nat → BitVec 64) : Prop := ∀ i ∈ [67, 70, 103, 104, 105, 106], g' i = g i

omit [Kraken.Labels] in
theorem preBl_congr (e : TblG g' g) (k : Nat) : preBl g' k = preBl g k := by
  simp only [preBl, tblBl_congr e]

omit [Kraken.Labels] in
theorem wBuf_congr (e : ∀ i < 64, g' i = g i) (k : Nat) : wBuf g' k = wBuf g k := by
  simp only [wBuf, e 61 (by decide), e 54 (by decide)]

omit [Kraken.Labels] in
theorem slotsBuf_congr' (e : TblG g' g) (k : Nat) : slotsBuf g' k = slotsBuf g k := by
  simp only [slotsBuf, e 103 (by simp), e 105 (by simp)]

omit [Kraken.Labels] in
theorem slotsCap_congr (e : TblG g' g) (k : Nat) : slotsCap g' k = slotsCap g k := by
  simp only [slotsCap, e 104 (by simp), e 106 (by simp)]

omit [Kraken.Labels] in
theorem slotsCnt_congr (e : TblG g' g) (k : Nat) : slotsCnt g' k = slotsCnt g k := by
  simp only [slotsCnt, e 67 (by simp), e 70 (by simp)]

/-- `ScanK` over the tables before `k`, other ghosts. -/
theorem ScanK.congrPre {ex : List Region} (h : ScanK c (preBl g k ++ ex) g d)
    (e64 : ∀ i < 64, g' i = g i) (e : TblG g' g) : ScanK c (preBl g' k ++ ex) g' d := by
  rw [preBl_congr e]
  exact h.congr e64

theorem PA.keep (hk : k ≤ 1) (h : PA c k g d)
    (hag : AgreeBl (scanBl c g (preBl g k)) d.dmem d'.dmem)
    (hmu : AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) (24 * (firstM c).mu.length))
    (hdf : d'.df = false) (hrun : MidRun c (scanBl c g (preBl g k)) d') : PA c k g d' :=
  { h with
    sk := h.sk.keep hag hmu hdf hrun
    prior := h.prior.keep fun _ hj ↦ hag.of_sub fun b hb ↦ ex_scanBl b (prior_mem hk hj b hb) }

/-- **`PA` across a walk's writes below the first claim's `mu`.** -/
theorem PA.walk (he : Entry c) (hk : k ≤ 1) (h : PA c k g d) {env : Env}
    (h0 : env.regions[0]? = some (c.base, 2016)) (hkept : Kept d.dmem d'.dmem)
    (hs : SameOutside d.dmem d'.dmem (InLim env limMu)) (hdf : d'.df = d.df) : PA c k g d' :=
  h.keep hk (h.sk.run.agree_stack he hs fun _ ↦ limMu_stack he h0) (agree_muWalk he h0 hs)
    (hdf.trans h.sk.k.df) (h.sk.run.write he hkept hs fun _ ↦ limMu_stack he h0)

theorem PA.congr (h : PA c k g d) (e64 : ∀ i < 64, g' i = g i) (e : TblG g' g)
    (e64' : g' 64 = g 64) (e65 : g' 65 = g 65) : PA c k g' d :=
  ⟨by have := h.sk; rw [← List.append_nil (preBl g k)] at this
      simpa using this.congrPre (ex := []) e64 e,
    h.prior.congr e, by simp only [sOf, e64']; exact h.lt,
    by rw [e65, wBuf_congr e64, sOf, e64']; exact h.base, by simp only [sOf, e64']; exact h.none⟩

theorem PB.keep (hk : k ≤ 1) (h : PB c k g d)
    (hag : AgreeBl (scanBl c g (preBl g k ++ tblBl g k)) d.dmem d'.dmem)
    (hmu : AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) (24 * (firstM c).mu.length))
    (hdf : d'.df = false) (hrun : MidRun c (scanBl c g (preBl g k ++ tblBl g k)) d') :
    PB c k g d' :=
  { h with
    sk := h.sk.keep hag hmu hdf hrun
    prior := h.prior.keep fun _ hj ↦ hag.of_sub fun b hb ↦
      ex_scanBl b (List.mem_append_left _ (prior_mem hk hj b hb))
    vb := { h.vb with
      slots := usizesAt_keepCap h.vb.slots h.vb.le
        (hag.of_sub fun b hb ↦ ex_scanBl b (List.mem_append_right _ hb)) } }

/-- **`PB` across a walk's writes below the first claim's `mu`.** -/
theorem PB.walk (he : Entry c) (hk : k ≤ 1) (h : PB c k g d) {env : Env}
    (h0 : env.regions[0]? = some (c.base, 2016)) (hkept : Kept d.dmem d'.dmem)
    (hs : SameOutside d.dmem d'.dmem (InLim env limMu)) (hdf : d'.df = d.df) : PB c k g d' :=
  h.keep hk (h.sk.run.agree_stack he hs fun _ ↦ limMu_stack he h0) (agree_muWalk he h0 hs)
    (hdf.trans h.sk.k.df) (h.sk.run.write he hkept hs fun _ ↦ limMu_stack he h0)

theorem VecB.congr (h : VecB c k g d) (e : TblG g' g) (e64' : g' 64 = g 64) : VecB c k g' d := by
  have hs : sOf g' = sOf g := by simp only [sOf, e64']
  exact ⟨by rw [hs, slotsBuf_congr' e]; exact h.slots, by rw [hs, slotsCnt_congr e]; exact h.cnt,
    by rw [hs]; exact h.pos, by rw [hs, slotsCap_congr e]; exact h.le,
    by rw [slotsCap_congr e]; exact h.cap4, by rw [slotsCap_congr e]; exact h.capLt⟩

theorem PB.congr (h : PB c k g d) (e64 : ∀ i < 64, g' i = g i) (e : TblG g' g)
    (e64' : g' 64 = g 64) (e65 : g' 65 = g 65) : PB c k g' d :=
  ⟨by rw [tblBl_congr e]; exact h.sk.congrPre e64 e, h.prior.congr e,
    by simp only [sOf, e64']; exact h.lt,
    by rw [e65, wBuf_congr e64, sOf, e64']; exact h.base, h.vb.congr e e64'⟩

end

/-! ## Edges between the scans' cuts -/

public section

variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem writesWithin_of_edgeOkF {k0 : Nat} {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat}
    {S : SState} {lim : List (Nat × Nat × Nat)} (h : edgeOkF k0 σ A B p S lim = true) :
    writesWithin S lim = true := by
  simp only [edgeOkF, Bool.and_eq_true] at h
  exact h.1.1.2

/-- A ghost an edge to a scan's cut keeps: the edges' ghosts are from `64` on. -/
theorem gOf_lt64 {σ : List (Nat × Sym)} {env : Env} (hσ : ∀ q ∈ σ, 64 ≤ q.1) {j : Nat}
    (hj : j < 64) : gOf σ env j = env.vars j :=
  gOf_keep fun q hq h ↦ by have := hσ q hq; omega

omit [Kraken.Labels] in
theorem rs0_lt64 : ∀ p ∈ rs0, p.1 < 64 := by
  intro p hp
  rw [rs0_eq] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

omit [Kraken.Labels] in
/-- Two cuts over the entry's regions first: their first eight regions are the same for ghosts that
agree below `64`. -/
theorem regions_pre_eq {A B : Cut2} {ex ex' : List (Nat × Nat)} (hA : A.rs = rs0 ++ ex)
    (hB : B.rs = rs0 ++ ex') {g g' : Nat → BitVec 64} (e : ∀ i < 64, g' i = g i) {r : Nat}
    (hr : r < 8) : (B.regions g')[r]? = (A.regions g)[r]? := by
  have hr' : r < rs0.length := by rw [rs0_eq]; simpa using hr
  rw [Cut.regions_get, Cut.regions_get, hA, hB, List.getElem?_append_left hr',
    List.getElem?_append_left hr']
  cases hq : rs0[r]? with
  | none => rfl
  | some p =>
    simp only [Option.map_some]
    rw [e _ (rs0_lt64 p (List.mem_of_getElem? hq))]

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **`realloc`'s GOT slot** at a scan's cut: ghost `76`. -/
theorem g76_eq {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz Out H A P g st rel) {ex : List (Nat × Nat)} (hrs : A.rs = rs0 ++ (76, 8) :: ex)
    {als : List (Sym × Nat × Int)} (hal : A.aliases = reAlias :: als) :
    g 76 = gotAddr "realloc" := by
  have h := hA.m.aliases gotRe 8 0 (by
    show A.aliases.lookup gotRe = _
    rw [hal]
    exact List.lookup_cons_self)
  have hb : (A.envAt k g st.data).base 8 = g 76 := by
    refine Env.base_eq (n := 8) ?_
    show (A.regions g)[8]? = _
    rw [Cut.regions_get, hrs, List.getElem?_append_right (by rw [rs0_eq]; rfl)]
    rfl
  rw [hb] at h
  simpa [gotRe, gotAddr, Sym.eval] using h.symm

/-- `reAlias` at a cut whose region `8` is `realloc`'s GOT slot. -/
theorem reAlias_ok {env : Env} (h8 : env.base 8 = gotAddr "realloc") :
    reAlias.1.eval env = env.base reAlias.2.1 + BitVec.ofInt 64 reAlias.2.2 := by
  show (Sym.label (gotLabel "realloc")).eval env = env.base 8 + BitVec.ofInt 64 0
  rw [h8]
  simp [Sym.eval, gotAddr]

end

/-! ## Table `0`'s phase `a` -/

public section

variable [Host] {k : Nat} {c : Call}

/-- A ghost an edge does not set. -/
theorem gOf_off {σ : List (Nat × Sym)} {env : Env} {j : Nat}
    (h : (σ.map Prod.fst).contains j = false) : gOf σ env j = env.vars j :=
  gOf_keep fun q hq he ↦ by
    have hm : q.1 ∈ σ.map Prod.fst := List.mem_map_of_mem hq
    rw [he] at hm
    simp [hm] at h

theorem tblG_of {σ : List (Nat × Sym)} {env : Env}
    (h : ∀ i ∈ [67, 70, 103, 104, 105, 106], (σ.map Prod.fst).contains i = false) :
    TblG (gOf σ env) env.vars := fun i hi ↦ gOf_off (h i hi)

end

/-! ## The slot scans' steps in the model -/

public section

variable [Kraken.Labels] {c : Call} {g g' : Nat → BitVec 64} {d : MachineData} {k : Nat}

/-- A slot of table `k`'s weights (`s < nSlots`) lies in them. -/
theorem slot_lt {s z : Nat} (hs : s < nSlots c k) (hz : z < 64) : 64 * s + z < (wM c k).size := by
  unfold nSlots at hs
  omega

theorem ScanK.congrPre0 (h : ScanK c (preBl g k) g d) (e64 : ∀ i < 64, g' i = g i)
    (e : TblG g' g) : ScanK c (preBl g' k) g' d := by
  rw [preBl_congr e]
  exact h.congr e64

/-- **The next slot in phase `a`**: slot `s` not weighted, `s + 1` below the slots. -/
theorem PA.next (h : PA c k g d) (e64 : ∀ i < 64, g' i = g i) (e : TblG g' g)
    (hs : sOf g' = sOf g + 1) (hb : g' 65 = wBuf g k + BitVec.ofNat 64 (1536 * (sOf g + 1)))
    (hw : ProverAsm.Model.KeccakGkr.slotW (wM c k) (sOf g) = false)
    (hlt : sOf g + 1 < nSlots c k) : PA c k g' d :=
  ⟨h.sk.congrPre0 e64 e, h.prior.congr e, by rw [hs]; exact hlt,
    by rw [hb, wBuf_congr e64, hs],
    by rw [hs, ProverAsm.Model.KeccakGkr.slotsUpto_succ, h.none, hw]; rfl⟩

/-- **The inner loop's next step**: the slot's weights `2 t` and `2 t + 1` zero. -/
theorem InnerAt.next {t : Nat} (hz : ∀ z < 2 * t, (wM c k).getD (64 * sOf g + z) 0 = 0)
    (h0 : (wM c k).getD (64 * sOf g + 2 * t) 0 = 0)
    (h1 : (wM c k).getD (64 * sOf g + 2 * t + 1) 0 = 0) (ht : t + 1 < 32)
    (e64 : g' 64 = g 64) (h66 : g' 66 = BitVec.ofNat 64 (48 * (t + 1))) : InnerAt c k g' :=
  ⟨t + 1, ht, h66, fun z hz' ↦ by
    rw [show sOf g' = sOf g by simp only [sOf, e64]]
    rcases (show z < 2 * t ∨ z = 2 * t ∨ z = 2 * t + 1 by omega) with h | rfl | rfl
    · exact hz z h
    · exact h0
    · rw [← Nat.add_assoc]; exact h1⟩

/-- **The inner loop's end**: its last step's two weights zero, the slot not weighted. -/
theorem slotW_of_inner (hz : ∀ z < 2 * 31, (wM c k).getD (64 * sOf g + z) 0 = 0)
    (h0 : (wM c k).getD (64 * sOf g + 2 * 31) 0 = 0)
    (h1 : (wM c k).getD (64 * sOf g + 2 * 31 + 1) 0 = 0) :
    ProverAsm.Model.KeccakGkr.slotW (wM c k) (sOf g) = false := by
  rw [ProverAsm.Model.KeccakGkr.slotW_false_iff]
  intro z hz'
  rcases (show z < 62 ∨ z = 62 ∨ z = 63 by omega) with h | rfl | rfl
  · exact hz z h
  · exact h0
  · exact h1

/-- **A weight of the slot nonzero**: the slot weighted. -/
theorem slotW_of_ne {s z : Nat} (hz : z < 64) (h : (wM c k).getD (64 * s + z) 0 ≠ 0) :
    ProverAsm.Model.KeccakGkr.slotW (wM c k) s = true :=
  (ProverAsm.Model.KeccakGkr.slotW_true_iff _ _).mpr ⟨z, hz, h⟩

/-- **The inner loop's tests** at a cut with table `k`'s slot `s` in region `9` and the offset
`66 = 48 t`: the two weights' and the loop's end. -/
theorem inner_conds (he : Entry c) {ex : List Region} (hsk : ScanK c ex g d) (hk : k < 2)
    (hs : sOf g < nSlots c k) {env : Env} (hmem : env.mem0 = d.dmem) (hv : env.vars = g)
    (h9 : env.base 9 = wBuf g k + BitVec.ofNat 64 (1536 * sOf g)) (hin : InnerAt c k g) :
    ∃ t < 32, g 66 = BitVec.ofNat 64 (48 * t) ∧
      (∀ z < 2 * t, (wM c k).getD (64 * sOf g + z) 0 = 0) ∧
      (SBool.cmp .eq .W64 (.bin .or .W64 (.bin .or .W64 (.loadx 9 8 (.var 66) 8)
        (.loadx 9 0 (.var 66) 8)) (.loadx 9 16 (.var 66) 8)) (.lit 0)).eval env =
        decide ((wM c k).getD (64 * sOf g + 2 * t) 0 = 0) ∧
      (SBool.cmp .eq .W64 (.bin .or .W64 (.bin .or .W64 (.loadx 9 32 (.var 66) 8)
        (.loadx 9 24 (.var 66) 8)) (.loadx 9 40 (.var 66) 8)) (.lit 0)).eval env =
        decide ((wM c k).getD (64 * sOf g + 2 * t + 1) 0 = 0) ∧
      (SBool.cmp .eq .W64 (.bin .add .W64 (.var 66) (.lit 48)) (.lit 1536)).eval env =
        decide (t = 31) := by
  obtain ⟨t, ht, h66, hz⟩ := hin
  have h66' : env.vars 66 = BitVec.ofNat 64 (48 * t) := by rw [hv]; exact h66
  refine ⟨t, ht, h66, hz, ?_, ?_, ?_⟩
  · exact w_cond (o := 0) hmem h9 h66' ht
      (hsk.limbs he hk (i := 64 * sOf g + 2 * t + 0) (by have := slot_lt (z := 2 * t) hs (by omega); omega)) rfl rfl rfl
  · exact w_cond (o := 1) hmem h9 h66' ht
      (hsk.limbs he hk (i := 64 * sOf g + 2 * t + 1) (by have := slot_lt (z := 2 * t + 1) hs (by omega); omega)) rfl rfl rfl
  · rw [eq_cond (add_eval 48 (show (Sym.var 66).eval env = _ from h66')) (lit_eval 1536)
      (by omega) (by norm_num)]
    exact decide_eq_decide.mpr (by omega)

end

/-! ## The slot's bytes -/

public section

variable [Kraken.Labels] {c : Call} {g : Nat → BitVec 64} {d : MachineData} {ex : List Region}

theorem toList_len_cw : (cwM c).toList.length = (wM c 0).size := by rw [wM_zero]; simp

theorem toList_len_bw : c.output.blockWeights.toList.length = (wM c 1).size := by rw [wM_one]; simp

/-- **A byte of slot `s` of table `k`** (`j < 1536` into it): byte `1536 s + j` of the table. -/
theorem slot_byte {k s j : Nat} (hs : s < nSlots c k) (hj : j < 1536) :
    1536 * s + j < 24 * (wM c k).size := by
  unfold nSlots at hs
  omega

/-- **A byte of table `0`'s slot** lies in `committed_weights`' block. -/
theorem slot0_inBlock (hsk : ScanK c ex g d) {s j : Nat} (hs : s < nSlots c 0) (hj : j < 1536) :
    InRange (g 61) (24 * (g 60).toNat) (wBuf g 0 + BitVec.ofNat 64 (1536 * s) + BitVec.ofNat 64 j) := by
  rw [add_add_ofNat]
  refine inRange_of_lt _ ?_
  have := slot_byte hs hj
  have h1 := hsk.cwLen.2.1
  rw [wM_zero] at this
  omega

/-- **A byte of table `1`'s slot**: a read byte, data memory at the entry. -/
theorem slot1_rd (hsk : ScanK c ex g d) {s j : Nat} (hs : s < nSlots c 1) (hj : j < 1536) :
    c.Rd (wBuf g 1 + BitVec.ofNat 64 (1536 * s) + BitVec.ofNat 64 j) ∧
      (c.m0.dmem.get? (wBuf g 1 + BitVec.ofNat 64 (1536 * s) + BitVec.ofNat 64 j)).isSome := by
  have h := sliceE_byte hsk.bw (i := 1536 * s + j) (by rw [toList_len_bw]; exact slot_byte hs hj)
  rw [toNat_ofNat_eq, ← add_add_ofNat] at h
  exact ⟨h.2, h.1⟩

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **The bytes of a scan's cut's regions** (`rs0`, `realloc`'s GOT slot, table `t`'s slot `s`): the
entry's or the GOT's (no outer memory, data memory at the entry), or in `committed_weights`' block
of the run. -/
theorem scan_regByte (he : Entry c) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c))) (hrs : A.rs = rs0 ++ [(76, 8), (65, 1536)])
    (hlab : A.labels = entryC.labels) (h76 : g 76 = gotAddr "realloc") {t s : Nat} (ht : t < 2)
    (hbase : g 65 = wBuf g t + BitVec.ofNat 64 (1536 * s)) (hs : s < nSlots c t)
    {ex : List Region} {d : MachineData} (hsk : ScanK c ex g d) {p : BitVec 64}
    (hp : InRegs (A.envAt k g st.data) p) :
    (¬Out c p ∧ (c.m0.dmem.get? p).isSome) ∨ InRange (g 61) (24 * (g 60).toNat) p := by
  rcases regByte_split he hA hrs hlab hp with h | ⟨r, b, n, hr8, hb, hin⟩
  · exact .inl h
  have hb' : (A.regions g)[r]? = some (b, n) := hb
  rw [Cut.regions_get, hrs] at hb'
  rcases (show r = 8 ∨ r = 9 ∨ 10 ≤ r by omega) with rfl | rfl | hr
  · simp only [show (rs0 ++ [(76, 8), (65, 1536)])[8]? = some (76, 8) from rfl, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [h76] at hin
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hin
    have hc := he.got_clean (l := "realloc") (by simp [runtimeSyms])
    exact .inl ⟨hc.2.2 i hi, hc.2.1 i hi⟩
  · simp only [show (rs0 ++ [(76, 8), (65, 1536)])[9]? = some (65, 1536) from rfl, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [hbase] at hin
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · exact .inr (slot0_inBlock hsk hs hj)
    · obtain ⟨hrd, hm⟩ := slot1_rd hsk hs hj
      exact .inl ⟨he.notOut_of (he.rd _ hrd).2.1 (he.rd _ hrd).1 (he.rdX _ hrd).1, hm⟩
  · rw [List.getElem?_eq_none (by simp [rs0_eq]; omega)] at hb'
    cases hb'

omit [Host] in
/-- Region `8` of a cut whose regions after the entry's start with `realloc`'s GOT slot. -/
theorem regions8 {B : Cut2} {g' : Nat → BitVec 64} {ex : List (Nat × Nat)}
    (hrs : B.rs = rs0 ++ (76, 8) :: ex) : (B.regions g')[8]? = some (g' 76, 8) := by
  rw [Cut.regions_get, hrs, List.getElem?_append_right (by simp [rs0_eq])]
  simp [rs0_eq]

omit [Host] in
/-- Region `9` of a scan's cut. -/
theorem regions9 {B : Cut2} {g' : Nat → BitVec 64} {x n : Nat}
    (hrs : B.rs = rs0 ++ [(76, 8), (x, n)]) : (B.regions g')[9]? = some (g' x, n) := by
  rw [Cut.regions_get, hrs, List.getElem?_append_right (by simp [rs0_eq])]
  simp [rs0_eq]

/-- `reAlias` at a target cut, `realloc`'s GOT slot its region `8`. -/
theorem reAlias_at {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData}
    {ex : List (Nat × Nat)} (hrs : B.rs = rs0 ++ (76, 8) :: ex) (h76 : g' 76 = gotAddr "realloc")
    {als : List (Sym × Nat × Int)} (hal : B.aliases = reAlias :: als)
    (hals : ∀ q ∈ als, q.1.eval (B.envAt k g' d) = (B.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g' d) = (B.envAt k g' d).base q.2.1 +
      BitVec.ofInt 64 q.2.2 := by
  rw [hal]
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · refine reAlias_ok (Env.base_eq (n := 8) ?_)
    show (B.regions g')[8]? = _
    rw [regions8 hrs, h76]
  · exact hals q hq

/-- **The entry's regions of a target cut**, from the source's, the ghosts below `64` kept. -/
theorem regions_pre_of {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c))) {ex ex' : List (Nat × Nat)} (hrs : A.rs = rs0 ++ ex)
    (hlab : A.labels = entryC.labels) (hB : B.rs = rs0 ++ ex') (e : ∀ i < 64, g' i = g i) :
    ∀ r < 8, (B.regions g')[r]? = (entryC.regions (gE c))[r]? := fun r hr ↦ by
  rw [regions_pre_eq hrs hB e hr]
  exact regions_pre hA hrs hlab hr

/-- **Table `t`'s slot `s`, a new region `9`** of a scan's cut `B` (born for table `0`, read only
for table `1`). -/
theorem fresh_slot (he : Entry c) {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData}
    (hk : KeptRel (rtRel (RelC c)) c.m0.dmem d.dmem) (hE : ∀ r < 8, (B.regions g')[r]? = (entryC.regions (gE c))[r]?)
    (hrs : B.rs = rs0 ++ [(76, 8), (65, 1536)]) (hro : ∀ r ∈ entryC.ro, r ∈ B.ro) (h8ro : 8 ∈ B.ro)
    (h8b : 8 ∉ B.born) (h76 : g' 76 = gotAddr "realloc") {t s : Nat} (ht : t < 2)
    (hb : (t = 0 ∧ 9 ∈ B.born) ∨ (t = 1 ∧ 9 ∉ B.born ∧ 9 ∈ B.ro))
    (hbase : g' 65 = wBuf g' t + BitVec.ofNat 64 (1536 * s)) (hs : s < nSlots c t)
    {ex : List Region} (hsk : ScanK c ex g' d) : Fresh2 c.m0 d (Out c) B g' 8 := by
  obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := hsk.run
  refine fresh_scan he le_rfl hk hE hro (by simp [Cut.regions, hrs, rs0_eq])
    (by rw [regions8 hrs, h76]) h8ro h8b (b9 := g' 65) (n9 := 1536) (regions9 hrs) (by decide) ?_ ?_ ?_
  · intro i hi
    rw [hbase]
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · exact (hr.block_off cw_scanBl (slot0_inBlock hsk hs hi)).2
    · obtain ⟨hrd, hm⟩ := slot1_rd hsk hs hi
      rw [hr.rd_get he hrd hm]
      exact hm
  · show _ ≤ _
    rw [hbase]
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · have h1 := hsk.cw.2.2.1
      have h2 := slot_byte hs (j := 1535) (by decide)
      rw [← toList_len_cw] at h2
      show (g' 61 + BitVec.ofNat 64 (1536 * s)).toNat + 1536 ≤ 2 ^ 64
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    · have h1 := hsk.bw.2.2.1
      have h2 := slot_byte hs (j := 1535) (by decide)
      rw [← toList_len_bw] at h2
      show (g' 54 + BitVec.ofNat 64 (1536 * s)).toNat + 1536 ≤ 2 ^ 64
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
  · rcases hb with ⟨rfl, hb9⟩ | ⟨rfl, hb9, hro9⟩
    · refine .inl ⟨hb9, fun i hi ↦ ?_⟩
      rw [hbase]
      rcases (hr.blocks _ cw_scanBl).2 _ (slot0_inBlock hsk hs hi) with h' | h' | h'
      · exact .inl (.inl h')
      · exact .inr (Option.isNone_iff_eq_none.mp h')
      · exact .inl (.inr (.inr (.inr (.inr h'))))
    · exact .inr ⟨hb9, hro9, fun i hi ↦ by rw [hbase]; exact (slot1_rd hsk hs hi).1⟩

end

/-! ## Calls from a scan's cut -/

public section

variable [Host] {k : Nat} {c : Call}

/-- RSP `8` into the frame at a call's leaf: `2000` below the entry's. -/
theorem rsp_call {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH A P g st (rtRel (RelC c)))
    (hA0 : A.rs[0]? = some (17, 2016)) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
  rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
  rw [Env.base_eq (region0 hA hA0)]
  exact sub_add_8 _

/-- A result ghost `j ≥ 64` of a call: the others kept. -/
theorem gC_res {env : Env} {d : MachineData} {j i : Nat} (hi : i ≠ j) :
    gC [] [(.rax, j)] [] env d i = env.vars i :=
  gC_keep (fun _ h ↦ by cases h) (fun q hq ↦ by
    simp only [List.mem_singleton] at hq; subst hq; exact Ne.symm hi) fun _ h ↦ by cases h

theorem perm_snoc_scanBl {x : Region} {g : Nat → BitVec 64} {ex : List Region} :
    (x :: scanBl c g ex).Perm (scanBl c g (ex ++ [x])) := by
  have : scanBl c g (ex ++ [x]) = scanBl c g ex ++ [x] := by simp [scanBl]
  rw [this]
  exact (List.perm_append_singleton _ _).symm

/-- **The first weighted slot's `malloc(32)`** (`c298` to `c317`, `c466` to `c489`): from the
inner loop of phase `a` with slot `s` weighted, the result (ghost `69`) null or a new block. -/
theorem first_malloc (he : Entry c) (hmal : MallocSpec c.rt c.S) {A B : Cut2} {t : Nat}
    (ht : t ≤ 1) {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A (PAi c t) g st (rtRel (RelC c)))
    (hArs : A.rs = rs0 ++ [(76, 8), (65, 1536)]) (hAlab : A.labels = entryC.labels)
    (hAal : A.aliases = [reAlias]) (hBrs : B.rs = rs0 ++ [(76, 8)]) (hBal : B.aliases = [reAlias])
    (hBbd : B.bounds = [alignFact 0 16])
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" B.i))
    (hW : writesWithin S lim0 = true) (hWm : writesWithin S limMu = true)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) (hrdi : S.reg .rdi = some (.lit 32))
    (hok : callOk2 [] [(.rax, 69)] [] A B 9 S lim0 [cstk] [] = true)
    (hcv : (A.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [(.rax, 69)] []) A B) = true)
    (hw : ProverAsm.Model.KeccakGkr.slotW (wM c t) (sOf g) = true) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', At2 k c.m0 2008 (Out c) NoH B (PAm c t) g' st2 (rtRel (RelC c)))
      st1 := by
  have hP := hA.p
  have hA0 : A.rs[0]? = some (17, 2016) := by rw [hArs]; rfl
  have h76 : g 76 = gotAddr "realloc" := g76_eq hA hArs hAal
  let env := A.envAt k g st.data
  have hb0 := region0 hA hA0
  have hs1 := hm.sameOutside_within hA.wf hWm
  have hr1 := rsp_call hA hA0 hm hrsp
  have hrd : (reg st1.data .rdi).toNat = 32 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    rfl
  refine (malloc_stepX (B := B) he hmal hA hA0 hP.sk.pv segBl_scanBl
    (fun p hp ↦ (scan_regByte he hA hArs hAlab h76 (by omega) hP.base hP.lt hP.sk hp).imp_right
      fun h ↦ ⟨_, cw_scanBl, h⟩) hm hpc hW
    hrsp hok hcv (by rw [hBrs]; rfl) (by rw [hBrs, rs0_eq]; decide)
    (fun st2 ↦ reAlias_at (g' := gC [] [(.rax, 69)] [] env st2.data) hBrs
      (by rw [gC_res (by decide)]; exact h76) hBal fun _ h ↦ by cases h) hBbd (by decide)
    (by rw [hrd]; decide)
    fun d hdf hagB hagS hres ↦ ?_).mono fun _ h ↦ ⟨_, h⟩
  set g' := gC [] [(.rax, 69)] [] env d
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gC_res (by omega)
  have eT : TblG g' g := fun i hi ↦ gC_res (by simp at hi; omega)
  have e64' : g' 64 = g 64 := gC_res (by decide)
  have hsO : sOf g' = sOf g := by simp only [sOf, e64']
  have hmu := (agree_muWalk he hb0 hs1).trans (mu_call he hr1 hagS)
  have hrun : MidRun c (scanBl c g (preBl g t)) d := by
    rcases hres with ⟨-, hpv⟩ | ⟨-, -, hpv⟩
    · exact hpv.midRun
    · exact hpv.midRun.sublist (List.sublist_cons_self _ _)
  have hag : AgreeBl (scanBl c g (preBl g t)) st.data.dmem d.dmem := fun b hb i hi ↦ hagB b hb i hi
  have hsk := hP.sk.keep hag hmu hdf hrun
  refine ⟨hsk.congrPre0 e64 eT,
    (hP.prior.keep fun _ hj ↦ hag.of_sub fun b hb ↦ ex_scanBl b (prior_mem ht hj b hb)).congr eT,
    by rw [hsO]; exact hP.lt, by rw [hsO]; exact hP.none, by rw [hsO]; exact hw, ?_⟩
  rw [hrd] at hres
  rcases hres with ⟨h0, -⟩ | ⟨hne, -, hpv⟩
  · exact .inl h0
  · refine .inr ⟨hne, ?_⟩
    rw [scanBl_congr e64, preBl_congr eT]
    exact hpv.midRun.perm1 perm_snoc_scanBl

end

/-! ## The inner loop and the next slot -/

@[expose] public section

/-- The inner loop's test of the pair's weight `o` (`(c1 | c0) | c2 = 0`). -/
def wTest (o : Nat) : SBool :=
  .cmp .eq .W64 (.bin .or .W64 (.bin .or .W64 (.loadx 9 (24 * o + 8) (.var 66) 8)
    (.loadx 9 (24 * o) (.var 66) 8)) (.loadx 9 (24 * o + 16) (.var 66) 8)) (.lit 0)

/-- The inner loop's end: the offset `66 + 48` is `1536`. -/
def endTest : SBool := .cmp .eq .W64 (.bin .add .W64 (.var 66) (.lit 48)) (.lit 1536)

/-- The ghost of table `t`'s weights' length: `62` (`committed_weights`) or `55`. -/
def lenV (t : Nat) : Nat := if t = 0 then 62 else 55

/-- The inner loop's step (ghost `66` over `48`). -/
def tOf (g : Nat → BitVec 64) : Nat := (g 66).toNat / 48

/-- The inner loop's next offset. -/
def σinner : List (Nat × Sym) := [(66, .bin .add .W64 (.var 66) (.lit 48))]

/-- The next slot: `64 + 1`, region `9` `1536` on. -/
def σslot : List (Nat × Sym) :=
  [(64, .bin .add .W64 (.var 64) (.lit 1)), (65, slotSub (.ptr 9 1576))]

end

public section

variable [Kraken.Labels] {c : Call} {g : Nat → BitVec 64} {d : MachineData} {ex : List Region}

/-- Table `t`'s weights' length, ghost `lenV t`. -/
theorem ScanK.len (h : ScanK c ex g d) {t : Nat} (ht : t < 2) :
    g (lenV t) = BitVec.ofNat 64 (wM c t).size ∧ (wM c t).size < 2 ^ 63 := by
  rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
  · exact ⟨h.cwLen.1, by have := h.cwLen.2; show (cwM c).size < _; omega⟩
  · refine ⟨h.bwLen, ?_⟩
    have := h.bw.2.2.1
    show c.output.blockWeights.size < _
    simp only [Array.length_toList] at this
    omega

theorem inner_conds' (he : Entry c) (hsk : ScanK c ex g d) {t : Nat} (ht : t < 2)
    (hs : sOf g < nSlots c t) {env : Env} (hmem : env.mem0 = d.dmem) (hv : env.vars = g)
    (h9 : env.base 9 = wBuf g t + BitVec.ofNat 64 (1536 * sOf g)) (hin : InnerAt c t g) :
    ∃ t' < 32, g 66 = BitVec.ofNat 64 (48 * t') ∧
      (∀ z < 2 * t', (wM c t).getD (64 * sOf g + z) 0 = 0) ∧
      (wTest 0).eval env = decide ((wM c t).getD (64 * sOf g + 2 * t') 0 = 0) ∧
      (wTest 1).eval env = decide ((wM c t).getD (64 * sOf g + 2 * t' + 1) 0 = 0) ∧
      endTest.eval env = decide (t' = 31) :=
  inner_conds he hsk ht hs hmem hv h9 hin

theorem slot_next_eval {env : Env} {b : BitVec 64} (h9 : env.base 9 = b) :
    (slotSub (.ptr 9 1576)).eval env = b + BitVec.ofNat 64 1536 := by
  simp only [slotSub, Sym.eval, BinOp.apply, low_W64, ext_W64, h9]
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  congr 1

theorem succ_eval {env : Env} {j a : Nat} (hx : env.vars j = BitVec.ofNat 64 a) :
    (Sym.bin .add .W64 (.var j) (.lit 1)).eval env = BitVec.ofNat 64 (a + 1) :=
  add_eval 1 hx

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **The inner loop's next step** (`c298`, `c466`, back to themselves): the pair's two weights
zero, not the loop's last step. -/
theorem inner_next (he : Entry c) {A : Cut2} {t : Nat} (ht : t ≤ 1) {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH A (PAi c t) g st (rtRel (RelC c)))
    (hArs : A.rs = rs0 ++ [(76, 8), (65, 1536)]) (hAal : A.aliases = [reAlias])
    (hAbd : A.bounds = alignFact 0 16 :: [(.var 66, 1489)])
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + A.i))
    (hWm : writesWithin S limMu = true)
    (hok : edgeOkF 18 σinner A A 10 S lim0 = true)
    (hcv : (A.dirty ++ lim0).all (covered σinner [] A A) = true)
    (h0 : (wTest 0).eval (A.envAt k g st.data) = true)
    (h1 : (wTest 1).eval (A.envAt k g st.data) = true)
    (hend : endTest.eval (A.envAt k g st.data) = false) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH A (PAi c t) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g ∧ tOf g' = tOf g + 1 := by
  have hP := hA.p
  have hA0 : A.rs[0]? = some (17, 2016) := by rw [hArs]; rfl
  let env := A.envAt k g st.data
  have hb0 := region0 hA hA0
  have hs := hm.sameOutside_within hA.wf hWm
  have h9 : env.base 9 = wBuf g t + BitVec.ofNat 64 (1536 * sOf g) := by
    rw [Env.base_eq (b := g 65) (n := 1536) (regions9 hArs)]
    exact hP.base
  obtain ⟨t', ht', h66, hz, hc0, hc1, hce⟩ :=
    inner_conds' he hP.sk (by omega) hP.lt rfl rfl h9 hP.inner
  rw [h0, eq_comm, decide_eq_true_eq] at hc0
  rw [h1, eq_comm, decide_eq_true_eq] at hc1
  rw [hend, eq_comm, decide_eq_false_iff_not] at hce
  set g' := gOf σinner env
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have eT : TblG g' g := fun i hi ↦ gOf_off (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have e64' : g' 64 = g 64 := gOf_off (by decide)
  have e65 : g' 65 = g 65 := gOf_off (by decide)
  have h66' : g' 66 = BitVec.ofNat 64 (48 * (t' + 1)) := by
    show (Sym.bin .add .W64 (.var 66) (.lit 48)).eval env = _
    rw [add_eval 48 (show (Sym.var 66).eval env = _ from h66)]
    congr 1
  have h76 : g' 76 = gotAddr "realloc" := (gOf_off (by decide)).trans (g76_eq hA hArs hAal)
  refine ⟨g', edge_stepX (B := A) (σ := σinner) he hA hm hpc (writesWithin_of_edgeOkF hok) hok hcv
    (by decide) hA0 (fresh2_none (by rw [hArs, rs0_eq]; decide))
    (reAlias_at hArs h76 hAal fun _ h ↦ by cases h) hAbd (fun q hq ↦ ?_)
    fun hk _ hdf ↦ ⟨(hP.toPA.walk he ht hb0 hk hs hdf).congr e64 eT e64' e65,
      InnerAt.next hz hc0 hc1 (by omega) e64' h66'⟩,
    by simp only [sOf, e64'], ?_⟩
  · simp only [List.mem_singleton] at hq
    subst hq
    show (g' 66).toNat < 1489
    rw [h66', toNat_ofNat_lt (by omega)]
    omega
  · simp only [tOf, h66', h66, toNat_ofNat_lt (show 48 * (t' + 1) < 2 ^ 64 by omega),
      toNat_ofNat_lt (show 48 * t' < 2 ^ 64 by omega)]
    omega

/-- **The next slot of phase `a`** (`c298` to `c289`, `c466` to `c457`): the inner loop's last
step's weights zero, so slot `s` is not weighted; `s + 1` below the slots. -/
theorem slot_next (he : Entry c) {A B : Cut2} {t : Nat} (ht : t ≤ 1) {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH A (PAi c t) g st (rtRel (RelC c)))
    (hArs : A.rs = rs0 ++ [(76, 8), (65, 1536)]) (hAlab : A.labels = entryC.labels)
    (hAal : A.aliases = [reAlias])
    (hBrs : B.rs = rs0 ++ [(76, 8), (65, 1536)]) (hBal : B.aliases = [reAlias])
    (hBbd : B.bounds = [alignFact 0 16]) (hBro : ∀ r ∈ entryC.ro, r ∈ B.ro) (h8ro : 8 ∈ B.ro)
    (h8b : 8 ∉ B.born) (hb9 : (t = 0 ∧ 9 ∈ B.born) ∨ (t = 1 ∧ 9 ∉ B.born ∧ 9 ∈ B.ro))
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hWm : writesWithin S limMu = true)
    (hok : edgeOkF 18 σslot A B 9 S lim0 = true)
    (hcv : (A.dirty ++ lim0).all (covered σslot [] A B) = true)
    (hnl : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.var 64) (.lit 1))
      (.bin .shr .W64 (.var (lenV t)) (.lit 6)))).eval (A.envAt k g st.data) = true)
    (h0 : (wTest 0).eval (A.envAt k g st.data) = true)
    (h1 : (wTest 1).eval (A.envAt k g st.data) = true)
    (hend : endTest.eval (A.envAt k g st.data) = true) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH B (PA c t) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g + 1 := by
  have hP := hA.p
  have hA0 : A.rs[0]? = some (17, 2016) := by rw [hArs]; rfl
  let env := A.envAt k g st.data
  have hb0 := region0 hA hA0
  have hs := hm.sameOutside_within hA.wf hWm
  have hk1 := hm.kept_ro hA.wf
  have h9 : env.base 9 = wBuf g t + BitVec.ofNat 64 (1536 * sOf g) := by
    rw [Env.base_eq (b := g 65) (n := 1536) (regions9 hArs)]
    exact hP.base
  obtain ⟨t', ht', h66, hz, hc0, hc1, hce⟩ :=
    inner_conds' he hP.sk (by omega) hP.lt rfl rfl h9 hP.inner
  rw [h0, eq_comm, decide_eq_true_eq] at hc0
  rw [h1, eq_comm, decide_eq_true_eq] at hc1
  rw [hend, eq_comm, decide_eq_true_eq] at hce
  subst hce
  obtain ⟨hlen, hlt63⟩ := hP.sk.len (t := t) (by omega)
  have hsl : sOf g < nSlots c t := hP.lt
  have hn64 : nSlots c t < 2 ^ 64 := by unfold nSlots; omega
  have hv64 : env.vars 64 = BitVec.ofNat 64 (sOf g) := (toNat_ofNat_eq (g 64)).symm
  rw [SBool.eval, eq_cond (succ_eval hv64) (shr6_eval (show (Sym.var (lenV t)).eval env = _ from hlen)
    (by omega)) (by omega) (by omega)] at hnl
  have hlt : sOf g + 1 < nSlots c t := by
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hnl
    unfold nSlots at hsl ⊢
    omega
  set g' := gOf σslot env
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have eT : TblG g' g := fun i hi ↦ gOf_off (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have h64 : g' 64 = BitVec.ofNat 64 (sOf g + 1) := succ_eval hv64
  have hsO : sOf g' = sOf g + 1 := by rw [sOf, h64, toNat_ofNat_lt (by omega)]
  have h65 : g' 65 = wBuf g t + BitVec.ofNat 64 (1536 * (sOf g + 1)) := by
    show (slotSub (.ptr 9 1576)).eval env = _
    rw [slot_next_eval h9, add_add_ofNat]
    congr 2
  have h76 : g' 76 = gotAddr "realloc" := (gOf_off (by decide)).trans (g76_eq hA hArs hAal)
  have hw : ProverAsm.Model.KeccakGkr.slotW (wM c t) (sOf g) = false :=
    slotW_of_inner hz hc0 hc1
  have hsk : ScanK c (preBl g' t) g' st'.data :=
    (hP.sk.write he hk1 hs (fun _ ↦ limMu_stack he hb0) (agree_muWalk he hb0 hs)
      (hm.df.trans hP.sk.k.df)).congrPre0 e64 eT
  have hfr : Fresh2 c.m0 st'.data (Out c) B g' 8 :=
    fresh_slot he (hA.kept.trans hk1) (regions_pre_of hA hArs hAlab hBrs e64) hBrs hBro h8ro h8b
      h76 (by omega) hb9 (s := sOf g + 1) (by rw [h65, wBuf_congr e64]) hlt hsk
  refine ⟨g', edge_stepX (B := B) (σ := σslot) he hA hm hpc (writesWithin_of_edgeOkF hok) hok hcv
    (by decide) (by rw [hBrs]; rfl) (fun r hr ↦ hfr r (by omega))
    (reAlias_at (hBrs.trans rfl) h76 hBal fun _ h ↦ by cases h) hBbd (fun q hq ↦ by cases hq)
    fun hk _ hdf ↦ (hP.toPA.walk he ht hb0 hk hs hdf).next e64 eT hsO h65 hw hlt, hsO⟩

end

/-! ## The phase's tests -/

public section

variable [Kraken.Labels] {c : Call} {g : Nat → BitVec 64} {d : MachineData} {ex : List Region}

theorem not_eval_false {env : Env} {b : SBool} (h : (SBool.not b).eval env = false) :
    b.eval env = true := by
  simpa [SBool.eval] using h

theorem not_eval_true {env : Env} {b : SBool} (h : (SBool.not b).eval env = true) :
    b.eval env = false := by
  simpa [SBool.eval] using h

/-- **The test of the table's last slot** (`64 + 1 = len >> 6`). -/
theorem last_eval (hsk : ScanK c ex g d) {t : Nat} (ht : t < 2) (hs : sOf g < nSlots c t)
    {env : Env} (hv : env.vars = g) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.var 64) (.lit 1))
      (.bin .shr .W64 (.var (lenV t)) (.lit 6))).eval env = decide (sOf g + 1 = nSlots c t) := by
  obtain ⟨hlen, hlt63⟩ := hsk.len ht
  have hv64 : env.vars 64 = BitVec.ofNat 64 (sOf g) := by rw [hv]; exact (toNat_ofNat_eq (g 64)).symm
  have hn64 : nSlots c t < 2 ^ 64 := by unfold nSlots; omega
  rw [eq_cond (succ_eval hv64) (shr6_eval (show (Sym.var (lenV t)).eval env = _ by
    show env.vars _ = _; rw [hv]; exact hlen) (by omega)) (by omega) (by omega)]

/-- **The test of an empty table** (`len >> 6 = 0`). -/
theorem empty_eval (hsk : ScanK c ex g d) {t : Nat} (ht : t < 2) {env : Env} (hv : env.vars = g) :
    (SBool.cmp .eq .W64 (.bin .shr .W64 (.var (lenV t)) (.lit 6)) (.lit 0)).eval env =
      decide (nSlots c t = 0) := by
  obtain ⟨hlen, hlt63⟩ := hsk.len ht
  rw [eq_cond (shr6_eval (show (Sym.var (lenV t)).eval env = _ by
    show env.vars _ = _; rw [hv]; exact hlen) (by omega)) (lit_eval 0) (by omega) (by norm_num)]

/-- **A table with no weighted slot**: scanned up to its last slot, none weighted. -/
theorem slotsM_nil {t s : Nat} (hnone : ProverAsm.Model.KeccakGkr.slotsUpto (wM c t) s = [])
    (hw : ProverAsm.Model.KeccakGkr.slotW (wM c t) s = false) (hl : s + 1 = nSlots c t) :
    slotsM c t = [] := by
  rw [slotsM_eq, ← hl, ProverAsm.Model.KeccakGkr.slotsUpto_succ, hnone, hw]
  rfl

theorem slotsM_nil0 {t : Nat} (h : nSlots c t = 0) : slotsM c t = [] := by
  rw [slotsM_eq, h]
  rfl

theorem groupsM_nil (h0 : slotsM c 0 = []) (h1 : slotsM c 1 = []) : groupsM c = [] := by
  rw [groupsM_eq, tblGroups, tblGroups, h0, h1, grps_nil, grps_nil]
  rfl

/-- **`P702` with both tables empty**: no slot, no group. -/
theorem P702.of_empty (hsk : ScanK c [] g d) (h0 : slotsM c 0 = []) (h1 : slotsM c 1 = [])
    (h100 : g 100 = 0) (h102 : g 102 = 0) (h104 : g 104 = 0) (h106 : g 106 = 0)
    (hbws : c.output.blockWeights.size = 64 * 2 ^ (shM c).slotLog) : P702 c g d := by
  have hg := groupsM_nil h0 h1
  have e0 : tblBl g 0 = [] := by show capBl (g 103) (g 104) 8 = []; rw [h104, capBl_zero]
  have e1 : tblBl g 1 = [] := by show capBl (g 105) (g 106) 8 = []; rw [h106, capBl_zero]
  have e2 : grpBl g = [] := by show capBl (g 101) (g 100) 24 = []; rw [h100, capBl_zero]
  have hbl : blk702 c g = scanBl c g [] := by rw [blk702_eq, e0, e1, e2]; rfl
  exact ⟨hsk.k, by rw [hbl]; exact hsk.run, hsk.cw, hsk.cwLen, hsk.bw, hsk.bwLen, hbws,
    ⟨by rw [h0]; exact usizesAt_nil, by rw [h0]; exact Nat.zero_le _⟩,
    ⟨by rw [h1]; exact usizesAt_nil, by rw [h1]; exact Nat.zero_le _⟩,
    by rw [hg]; exact groupsAt_nil, by rw [h102, hg]; rfl, by rw [hg]; exact Nat.zero_le _⟩

theorem slotSub_add40 {env : Env} (j : Nat) :
    (slotSub (.bin .add .W64 (.var j) (.lit 40))).eval env = env.vars j := by
  simp only [slotSub, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.add_sub_cancel]

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **Phase `a`'s inner loop's facts at the cut**: the pair's weights and the loop's end. -/
theorem PAi.conds (he : Entry c) {A : Cut2} {t : Nat} (ht : t ≤ 1) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH A (PAi c t) g st (rtRel (RelC c)))
    (hArs : A.rs = rs0 ++ [(76, 8), (65, 1536)]) :
    ∃ t' < 32, g 66 = BitVec.ofNat 64 (48 * t') ∧
      (∀ z < 2 * t', (wM c t).getD (64 * sOf g + z) 0 = 0) ∧
      (wTest 0).eval (A.envAt k g st.data) =
        decide ((wM c t).getD (64 * sOf g + 2 * t') 0 = 0) ∧
      (wTest 1).eval (A.envAt k g st.data) =
        decide ((wM c t).getD (64 * sOf g + 2 * t' + 1) 0 = 0) ∧
      endTest.eval (A.envAt k g st.data) = decide (t' = 31) := by
  have hP := hA.p
  refine inner_conds' he hP.sk (by omega) hP.lt rfl rfl ?_ hP.inner
  rw [Env.base_eq (b := g 65) (n := 1536) (regions9 hArs)]
  exact hP.base

/-- **A weight of the pair nonzero**: slot `s` weighted. -/
theorem PAi.weighted (he : Entry c) {A : Cut2} {t : Nat} (ht : t ≤ 1) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH A (PAi c t) g st (rtRel (RelC c)))
    (hArs : A.rs = rs0 ++ [(76, 8), (65, 1536)]) {o : Nat} (ho : o < 2)
    (h : (wTest o).eval (A.envAt k g st.data) = false) :
    ProverAsm.Model.KeccakGkr.slotW (wM c t) (sOf g) = true := by
  obtain ⟨t', ht', -, -, hc0, hc1, -⟩ := PAi.conds he ht hA hArs
  rcases (show o = 0 ∨ o = 1 by omega) with rfl | rfl
  · rw [h, eq_comm, decide_eq_false_iff_not] at hc0
    exact slotW_of_ne (z := 2 * t') (by omega) (by simpa using hc0)
  · rw [h, eq_comm, decide_eq_false_iff_not] at hc1
    exact slotW_of_ne (z := 2 * t' + 1) (by omega) (by simpa [Nat.add_assoc] using hc1)

/-- **The inner loop's last step, both weights zero**: slot `s` not weighted. -/
theorem PAi.zero (he : Entry c) {A : Cut2} {t : Nat} (ht : t ≤ 1) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH A (PAi c t) g st (rtRel (RelC c)))
    (hArs : A.rs = rs0 ++ [(76, 8), (65, 1536)])
    (h0 : (wTest 0).eval (A.envAt k g st.data) = true)
    (h1 : (wTest 1).eval (A.envAt k g st.data) = true)
    (hend : endTest.eval (A.envAt k g st.data) = true) :
    ProverAsm.Model.KeccakGkr.slotW (wM c t) (sOf g) = false := by
  obtain ⟨t', ht', -, hz, hc0, hc1, hce⟩ := PAi.conds he ht hA hArs
  rw [h0, eq_comm, decide_eq_true_eq] at hc0
  rw [h1, eq_comm, decide_eq_true_eq] at hc1
  rw [hend, eq_comm, decide_eq_true_eq] at hce
  subst hce
  exact slotW_of_inner hz hc0 hc1

end

/-! ## Writes into the scans' blocks -/

public section

variable [Kraken.Labels] {c : Call} {g : Nat → BitVec 64} {d d' : MachineData} {ex : List Region}

/-- Two blocks of the run, one among the scans' kept and `committed_weights`' blocks, the other
among `ex`, share no byte. -/
theorem MidRun.off_ex {lines : Nat → BitVec 64 × Nat} {σc : RtState}
    (hr : RunAt c lines (scanBl c g ex) (sp1 c) σc d) (hdj : (scanBl c g ex).Pairwise
      fun a b ↦ Apart a.1 a.2 b.1 b.2) {b : Region} (hb : b ∈ keptBl c g ++ [(g 61, 24 * (g 60).toNat)])
    {x : Region} (hx : x ∈ ex) {p : BitVec 64} (hpx : InRange x.1 x.2 p) : ¬InRange b.1 b.2 p := by
  have hl : scanBl c g ex = (keptBl c g ++ [(g 61, 24 * (g 60).toNat)]) ++ ex := by simp [scanBl]
  have hd := hdj
  rw [hl, List.pairwise_append] at hd
  have hbm : b ∈ scanBl c g ex := by rw [hl]; exact List.mem_append_left _ hb
  have hxm : x ∈ scanBl c g ex := by rw [hl]; exact List.mem_append_right _ hx
  exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (hd.2.2 b hb x hx) (hr.blockNw hbm)
    (hr.blockNw hxm) hpx

/-- **`ScanK` across the function's writes on the stack and into the blocks `ex`**, missing the
first claim's `mu`. -/
theorem ScanK.writeEx (he : Entry c) (h : ScanK c ex g d) (hk : Kept d.dmem d'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet c.m0 c.n p ∨ ∃ x ∈ ex, InRange x.1 x.2 p)
    (hmu : AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) (24 * (firstM c).mu.length))
    (hdf : d'.df = false) : ScanK c ex g d' := by
  obtain ⟨⟨lines, σc, hr⟩, hpos, hdj⟩ := h.run
  have hag : AgreeBl (keptBl c g ++ [(g 61, 24 * (g 60).toNat)]) d.dmem d'.dmem :=
    fun b hb i hi ↦ hs _ fun hw ↦ by
      have hbm : b ∈ scanBl c g ex := by
        simp only [List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · exact keptBl_sub_scanBl b hb
        · exact cw_scanBl
      rcases hW _ hw with hst | ⟨x, hx, hpx⟩
      · exact he.block_not_stack hr hbm (inRange_of_lt _ hi) hst
      · exact MidRun.off_ex hr hdj hb hx hpx (inRange_of_lt _ hi)
  exact { h with
    k := h.k.keep (hag.of_sub fun _ hb ↦ List.mem_append_left _ hb) hmu hdf
    run := ⟨⟨lines, σc, hr.write he hk hs fun p hp ↦ (hW p hp).imp_right fun ⟨x, hx, h⟩ ↦
      ⟨x, ex_scanBl x hx, h⟩⟩, hpos, hdj⟩
    cw := sliceE_keepCap h.cw (by simpa using h.cwLen.2.1)
      (hag (g 61, 24 * (g 60).toNat) (List.mem_append_right _ (List.mem_singleton_self _))) }

/-- **A `usize` a leaf wrote**: the leaf's writes give the `8` bytes at `off` of region `r`. -/
theorem leaf_usize {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r : Nat}
    {b : BitVec 64} {n off : Nat} {v : Sym} (hb : env.regions[r]? = some (b, n)) (hoff : off + 8 ≤ n)
    (hw : ∀ t < 8, findWrite r (off + t) S.mem = some (v, t)) :
    ProverAsm.Statement.Commit.UsizeAt m.dmem (b + BitVec.ofNat 64 off) (v.eval env).toNat := by
  refine ⟨(v.eval env).isLt, fun i hi ↦ ?_⟩
  have hi8 : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
  rw [add_add_ofNat, hm.mem r b n hb (off + i) (by omega)]
  unfold memByte
  rw [hw i hi8]
  simp only [LeanVM.Protocol.KeccakHash.wordBytes, List.getElem_map, List.getElem_range,
    Option.some.injEq, Sym.byteOf]
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.toUInt64_eq, UInt64.toNat_ofNat',
    UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (v.eval env).isLt,
    Nat.toUInt64_eq, UInt64.toNat_ofNat', show 8 * i % 2 ^ 64 % 64 = 8 * i by omega]

end

/-! ## The first weighted slot's block -/

public section

variable [Kraken.Labels] {c : Call} {g : Nat → BitVec 64} {d d' : MachineData}

/-- **Writes into the last of the scans' blocks** keep the others before it. -/
theorem ScanK.agree_pre (he : Entry c) {pre : List Region} {x : Region} (h : ScanK c (pre ++ [x]) g d)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet c.m0 c.n p ∨ InRange x.1 x.2 p) : AgreeBl pre d.dmem d'.dmem := by
  obtain ⟨⟨lines, σc, hr⟩, -, hdj⟩ := h.run
  have hsub : (pre ++ [x]).Sublist (scanBl c g (pre ++ [x])) :=
    (List.sublist_cons_self _ _).trans (List.sublist_append_right _ _)
  have hd := (hdj.sublist hsub)
  rw [List.pairwise_append] at hd
  intro b hb i hi
  have hbm : b ∈ scanBl c g (pre ++ [x]) := ex_scanBl b (List.mem_append_left _ hb)
  have hxm : x ∈ scanBl c g (pre ++ [x]) := ex_scanBl x (List.mem_append_right _ (List.mem_singleton_self _))
  refine hs _ fun hw ↦ ?_
  rcases hW _ hw with hst | hin
  · exact he.block_not_stack hr hbm (inRange_of_lt _ hi) hst
  · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (hd.2.2 b hb x (List.mem_singleton_self _))
      (hr.blockNw hbm) (hr.blockNw hxm) hin (inRange_of_lt _ hi)

theorem zero69 {env : Env} {j : Nat}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval env = false) :
    env.vars j ≠ 0 := by
  have h0 := h
  rw [zero_cond (x := .var j) (a := (env.vars j).toNat)
    (by show env.vars j = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) (env.vars j).isLt] at h0
  simp only [decide_eq_false_iff_not] at h0
  exact fun h' ↦ h0 (by rw [h']; rfl)

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **`malloc(32)`'s block not null** (`c317` to `c319`, `c489` to `c491`): the block, region `9`,
a block of the run. -/
theorem first_block (he : Entry c) {A B : Cut2} {t : Nat} (ht : t ≤ 1) {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH A (PAm c t) g st (rtRel (RelC c)))
    (hArs : A.rs = rs0 ++ [(76, 8)]) (hAlab : A.labels = entryC.labels)
    (hAal : A.aliases = [reAlias]) (hBrs : B.rs = rs0 ++ [(76, 8), (69, 32)])
    (hBal : B.aliases = [reAlias]) (hBbd : B.bounds = [alignFact 0 16])
    (hBro : B.ro = entryC.ro ++ [8]) (hBborn : B.born = [9])
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hWm : writesWithin S limMu = true) (hok : edgeOkF 18 [] A B 9 S lim0 = true)
    (hcv : (A.dirty ++ lim0).all (covered [] [] A B) = true)
    (hne : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 69) (.var 69)) (.lit 0)).eval
      (A.envAt k g st.data) = false) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH B (PAb c t) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g := by
  have hP := hA.p
  have hA0 : A.rs[0]? = some (17, 2016) := by rw [hArs]; rfl
  let env := A.envAt k g st.data
  have hb0 := region0 hA hA0
  have hs := hm.sameOutside_within hA.wf hWm
  have hk1 := hm.kept_ro hA.wf
  have h69 : g 69 ≠ 0 := zero69 hne
  obtain ⟨-, hrun⟩ := hP.res.resolve_left h69
  have hgg : gOf [] env = g := funext fun _ ↦ rfl
  have hmu := agree_muWalk he hb0 hs
  have hdf : st'.data.df = false := hm.df.trans hP.sk.k.df
  have hsk0 := hP.sk.write he hk1 hs (fun _ ↦ limMu_stack he hb0) hmu hdf
  have hrun' := hrun.write he hk1 hs fun _ ↦ limMu_stack he hb0
  have hsk : ScanK c (preBl g t ++ [(g 69, 32)]) g st'.data := { hsk0 with run := hrun' }
  obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := hrun'
  have hbm : (g 69, 32) ∈ scanBl c g (preBl g t ++ [(g 69, 32)]) :=
    ex_scanBl _ (List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨hmap, hnw, hown⟩ := hr.sub_owned hbm (o := 0) (n := 32) (by decide)
  simp only [show (BitVec.ofNat 64 0 : BitVec 64) = 0 from rfl, add_zero] at hmap hnw hown
  have h76 : g 76 = gotAddr "realloc" := g76_eq hA hArs hAal
  have hfr : Fresh2 c.m0 st'.data (Out c) B g 8 :=
    fresh_scan he le_rfl (hA.kept.trans hk1) (regions_pre_of hA hArs hAlab hBrs fun _ _ ↦ rfl)
      (by rw [hBro]; exact fun r hr ↦ List.mem_append_left _ hr)
      (by simp [Cut.regions, hBrs, rs0_eq]) (by rw [regions8 hBrs, h76])
      (by rw [hBro]; simp) (by rw [hBborn]; decide) (regions9 hBrs) (by decide) hmap hnw
      (.inl ⟨by rw [hBborn]; simp, hown⟩)
  refine ⟨gOf [] env, edge_stepX (B := B) (σ := []) he hA hm hpc (writesWithin_of_edgeOkF hok) hok
    hcv (by decide) (by rw [hBrs]; rfl) (by rw [hgg]; exact fun r hr ↦ hfr r (by omega))
    (by rw [hgg]; exact reAlias_at hBrs h76 hBal fun _ h ↦ by cases h) hBbd
    (fun q hq ↦ by cases hq) fun _ _ _ ↦ ?_, rfl⟩
  rw [hgg]
  exact ⟨hsk, hP.prior.keep fun _ hj ↦ (hP.sk.run.agree_stack he hs fun _ ↦ limMu_stack he hb0).of_sub
      fun b hb ↦ ex_scanBl b (prior_mem ht hj b hb), hP.lt, hP.none, hP.w⟩

end

/-! ## The first slot's push -/

public section

variable [Kraken.Labels] {c : Call} {g : Nat → BitVec 64} {d d' : MachineData} {ex : List Region}

theorem mu_stack (he : Entry c) {i : Nat} (hi : i < 24 * (firstM c).mu.length) :
    scratchRet c.m0 c.n (BitVec.ofNat 64 (fr c 1560) + BitVec.ofNat 64 i) := by
  obtain ⟨e, hlt⟩ := mu_addr he hi
  rw [e]
  exact he.frame_stack (by omega)

/-- **`ScanK` across a walk's writes below `mu` and into the blocks `ex`.** -/
theorem ScanK.walkEx (he : Entry c) (h : ScanK c ex g d) (hk : Kept d.dmem d'.dmem) {env : Env}
    (h0 : env.regions[0]? = some (c.base, 2016)) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → InLim env limMu p ∨ ∃ x ∈ ex, InRange x.1 x.2 p) (hdf : d'.df = false) :
    ScanK c ex g d' := by
  obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := h.run
  refine h.writeEx he hk hs (fun p hp ↦ (hW p hp).imp_left (limMu_stack he h0)) (fun i hi ↦ ?_) hdf
  refine hs _ fun hw ↦ ?_
  rcases hW _ hw with hl | ⟨x, hx, hin⟩
  · exact mu_off he h0 i hi hl
  · exact he.block_not_stack hr (ex_scanBl x hx) hin (mu_stack he hi)

/-- The mu bytes across a walk's writes below `mu` and into the blocks `ex`. -/
theorem ScanK.muEx (he : Entry c) (h : ScanK c ex g d) {env : Env}
    (h0 : env.regions[0]? = some (c.base, 2016)) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → InLim env limMu p ∨ ∃ x ∈ ex, InRange x.1 x.2 p) :
    AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) (24 * (firstM c).mu.length) := by
  obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := h.run
  intro i hi
  refine hs _ fun hw ↦ ?_
  rcases hW _ hw with hl | ⟨x, hx, hin⟩
  · exact mu_off he h0 i hi hl
  · exact he.block_not_stack hr (ex_scanBl x hx) hin (mu_stack he hi)

omit [Kraken.Labels] in
/-- A write range in region `r` of a leaf's environment: in the region's bytes. -/
theorem inLim_region {env : Env} {r lo hi : Nat} {b : BitVec 64} {n : Nat}
    (hb : env.regions[r]? = some (b, n)) (hhi : hi ≤ n) (hnw : b.toNat + n ≤ 2 ^ 64) {p : BitVec 64}
    (hp : InLim env [(r, lo, hi)] p) : InRange b n p := by
  obtain ⟨q, hq, b', sz, hb', hlo, hhi'⟩ := hp
  simp only [List.mem_singleton] at hq
  subst hq
  rw [hb] at hb'
  cases hb'
  simp only at hlo hhi'
  rw [inRange_iff hnw]
  exact ⟨by omega, by omega⟩

/-- **Phase `b`'s pointer into the next slot**: `40 + w + 1536 (s + 1)`, less `40`. -/
theorem slotRcx_eval {env : Env} {ws j : Nat} {s : Nat} (hs : env.vars j = BitVec.ofNat 64 s) :
    (slotSub (slotRcx ws j)).eval env = env.vars ws + BitVec.ofNat 64 (1536 * (s + 1)) := by
  simp only [slotSub, slotRcx, Sym.eval, BinOp.apply, low_W64, ext_W64, hs]
  have h9 : shiftCount .W64 (BitVec.ofNat 64 9) = 9 := by decide
  rw [h9, BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 9 = BitVec.ofNat 64 512 from rfl,
    BitVec.ofNat_mul, BitVec.ofNat_add]
  rw [show (2#64 : BitVec 64) = 2 from rfl, show (512#64 : BitVec 64) = 512 from rfl,
    show (1#64 : BitVec 64) = 1 from rfl, show (1536#64 : BitVec 64) = 1536 from rfl]
  ring

/-- `(ptr 9 0)`: region `9`'s base. -/
theorem ptr9_eval {env : Env} {b : BitVec 64} (h : env.base 9 = b) : (Sym.ptr 9 0).eval env = b := by
  simp [Sym.eval, h]

omit [Kraken.Labels] in
/-- The one slot pushed: `[s]` at the block. -/
theorem usizesAt_one {dm : DataMem} {a : BitVec 64} {s : Nat}
    (h : ProverAsm.Statement.Commit.UsizeAt dm a s) (hnw : a.toNat + 8 ≤ 2 ^ 64) :
    UsizesAt dm a [s] :=
  ⟨by simpa using hnw, fun i hi ↦ by
    obtain rfl : i = 0 := by simpa using hi
    simpa using h⟩

theorem slotsUpto_first {t s : Nat} (hnone : ProverAsm.Model.KeccakGkr.slotsUpto (wM c t) s = [])
    (hw : ProverAsm.Model.KeccakGkr.slotW (wM c t) s = true) :
    ProverAsm.Model.KeccakGkr.slotsUpto (wM c t) (s + 1) = [s] := by
  rw [ProverAsm.Model.KeccakGkr.slotsUpto_succ, hnone, hw]
  rfl

end

end ProverX64V3Clmul.KeccakGkr.Prove
