module

public import X86.Auto.MlFWalks2
public import X86.Auto.MlFAlloc
public import X86.Auto.MlFDefs
public import X86.Pilot.MlFoldArith
public meta import X86.Auto.MlFWalks2
public meta import X86.Sym

/-!
# `multilinear::fold`: the invariants and the entry

`Nm`: the named values at the entry. `Bk`: the block (`Heap`: the dangling `8` for a capacity of zero, else fresh and
in the registry) and the table's bytes kept. The loops add the pairs done (`len = p width`, `Done`).
-/

namespace X86.Auto.MlF

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Multilinear_fold_85cb3a14 X86.Pilot
open X86.Pilot.MallocKit (Stk W)
open X86.Pilot.MlFold

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- The entry's named values. -/
def Nm (m : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 18 = tabOf m ∧ g 19 = reg m .rdx ∧ g 20 = reg m .rcx ∧ g 21 = outOf m ∧ g 22 = t0Of m ∧ g 23 = t1Of m

/-- The table's bytes kept. -/
def TK (m : MachineData) (d : MachineData) : Prop := KeepH [(tabOf m, 16 * nOf m)] m.dmem d.dmem

/-- The block `g 24`, the table kept. -/
def Bk (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop := Nm m g ∧ Heap m (g 24) d ∧ TK m d

/-- At the 32-bit `DIV`: `n` and `2 width` below `2 ^ 32`. -/
def I47 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Bk m g d ∧ nOf m < 2 ^ 32 ∧ 2 * wOf m < 2 ^ 32

/-- Back from `malloc`: the capacity is positive. -/
def InvA (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop := Bk m g d ∧ capOf m ≠ 0

/-- **The entry**: before `malloc`, only the named values. -/
def InvT (m : MachineData) (g : Nat → BitVec 64) (_ : MachineData) : Prop := Nm m g

omit [XHostV] [AllocModel] in
theorem c42_heap : c42.heap = [tabH, blkH] := by decide +kernel
omit [XHostV] [AllocModel] in
theorem c47_heap : c47.heap = [tabH, blkH] := by decide +kernel
omit [XHostV] [AllocModel] in
theorem cA_heap : cA.heap = [tabH, blkH] := by decide +kernel
omit [XHostV] [AllocModel] in
theorem cA_hregs : cA.hregs = [] := by decide +kernel
omit [XHostV] [AllocModel] in
theorem cT_heap : cT.heap = [tabH] := by decide +kernel

omit [XHostV] [AllocModel] in
theorem none_of_kept {d d' : DataMem} (hk : Kept d d') {q : BitVec 64} (h : d'.get? q = none) : d.get? q = none := by
  cases hq : d.get? q with
  | none => rfl
  | some x =>
    have := hk q (by rw [hq]; rfl)
    rw [h] at this
    exact absurd this (by decide)

omit [XHostV] [AllocModel] in
/-- `n / 2` capacity's block of `16 (n / 2)` bytes, as the code computes it. -/
theorem blk_bytes {x : BitVec 64} (hn : 16 * x.toNat < 2 ^ 63) :
    (BinOp.shl.apply Width.W64 (BinOp.shr.apply Width.W64 x 1#64) 4#64).toNat = 16 * (x.toNat / 2) := by
  rw [shr1_eval, shl_eval _ 4 rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : x.toNat / 2 < 2 ^ 64)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

omit [XHostV] [AllocModel] in
/-- The `(n | 2 width) >> 32 = 0` branch: both below `2 ^ 32`. -/
theorem n32_of {m : MachineData} (hw : 32 * wOf m < 2 ^ 64)
    (h : BinOp.shr.apply Width.W64 (BinOp.or.apply Width.W64 (m.regs.get64 Reg64.rdx)
      (m.regs.get64 Reg64.rcx + m.regs.get64 Reg64.rcx)) 32#64 = 0#64) :
    nOf m < 2 ^ 32 ∧ 2 * wOf m < 2 ^ 32 := by
  simp only [BinOp.apply, low_W64, ext_W64] at h
  have h1 := congrArg BitVec.toNat h
  rw [show shiftCount .W64 32#64 = 32 from rfl,
    show ∀ x : BitVec 64, x.ushiftRight 32 = x >>> 32 from fun _ => rfl, BitVec.toNat_ushiftRight,
    BitVec.toNat_or, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow] at h1
  have h2 := @Nat.left_le_or (m.regs.get64 Reg64.rdx).toNat (m.regs.get64 Reg64.rcx + m.regs.get64 Reg64.rcx).toNat
  have h3 := @Nat.right_le_or (m.regs.get64 Reg64.rdx).toNat (m.regs.get64 Reg64.rcx + m.regs.get64 Reg64.rcx).toNat
  have h4 := BitVec.toNat_add (m.regs.get64 Reg64.rcx) (m.regs.get64 Reg64.rcx)
  have h5 := (m.regs.get64 Reg64.rdx).isLt
  have hb : (2 : Nat) ^ Width.W64.bits = 2 ^ 64 := rfl
  unfold nOf wOf reg at *
  rw [hb] at h1 h4 h5
  rw [Nat.zero_mod] at h1
  omega

/-! ## A leaf's writes -/

variable {fsz : Nat} {O : List (BitVec 64 × Nat)} {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState} {S : SState} {m0 : MachineData}

omit [AllocModel] in
/-- A leaf writing inside its regions keeps every byte apart from each region it writes. -/
theorem leafApart (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    (hs : (limOf S).all (fun q => decide (q.2.2 ≤ sizeAt A.toCut q.1)) = true) {x : BitVec 64} {l : Nat}
    (hxn : NoWrap x l) (hx : ∀ q ∈ limOf S, ∀ b n, (A.regions g)[q.1]? = some (b, n) → SepH b n x l) :
    ∀ a, InRange x l a → st'.data.dmem.get? a = st.data.dmem.get? a := by
  intro a ha
  refine (hm.sameOutside_within hA.wf (writesWithin_limOf S)) a fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
  have hs1 := List.all_eq_true.mp hs q hq
  have hb' : (A.regions g)[q.1]? = some (b, sz) := hb
  rw [decide_eq_true_eq, sizeAt_of hb'] at hs1
  have hap := hx q hq b sz hb'
  rw [inRange_iff hxn] at ha
  unfold SepH Apart at hap
  omega

/-- **The registry kept** by a leaf writing inside its regions. -/
theorem leafLive (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    (hs : (limOf S).all (fun q => decide (q.2.2 ≤ sizeAt A.toCut q.1)) = true) (hO : (base, size) ∈ O) :
    live st'.data.dmem = live st.data.dmem :=
  live_congr fun i hi => leafApart hA hm hs base_nw (fun q _ b n hb => .inr (.inr (hA.outer q.1 b n hb _ hO))) _ (by
    have := base_nw (self := ‹AllocModel›)
    unfold NoWrap at this
    rw [inRange_iff base_nw, toNat_add_ofNat _ _ (by omega)]
    omega)

/-- `Bk` through a leaf writing inside its regions, none of them the table. -/
theorem bk_leaf (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    (hs : (limOf S).all (fun q => decide (q.2.2 ≤ sizeAt A.toCut q.1)) = true) (hO : (base, size) ∈ O)
    (hr : ∀ q ∈ limOf S, ∀ b n, (A.regions g)[q.1]? = some (b, n) → SepH b n (tabOf m) (16 * nOf m))
    (hrn : NoWrap (tabOf m) (16 * nOf m)) {g' : Nat → BitVec 64} (hB : Bk m g st.data)
    (h24 : g' 24 = g 24) (hN : Nm m g') : Bk m g' st'.data := by
  obtain ⟨-, ⟨h0, h1⟩, hK⟩ := hB
  have hl := leafLive hA hm hs hO
  have hk := hm.kept hA.wf
  refine ⟨hN, ⟨fun hc => ?_, fun hc => ?_⟩, fun x hx a ha => ?_⟩
  · obtain ⟨e, hsame⟩ := h0 hc
    exact ⟨h24 ▸ e, fun q => (hl ▸ hsame q)⟩
  · obtain ⟨hn0, hal, hF, hAd⟩ := h1 hc
    rw [h24]
    exact ⟨hn0, hal, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk, hF.2.2.2⟩, ⟨by rw [hl]; exact hAd.1,
      fun q hq => by rw [hl]; exact hAd.2 q hq, hAd.3⟩⟩
  · rw [List.mem_singleton] at hx
    subst hx
    exact (leafApart hA hm hs hrn hr a ha).trans (hK _ (List.mem_singleton_self _) a ha)

omit [AllocModel] in
/-- Every region of a cut whose only heap range is `x` and that has no element regions misses `x`. -/
theorem regSep1 (hA : At2H k m0 fsz O A P g st) {x : BitVec 64 × Nat} (hH : A.H k g st.data = [x])
    (hh : A.hregs = []) {r : Nat} {b : BitVec 64} {n : Nat} (hb : (A.regions g)[r]? = some (b, n)) :
    SepH b n x.1 x.2 :=
  hA.hout r b n hb (by unfold isH; rw [hh]; rfl) x (by rw [hH]; simp)

omit [AllocModel] in
/-- Every region of a cut whose heap ranges are `[x, y]`, its element regions in `y`, misses `x`. -/
theorem regSep2 (hA : At2H k m0 fsz O A P g st) {x y : BitVec 64 × Nat} (hH : A.H k g st.data = [x, y])
    (hh : ∀ q ∈ A.hregs, q.2 = 1) {r : Nat} {b : BitVec 64} {n : Nat} (hb : (A.regions g)[r]? = some (b, n)) :
    SepH b n x.1 x.2 := by
  cases hr : isH A r with
  | false => exact hA.hout r b n hb hr x (by rw [hH]; simp)
  | true =>
    simp only [isH, List.any_eq_true, beq_iff_eq] at hr
    obtain ⟨q, hq, rfl⟩ := hr
    obtain ⟨z, hz, hw⟩ := hA.hin q hq b n hb
    rw [hH, hh q hq] at hz
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hz
    subst hz
    have hp := hA.hpair
    rw [hH, List.pairwise_pair] at hp
    unfold SepH at hp ⊢
    unfold Within at hw
    unfold Apart at hp ⊢
    omega

end

end

end X86.Auto.MlF
