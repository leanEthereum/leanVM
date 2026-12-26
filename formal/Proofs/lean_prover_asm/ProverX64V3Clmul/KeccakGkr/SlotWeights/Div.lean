module

public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Eq

/-!
# `slot_weights`' division

`slot_log` is `0` for `depth > 24`, else `64 - lzcnt(25 (24 / depth) - 1)`; the quotient comes from
`divb %r15b` (directive `30`), which the executor does not run.

- `EqF.step`: `EqF` across a walk that writes only the frame.
- `edgeE`: from `eC`, the cut before the division (`PD0`, `depth ≤ 24`, AX `24`), or the call of
  `malloc` (`depth > 24`, `edgeE_malloc`, in `Alloc`).
- `edgeD`: the division as one step (lane A's `step_divb`), to `d1C` with AL the quotient (`PD1`).
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.KeccakGkr
open ProverAsm.Model.KeccakGkr (Shape)
open ProverX64V3Clmul.Mle.FillTab (Disp)
open LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.Field.Powers (gOf_keep gOf_given)

set_option Elab.async false

@[expose] public section

/-- Before the division: `eq_table` done, `depth ≤ 24`, AX `24` (ghost `55`). -/
def PD0 [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (D : BitVec 64 → Prop)
    (m0 : MachineData) (sh : Shape) (c : KeccakClaim) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  EqF rt S σ X lines D m0 sh c g d ∧ sh.depth ≤ 24 ∧ g 55 = 24#64

/-- After the division: AL the quotient `24 / depth`. -/
def PD1 [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (D : BitVec 64 → Prop)
    (m0 : MachineData) (sh : Shape) (c : KeccakClaim) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  EqF rt S σ X lines D m0 sh c g d ∧ sh.depth ≤ 24 ∧
    (d.regs.get64 .rax).setWidth 8 = BitVec.ofNat 8 (24 / sh.depth)

end

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState}
  {Sc : Nat} {X : Disp} {lines : Nat → BitVec 64 × Nat} {D : BitVec 64 → Prop} {sh : Shape}
  {c : KeccakClaim} {pp wp : BitVec 64} {first count : Nat} {m0 d d' : MachineData}

omit [Kraken.Labels] in
/-- The `i`th byte of a range that does not wrap is in it. -/
theorem inRange_add {a : BitVec 64} {n i : Nat} (hi : i < n) (hn : n ≤ 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- **A byte the run's blocks hold is not the frame's**: it was the runtime's, unmapped or `D`'s at
the entry. -/
theorem born_not_fr (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0) {p : BitVec 64}
    (h : σ.own p ∨ (m0.dmem.get? p).isNone ∨ D p) : ¬ Fr m0 p := fun hf ↦ by
  have hs := frame_scratchRet hpre.rt.1 hf
  rcases h with h | h | h
  · exact hpre.rt.2.2.2.1 p hs h
  · have hm := hpre.rt.1.2.2
    unfold scratchRet InRange at hs
    have := hm _ hs
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
    exact not_isNone_of_isSome this h
  · exact hpre.dNotStack p h hs

/-- A block of the run, as numbers: it does not wrap. -/
theorem Run.noWrap {bl : List (BitVec 64 × Nat)} (h : Run rt S σ X lines D m0 bl d)
    {b : BitVec 64 × Nat}
    (hb : b ∈ bl) : NoWrap b.1 b.2 := by
  obtain ⟨σc, hf, hbl⟩ := h.byD
  exact (hf.2.2.1.2.2 b (hbl b hb).1).2.1

/-- **`eq`'s entries where only the frame changes.** -/
theorem eqv_step (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    {bl : List (BitVec 64 × Nat)}
    (h : Run rt S σ X lines D m0 bl d) {b : BitVec 64} {N : Nat} (hb : (b, 24 * N) ∈ bl)
    {f : Nat → E} (hv : ∀ x < N, EAt d.dmem (b + BitVec.ofNat 64 (24 * x)) (f x))
    (hs : SameOutside d.dmem d'.dmem (Fr m0)) :
    ∀ x < N, EAt d'.dmem (b + BitVec.ofNat 64 (24 * x)) (f x) := fun x hx ↦
  EAt.of_agree (hv x hx) fun t ht ↦ by
    have hnw := Run.noWrap h hb
    unfold NoWrap at hnw
    obtain ⟨σc, -, hbl⟩ := h.byD
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs _ (born_not_fr hpre ((hbl _ hb).2 _ (inRange_add (by omega) (by simp at hnw; omega))))

/-- **`EqF` across a walk that writes the frame**, the ghosts `18` to `23` kept. -/
theorem EqF.step (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    {g g' : Nat → BitVec 64}
    (h : EqF rt S σ X lines D m0 sh c g d) (hg : ∀ j, 18 ≤ j → j ≤ 23 → g' j = g j)
    (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) (hs : SameOutside d.dmem d'.dmem (Fr m0)) :
    EqF rt S σ X lines D m0 sh c g' d' := by
  obtain ⟨⟨h18, h19, h20⟩, hrun, hdf0, h21, h23, h22, hv⟩ := h
  rw [← hg 22 (by decide) (by decide)] at hrun hv h22
  refine ⟨⟨?_, ?_, ?_⟩, Run.step hpre hrun hk hs fun p hp ↦ .inl hp, hdf.trans hdf0,
    by rw [hg 21 (by decide) (by decide)]; exact h21, by rw [hg 23 (by decide) (by decide)]; exact h23,
    h22, eqv_step hpre hrun List.mem_cons_self hv hs⟩
  · rw [hg 18 (by decide) (by decide)]; exact h18
  · rw [hg 19 (by decide) (by decide)]; exact h19
  · rw [hg 20 (by decide) (by decide)]; exact h20

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState}
  {Sc : Nat} {X : Disp} {lines : Nat → BitVec 64 × Nat} {D : BitVec 64 → Prop}
  {sh : Shape} {c : KeccakClaim} {pp wp : BitVec 64} {first count : Nat} {m0 : MachineData}

/-- **The division**: from `d0C`, `divb %r15b` as one step, to `d1C` with AL `24 / depth`. -/
theorem edgeD (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (hp : Placed OpenSlotWeights.code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameBytes (Out S σ D m0) NoH d0C (PD0 rt S σ X lines D m0 sh c) g st (rtRel (SwRel σ X lines))) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ g', At2 k m0 frameBytes (Out S σ D m0) NoH d1C
        (PD1 rt S σ X lines D m0 sh c) g' st' (rtRel (SwRel σ X lines)))
      st := by
  obtain ⟨hE, hd24, h55⟩ := hA.p
  have hk : [divbDir .r15].IsInfixAt Host.prog (k + 30) :=
    List.isInfixAt_iff_getElem?.mpr fun i hi ↦ by
      obtain rfl : i = 0 := by simpa using hi
      exact hp.1.getElem?_of code_30 rfl
  obtain ⟨dd, pc⟩ := st
  have hpc : pc = Host.addrOf (k + 30) := hA.pc
  subst hpc
  have hm := hA.m
  have h3 : g 3 = BitVec.ofNat 64 sh.depth := (hA.fixed.regs .rdx).trans hpre.depth
  have hr15 : dd.regs.get64 .r15 = BitVec.ofNat 64 sh.depth := (hm.regs .r15 (.var 3) rfl).trans h3
  have hrax : dd.regs.get64 .rax = 24#64 := (hm.regs .rax (.var 55) rfl).trans h55
  have hd0 := hpre.depth0
  have hr8 : dd.regs.get (.low .r15 .W8) = BitVec.ofNat 8 sh.depth := by
    rw [get_low, hr15]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_low, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Width.bits]
    omega
  have hax : dd.regs.get (.low .rax .W16) = 24#16 := by
    rw [get_low, hrax]; rfl
  have hq : (dd.regs.get (.low .rax .W16)).toNat / (dd.regs.get (.low .r15 .W8)).toNat =
      24 / sh.depth := by
    have h24 : (24#16).toNat = 24 := rfl
    rw [hax, hr8, h24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show sh.depth < 2 ^ 8 by omega)]
  have hb : dd.regs.get (.low .r15 .W8) ≠ 0 := by
    rw [hr8]
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show sh.depth < 2 ^ 8 by omega)] at this
    simp at this
    omega
  refine (step_divb hk hm hb
    (by rw [hq]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide))).mono fun st' ⟨hpc', hm', hal, _, _, hmem⟩ ↦ ⟨gOf [] (d0C.envAt k g dd), ?_⟩
  refine hA.nextF hm' (by rw [hpc', show d1C.i = 31 from rfl]) ok_div (fresh2_none (Nat.le_of_eq rfl)) (fun q hq ↦ by cases hq)
    (fun q hq ↦ by cases hq)
    (fun a h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_div_cov (h.elim id False.elim)))
    ⟨EqF.step hpre hE (fun _ _ _ ↦ rfl) (by rw [hmem]; exact Kept.refl _) hm'.df
      (by rw [hmem]; exact SameOutside.refl _ _), hd24, by rw [hal, hq]⟩

end

end ProverX64V3Clmul.KeccakGkr.SlotWeights
