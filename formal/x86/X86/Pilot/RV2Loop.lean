module

public import X86.Pilot.RV2Exit3
public import X86.Pilot.RVKcPt
public meta import X86.Code.F.Whir_replay_whir_ccdce52b
public meta import X86.Sym

/-!
# `whir::replay_whir`: the fold rounds

`Kn m l`: what follows level `l`'s folds in the model. At the rounds' head (`In`, directive 50, `j` rounds left):
R12 `j`, RBX the fold count, RBP the rate, R13 the level, the frame's `log_n` and `folded`. `s50`: `skip_scalars(4)`;
`s55`: its result tested, `grind_check(FOLD_GRINDING_BITS)`; `s60`: its result tested, `skip_samples(2)`.
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf)
open X86.Pilot.RV2Walks X86.Code.F.Whir_replay_whir_ccdce52b

@[expose] public section

def sscL : Label := X86.Code.F.Skip_scalars_b37c0158.sym
def grL : Label := X86.Code.F.Grind_check_b736ba0a.sym
def sksL : Label := X86.Code.F.Skip_samples_42bcc216.sym

variable [AllocModel] [XHostV]

/-- What follows level `l`'s folds. -/
def Kn (m : MachineData) (l : Nat) : WS → Res := aft (wpOf m) (levels (wpOf m) ((wpOf m).R - l)) l

/-- `folded` before level `l`'s rounds. -/
def fb (l : Nat) : Nat := if l = 0 then 0 else 4 * l + 2

/-- The level's frame words: `log_n`, `folded`. -/
def lvW (m : MachineData) (l : Nat) : List (Nat × BitVec 64) := [(8, reg m .rsi), (56, BitVec.ofNat 64 (fb l))]

omit [AllocModel] [XHostV] in
theorem lvW_off (m : MachineData) (l : Nat) : offOk (lvW m l) = true := by simp [lvW, offOk]

/-- The registers in level `l`'s rounds, `j` left. -/
def RI (m : MachineData) (l j : Nat) (d : MachineData) : Prop :=
  reg d .r12 = BitVec.ofNat 64 j ∧ reg d .rbx = BitVec.ofNat 64 (WdcModel.foldAt l) ∧
    reg d .rbp = BitVec.ofNat 64 (WdcModel.rateAt (rOf m) l) ∧ reg d .r13 = BitVec.ofNat 64 l ∧
    WordsAt d.dmem (B m) (lvW m l)

omit [AllocModel] [XHostV] in
/-- The rounds' registers through a walk keeping the callee-saved registers and its words, and a callee. -/
theorem RI.call {m : MachineData} {l j : Nat} {d d1 d2 : MachineData} (h : RI m l j d)
    (hcs : ∀ r, calleeSaved r = true → reg d1 r = reg d r)
    (hsv : ∀ r, calleeSaved r = true → reg d2 r = reg d1 r)
    (hw : WordsAt d2.dmem (B m) (lvW m l)) : RI m l j d2 :=
  ⟨(hsv .r12 rfl).trans ((hcs .r12 rfl).trans h.1), (hsv .rbx rfl).trans ((hcs .rbx rfl).trans h.2.1),
    (hsv .rbp rfl).trans ((hcs .rbp rfl).trans h.2.2.1), (hsv .r13 rfl).trans ((hcs .r13 rfl).trans h.2.2.2.1), hw⟩

/-- **The rounds' head**, `j` rounds left at level `l`. -/
def In (k : Nat) (m : MachineData) (c : Cfg) (l j : Nat) (st : MachineState) : Prop :=
  l < LOf m ∧ 1 ≤ j ∧ j ≤ WdcModel.foldAt l ∧ ∃ x, At k m c 50 x (folds (wpOf m) (Kn m l) j) (RI m l j) st

/-- Back from `skip_scalars(4)`. -/
def B55 (k : Nat) (m : MachineData) (c : Cfg) (l j : Nat) (st : MachineState) : Prop :=
  l < LOf m ∧ 1 ≤ j ∧ j ≤ WdcModel.foldAt l ∧
    ∃ x, Back k m c 55 (skS (wpOf m) 4 x) (fr2 (wpOf m) (Kn m l) (j - 1)) (RI m l j) true st

/-- Back from `grind_check(FOLD_GRINDING_BITS)`. -/
def B60 (k : Nat) (m : MachineData) (c : Cfg) (l j : Nat) (st : MachineState) : Prop :=
  l < LOf m ∧ 1 ≤ j ∧ j ≤ WdcModel.foldAt l ∧
    ∃ y, Back k m c 60 (gr (wpOf m) 7 y) (fun y => folds (wpOf m) (Kn m l) (j - 1) (sks 2 y)) (RI m l j) false st

/-- Back from `skip_samples(2)`. -/
def A65 (k : Nat) (m : MachineData) (c : Cfg) (l j : Nat) (st : MachineState) : Prop :=
  l < LOf m ∧ 1 ≤ j ∧ j ≤ WdcModel.foldAt l ∧
    ∃ x, At k m c 65 x (folds (wpOf m) (Kn m l) (j - 1)) (RI m l j) st

/-- The words of a point through the call slot and a callee writing in `XT`. -/
theorem lvW_call {m : MachineData} (hpre : Pre m) {l : Nat} {d d1 d2 : DataMem} (hw : WordsAt d (B m) (lvW m l))
    (hf1 : SameOutside d d1 (InRange (B m) 8)) {X : BitVec 64 → Prop} (hf2 : SameOutside d1 d2 X)
    (hX : ∀ q, X q → XT m q) : WordsAt d2 (B m) (lvW m l) :=
  words_xt hpre (lvW_off m l) (words_xt hpre (lvW_off m l) hw hf1 fun _ => slot_xt hpre) hf2 hX

theorem s50 {k : Nat} (hp : Placed code k) (hss : Spec (Labels.label sscL) SkipScalars.Pre SkipScalars.Post)
    {m : MachineData} (hpre : Pre m) {c : Cfg} {l j : Nat} {st : MachineState} (hI : In k m c l j st) :
    Eventually stepX (B55 k m c l j) st := by
  obtain ⟨hl, hj1, hj, x, hA⟩ := hI
  have hwf := E1_wf hpre hA.b.ko (Host.addrOf (k + 55)).toBitVec
  have hm := E1_match hA.b (Host.addrOf (k + 55)).toBitVec
  have hok := c50
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨hcall, hsi⟩ := hok
  refine walk_then hp w50 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨hf1, hk1, hdi1, hsp1, hdf1⟩ := callFacts hpre hA.b hm1 hcall
  have hcs1 := hm1.calleeSaved (by simp only [callOk, Bool.and_eq_true] at hcall; exact hcall.2)
  have hM1 := hA.mem.slot hpre hf1 hk1
  have hc : SkipScalars.cntOf st1.data = 4 := by
    unfold SkipScalars.cntOf; rw [show st1.data.regs.get64 .rsi = _ from reg_of hm1 hsi]; rfl
  have hg1 : X86.word st1.data.dmem (selfOf m) = 0 := by
    rw [gnd_frame hpre (hf1.mono fun q h => by unfold InRange at *; omega)]; exact hA.gnd
  refine call_leaf hpc1 hss (sscPre hpre hM1 hg1 hdi1 hsp1 (hdf1.trans (hA.b.df.trans hpre.stk.df)))
    fun st2 hpc2 hsp2 hq => .done _ ⟨hl, hj1, hj, x, ?_⟩
  obtain ⟨hax, hok2, hgr, hxc, hsv⟩ := sscStep hpre hM1 hdi1 hsp1 hc hq
  refine ⟨hpc2, ptb_call hpre hA.b hf1 hk1 hsp1 hdf1 (hcs1 .r14 rfl) hxc (fun _ h => h) hsv hsp2, ?_,
    by rw [hax]; exact (lift_word _ x).symm, fun e he => RVKc.skip_ne (lift_err he),
    hA.regs.call hcs1 hsv.1 (lvW_call hpre hA.regs.2.2.2.2 hf1 hxc fun _ h => h), fun y hy => ?_⟩
  · rw [hA.run]
    cases j with
    | zero => omega
    | succ j => rfl
  · obtain ⟨h1, h2⟩ := lift_ok hy
    have := hok2 _ h1
    rw [h2]
    exact ⟨this, fun _ => hgr⟩

theorem s55 {k : Nat} (hp : Placed code k) (hgr : Spec (Labels.label grL) GrindCheck.Pre RVGrind.Post2)
    {m : MachineData} (hpre : Pre m) {c : Cfg} {l j : Nat} {st : MachineState} (hB5 : B55 k m c l j st) :
    Eventually stepX (fun st' => At189 k m c st' ∨ B60 k m c l j st') st := by
  obtain ⟨hl, hj1, hj, x, hB⟩ := hB5
  have hwf := E1_wf hpre hB.b.ko (Host.addrOf (k + 60)).toBitVec
  have hm := E1_match hB.b (Host.addrOf (k + 60)).toBitVec
  have hok := c55
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨herr, hcall⟩, hsi⟩ := hok
  refine walk_then hp w55 hwf (by walk_ret) hB.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ =>
    .done _ (.inl (errLeaf hpre hB hm1 herr hpc1 hc1.1)), fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  obtain ⟨y, hy⟩ := back_ok hB hc1.1
  obtain ⟨hMy, hgy⟩ := hB.ok y hy
  obtain ⟨hf1, hk1, hdi1, hsp1, hdf1⟩ := callFacts hpre hB.b hm1 hcall
  have hcs1 := hm1.calleeSaved (by simp only [callOk, Bool.and_eq_true] at hcall; exact hcall.2)
  have hM1 := hMy.slot hpre hf1 hk1
  have hg1 : X86.word st1.data.dmem (selfOf m) = 0 := by
    rw [gnd_frame hpre (hf1.mono fun q h => by unfold InRange at *; omega)]; exact hgy rfl
  have hbits : GrindCheck.bitsOf st1.data = 7 := by
    unfold GrindCheck.bitsOf; rw [show st1.data.regs.get64 .rsi = _ from reg_of hm1 hsi]; rfl
  have hdf : st1.data.df = false := hdf1.trans (hB.b.df.trans hpre.stk.df)
  refine call_leaf hpc1 hgr (grindPre hpre hM1 hg1 hdi1 hsp1 hdf (by rw [hbits]; decide))
    fun st2 hpc2 hsp2 hq => .done _ (.inr ⟨hl, hj1, hj, y, ?_⟩)
  obtain ⟨hax, hok2, hxc, hsv⟩ := grindStep hpre hM1 hg1 hdi1 hsp1 hdf hbits (by decide) hq
  refine ⟨hpc2, ptb_call hpre hB.b hf1 hk1 hsp1 hdf1 (hcs1 .r14 rfl) hxc (fun _ h => h) hsv hsp2,
    by rw [hB.run, hy]; rfl, by rw [hax]; exact (lift_word _ y).symm, fun e he => RVKc.grind_ne (lift_err he),
    hB.regs.call hcs1 hsv.1 (lvW_call hpre hB.regs.2.2.2.2 hf1 hxc fun _ h => h), fun y' hy' => ?_⟩
  obtain ⟨h1, h2⟩ := lift_ok hy'
  rw [h2]
  exact ⟨(hok2 _ h1).1, fun h => absurd h (by decide)⟩

theorem s60 {k : Nat} (hp : Placed code k) (hsk : Spec (Labels.label sksL) SkipSamples.Pre RVSkipS.Post2)
    {m : MachineData} (hpre : Pre m) {c : Cfg} {l j : Nat} {st : MachineState} (hB6 : B60 k m c l j st) :
    Eventually stepX (fun st' => At189 k m c st' ∨ A65 k m c l j st') st := by
  obtain ⟨hl, hj1, hj, y, hB⟩ := hB6
  have hwf := E1_wf hpre hB.b.ko (Host.addrOf (k + 65)).toBitVec
  have hm := E1_match hB.b (Host.addrOf (k + 65)).toBitVec
  have hok := c60
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨herr, hcall⟩, hsi⟩ := hok
  refine walk_then hp w60 hwf (by walk_ret) hB.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ =>
    .done _ (.inl (errLeaf hpre hB hm1 herr hpc1 hc1.1)), fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  obtain ⟨y', hy'⟩ := back_ok hB hc1.1
  obtain ⟨hMy, -⟩ := hB.ok y' hy'
  obtain ⟨hf1, hk1, hdi1, hsp1, hdf1⟩ := callFacts hpre hB.b hm1 hcall
  have hcs1 := hm1.calleeSaved (by simp only [callOk, Bool.and_eq_true] at hcall; exact hcall.2)
  have hM1 := hMy.slot hpre hf1 hk1
  have hc : SkipSamples.cntOf st1.data = 2 := by
    unfold SkipSamples.cntOf; rw [show st1.data.regs.get64 .rsi = _ from reg_of hm1 hsi]; rfl
  refine call_leaf hpc1 hsk (sksPre hpre hM1 hdi1 hsp1 (hdf1.trans (hB.b.df.trans hpre.stk.df)))
    fun st2 hpc2 hsp2 hq => .done _ (.inr ⟨hl, hj1, hj, sks 2 y', ?_⟩)
  obtain ⟨hM2, hg2, hxc, hsv⟩ := sksStep hpre hM1 hdi1 hsp1 hc (by decide) hq
  exact ⟨hpc2, ptb_call hpre hB.b hf1 hk1 hsp1 hdf1 (hcs1 .r14 rfl) hxc (fun _ h => h) hsv hsp2,
    by rw [hB.run, hy']; rfl, hB.regs.call hcs1 hsv.1 (lvW_call hpre hB.regs.2.2.2.2 hf1 hxc fun _ h => h), hM2,
    hg2⟩

end

end X86.Pilot.RV2
