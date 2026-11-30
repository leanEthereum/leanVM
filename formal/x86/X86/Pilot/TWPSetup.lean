module

public import X86.Pilot.TWPCall
public meta import X86.Code.F.Table_write_pairs
public meta import X86.Sym

/-!
# `write_pairs`: after `dispatch`, to the XOR loop

`w61` zeroes the accumulators; an empty `out` goes to the reduction (`A104`, every accumulated word zero), else to the
loop's head at slot 0 (`H78`), the slots' end in R12 (`step61`). A walk's writes to the stack keep the slots and the
rows (`keepSR`).
-/

namespace X86.Pilot.TWP

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TWPWalks X86.Pilot.DispatchKit
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)
open X86.Code.F.Table_write_pairs

@[expose] public section

/-- `x & x == 0` is `x = 0`. -/
theorem andz (x : BitVec 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = decide (x = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rfl

theorem eqz (x : BitVec 64) : CmpOp.apply .eq .W64 x (BitVec.ofNat 64 0) = decide (x = 0) := by
  simp only [CmpOp.apply, low_W64]
  rfl

theorem accR_mem {p : Reg64 × Nat} (hp : p ∈ accR) : p.1 ∈ [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10] := by
  simp only [accR, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem mem24 {m : MachineData} {q : BitVec 64} : (24, BitVec.ofNat 64 (nT m)) ∈ wsC m q :=
  List.mem_append_right _ List.mem_cons_self

theorem mem32 {m : MachineData} {q : BitVec 64} : (32, q) ∈ wsC m q :=
  List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

section
variable [AllocModel] [XHost]

/-- **Writes to the stack keep the slots and the rows.** -/
theorem keepSR {D : Nat} {X : Ix} {m : MachineData} (h : Pre D X m) {q : BitVec 64} {d0 : DataMem}
    (hq : 0 < nT m → Fresh m.dmem d0 q (64 * nT m)) {d d' : DataMem}
    (hf : SameOutside d d' (fun p => InRange (K D X m) (Z D X + 16) p)) :
    (∀ b < nT m, SlotOk X m q b d → SlotOk X m q b d') ∧ (∀ i < nC m, X.rows m i d → X.rows m i d') := by
  have ho := (nums h).oN
  have hw := h.wNw
  have oK := h.oK
  unfold NoWrap at hw
  unfold Apart at oK
  refine ⟨fun b hb hs w hw' => ?_, fun i hi hr => X.loc m i d d' (fun p hp => hf p fun hk => ?_) hr⟩
  · have hF := hq (by omega)
    have hqn := hF.1
    unfold NoWrap at hqn
    rw [hf.word (a := q + BitVec.ofNat 64 (64 * b + 8 * w)) fun j hj hk => ?_]
    · exact hs w hw'
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hk
      have hin : InRange q (64 * nT m) (q + BitVec.ofNat 64 (64 * b + 8 * w + j)) :=
        (inRange_iff hF.1).mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      have h1 := fresh_none hF hin
      have h2 := mapped_in h.wMap hk
      rw [h1] at h2
      exact absurd h2 (by decide)
  · have := (inRange_iff ho).mp (rows_out ho hp)
    have := (inRange_iff hw).mp hk
    omega

/-- The environment of `w61`. -/
abbrev E61 (m : MachineData) (st : MachineState) (k : Nat) : Env :=
  Env.ofMachine st.data [(B0 m, 352)] (fun _ => 0) (Host.addrOf (k + 104)).toBitVec

/-- What a walk writing `[40, 104)` from `A61` keeps. -/
structure Keep61 (D : Nat) (X : Ix) (m : MachineData) (st : MachineState) (d : DataMem) : Prop where
  stk : SameOutside st.data.dmem d (fun p => InRange (K D X m) (Z D X + 16) p)
  lv : ∀ p, live d p = live st.data.dmem p
  f : SameOutside m.dmem d (FrO D X m)

theorem keep61 {D k : Nat} {X : Ix} {m : MachineData} (h : Pre D X m) {q : BitVec 64} {st : MachineState}
    (hA : A61 D k X m q st) {S : SState} {st1 : MachineState} (hm1 : Match (E61 m st k) S st1.data)
    (hw1 : writesWithin S [(0, 40, 104)] = true) : Keep61 D X m st st1.data.dmem := by
  have hN := nums h
  obtain ⟨b0m, b0n, -, -, -⟩ := reg0 h
  have zR := hN.zR
  have z336 := hN.z336
  have r16 := hN.r16
  have bN := hN.bN
  have kN := hN.kN
  have hwf : (E61 m st k).WF := Env.wf_of ⟨⟨b0m.of_kept hA.cf.kept, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hf : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m + BitVec.ofNat 64 40) (104 - 40)) :=
    hm1.sameOutside_range hwf hw1 (r := 0) (sz := 352) (lo := 40) (hi := 104) rfl (b0n.mono (by decide))
      (by decide)
  have b40 : NoWrap (B0 m + BitVec.ofNat 64 40) 64 := b0n.shift (by decide) (by decide)
  have e40 : (B0 m + BitVec.ofNat 64 40).toNat = (B0 m).toNat + 40 := toNat_add_ofNat _ _ (by omega)
  have inK40 : ∀ p, InRange (B0 m + BitVec.ofNat 64 40) (104 - 40) p → InRange (K D X m) (Z D X) p := fun p hp => by
    have := inN b40 hp
    exact inK h ((inRange_iff (b0n.mono (by decide))).mpr (by omega))
  have hw := h.wNw
  unfold NoWrap at hw
  have inKw : ∀ p, InRange (B0 m + BitVec.ofNat 64 40) (104 - 40) p → InRange (K D X m) (Z D X + 16) p :=
    fun p hp => by
      have := (inRange_iff (by omega)).mp (inK40 p hp)
      exact (inRange_iff hw).mpr (by omega)
  refine ⟨hf.mono inKw, live_eq hf fun i hi hx => ?_, (hA.f.trans hf).mono fun p hp => ?_⟩
  · have hg := h.wG
    have bg := base_nw (self := ‹AllocModel›)
    unfold NoWrap at bg
    unfold Apart at hg
    have := (inRange_iff hw).mp (inKw _ hx)
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega
  · rcases hp with hp | hp
    · exact hp
    · exact .inr (.inl (inK40 p hp))

theorem cf61 {D k : Nat} {X : Ix} {m : MachineData} (h : Pre D X m) {q : BitVec 64} {st : MachineState}
    (hA : A61 D k X m q st) {S : SState} {st1 : MachineState} (hm1 : Match (E61 m st k) S st1.data)
    (hw1 : writesWithin S [(0, 40, 104)] = true) : CallFrame m (B0 m) (wsC m q) st1.data := by
  obtain ⟨b0m, b0n, -, -, -⟩ := reg0 h
  have hwf : (E61 m st k).WF := Env.wf_of ⟨⟨b0m.of_kept hA.cf.kept, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  exact hA.cf.walk hm1 hwf hw1 (r := 0) (sz := 352) rfl rfl fun q hq hne => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    subst hq
    exact absurd rfl hne

/-- An empty `out`: the reduction's cut. -/
theorem toA104z {D k : Nat} {X : Ix} {m : MachineData} (h : Pre D X m) {q : BitVec 64} {st : MachineState}
    (hA : A61 D k X m q st) (hl0 : len m = 0) {st1 : MachineState} (hm1 : Match (E61 m st k) w61.S0 st1.data)
    (hpc1 : st1.pc = Host.addrOf (k + 104)) : A104 D k X m st1 := by
  obtain ⟨b0m, b0n, -, -, -⟩ := reg0 h
  have hwf : (E61 m st k).WF := Env.wf_of ⟨⟨b0m.of_kept hA.cf.kept, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  ok_split w61_ok with d_sp d_k d_sy d_ww d_rg e_sp e_k e_11 e_12 e_z e_ww e_rg
  have hc0 : nC m = 0 := by unfold nC; omega
  have hK := keep61 h hA hm1 d_ww
  have cf1 := cf61 h hA hm1 d_ww
  have hWt := words_walk hm1 hwf (r := 0) (sz := 352) (by rw [d_rg]; rfl) rfl d_sy
  refine ⟨hpc1, (hm1.regs .rsp _ d_sp).trans (eval_ptr rfl 8), fun w hw => ?_, fun i hi => absurd hi (by omega),
    (keepR hm1 d_k (by simp)).trans hA.rbx, (keepR hm1 d_k (by simp)).trans hA.r15,
    (keepR hm1 d_k (by simp)).trans hA.r14,
    ⟨fun w hw => cf1.words w (List.mem_append_left _ hw), cf1.df, cf1.kept⟩,
    fun p hp => (hK.lv p).trans (hA.lv p hp), hK.f⟩
  have e : accV X m w = 0 := by
    unfold accV
    rw [hc0, xsR_self]
  rw [e]
  rcases (show w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact wAt (s := .lit 0) hWt (by simp [accZ])

/-- A nonempty `out`: the loop's head at slot 0. -/
theorem toH78 {D k : Nat} {X : Ix} {m : MachineData} (h : Pre D X m) {q : BitVec 64} {st : MachineState}
    (hA : A61 D k X m q st) (hl1 : 0 < len m) {st1 : MachineState} (hm1 : Match (E61 m st k) w61.S2 st1.data)
    (hpc1 : st1.pc = Host.addrOf (k + 78)) : H78 D k X m q 0 st1 := by
  have hN := nums h
  obtain ⟨b0m, b0n, -, -, -⟩ := reg0 h
  have hk := hA.cf.kept
  have hwf : (E61 m st k).WF := Env.wf_of ⟨⟨b0m.of_kept hk, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  ok_split w61_ok with d_sp d_k d_sy d_ww d_rg e_sp e_k e_11 e_12 e_z e_ww e_rg
  have hq32 : (E61 m st k).load 0 32 8 = q :=
    (load_eq rfl (b0m.of_kept hk) (by decide)).trans (hA.cf.words (32, q) mem32)
  have ht := hN.t1 hl1
  obtain ⟨q0, hF, hlq⟩ := hA.own ht
  have hK := keep61 h hA hm1 e_ww
  obtain ⟨kS, kR⟩ := keepSR h (d0 := st.data.dmem) (fun _ => hF) hK.stk
  refine ⟨hpc1, (hm1.regs .rsp _ e_sp).trans (eval_ptr rfl 8), ht, ?_, ?_, fun p hp => ?_,
    fun b hb => kS b hb (hA.sl b hb), fun i hi => kR i hi (hA.rows i hi),
    (keepR hm1 e_k (by simp)).trans hA.rbx, (keepR hm1 e_k (by simp)).trans hA.r15,
    (keepR hm1 e_k (by simp)).trans hA.r14, cf61 h hA hm1 e_ww, q0,
    ⟨hF.1, hF.2.1, hF.2.2.1.of_kept (hm1.kept hwf), hF.2.2.2⟩, (hK.lv q).trans hlq,
    fun p hp => (hK.lv p).trans (hA.lv p hp), hK.f⟩
  · rw [show reg st1.data .r11 = _ from hm1.regs .r11 _ e_11]
    show (E61 m st k).load 0 32 8 = _
    rw [hq32, Nat.mul_zero, BitVec.add_zero]
  · rw [show reg st1.data .r12 = _ from hm1.regs .r12 _ e_12]
    show BinOp.apply .add .W64 ((E61 m st k).load 0 32 8) ((E61 m st k).regs .r12) = _
    rw [hq32, show (E61 m st k).regs .r12 = _ from hA.r12]
    simp only [BinOp.apply, low_W64, ext_W64]
  · rw [accJ_zero]
    have e := List.all_eq_true.mp (show zeros w61.S2 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10] = true from e_z)
      p.1 (accR_mem hp)
    exact hm1.regs p.1 _ (beq_iff_eq.mp e)

/-- **After `dispatch`, to the loop's head or the reduction.** -/
theorem step61 {D k : Nat} {X : Ix} (hp : Placed code k) {m : MachineData} (h : Pre D X m) {q : BitVec 64}
    {st : MachineState} (hA : A61 D k X m q st) :
    Eventually stepX (fun st' => H78 D k X m q 0 st' ∨ A104 D k X m st') st := by
  have hN := nums h
  obtain ⟨b0m, b0n, -, -, -⟩ := reg0 h
  have hk := hA.cf.kept
  have hwf : (E61 m st k).WF := Env.wf_of ⟨⟨b0m.of_kept hk, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (E61 m st k) T8 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hcap : (E61 m st k).load 0 24 8 = BitVec.ofNat 64 (nT m) :=
    (load_eq rfl (b0m.of_kept hk) (by decide)).trans (hA.cf.words (24, BitVec.ofNat 64 (nT m)) mem24)
  have h13 : (E61 m st k).regs .r13 = reg m .r8 := hA.r13
  refine walk_then hp w61 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inr ?_),
    fun st1 ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inl ?_), trivial⟩
  · have c2 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((E61 m st k).regs .r13) ((E61 m st k).regs .r13))
      (BitVec.ofNat 64 0) = true := hc.2.1
    rw [andz, h13, decide_eq_true_iff] at c2
    exact toA104z h hA (by unfold len; rw [c2]; rfl) hm1 hpc1
  · -- Freeing a zero capacity: refuted.
    exfalso
    have c1 : CmpOp.apply .eq .W64 ((E61 m st k).load 0 24 8) (BitVec.ofNat 64 0) = false := hc.1
    have c2 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((E61 m st k).regs .r13) ((E61 m st k).regs .r13))
      (BitVec.ofNat 64 0) = true := hc.2.1
    rw [andz, h13, decide_eq_true_iff] at c2
    rw [eqz, hcap, decide_eq_false_iff_not] at c1
    have hl0 : len m = 0 := by unfold len; rw [c2]; rfl
    exact c1 (by rw [hN.t0 hl0]; rfl)
  · have c1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((E61 m st k).regs .r13) ((E61 m st k).regs .r13))
      (BitVec.ofNat 64 0) = false := hc.1
    rw [andz, h13, decide_eq_false_iff_not] at c1
    refine toH78 h hA ?_ hm1 hpc1
    unfold len
    refine Nat.pos_of_ne_zero fun e => c1 (BitVec.eq_of_toNat_eq ?_)
    rw [e]
    rfl

end

end

end X86.Pilot.TWP
