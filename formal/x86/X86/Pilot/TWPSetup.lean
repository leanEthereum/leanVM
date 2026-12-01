module

public import X86.Pilot.TWPCall
public meta import X86.Code.F.Table_write_pairs_5f5a922d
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
open X86.Code.F.Table_write_pairs_5f5a922d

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
variable [AllocModel] [XHostV]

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

end

end

end X86.Pilot.TWP
