module

public import X86.Pilot.DRdLoop
public import X86.Pilot.ADCallPre

/-!
# `round`'s first phase: what `absorb` and `keccak_f` keep

Until `messages.reserve`, `round` writes only the state's 232 bytes and the stack below the return address (`P1`). From
a call site 8 above the frame (`B m + 8`), `absorb`'s precondition holds (`ab_pre`), its frame lies in the state and the
stack below the frame's 8 (`ab_frame`), and its result is the model's step (`ADAbsorb.absorb_fs`).
-/

namespace X86.Pilot.DRd

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)

@[expose] public section

section
variable [XHostV] [AllocModel] {K : Nat} {m : MachineData}

/-- **The first phase's frame**: only the state and the stack below the return address differ from the entry. -/
def P1 (K : Nat) (m : MachineData) (d : DataMem) : Prop :=
  SameOutside m.dmem d (fun q => InRange (selfOf m) 232 q ∨ InRange (W K m) (stack + K) q)

/-- The state, the stack window and the round constants, as numbers. -/
theorem p1_geo (hpre : Pre K m) :
    (selfOf m).toNat + 232 ≤ 2 ^ 64 ∧ (W K m).toNat + (stack + K + 8) ≤ 2 ^ 64 ∧
      (KeccakF.tbl KeccakF.rcL).toNat + 192 ≤ 2 ^ 64 ∧
      ((selfOf m).toNat + 232 ≤ (W K m).toNat ∨ (W K m).toNat + (stack + K + 8) ≤ (selfOf m).toNat) ∧
      ((KeccakF.tbl KeccakF.rcL).toNat + 192 ≤ (selfOf m).toNat ∨
        (selfOf m).toNat + 232 ≤ (KeccakF.tbl KeccakF.rcL).toNat) ∧
      ((KeccakF.tbl KeccakF.rcL).toNat + 192 ≤ (W K m).toNat ∨
        (W K m).toNat + (stack + K + 8) ≤ (KeccakF.tbl KeccakF.rcL).toNat) := by
  have hL := lay0 hpre
  lay_ap hL 0 5 as a05
  have hs := hpre.rd.sNw
  have hW := hpre.rd.stk.wNw
  have hr := hpre.rcNw
  have hrs : Apart (KeccakF.tbl KeccakF.rcL) 192 (selfOf m) 232 :=
    ADEqT.apart_img rcSize (by decide) (by decide) hpre.rd.imgSep (r := (selfOf m, 232)) (by simp) hs
      (by show 0 < 232; decide)
  have hrw : Apart (KeccakF.tbl KeccakF.rcL) 192 (W K m) (stack + K + 8) :=
    ADEqT.apart_img rcSize (by decide) (by decide) hpre.rd.imgSep (r := (W K m, stack + K + 8)) (by simp) hW
      (by show 0 < stack + K + 8; omega)
  have := a05 (by decide) (by omega)
  unfold NoWrap at hs hW hr
  unfold Apart at this hrs hrw
  exact ⟨hs, hW, hr, this, hrs, hrw⟩

/-- The round constants at any machine of the first phase. -/
theorem p1_rc (hpre : Pre K m) {d : DataMem} (h : P1 K m d) : BytesAt d (KeccakF.tbl KeccakF.rcL) KeccakF.rcBytes := by
  obtain ⟨s0, w0, r0, sw, rs, rw⟩ := p1_geo hpre
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  refine hpre.rd.rcAt.of_sameOutside h fun i hi => ?_
  rw [KeccakF.rcBytes_length] at hi
  rintro (hq | hq)
  · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hq; omega
  · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hq; omega

/-- **`absorb`'s precondition** from a call site 8 above the frame. -/
theorem ab_pre (hpre : Pre K m) {d : MachineData} (hsp : rspOf d = B m + BitVec.ofNat 64 8)
    (hdi : reg d .rdi = selfOf m) (hk : Kept m.dmem d.dmem) (hP : P1 K m d.dmem)
    (hg : word d.dmem (selfOf m) = 0) (hn : (word d.dmem (selfOf m + BitVec.ofNat 64 224)).toNat ≤ 4) :
    FsAbsorb.Pre d := by
  obtain ⟨s0, w0, r0, sw, rs, rw⟩ := p1_geo hpre
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hS : FsAbsorb.selfOf d = selfOf m := hdi
  have hsp' : (rspOf d).toNat = (B m).toNat + 8 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]
  have hF : (FsAbsorb.F d).toNat = (B m).toNat + 8 - 336 := by
    unfold FsAbsorb.F; rw [toNat_below (by omega), hsp']
  obtain ⟨hFm, hFn⟩ := part_ok hpre.rd.stk.wMap hpre.rd.stk.wNw hk (b := FsAbsorb.F d) (n := 344)
    (by omega) (by omega)
  refine ⟨by rw [hS]; exact hg, by unfold FsAbsorb.nOf; rw [hS]; omega, by rw [hS]; exact hpre.rd.sMap.of_kept hk,
    by rw [hS]; exact hpre.rd.sNw, by omega, hFm, hFn, ?_, p1_rc hpre hP, hpre.rcNw, ?_, ?_⟩
  · rw [hS]; unfold Apart; omega
  · rw [hS]; unfold Apart; omega
  · unfold Apart; omega

/-- **`absorb`'s frame**: the state, and the stack below the frame's 8. -/
theorem ab_frame (hpre : Pre K m) {d : MachineData} (hsp : rspOf d = B m + BitVec.ofNat 64 8)
    (hdi : reg d .rdi = selfOf m) {q : BitVec 64}
    (hq : InRange (FsAbsorb.selfOf d + BitVec.ofNat 64 24) 208 q ∨ InRange (FsAbsorb.F d) 336 q) :
    InRange (selfOf m) 232 q ∨ ((W K m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 32) := by
  obtain ⟨s0, w0, r0, sw, rs, rw⟩ := p1_geo hpre
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hS : FsAbsorb.selfOf d = selfOf m := hdi
  have hsp' : (rspOf d).toNat = (B m).toNat + 8 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]
  have hF : (FsAbsorb.F d).toNat = (B m).toNat + 8 - 336 := by
    unfold FsAbsorb.F; rw [toNat_below (by omega), hsp']
  rcases hq with hq | hq
  · rw [hS, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hq
    left
    rw [inRange_iff (by omega)]
    omega
  · rw [inRange_iff (by omega), hF] at hq
    right
    omega

/-- A frame in the state and the stack below the frame's 8 keeps the first phase. -/
theorem p1_step (hpre : Pre K m) {d d' : DataMem} (h : P1 K m d) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → InRange (selfOf m) 232 q ∨ ((W K m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 32)) :
    P1 K m d' := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  refine (h.trans hf).mono fun q hq => ?_
  rcases hq with hq | hq
  · exact hq
  rcases hX q hq with hq | hq
  · exact .inl hq
  · right
    rw [inRange_iff (by have := hpre.rd.stk.wNw; unfold NoWrap at this; omega)]
    omega

/-- The frame's words miss a frame in the state and the stack below the frame's 8. -/
theorem p1_words (hpre : Pre K m) {X : BitVec 64 → Prop}
    (hX : ∀ q, X q → InRange (selfOf m) 232 q ∨ ((W K m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 32)) :
    ∀ p ∈ ws m, ∀ j < 8, ¬X (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  obtain ⟨s0, w0, r0, sw, rs, rw⟩ := p1_geo hpre
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  intro p hp j hj hx
  have ho : 32 ≤ p.1 ∧ p.1 ≤ 152 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have ha : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (B m).toNat + p.1 + j := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  rcases hX _ hx with hq | hq
  · rw [inRange_iff (by omega), ha] at hq; omega
  · rw [ha] at hq; omega

end

end

end X86.Pilot.DRd
