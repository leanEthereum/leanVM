module

public import ProverAsm.Bus.X64.Rms.Step
public import ProverAsm.Bus.X64.Rms.Exit

/-!
# `round_message_scalar`'s window: a leaf at a panic's call

A panic's cut (`pnc`) has the frame's regions and the call's return slot, 8 bytes below the frame
(region 4, born: outer memory once the stack holds `736` bytes). `to_pnc`: a leaf at a panic's
cut reaches a stop entry (`Exit.p937_step` …).
-/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.FoldWindow (lab)

set_option Elab.async false

public section
variable [Host] {k S R fullPairs index : Nat} {identity : List (Nat × Nat)} {eq : SplitEq}
  {values : Array E} {m0 : MachineData}

/-- **A leaf at a panic's cut**, its return slot 8 bytes below the frame. -/
theorem to_pnc (hI : Inp S R fullPairs identity eq values index m0) (hS : 736 ≤ S) {A : Cut2} {i r : Nat}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : AtR k S m0 A Q g st) (hA0 : A.rs[0]? = some (17, 736)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, 728))
    (hAl : A.labels = labs)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (pnc i r).i))
    {σ : List (Nat × Sym)} (hok : edgeOk2 σ A (pnc i r) 4 Sy dirtyB = true)
    (h106 : σ.lookup 106 = some (.ptr 0 (-8))) :
    AtR k S m0 (pnc i r) (fun _ _ => True) (gOf σ (A.envAt k g st.data)) st' := by
  set env := A.envAt k g st.data
  set g' := gOf σ env
  have h18 : σ.all (fun q => decide (18 ≤ q.1)) = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok; exact hok.1.1.1.1.1.1.1.1
  have low : ∀ j < 18, g' j = g j := fun j hj => by simp only [g', gOf, fixed_sv h18 hj]; rfl
  have hst := stack_facts hI
  have h728 := rsp_sub hI (show 728 ≤ S by omega)
  have b0 : env.base 0 = rspOf m0 - BitVec.ofNat 64 728 := by
    have : env.regions[0]? = some (g 17, 736) := by
      show (A.regions g)[0]? = _
      rw [Cut.regions_get, hA0]; rfl
    rw [Env.base_eq this, hA.fixed.base_eq]
  have e106 : g' 106 = rspOf m0 - BitVec.ofNat 64 736 := by
    simp only [g', gOf, sv, h106, Option.getD_some]
    show env.base 0 + BitVec.ofInt 64 (-8) = _
    rw [b0, show BitVec.ofInt 64 (-8) = -8#64 by decide, ← BitVec.sub_eq_add_neg, BitVec.sub_sub,
      show BitVec.ofNat 64 728 + 8#64 = BitVec.ofNat 64 736 by decide]
  have h736 := rsp_sub hI hS
  have hreg : ∀ _d : MachineData, (pnc i r).regions g' = [(g' 17, 736), (g' 5, 96), (g' 4, 40), (g' 18, 32), (g' 106, 8)] :=
    fun _ => rfl
  have hslot : ∀ j < 8, scratchRet m0 S (g' 106 + BitVec.ofNat 64 j) := fun j hj => by
    rw [scratchRet_iff hI, e106, toNat_add_ofNat _ _ (by rw [h736]; omega), h736]; omega
  have hfr : Fresh2 m0 st'.data (Out S m0) (pnc i r) g' 4 := by
    intro r' hr' b n hb
    rw [hreg st'.data] at hb
    have hr4 : r' = 4 := by
      by_contra h
      rw [List.getElem?_eq_none (by simp; omega)] at hb; cases hb
    subst hr4
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hsn : (g' 106).toNat = (rspOf m0).toNat - 736 := by rw [e106, h736]
    refine ⟨fun j hj => hk _ ?_, by unfold NoWrap; omega, fun r2 b2 n2 hne hb2 _ => ?_,
      fun h => (h (by simp [pnc])).elim, fun _ j hj => .inl ?_⟩
    · have := hI.stack.2.2 (S - 736 + j) (by omega)
      rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 736 + j) =
          g' 106 + BitVec.ofNat 64 j from by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by rw [rsp_sub hI le_rfl]; omega), toNat_add_ofNat _ _ (by omega), hsn,
          rsp_sub hI le_rfl]
        omega] at this
    · rw [hreg st'.data] at hb2
      match r2, hb2 with
      | 0, hb2 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        left; rw [hsn, low 17 (by decide), hA.fixed.base_eq, h728]; omega
      | 1, hb2 =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        rw [low 5 (by decide), show (5 : Nat) = Reg64.rdi.idx from rfl, hA.fixed.regs,
          show m0.regs.get64 Reg64.rdi = reg m0 .rdi from rfl]
        have ho := hI.msgOff.2
        rcases ho with h | h
        · right; rw [hsn]; rw [rsp_sub hI le_rfl] at h; omega
        · left; rw [hsn]; rw [rsp_sub hI le_rfl] at h; omega
      | 2, hb2 =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        rw [low 4 (by decide), show (4 : Nat) = Reg64.rsi.idx from rfl, hA.fixed.regs]
        have hob := hI.obj (reg m0 .rsi, 40) (by simp [objs])
        exact (obj_apart hob (by simp) (by decide) (.inl hslot)).symm
      | 3, hb2 =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        have hl : g' 18 = lab nibL := by
          have := lab_next hA hAl rfl hok st'.data
          have e3 : ((pnc i r).envAt k g' st'.data).base 3 = g' 18 :=
            Env.base_eq (n := 32) (by show ((pnc i r).regions g')[3]? = _; rw [hreg st'.data]; rfl)
          rw [← e3, this]
        rw [hl]
        have hb : Apart (lab nibL) 32 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := (nib_table hI).1.2.1.2.2
        unfold Apart at hb
        rw [rsp_sub hI le_rfl] at hb
        rcases hb with h | h
        · right; rw [hsn]; omega
        · left; rw [hsn]; omega
      | 4, _ => exact absurd rfl hne
      | n + 5, hb2 => simp at hb2
    · rw [Out_iff hI (by omega), toNat_add_ofNat _ _ (by omega), hsn]; omega
  exact stepF hA hA0 rfl (fun q hq => by rw [hAd q hq]) (by simp [pnc, dirtyB]) (fun a h1 h2 => frame_W hI (by omega) a h1 h2)
    hm hpc hok hfr (fun q hq => by
      simp only [pnc, List.mem_singleton] at hq
      subst hq
      show ((pnc i r).envAt k g' st'.data).base 0 + BitVec.ofInt 64 (-8) =
        ((pnc i r).envAt k g' st'.data).base 4 + BitVec.ofInt 64 0
      rw [Env.base_eq (n := 736) (by show ((pnc i r).regions g')[0]? = _; rw [hreg st'.data]; rfl),
        Env.base_eq (n := 8) (by show ((pnc i r).regions g')[4]? = _; rw [hreg st'.data]; rfl), e106,
        low 17 (by decide), hA.fixed.base_eq, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
        show BitVec.ofInt 64 (-8) = -8#64 by decide, ← BitVec.sub_eq_add_neg, BitVec.sub_sub]
      rfl)
    (fun q hq => by simp [pnc] at hq) trivial

end

end ProverAsm.Bus.X64.Rms
