module

public import X86.Pilot.PSumFreeKit
public meta import X86.Code.F.Sumcheck_product_sumcheck_79cce789
public meta import X86.Sym

/-!
# `sumcheck::product_sumcheck`: the old blocks freed (195 to 199, 214 to 218)

`w195` (`w214`): `a`'s (`b`'s) capacity zero, nothing; else `free` of its block (`freeCall`, by `afterFree`). The
cuts after keep the other vectors (`Mem.perm` puts `b` first).
-/

namespace X86.Pilot.PSumFree

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.PSum X86.Pilot.PSumDefs X86.Pilot.PSumCuts X86.Pilot.PSumKit X86.Pilot.PSumKeep
  X86.Pilot.PSumStep X86.Pilot.PSumSmp X86.Pilot.PSumFreeKit X86.Pilot.PSumWalks X86.Code.F.Sumcheck_product_sumcheck_79cce789
open X86.Pilot.ADCallees (blkR)

@[expose] public section

section
variable [AllocModel]

omit [AllocModel] in
theorem _root_.X86.Pilot.PSumCuts.Mem.perm [XHostV] [AllocModel] {m : MachineData} {d : DataMem}
    {vs vs' : List (BitVec 64)} (h : Mem m d vs) (hp : vs.Perm vs') : Mem m d vs' := by
  refine ⟨fun v hv => h.vec v (hp.mem_iff.mpr hv), h.ps, ?_, fun v hv => h.nb v (hp.mem_iff.mpr hv), h.ground, h.n4⟩
  exact (List.Perm.pairwise_iff (fun h hy hx => (h hx hy).symm) ((hp.map _).append_left _)).mp h.sep

variable [XHostV]

/-- A walk's writes in region 0 below 16 are below the body's RSP. -/
theorem blw_r0 {m : MachineData} (hpre : Pre m) {lo hi : Nat} (h : lo ≤ hi) (h16 : hi ≤ 16) {q : BitVec 64}
    (hq : InRange (r0 m + BitVec.ofNat 64 lo) (hi - lo) q) : Blw m q := by
  obtain ⟨hsp, hhi, -, hr, hs, -, -⟩ := geo hpre
  have hk : KS = 856 := rfl
  have hw : (W KS m).toNat = (rspOf m).toNat - (stack + KS) := hs
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega), hr]; omega), toNat_add_ofNat _ _ (by omega), hr] at hq
  rw [Blw, inRange_iff (by rw [hw]; omega), hw]
  omega

/-- **No block**: nothing written. -/
theorem freeSkip {m : MachineData} (hpre : Pre m) {st : MachineState} {d : DataMem} {v0 : BitVec 64}
    {vs : List (BitVec 64)} (bd : Body m st) (hmem : Mem m st.data.dmem (v0 :: vs)) (hvs : ∀ v ∈ vs, v ∈ hd5 m)
    (hsv : sV m ∈ vs) (hd : d = st.data.dmem) : FreeOut m st.data.dmem d vs := by
  subst hd
  exact afterFree hpre bd hmem hvs hsv (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ h => h

/-- **`free` of `v0`'s block**, called from the body (RSP 8 below `B`) after a walk below it. -/
theorem freeCall {k i : Nat} {env : Env} (hfree : Spec (Labels.label "free") FreePre FreePost) {m : MachineData}
    (hpre : Pre m) {st st2 : MachineState} {v0 : BitVec 64} {vs : List (BitVec 64)} (bd : Body m st)
    (hmem : Mem m st.data.dmem (v0 :: vs)) (hvs : ∀ v ∈ vs, v ∈ hd5 m) (hsv : sV m ∈ vs)
    (hc : capAt st.data.dmem v0 ≠ 0) (hf2 : SameOutside st.data.dmem st2.data.dmem (Blw m))
    (hk2 : Kept st.data.dmem st2.data.dmem) (hsp2 : rspOf st2.data = r0 m + BitVec.ofNat 64 8)
    (hdf2 : st2.data.df = st.data.df) (hdi : reg st2.data .rdi = ptrAt st.data.dmem v0)
    (hpc : Stop.Ok env k st2 (.call "free" i)) {R : MachineState → Prop}
    (cont : ∀ st3 : MachineState, st3.pc = Host.addrOf (k + i) → rspOf st3.data = B m → st3.data.df = m.df →
      (∀ r, calleeSaved r = true → reg st3.data r = reg st2.data r) → FreeOut m st.data.dmem st3.data.dmem vs →
      Eventually stepX R st3) : Eventually stepX R st2 := by
  obtain ⟨hsp0, hhi, -, hr0, hs0, hsz0, -⟩ := geo hpre
  have hK : KS = 856 := rfl
  have hv0 := hmem.vec v0 (List.mem_cons_self ..)
  obtain ⟨-, hlv0, hM0, hN0, hG0, -⟩ := hv0.own hc
  have hR0 : blkR st.data.dmem v0 16 = (ptrAt st.data.dmem v0, capAt st.data.dmem v0 * 16) := by
    simp only [blkR, blkAt, hc, ↓reduceIte]
  have hSB : Apart (Stack m).1 (Stack m).2 (ptrAt st.data.dmem v0) (capAt st.data.dmem v0 * 16) := by
    have h := (List.pairwise_append.mp hmem.sep).2.2 (Stack m) (by simp [wrL]) _
      (List.mem_map_of_mem (List.mem_cons_self ..))
    rw [hR0] at h
    exact h (by simp [Stack]) (by have := hv0.capOk; omega)
  have hSG := hpre.sG
  unfold Apart at hSG
  rw [hs0, hsz0] at hSG
  unfold Apart at hSB
  rw [hs0, hsz0] at hSB
  have hs2 : (rspOf st2.data).toNat = (rspOf m).toNat - 208 := by
    rw [hsp2, toNat_add_ofNat _ _ (by omega), hr0]; omega
  have hwin : (win st2.data).toNat = (rspOf m).toNat - 208 - stack := by
    unfold win; rw [toNat_below (by omega), hs2]
  have hl2 : ∀ q, live st2.data.dmem q = live st.data.dmem q := (inStk_blw hpre).live hpre hf2
  have hb := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hb hN0
  have hP : FreePre st2.data := by
    refine ⟨⟨by omega, stack_part hpre ((stack_ok hpre bd).1.of_kept hk2) (by rw [hwin, hs0]; omega)
      (by rw [hwin, hs0, hsz0]; omega), by unfold NoWrap; omega, ?_, by rw [hdf2, bd.df]; exact hpre.df⟩,
      .inr ⟨capAt st.data.dmem v0 * 16, ?_⟩⟩
    · unfold Apart; rw [hwin]; omega
    · rw [hdi]
      exact ⟨(hl2 _).trans hlv0, hM0.of_kept hk2, hN0, hG0, by unfold Apart; rw [hwin]; omega⟩
  have hnz : reg st2.data .rdi ≠ 0 := by rw [hdi]; exact (hv0.own hc).1
  refine call_leaf hpc hfree hP fun st3 hpc3 hsp3 hq => ?_
  have e := hq.2 (capAt st.data.dmem v0 * 16) (by rw [hdi, hl2]; exact hlv0) hnz
  rw [hdi] at e
  obtain ⟨-, -, hlo, hfr3, hcs3, hko3, hdf3⟩ := e
  refine cont st3 hpc3 (by rw [hsp3, hsp2, b_r0, BitVec.add_assoc]; rfl) (hdf3.trans (hdf2.trans bd.df)) hcs3 ?_
  refine afterFree hpre bd hmem hvs hsv ((hf2.trans hfr3).mono fun q h => ?_) (fun q hq => ?_) fun q hq hs => ?_
  · rw [hR0]
    rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · refine .inl ?_
      have hw : (W KS m).toNat = (rspOf m).toNat - (stack + KS) := hs0
      rw [Blw, inRange_iff (by rw [hw]; omega), hw]
      rw [inRange_iff (by rw [hwin]; omega), hwin] at h
      omega
  · rw [hR0] at hq
    exact (hlo q (hq (by have := hv0.capOk; omega))).trans (hl2 q)
  · rw [hR0] at hq
    exact hko3 q hq (hk2 q hs)

end

end

end X86.Pilot.PSumFree
