/-
  LeanVM.Guest.CoreMode.Fn.open_stacked.Sound

  `open_stacked`'s own residual families, sound (`CoreMode/FnReg.lean`): its rate values pinned on its returning
  paths (`valExpB_sound`), its table read at its rate selector (`topSels_sound`); its divisors, nonzero where the
  lane count's statements hold (`osLanes_ne_zero`).
-/

module

import LeanVM.Guest.EndExecCoreRes
import LeanVM.Guest.CoreMode.Fam.ResF
import LeanVM.Guest.CoreMode.Fam.ResExpC
public import LeanVM.Guest.CoreMode.Fn.open_stacked.Fam
public import LeanVM.Guest.CoreMode.Fn.open_stacked.Data
import LeanVM.Guest.CoreMode.Fam.MonoChain
import LeanVM.Guest.B1.Whir.DataAll
import LeanVM.Guest.B1.Whir.FactsSound
import LeanVM.Guest.B1.Whir.LanePin
public import LeanVM.Guest.EndExecCoreFn
import LeanVM.Guest.EndExecW
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.B1.Whir.Flatness
import Clean.Circuit.Basic
import Std.Tactic.BVDecide.Normalize.Prop
import LeanVM.Guest.Exec

namespace LeanVM.Guest.CoreMode.Own.open_stacked

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.EndExec

public section

section

variable {σ : Val} {rd : Reader} {fn : Fn} {es : List Ev} {vs : List V}

theorem expFam_holds (hw : walk σ fn.body = .ret es vs) (hh : ∀ e ∈ es, e.Holds rd σ) {r : CRes}
    (h : expFam fn r = true) : r.Holds σ := by
  unfold expFam at h
  split at h
  · simp only [Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨e, -, he, hσ⟩ := valExpB_sound hw hh
      ((Bool.or_eq_true_iff.mp h.2).elim (fun h2 ↦ by rw [valExpB, h2, Bool.or_true]) id)
    exact ltF_of_pow h.1 he hσ
  · cases h

theorem selPt_sound (hw : walk σ fn.body = .ret es vs) {B J o : ℕ} {cs : List CCell} (h : selPt fn B J o cs = true) :
    ∃ e, σ (V.n J) = ofK (addressOfIndex e) ∧ (⟨[(B, 1)], o + e⟩ : CCell) ∈ cs := by
  unfold selPt at h
  obtain ⟨p, hp, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hJ, -⟩, hall⟩ := h
  obtain ⟨e, he, hσ⟩ := topSels_sound hw (show (p.1, p.2) ∈ Res.topSels fn.body from hp)
  rw [hJ] at hσ
  exact ⟨e, hσ, by simpa using hall e he⟩

theorem selPts_holds (hw : walk σ fn.body = .ret es vs) {r : CRes} (h : selPts fn r = true) : r.Holds σ := by
  unfold selPts at h
  split at h
  · rename_i a b o cs
    rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨e, he, hm⟩ := selPt_sound hw h
      refine ⟨_, hm, ?_⟩
      simp only [CCell.addrW, CCell.valW, prodW, vw, pow_one, mul_one, he]
      rw [mul_assoc, Exec.ofK_gpow_mul, Nat.add_comm e o]
    · obtain ⟨e, he, hm⟩ := selPt_sound hw h
      refine ⟨_, hm, ?_⟩
      simp only [CCell.addrW, CCell.valW, prodW, vw, pow_one, mul_one, he]
      rw [← Exec.ofK_gpow_mul o e]
      ring_nf
  · cases h

end

/-- **Its families** (`expFam_holds`, `selPts_holds`), on its honest instances' returning paths. -/
theorem fams_ok : ∀ c ∈ fams, OwnOk c := by
  intro c hc r hr I hI σ bufs kids ht fn hf x hx
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hc
  obtain ⟨args, rets, hv⟩ := inst_valid' hr hI ht
  obtain ⟨fn', hfn', -, es, vs, hw, -, hh, -⟩ := hv
  obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hfn')
  simp only [Bool.or_eq_true] at hx
  rcases hx with hx | hx
  · exact expFam_holds hw hh hx
  · exact selPts_holds hw hx

/-- `g_total` and the last `spread` are nonzero at an honest instance of the arm `m`: its body
holds there, the lane count's statements with it. -/
theorem nzVal_arm {m : ℕ} (hm : m < B1.Whir.ligNSizes) :
    NzVal (B1.openStackedName m) (.n B1.Whir.osGTotal) ∧
      NzVal (B1.openStackedName m) (.n (B1.Whir.osSpread (B1.Whir.osCfg m))) := by
  have key : ∀ r : PRef, r.Ok → ∀ I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, ∀ σ bufs kids,
      I.t = .node (B1.openStackedName m) σ bufs kids →
      σ (.n B1.Whir.osGTotal) ≠ 0 ∧ σ (.n (B1.Whir.osSpread (B1.Whir.osCfg m))) ≠ 0 := by
    intro r hr I hI σ bufs kids ht
    obtain ⟨args, rets, hv⟩ := inst_valid' hr hI ht
    obtain ⟨fn, hfn, -, hbody⟩ := B1.Whir.osData_all m hm
    obtain ⟨-, hb⟩ := LeanVM.Guest.Res.holds_of_valid hr.fs_pos hv hfn
    rw [hbody, B1.Whir.osBody_eq, B1.Whir.holdsList_flat_ret _ (B1.Whir.osBodyA_flat _)] at hb
    obtain ⟨hA, -⟩ := hb
    simp only [B1.Whir.osBodyA, B1.Whir.allOk_append] at hA
    obtain ⟨hH, -⟩ := hA
    obtain ⟨h1, h2⟩ := B1.Whir.osHead_lanes hH
    exact B1.Whir.osLanes_ne_zero h1 h2
  exact ⟨fun r hr I hI σ bufs kids ht ↦ (key r hr I hI σ bufs kids ht).1,
    fun r hr I hI σ bufs kids ht ↦ (key r hr I hI σ bufs kids ht).2⟩

/-- **Its divisors, nonzero.** -/
theorem nzs_ok : ∀ c ∈ nzs, NzOk c := by
  have hn : nzs = (List.range B1.Whir.ligNSizes).flatMap fun m ↦
      [(B1.openStackedName m, V.n B1.Whir.osGTotal),
        (B1.openStackedName m, V.n (B1.Whir.osSpread (B1.Whir.osCfg m)))] := by
    decide +kernel
  intro c hc
  rw [hn] at hc
  obtain ⟨m, hm, hc⟩ := List.mem_flatMap.mp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact (nzVal_arm (List.mem_range.mp hm)).1
  · exact (nzVal_arm (List.mem_range.mp hm)).2

end

end LeanVM.Guest.CoreMode.Own.open_stacked
