/-
  Rv64mcFaithful.ProofF.Keccak.NextWeights

  **`verify_layer`'s `from_iter` meets `NextWeightsC`** over any program holding its template, on the image's
  allocator, from the contracts of `allocate_first_fit`, `halt` and `clmul` (`total`). The run: the prologue, the
  range's length (`cnt_eq`), no capacity overflow (`ovf_zero`); an empty range to the exit with the dangling buffer;
  otherwise the allocation (`alloc_entry`), whose `Err` halts only without room for `nwP`, and whose `Ok` hands over
  to `mid` at label 51 with `C102`.

  ## Main results

  * `total`
-/

import Rv64mcFaithful.ProofF.Keccak.NextWeights.Mid
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs

namespace Rv64mc.ProofF.Keccak.NextWeights

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Spec.Field
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffPre AffPost AffW)
open Rv64mc.ProofF.Keccak.Callees (ClmulC)
open Rv64mc.GenF.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter (Link tmpl)

-- three executor runs: the prologue to the allocation, its two outcomes, and the hand-off to `mid`
set_option maxHeartbeats 1400000 in
-- the register files of the runs carry the range's length as the code computes it
set_option maxRecDepth 20000 in
-- one rewrite list for every goal a run leaves, each goal using part of it
set_option linter.unusedSimpArgs false in
set_option rv_sym.heap true in
/-- **`verify_layer`'s `from_iter` is total**, with 176 bytes of frame above `clmul`'s need. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i needC need : Nat} {L : Link} (hae : env.alloc = AllocEnv.image)
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (haff : AffSpecT env p L.allocateFirstFit.idx) (hhalt : HaltH env p L.halt.idx)
    (hC : ClmulC env p L.clmul.idx needC) (hn : 176 + needC ≤ need) : NextWeightsC env p i need := by
  intro ws zs zbs s e live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, hH⟩, hal⟩, hW⟩ := hpre
  obtain ⟨rfl, hslot, hit, ⟨hwsS, hws, hwsA⟩, ⟨hVS, hzV, hzbs, hz64⟩, hs, hs64, he, he1600⟩ := hP
  obtain ⟨g, hA0, -, hτ⟩ := hH
  subst hsp hra
  have htop : env.stackLimit.toNat ≤ (regs .x2).toNat := by omega
  have hlive : ∀ b ∈ live, env.alloc.bottom ≤ b.addr ∧ b.stop ≤ env.alloc.top := fun b hb => by
    have := hA0.1.2.2.1.block b hb; rw [hA0.1.1, hA0.1.2.1] at this; exact ⟨this.2.2.2.1, this.2.2.2.2⟩
  have hitw := stable_win hit hW htop hlive
  have hit8 := hit.1
  have hitS : (regs .x11).toNat + 32 ≤ env.stackLimit.toNat ∨ (regs .x2).toNat ≤ (regs .x11).toNat := by
    have := env.layout
    rcases hit.2 with h | ⟨b, hb, h1, h2⟩
    · exact .inr h.1
    · have := hlive b hb; exact .inl (by omega)
  have hi16 : (regs .x11 + 16#64).toNat = (regs .x11).toNat + 16 := toNat_add_ofNat (by omega)
  have hi24 : (regs .x11 + 24#64).toNat = (regs .x11).toNat + 24 := toNat_add_ofNat (by omega)
  have hi8 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
  have ha := haff g.list.holes
  have hR := And.intro (rfl : regs .x2 = regs .x2) (rfl : regs .x1 = regs .x1)
  rv_introT hR
  rv_symTH hp stop [56, 80, 296] with [hL, hD] using [ha]
  all_goals try rw [hD]
  all_goals simp only [hs, he, cnt_eq (s := s) (e := e) hs64 (by omega), shl4 (e - s),
    ovf_zero (show e - s ≤ 1600 by omega)] at hc
  all_goals try simp only [hs, he, cnt_eq (s := s) (e := e) hs64 (by omega), shl4 (e - s),
    ovf_zero (show e - s ≤ 1600 by omega)] at hc_1
  all_goals try simp only [hs, he, cnt_eq (s := s) (e := e) hs64 (by omega), shl4 (e - s),
    ovf_zero (show e - s ≤ 1600 by omega)] at hc_2
  all_goals try simp only [hs, he, cnt_eq (s := s) (e := e) hs64 (by omega), shl4 (e - s),
    ovf_zero (show e - s ≤ 1600 by omega)] at ⊢
  -- the empty range's path into the non-empty one
  · exfalso
    have := congrArg BitVec.toNat hc_2
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc
    simp only [BitVec.toNat_ofNat] at this
    omega
  -- the empty range: the dangling buffer, then the exit
  · have hes : e ≤ s := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc
      omega
    refine exit hp (by omega) hal hW rfl hslot (n := 0) (q := 8#64) (cap := 0) (bs := []) (by omega) hk _ _
      ⟨?_, ?_, ?_, le_refl _, by decide,
      by simp, BufH.nil _, .inl rfl, ⟨g, live, ?_, ⟨fun b hb _ => hb, fun b hb hbl => absurd hb hbl⟩, rfl,
        fun b hb => absurd hb (List.not_mem_nil)⟩, ?_, ?_, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · rfl
    · rfl
    · and_intros <;> (rv_mem; rfl)
    · refine allocAt_keep hA0 (W := fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat)
        ?_ fun a ha => ⟨by have := env.stat_le_stack; omega, by have := env.layout; omega⟩
      rv_frameTH
    · rv_frameTH
      all_goals exact .inl ⟨by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
        by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega⟩
    · rv_staticTH
    · simp only [MachineState.code_setMem]
  · refine holes_of_alloc hae (allocAt_keep hA0
      (W := fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat) ?_ ?_)
    · rv_frameTH
    · intro a ha
      have := env.stat_le_stack
      have := env.layout
      exact ⟨by omega, by omega⟩
  · have hHO := holesOk_of_canon hA0.1.2.2.1
    rw [hA0.1.1, hA0.1.2.1] at hHO
    exact hHO.1
  · have hHO := holesOk_of_canon hA0.1.2.2.1
    exact hHO.2
  · exact ⟨1, rfl⟩
  · simp only [BitVec.toNat_ofNat]; omega
  · rv_symTH hp stop [82] with [hL]
    have hes : s < e := by
      by_contra h
      apply hc
      rw [show e - s = 0 by omega]
    have hP : nwP s e = alignSize (16 * (e - s)) := by unfold nwP; simp [hes]
    have h16 : (BitVec.ofNat 64 (16 * (e - s))).toNat = 16 * (e - s) := by
      rw [BitVec.toNat_ofNat]; omega
    simp only [hs, he, hD, cnt_eq (s := s) (e := e) hs64 (by omega), shl4 (e - s), h16,
      show (8#64 : Word).toNat = 8 from rfl] at hret1_16
    have w0 : (regs .x2 + 18446744073709551488#64).toNat = (regs .x2).toNat - 128 :=
      toNat_neg (k := 128) rfl (by omega)
    have w8 : (regs .x2 + 18446744073709551496#64).toNat = (regs .x2).toNat - 128 + 8 :=
      by rw [toNat_neg (k := 120) rfl (by omega)]; omega
    have w16 : (regs .x2 + 18446744073709551504#64).toNat = (regs .x2).toNat - 128 + 16 :=
      by rw [toNat_neg (k := 112) rfl (by omega)]; omega
    rw [w0] at hret1_16
    rcases hff : firstFit g.list.holes (alignSize (16 * (e - s))) 8 with _ | ⟨P, hs'⟩ <;>
      simp only [hff] at hret1_16
    · -- `Err`: no room for the buffer, `halt`
      have hnone : galloc g (16 * (e - s)) 8 = none := by
        unfold galloc LHeap.alloc HoleList.allocate; rw [hff]; rfl
      have hnr := galloc_none_not_room hA0.1 hτ ⟨1, rfl⟩ hnone
      rw [← hP] at hnr
      replace hstop : ∀ fr st r' m', r' .x10 = 2 → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
          Q ⟨fr :: st, r', m'⟩ := fun fr st r' m' h2 hacc => hstop fr st r' m' ⟨h2, hnr⟩ hacc
      have hz : m1.getMem (regs .x2 + 18446744073709551496#64) = 0#64 :=
        BitVec.eq_of_toNat_eq (by rw [← memNat_word w8]; exact hret1_16.1)
      rv_symTH hp with [hL, hz] using [hhalt]
      all_goals exact absurd hz hc_3
    · -- `Ok`: the buffer, `used` raised, into the loop
      have hz : m1.getMem (regs .x2 + 18446744073709551496#64) = 8#64 :=
        BitVec.eq_of_toNat_eq (by rw [← memNat_word w8]; exact hret1_16.2.1)
      rv_symTH hp stop [128, 296] with [hL, hz]
      · exact absurd (hz.symm.trans hc) (by decide)
      · exfalso
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc
        omega
      obtain ⟨hAS, hPR, hfresh, hhi⟩ := alloc_entry hae hA0 hτ
        (by rv_frameTH) hret1_14
        (by rv_mem; rw [w0]; omega) (by rv_mem; rw [w0]; omega) (by rv_mem; rw [hD]; rfl) hff hret1_16.2.2.2
        (s16 := regs .x2 + 18446744073709551504#64) (by rw [← memNat_word w16]; exact hret1_16.2.2.1)
      have hP0 : (m1.getMem (regs .x2 + 18446744073709551488#64)).toNat = P := by
        rw [← memNat_word w0]; exact hret1_16.1
      have hn0 : 0 < e - s := by omega
      rw [alignSize_16 hn0, ← hP0] at hAS hPR hfresh
      rw [alignSize_16 hn0] at hP
      have hBk := hAS.1.2.2.1.block _ (List.mem_cons_self ..)
      rw [hAS.1.1, hAS.1.2.1] at hBk
      simp only [Hole.stop] at hBk
      obtain ⟨Zp, hV8, hV16, hZst, hzs⟩ := zs_facts (top := regs .x2) hA0.1.2.2.1 hzV hzbs (by simp; omega)
      rw [List.length_map] at hV16 hZst
      have hm1 := wr_m1 hae (top := regs .x2) hA0
        (by rv_frameTH) hret1_14
        (by rv_mem; rw [w0]; omega) (by rv_mem; rw [hD]; rfl)
      have kS := fun (a : Word) (h1 : (regs .x2).toNat - 176 ≤ a.toNat) (h2 : a.toNat < (regs .x2).toNat)
          (h3 : a.toNat < (regs .x2).toNat - 128 ∨ (regs .x2).toNat - 104 ≤ a.toNat) =>
        hret1_14 a (by
          have := env.layout
          have := env.stat_le_stack
          have hb := hA0.1.1
          have ht := hA0.1.2.1
          simp only [AffW, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
          rintro (h | h | h | h | ⟨g0, hg0, hgm⟩)
          · subst h; rw [w0] at h1 h2 h3; omega
          · have := congrArg BitVec.toNat h
            rw [BitVec.toNat_add, w0, show (8 : Word).toNat = 8 from rfl] at this
            omega
          · have := congrArg BitVec.toNat h
            rw [BitVec.toNat_add, w0, show (16 : Word).toNat = 16 from rfl] at this
            omega
          · rw [hD] at h
            have e' : a.toNat = 2684362776 := by rw [h]; rfl
            have hss := env.stat_le_stack
            rw [hae] at hss
            simp only [AllocEnv.image] at hss
            omega
          · have hk := hA0.1.2.2.1.hole g0 hg0
            rw [hb, ht] at hk
            simp only [Hole.Mem, Hole.stop] at hgm hk
            omega)
      refine mid (h1 := ⟨{ g.list with holes := hs' }, g.used + 16 * (e - s)⟩) hp hL hC (by omega) hal hW rfl hslot
        hlive hit hwsS hws hwsA hVS hV8 hV16 hZst hzs hz64 hes
        he1600 ⟨hBk.2.2.2.1, by omega, Nat.mod_eq_zero_of_dvd hBk.2.1⟩ (by rw [hP]; exact hPR) hfresh hk _ _
        ⟨by rv_mem; rfl, ?_, by rv_mem; rfl, by rv_mem; rfl, by rv_mem; rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rv_mem; rw [show s + (e - s) = e by omega]
      · have hss := env.stat_le_stack
        rw [hae] at hss
        simp only [AllocEnv.image] at hss
        unfold Sl
        and_intros
        all_goals rv_mem
        all_goals rfl
      · rv_frameTH
        · refine .inr (.inr (.inl ?_))
          rw [hae]; exact ⟨by decide, by decide⟩
        all_goals exact .inl ⟨by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
          by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega⟩
      · refine allocAt_keep hAS (W := fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat) ?_
          fun a ha => ⟨by have := env.stat_le_stack; omega, by have := env.layout; omega⟩
        rv_frameTH
      · rv_staticTH
      · simp only [MachineState.code_setMem]; rw [hret1_17]; simp only [MachineState.code_setMem]
  · exfalso
    exact hc trivial

end Rv64mc.ProofF.Keccak.NextWeights

/-- info: 'Rv64mc.ProofF.Keccak.NextWeights.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.NextWeights.total
