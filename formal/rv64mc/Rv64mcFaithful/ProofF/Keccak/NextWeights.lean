/-
  Rv64mcFaithful.ProofF.Keccak.NextWeights

  **`verify_layer`'s `from_iter` meets `NextWeightsC`** over any program holding its template, on the image's
  allocator, from the contracts of `allocate_first_fit`, `halt` and `clmul` (`total`). The run: the prologue, the
  range's length (`cnt_eq`), no capacity overflow (`ovf_zero`); an empty range to the exit with the dangling buffer;
  otherwise the call to the allocator, from whose return `after_alloc` (`NextWeights/AfterAlloc.lean`) goes on.

  ## Main results

  * `total`
-/

import Rv64mcFaithful.ProofF.Keccak.NextWeights.AfterAlloc
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs

namespace Rv64mc.ProofF.Keccak.NextWeights

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Spec.Field
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffPre AffPost AffW)
open Rv64mc.ProofF.Shared.Contracts (ClmulC)
open Rv64mc.GenF.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter (Link tmpl)

-- one executor run: the prologue to the allocator's return, and the empty range to the exit
set_option maxHeartbeats 320000 in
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
  all_goals simp only [hs, he, cnt_eq (s := s) (e := e) hs64 (by omega), Shared.shl4_eq (e - s),
    ovf_zero (show e - s ≤ 1600 by omega)] at hc
  all_goals try simp only [hs, he, cnt_eq (s := s) (e := e) hs64 (by omega), Shared.shl4_eq (e - s),
    ovf_zero (show e - s ≤ 1600 by omega)] at hc_1
  all_goals try simp only [hs, he, cnt_eq (s := s) (e := e) hs64 (by omega), Shared.shl4_eq (e - s),
    ovf_zero (show e - s ≤ 1600 by omega)] at hc_2
  all_goals try simp only [hs, he, cnt_eq (s := s) (e := e) hs64 (by omega), Shared.shl4_eq (e - s),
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
  · exact after_alloc hae hp hL hD hhalt hC hn hslot hit hwsS hws hwsA hVS hzV hzbs hz64 hs hs64 he he1600 hA0 hτ hW
      hstk hal hstop hk hlive hret1_1 hret1_4 hret1_14 hret1_15 hret1_16 hret1_17 hc
  · exfalso
    exact hc trivial

end Rv64mc.ProofF.Keccak.NextWeights

/-- info: 'Rv64mc.ProofF.Keccak.NextWeights.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.NextWeights.total
