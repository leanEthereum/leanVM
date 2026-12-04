/-
  Rv64mcFaithful.ProofF.Runtime.FromElemE.FromElemE

  **`<E as SpecFromElem>::from_elem` meets `FromElemEC`** (wave T4), over any program holding its template, on the
  image's allocator.

  The run (`Defs.lean`): for no bytes the header `(0, 8, 0)` at once; else the allocation, `halt` on `Err`, for
  `n ≥ 2` `memset` of the first `n - 1` elements, and the tail (`tailT`, `Tail.lean`). The paths the bound on `n`
  rules out (`capacity_overflow`, and the shift's zero against `n ≠ 0`) close by contradiction.

  ## Main results

  * `run`: the exact contract over a fixed ghost allocator; `total`
-/

import Rv64mcFaithful.ProofF.Runtime.FromElemE.Tail

namespace Rv64mc.ProofF.Runtime.FromElemE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Shifted (mem0 mem0_frame mem0_read)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocAt_setMem)
open Rv64mc.ProofF.Runtime.FromElemOpt (keptOf slotW hdr3_keep keepA_of_unw)
open Rv64mc.GenF.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM : Nat}

set_option maxHeartbeats 450000 in -- the whole run to the tail in one executor pass, and every branch closed in it
set_option rv_sym.heap true in
/-- **The exact contract over a fixed ghost allocator** `g`. -/
theorem run (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (hae : env.alloc = AllocEnv.image) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hC : AbortsH env p L.capacityOverflow.idx 0) (hM : MemsetGH env p L.memset.idx needM)
    (hH : HaltH env p L.halt.idx) (g : LHeap) (live : List Hole) (τ : Nat) :
    HoldsTH env p i (80 + needM)
      (fun regs m => SretOk env live regs ∧ eB * (regs .x11).toNat ≤ 2 ^ 63 - 1 ∧
        AllocAtS env m g live ∧ g.list.hi ≤ τ)
      (fun regs _ _ m' => HeapPost env.alloc live [] τ (allocP (eB * (regs .x11).toNat))
        (fun live' => FreshEVec live regs m' live' (List.replicate (regs .x11).toNat (0, 0)) ∧
          m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = regs .x11) m')
      (HeapW env live [] fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + vecB)
      (fun regs m r' m' => HeapStop env.alloc τ (allocP (eB * (regs .x11).toNat)) regs m r' m') := by
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hD
  obtain ⟨i1, i2, i3, i4, -, i6, -, -, -, -, i11, i12⟩ := imgFacts hae
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have hs := hF.site hae (g := g) (lv := live) (τ := g.list.hi) le_rfl eA
  rv_autoTH hp stop [104] through [76] with [hL] using [hs, hC, hM, hH]
  all_goals obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hpre_12.winFacts
  all_goals have hlim : env.stackLimit.toNat + 80 ≤ top.toNat := by omega
  all_goals have hgk : GhostOk env.alloc g live := hpre_9.get.1
  all_goals have hnb : 16 * (regs .x11).toNat ≤ 2 ^ 63 - 1 := hpre_8
  all_goals have hb : (regs .x11 <<< 4).toNat = 16 * (regs .x11).toNat := shl4 (by omega)
  all_goals have hz : regs .x11 <<< 4 = 0#64 → (regs .x11).toNat = 0 := fun h => (by
    have := congrArg BitVec.toNat h; rw [hb] at this; simp at this; omega)
  all_goals have hly := env.layout
  all_goals obtain ⟨hs8, hsr, hunw⟩ := sret_of (m := m) hgk hpre_2 ⟨hpre_5, hpre_6, hpre_7⟩
  all_goals have h10_8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_lt (by omega)
  all_goals have h10_16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_lt (by omega)
  all_goals have e8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := toNat_neg rfl (by omega)
  all_goals have e16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := toNat_neg rfl (by omega)
  all_goals have e24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := toNat_neg rfl (by omega)
  all_goals have e32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := toNat_neg rfl (by omega)
  all_goals have e40 : (top + 18446744073709551576#64).toNat = top.toNat - 40 := toNat_neg rfl (by omega)
  all_goals have e48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := toNat_neg rfl (by omega)
  all_goals have e56 : (top + 18446744073709551560#64).toNat = top.toNat - 56 := toNat_neg rfl (by omega)
  all_goals have e64 : (top + 18446744073709551552#64).toNat = top.toNat - 64 := toNat_neg rfl (by omega)
  all_goals have e72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := toNat_neg rfl (by omega)
  all_goals have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := toNat_neg rfl (by omega)
  -- no bytes and `n ≥ 2`: infeasible
  · exfalso; have := hz hc_2; rw [BitVec.le_def] at hc; simp at hc; omega
  · exfalso; have := hz hc_2; rw [BitVec.le_def] at hc; simp at hc; omega
  -- no bytes: `ra`, the saves, the write set, the post
  · rw [Tactic.rf_get_x1, hdr3_keep (by omega) (by omega)]
    exact (mem0_read (by omega)).1
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [Tactic.rf_get_x8, hdr3_keep (by omega) (by omega)]; exact (mem0_read (by omega)).2.1
    · rw [Tactic.rf_get_x9, hdr3_keep (by omega) (by omega)]; exact (mem0_read (by omega)).2.2.1
    · rw [Tactic.rf_get_x18, hdr3_keep (by omega) (by omega)]; exact (mem0_read (by omega)).2.2.2.1
    · rw [Tactic.rf_get_x19, hdr3_keep (by omega) (by omega)]; exact (mem0_read (by omega)).2.2.2.2.1
    · rw [Tactic.rf_get_x20, hdr3_keep (by omega) (by omega)]; exact (mem0_read (by omega)).2.2.2.2.2
  · exact HeapW.stack (by omega) (by rw [hpre_2]; omega)
  · exact HeapW.stack (by omega) (by rw [hpre_2]; omega)
  · exact HeapW.stack (by omega) (by rw [hpre_2]; omega)
  · exact HeapW.stack (by omega) (by rw [hpre_2]; omega)
  · exact HeapW.stack (by omega) (by rw [hpre_2]; omega)
  · exact HeapW.stack (by omega) (by rw [hpre_2]; omega)
  · exact HeapW.out ⟨by omega, by simp only [vecB, GenF.Layouts.Vec.byteSize]; omega⟩
  · exact HeapW.out ⟨by omega, by simp only [vecB, GenF.Layouts.Vec.byteSize]; omega⟩
  · exact HeapW.out ⟨by omega, by simp only [vecB, GenF.Layouts.Vec.byteSize]; omega⟩
  · have hM0 : AllocAt env.alloc (mem0 m top ret regs) g live :=
      allocAt_keep hpre_9.get (mem0_frame (env := env) (by omega)) fun a ha => ⟨by omega, by omega⟩
    have hkS : ∀ y : Word, (regs .x10).toNat ≤ y.toNat → y.toNat < (regs .x10).toNat + 24 →
        Auto.KeepA env g y := fun y h1 h2 => keepA_of_unw hgk (fun b hb => hb) (hunw y h1 h2)
    refine ⟨g, live, allocAt_setMem (allocAt_setMem (allocAt_setMem hM0 (hkS _ le_rfl (by omega)))
      (hkS _ (by omega) (by omega))) (hkS _ (by omega) (by omega)),
      ⟨fun b hb _ => hb, fun b hb hn => absurd hb hn⟩, ⟨[], by simp, by simp, ?_⟩, ?_⟩
    · rw [hc, show (0#64 : Word).toNat = 0 from rfl, List.replicate_zero]
      have hv := vecAt_vecHdr (M := mem0 m top ret regs) (a := regs .x10) (q := 8#64)
        (es := ([] : List (Word × Word))) (bs := []) (by omega) (by simp) (by simp) (BufH.nil _) (.inl rfl)
        (fun k h => absurd h (by simp))
      exact hv
    · rw [hc]; simp [GenF.Layouts.Vec.cap]
  -- no bytes and `n ≠ 0`: infeasible
  · exfalso; exact hc (BitVec.eq_of_toNat_eq (by simp [hz hc_2]))
  -- the allocator through the six saves
  · exact ⟨allocAt_keep hpre_9.get (mem0_frame (env := env) (by omega)) fun a ha => ⟨by omega, by omega⟩⟩
  -- the request's size
  · rw [hb]; show 16 * _ + 8 ≤ _; omega
  all_goals have hn0 : ¬ regs .x11 <<< 4 = 0#64 → (regs .x11).toNat ≠ 0 := fun h h0 => (by
    apply h; apply BitVec.eq_of_toNat_eq; rw [hb, h0]; rfl)
  -- `Err`: no room
  · rw [hb, show (8#64).toNat = 8 from rfl] at hret2_16
    rw [allocP_eq (hn0 hc_2)]
    exact galloc_none_not_room hgk hpre_10 ⟨1, rfl⟩ (AffErr.of_eq hret2_16 (w := top + 18446744073709551552#64)
      (by omega) hc)
  -- `Ok` and `n = 0`: infeasible
  iterate 4
    · exfalso; exact hc_2 (by rw [hc]; rfl)
  -- `capacity_overflow`: unreachable
  rotate_right
  · exfalso; have := ovf_big hc; omega
  all_goals rw [hb, show (8#64).toNat = 8 from rfl] at hret2_16
  all_goals obtain ⟨q, g', hN⟩ := AffNew.of_ne hret2_16 (w := top + 18446744073709551552#64) (by omega) hc_3
  all_goals have hq := hN.ptr (top + 18446744073709551544#64) rfl
  all_goals have hAN := hN.done (top + 18446744073709551560#64) (by omega)
  all_goals have hq8 := hAN.al8
  all_goals have hqh := hAN.hi
  all_goals have hql := hAN.lo
  all_goals have hal := le_alignSize (16 * (regs .x11).toNat)
  all_goals have hK0 := keptOf hpre_2 hlim eA hAN hret2_14 (fun _ ha => slotW hlim ha) hret2_15 hret2_17 hpre_12
  -- `Ok`, `n = 1`: the tail
  · have hn1 : (regs .x11).toNat = 1 := by
      rw [BitVec.lt_def] at hc_4
      have : (regs .x11).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
      simp at hc_4 this; omega
    exact tailT hp hL hk hpre_2 hlim hpre_11 ⟨hpre_5, hpre_6, hpre_7⟩ hpre_8 hgk hpre_10 hAN.eq hAN.fresh hq
      (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by
        show (MachineState.getMem m2 _).toNat = _; rw [hq]; omega⟩ hK0 fun t ht => absurd ht (by omega)
  all_goals have hn2 : 2 ≤ (regs .x11).toNat := (by rw [BitVec.le_def] at hc; simpa using hc)
  all_goals have hl : (regs .x11 <<< 4 + 18446744073709551600#64).toNat = 16 * ((regs .x11).toNat - 1) := (by
    rw [sub16 hb (by omega)]; omega)
  -- `memset`'s destination: the new block
  · show DstOk env (top + 18446744073709551536#64) (MachineState.getMem m2 (top + 18446744073709551544#64))
      (regs .x11 <<< 4 + 18446744073709551600#64).toNat
    unfold DstOk
    rw [hq, hl]
    exact .inr (.inr ⟨by omega, by omega⟩)
  -- `Ok`, `n ≥ 2`: the tail after `memset`
  · have hK := FromElemE.Kept.memset hK0 hpre_2 hlim hq (by rw [hl]; omega) hret4_14 hret4_15 hret4_18
    exact tailT hp hL hk hpre_2 hlim hpre_11 ⟨hpre_5, hpre_6, hpre_7⟩ hpre_8 hgk hpre_10 hAN.eq hAN.fresh hq
      (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by
        show (MachineState.getMem m2 _ + _).toNat = _
        rw [BitVec.toNat_add, hq, hl, Nat.mod_eq_of_lt (by omega)]⟩ hK
      (zero_elems hq hq8 (by omega) fun j hj => hret4_16 j (by rw [hl]; exact hj))

/-- **`vec![E::ZERO; n]` meets `FromElemEC`**, with its 80 bytes of frame above `memset`'s `needM`. -/
theorem total (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (hae : env.alloc = AllocEnv.image) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hC : AbortsH env p L.capacityOverflow.idx 0) (hM : MemsetGH env p L.memset.idx needM)
    (hH : HaltH env p L.halt.idx) {need : Nat} (hn : 80 + needM ≤ need) : FromElemEC env p i need := by
  intro live own τ
  refine HoldsTH.of_forall (fun x => (run hp hL hD hae hF hC hM hH x live τ).mono_need hn)
    fun _ _ _ _ ⟨hpre, g, hat, hown, hτ⟩ => ?_
  obtain ⟨rfl, hs, hb⟩ := hpre
  exact ⟨g, ⟨hs, hb, ⟨hat⟩, hτ⟩, fun _ _ h => h, fun _ h => h, fun _ _ h => h⟩

end Rv64mc.ProofF.Runtime.FromElemE

/-- info: 'Rv64mc.ProofF.Runtime.FromElemE.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Runtime.FromElemE.total
