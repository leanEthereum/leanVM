/-
  Rv64mcFaithful.ProofF.Runtime.FromElemOpt.FromElemOpt

  **`<Option<E> as SpecFromElem>::from_elem` meets `FromElemOptEC`** (wave T3), over any program holding its
  template, on the image's allocator.

  The run: six saves; `n` checked against `isize::MAX / 24` (`capacity_overflow`, unreachable under `Pre`); for no
  bytes the header `(0, 8, 0)` at once; else the inlined `GlobalAlloc::alloc` (`allocate_first_fit` into `sp + 8`
  through its site contract, `halt` on `Err`, `used` raised), then for `n ≥ 2` one of the two fill loops (`fillT`,
  `Loops.lean`), and the last slot's copy with the header (`tailT`, `Tail.lean`). After the allocation the run
  carries `Kept`: the allocator with the new block in use, every word outside the entry's write set, the saves.

  ## Main results

  * `keptOf`: `Kept` after the allocation
  * `run`: the exact contract over a fixed ghost allocator; `total`
-/

import Rv64mcFaithful.ProofF.Runtime.FromElemOpt.Loops

namespace Rv64mc.ProofF.Runtime.FromElemOpt

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Shifted (mem0 mem0_frame mem0_read)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocAt_setMem)
open Rv64mc.GenF.Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal (Link tmpl)

/-- **`Kept` after the allocation**: the site's frame (a step's write set below the saves), the static and the code
kept, and `used` raised over the allocator's static. -/
theorem keptOf {env : EnvH} {live : List Hole} {g g' : LHeap} {q s τ0 : Nat} {top ret A w : Word}
    {regs : Reg → Word} {m m1 : MachineState} {W : Word → Prop} (hpre_2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 80 ≤ top.toNat) (hA : A.toNat = env.alloc.heap)
    (hD : AllocNew env g live τ0 s 8 q g' (m1.setMem A (m1.getMem A + m1.getMem w)))
    (hfr : FrameW W (mem0 m top ret regs) m1) (hW : ∀ a, W a → StepW env live (top + 18446744073709551568#64) a)
    (hst : env.Static m1) (hcd : m1.code = (mem0 m top ret regs).code) (hwin : WindowsH env top m) :
    Kept env live g' q (alignSize s) top ret regs m (m1.setMem A (m1.getMem A + m1.getMem w)) := by
  have e48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := toNat_neg rfl (by omega)
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hwin.winFacts
  have hly := env.layout
  have hss := (env.alloc_fields.2.2.1 env.alloc.firstNextOff (by simp)).2
  have hsl := env.alloc_ok.2.2.2.2
  have hmc : (m1.setMem A (m1.getMem A + m1.getMem w)).code = m.code := by
    rw [MachineState.code_setMem, hcd]; simp [mem0]
  refine ⟨hD.mem, fun y hy => ?_, fun y h1 h2 => ?_, ?_, hwin.after hmc, hmc⟩
  · have hyA : y ≠ A := fun h => hy (HeapW.static (by rw [h, hA]) (by rw [h, hA]; omega))
    rw [MachineState.getMem_setMem_ne hyA,
      hfr y fun h => hy ((hW y h).heapW (fun b hb _ => hb) (by rw [hpre_2, e48]; omega))]
    exact mem0_frame (env := env) (by omega) y fun h => hy (HeapW.stack (by omega) (by rw [hpre_2]; exact h.2))
  · have hyA : y ≠ A := fun h => by rw [h, hA] at h1; omega
    rw [MachineState.getMem_setMem_ne hyA]
    refine hfr y fun h => ?_
    rcases hW y h with h | h | h | h
    · rw [e48] at h; omega
    · exact h
    · omega
    · omega
  · refine EnvH.static_setMem hst ?_
    rw [hA]; rcases hsl with h | h
    · left; omega
    · right; omega

/-- The site's write set below the saves: the callee's stack and the result slot at `sp + 8`. -/
theorem slotW {env : EnvH} {live : List Hole} {top a : Word} (hlim : env.stackLimit.toNat + 80 ≤ top.toNat)
    (h : StepW env live (top + 18446744073709551536#64) a ∨ a = top + 18446744073709551544#64 ∨
      a = top + 18446744073709551544#64 + 8 ∨ a = top + 18446744073709551544#64 + 16) :
    StepW env live (top + 18446744073709551568#64) a := by
  have e48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := toNat_neg rfl (by omega)
  have e72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := toNat_neg rfl (by omega)
  have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := toNat_neg rfl (by omega)
  have t8 : (8 : Word).toNat = 8 := rfl
  have t16 : (16 : Word).toNat = 16 := rfl
  rcases h with h | h | h | h
  · exact StepW.mono h (fun b hb => hb) (by omega)
  all_goals
    subst h; refine StepW.stack ?_ ?_ <;>
    first
      | omega
      | (rw [BitVec.toNat_add]; omega)

/-- The three header stores write the 24 bytes from `a` only. -/
theorem hdr3_keep {M : MachineState} {a y v0 v1 v2 : Word} (ha : a.toNat + 24 ≤ 2 ^ 64)
    (hy : y.toNat < a.toNat ∨ a.toNat + 24 ≤ y.toNat) :
    (((M.setMem a v0).setMem (a + 8#64) v1).setMem (a + 16#64) v2).getMem y = M.getMem y := by
  have e8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_lt (by omega)
  have e16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_lt (by omega)
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]

theorem allocP_eq {k : Nat} (hk : k ≠ 0) : allocP (GenF.Layouts.OptionE.byteSize * k) = alignSize (24 * k) := by
  unfold allocP; split
  · rename_i h; simp only [GenF.Layouts.OptionE.byteSize] at h; omega
  · rfl

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat}

set_option maxHeartbeats 600000 in -- the whole run up to the loops in one executor pass, and every branch closed in it
set_option rv_sym.heap true in
/-- **The exact contract over a fixed ghost allocator** `g`. -/
theorem run (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (hd : (L.d_c8_d6dfd6bc.addr, 0x0555555555555555#64) ∈ env.data)
    (hn : 80 ≤ need) (hae : env.alloc = AllocEnv.image)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hC : AbortsH env p L.capacityOverflow.idx 0)
    (hH : HaltH env p L.halt.idx) (g : LHeap) (live : List Hole) (τ : Nat) (o : Option (Word × Word)) :
    HoldsTH env p i need
      (fun regs m => OptPre env o live regs m ∧ AllocAtS env m g live ∧ g.list.hi ≤ τ)
      (fun regs _ _ m' => HeapPost env.alloc live [] τ (allocP (GenF.Layouts.OptionE.byteSize * (regs .x12).toNat))
        (fun live' => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
          OptEVecAtH m' (regs .x10) (List.replicate (regs .x12).toNat o) bufs) m')
      (HeapW env live [] fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + vecB)
      (fun regs m r' m' => HeapStop env.alloc τ (allocP (GenF.Layouts.OptionE.byteSize * (regs .x12).toNat))
        regs m r' m') := by
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hD
  obtain ⟨i1, i2, i3, i4, -, i6, -, -, -, -, i11, i12⟩ := imgFacts hae
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have hs := hF.site hae (g := g) (lv := live) (τ := g.list.hi) le_rfl eA
  rw [← hL.d_c8_d6dfd6bc] at hd
  rv_autoTH hp stop [96, 128, 134] with [hL] using [hs, hC, hH]
  all_goals obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hpre_17.winFacts
  all_goals have hlim : env.stackLimit.toNat + 80 ≤ top.toNat := by omega
  all_goals have hgk : GhostOk env.alloc g live := hpre_14.get.1
  all_goals have hb : (regs .x12 <<< 4 + regs .x12 <<< 3).toNat = 24 * (regs .x12).toNat := bytes_eq (by omega)
  all_goals have hly := env.layout
  all_goals
    have hM0 : AllocAt env.alloc (mem0 m top ret regs) g live :=
      allocAt_keep hpre_14.get (mem0_frame (env := env) (by omega)) fun a ha => ⟨by omega, by omega⟩
  all_goals have e8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := toNat_neg rfl (by omega)
  all_goals have e16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := toNat_neg rfl (by omega)
  all_goals have e24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := toNat_neg rfl (by omega)
  all_goals have e32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := toNat_neg rfl (by omega)
  all_goals have e40 : (top + 18446744073709551576#64).toNat = top.toNat - 40 := toNat_neg rfl (by omega)
  all_goals have e48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := toNat_neg rfl (by omega)
  all_goals have e56 : (top + 18446744073709551560#64).toNat = top.toNat - 56 := toNat_neg rfl (by omega)
  all_goals have e64 : (top + 18446744073709551552#64).toNat = top.toNat - 64 := toNat_neg rfl (by omega)
  all_goals have e72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := toNat_neg rfl (by omega)
  all_goals have h10 : (regs .x10).toNat + 24 ≤ 2 ^ 64 := by omega
  all_goals have h10_8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_lt (by omega)
  all_goals have h10_16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_lt (by omega)
  -- the constant's window
  · exact (hpre_17.data_ok _ hd).1
  · exact (hpre_17.data_ok _ hd).2
  -- no bytes and `n ≠ 0`: infeasible
  · exfalso; have := congrArg BitVec.toNat hc_2; rw [hb] at this
    rw [BitVec.le_def] at hc; simp at this hc; omega
  · exfalso; have := congrArg BitVec.toNat hc_2; rw [hb] at this
    exact hc (BitVec.eq_of_toNat_eq (by simp at this ⊢; omega))
  -- no bytes: `ra`, the saves, the write set, the post
  · rw [Tactic.rf_get_x1, hdr3_keep h10 (by rw [hpre_2] at hpre_10; omega)]
    exact (mem0_read (by omega)).1
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [Tactic.rf_get_x8, hdr3_keep h10 (by rw [hpre_2] at hpre_10; omega)]; exact (mem0_read (by omega)).2.1
    · rw [Tactic.rf_get_x9, hdr3_keep h10 (by rw [hpre_2] at hpre_10; omega)]; exact (mem0_read (by omega)).2.2.1
    · rw [Tactic.rf_get_x18, hdr3_keep h10 (by rw [hpre_2] at hpre_10; omega)]
      exact (mem0_read (by omega)).2.2.2.1
    · rw [Tactic.rf_get_x19, hdr3_keep h10 (by rw [hpre_2] at hpre_10; omega)]
      exact (mem0_read (by omega)).2.2.2.2.1
    · rw [Tactic.rf_get_x20, hdr3_keep h10 (by rw [hpre_2] at hpre_10; omega)]
      exact (mem0_read (by omega)).2.2.2.2.2
  · exact HeapW.stack (by omega) (by rw [hpre_2]; omega)
  · exact HeapW.stack (by omega) (by rw [hpre_2]; omega)
  · exact HeapW.stack (by omega) (by rw [hpre_2]; omega)
  · exact HeapW.stack (by omega) (by rw [hpre_2]; omega)
  · exact HeapW.stack (by omega) (by rw [hpre_2]; omega)
  · exact HeapW.stack (by omega) (by rw [hpre_2]; omega)
  · exact HeapW.out ⟨by omega, by simp only [vecB, GenF.Layouts.Vec.byteSize]; omega⟩
  · exact HeapW.out ⟨by omega, by simp only [vecB, GenF.Layouts.Vec.byteSize]; omega⟩
  · exact HeapW.out ⟨by omega, by simp only [vecB, GenF.Layouts.Vec.byteSize]; omega⟩
  · rw [hc]
    have hk : ∀ y : Word, (regs .x10).toNat ≤ y.toNat → y.toNat < (regs .x10).toNat + 24 →
        Auto.KeepA env g y := fun y h1 h2 => keepA_of_unw hgk (fun b hb => hb) (hpre_11 y h1 h2)
    refine ⟨g, live, allocAt_setMem (allocAt_setMem (allocAt_setMem hM0 (hk _ le_rfl (by omega)))
      (hk _ (by omega) (by omega))) (hk _ (by omega) (by omega)),
      ⟨fun b hb _ => hb, fun b hb hn => absurd hb hn⟩, [], by simp, by simp, ?_⟩
    exact optVecAt_vecHdr (nw := 0#64) (q := 8#64) (o := o) h10 (by simp) (BufH.nil _) (.inl rfl)
      (fun k h => absurd h (by simp))
  · exact ⟨hM0⟩
  · rw [hb]; show 24 * _ + 8 ≤ _; omega
  all_goals have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := toNat_neg rfl (by omega)
  all_goals
    have hz : ∀ k : Nat, (regs .x12).toNat = k → (regs .x12 <<< 4 + regs .x12 <<< 3).toNat = 24 * k := fun k h => by
      rw [hb, h]
  -- `Err`: no room
  · have he := AffErr.of_eq hret1_16 (w := top + 18446744073709551552#64) (by omega) hc
    rw [hb] at he
    have hz0 : (regs .x12).toNat ≠ 0 := fun h0 => by
      have : regs .x12 <<< 4 + regs .x12 <<< 3 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hz 0 h0]; rfl)
      contradiction
    rw [allocP_eq hz0]; exact galloc_none_not_room hgk hpre_15 ⟨1, rfl⟩ he
  -- `Ok`, `n = 1`: the tail
  · obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 (w := top + 18446744073709551552#64) (by omega) hc_3
    have hq := hN.ptr (top + 18446744073709551544#64) rfl
    have hD := hN.done (top + 18446744073709551560#64) (by omega)
    rw [hb] at hD
    have hn1 : (regs .x12).toNat = 1 := by
      rw [BitVec.lt_def] at hc_4
      have : (regs .x12).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
      simp at hc_4 this; omega
    exact tailT hp hL hk hpre_2 hlim hpre_16
      ⟨hpre_5, hpre_6, hpre_7, hpre_8, hpre_9, hpre_10, hpre_11, hpre_12, hpre_13⟩ hgk hpre_15 hD.eq hD.fresh hq
      (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by
        show (MachineState.getMem m1 _).toNat = _; rw [hq]; omega⟩
      (keptOf hpre_2 hlim eA hD hret1_14 (fun _ ha => slotW hlim ha) hret1_15 hret1_17 hpre_17)
      fun t ht => absurd ht (by omega)
  -- `Ok` and `n = 0`: infeasible
  iterate 4
    · exfalso
      have : regs .x12 <<< 4 + regs .x12 <<< 3 = 0#64 := by rw [hc]; rfl
      contradiction
  -- `Ok`, `n ≥ 2`: the fill
  · obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 (w := top + 18446744073709551552#64) (by omega) hc_3
    have hq := hN.ptr (top + 18446744073709551544#64) rfl
    have hD := hN.done (top + 18446744073709551560#64) (by omega)
    rw [hb] at hD
    have hn2 : 2 ≤ (regs .x12).toNat := by rw [BitVec.le_def] at hc; simpa using hc
    exact fillT hp hL hk hpre_2 hlim hpre_16
      ⟨hpre_5, hpre_6, hpre_7, hpre_8, hpre_9, hpre_10, hpre_11, hpre_12, hpre_13⟩ hgk hpre_15 hD.eq hD.fresh hq
      hn2 ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hb⟩
      (keptOf hpre_2 hlim eA hD hret1_14 (fun _ ha => slotW hlim ha) hret1_15 hret1_17 hpre_17)
  -- `capacity_overflow`: unreachable
  · exfalso
    rw [getMem_data hd (by rv_staticTH), BitVec.lt_def] at hc
    simp at hc; omega

/-- **`vec![o; n]` meets `FromElemOptEC`**, with its 80 bytes of frame, the capacity bound `isize::MAX / 24` in the
static data. -/
theorem total (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (hd : (L.d_c8_d6dfd6bc.addr, 0x0555555555555555#64) ∈ env.data)
    (hn : 80 ≤ need) (hae : env.alloc = AllocEnv.image)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hC : AbortsH env p L.capacityOverflow.idx 0)
    (hH : HaltH env p L.halt.idx) : FromElemOptEC env p i need := by
  intro o live own τ
  refine HoldsTH.of_forall (fun x => run hp hL hD hd hn hae hF hC hH x live τ o)
    fun _ _ _ _ ⟨hpre, g, hat, hown, hτ⟩ => ?_
  obtain ⟨rfl, h8, he, hr, ho, hs, hap, hnn⟩ := hpre
  exact ⟨g, ⟨optPre_of hat.1 h8 he hr ho hs hap hnn, ⟨hat⟩, hτ⟩, fun _ _ h => h, fun _ h => h, fun _ _ h => h⟩

end Rv64mc.ProofF.Runtime.FromElemOpt

/-- info: 'Rv64mc.ProofF.Runtime.FromElemOpt.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Runtime.FromElemOpt.total
