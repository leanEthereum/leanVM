/-
  Rv64mcFaithful.ProofF.Runtime.BoxNewUninit.BoxNewUninit

  **`Box::<T>::new_uninit` meets `BoxNewUninitC`** (wave T4), over any program holding its template, on the image's
  allocator. The run is the inlined `GlobalAlloc::alloc` of `80` bytes at alignment `8`: `allocate_first_fit` into
  `sp + 8` through its site contract (`AffSpecT.site`), `halt` on `Err`, else `used` raised and the pointer returned.

  ## Main results

  * `run`: the contract over a fixed ghost allocator; `total`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.VecRuntime
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mc.GenF.Tmpl.Alloc.Boxed.BoxNewUninit

namespace Rv64mc.ProofF.Runtime.BoxNewUninit

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr)
open Rv64mc.GenF.Alloc.Boxed.BoxNewUninit (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat}

set_option rv_sym.heap true in
/-- **The contract over a fixed ghost allocator** `g`. -/
theorem run (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (hn : 48 ≤ need) (hae : env.alloc = AllocEnv.image) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hH : HaltH env p L.halt.idx) (g : LHeap) (live : List Hole) (τ : Nat) :
    HoldsTH env p i need
      (fun _ m => AllocAtS env m g live ∧ g.list.hi ≤ τ)
      (fun _ _ r' m' => HeapPost env.alloc live [] τ (alignSize boxB)
        (fun live' => ∃ b : Hole, live'.Perm (b :: live) ∧ b ∉ live ∧
          b.addr = (r' .x10).toNat ∧ b.size = alignSize boxB ∧ InHeapB env b) m')
      (HeapW env live [] fun _ _ _ => False)
      (fun regs m r' m' => HeapStop env.alloc τ (alignSize boxB) regs m r' m') := by
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hD
  obtain ⟨i1, i2, i3, i4, -, i6, -, -, -, -, i11, i12⟩ := imgFacts hae
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have hs := hF.site hae (g := g) (lv := live) (τ := g.list.hi) le_rfl eA
  rv_autoTH hp with [hL] using [hs, hH]
  all_goals obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hpre_8.winFacts
  all_goals have hgk : GhostOk env.alloc g live := hpre_5.get.1
  all_goals have e8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := toNat_neg rfl (by omega)
  all_goals have e16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := toNat_neg rfl (by omega)
  all_goals have e24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := toNat_neg rfl (by omega)
  all_goals have e32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := toNat_neg rfl (by omega)
  all_goals have e40 : (top + 18446744073709551576#64).toNat = top.toNat - 40 := toNat_neg rfl (by omega)
  all_goals have e48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := toNat_neg rfl (by omega)
  -- the allocator through the two saves
  · refine hpre_5.keep (fun b h1 h2 => ?_) (fun b h1 h2 => ?_) <;>
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  -- `Err`: no room
  · rw [show (80#64).toNat = 80 from rfl, show (8#64).toNat = 8 from rfl] at hret1_16
    exact galloc_none_not_room hgk hpre_6 ⟨1, rfl⟩ (AffErr.of_eq hret1_16 (w := top + 18446744073709551584#64)
      (by omega) hc)
  all_goals rw [show (80#64).toNat = 80 from rfl, show (8#64).toNat = 8 from rfl] at hret1_16
  all_goals obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 (w := top + 18446744073709551584#64) (by omega) hc
  all_goals have hq := hN.ptr (top + 18446744073709551576#64) rfl
  all_goals have hAN := hN.done (top + 18446744073709551592#64) (by omega)
  all_goals have f32 : (top + 18446744073709551576#64 + 8).toNat = top.toNat - 32 := (by
    rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_lt (by rw [e40]; omega), e40]; omega)
  all_goals have f24 : (top + 18446744073709551576#64 + 16).toNat = top.toNat - 24 := (by
    rw [show (16 : Word) = BitVec.ofNat 64 16 from rfl, toNat_add_lt (by rw [e40]; omega), e40]; omega)
  all_goals have hS : ∀ y : Word, ¬ HeapW env live [] (fun _ _ _ => False) regs m y →
      ¬ (StepW env live (top + 18446744073709551568#64) y ∨ y = top + 18446744073709551576#64 ∨
        y = top + 18446744073709551576#64 + 8 ∨ y = top + 18446744073709551576#64 + 16) := (by
    rintro y hy (h | h | h | h)
    · exact hy (h.heapW (fun b hb _ => hb) (by rw [hpre_2, e48]; omega))
    · subst h; exact hy (HeapW.stack (by rw [e40]; omega) (by rw [e40, hpre_2]; omega))
    · subst h; exact hy (HeapW.stack (by rw [f32]; omega) (by rw [f32, hpre_2]; omega))
    · subst h; exact hy (HeapW.stack (by rw [f24]; omega) (by rw [f24, hpre_2]; omega)))
  all_goals have hS' : ∀ y : Word, top.toNat - 16 ≤ y.toNat → y.toNat < top.toNat →
      ¬ (StepW env live (top + 18446744073709551568#64) y ∨ y = top + 18446744073709551576#64 ∨
        y = top + 18446744073709551576#64 + 8 ∨ y = top + 18446744073709551576#64 + 16) := (by
    rintro y h1 h2 (h | h | h | h)
    · rcases h with h | h | h | h
      · rw [e48] at h; omega
      · exact h
      · omega
      · omega
    · subst h; rw [e40] at h1; omega
    · subst h; rw [f32] at h1; omega
    · subst h; rw [f24] at h1; omega)
  all_goals have hAne : ∀ y : Word, top.toNat - 48 ≤ y.toNat → y.toNat < top.toNat →
      y ≠ L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo := fun y h1 h2 => Tactic.ne_of_toNat (by omega)
  -- `ra` and `s0` restored
  · rw [Tactic.rf_get_x1, MachineState.getMem_setMem_ne (hAne _ (by omega) (by omega)),
      hret1_14 _ (hS' _ (by omega) (by omega)), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_eq]
  · rw [hret1_14 _ (hS' _ (by omega) (by omega)), MachineState.getMem_setMem_eq]
  -- the frame
  · intro y hy
    have hyA : y ≠ L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo := fun h => hy (HeapW.static (by rw [h, eA])
      (by rw [h, eA]; omega))
    rw [MachineState.getMem_setMem_ne hyA, hret1_14 y (hS y hy),
      MachineState.getMem_setMem_ne (fun h => hy (HeapW.stack (by rw [h, e16]; omega) (by rw [h, hpre_2, e16]; omega))),
      MachineState.getMem_setMem_ne (fun h => hy (HeapW.stack (by rw [h, e8]; omega) (by rw [h, hpre_2, e8]; omega)))]
  -- the post
  · exact ⟨g', _, hAN.mem, ⟨(hAN.postRel []).1, fun b hb hbl =>
      le_trans ((hAN.postRel []).2 b hb hbl) (Nat.add_le_add_right hpre_6 _)⟩, _, List.Perm.refl _, hAN.fresh,
      (hq.trans rfl).symm, rfl, hAN.lo, hAN.hi, hAN.al8⟩

/-- **`Box::<T>::new_uninit` meets `BoxNewUninitC`**, with its 48 bytes of frame. -/
theorem total (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (hn : 48 ≤ need) (hae : env.alloc = AllocEnv.image) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hH : HaltH env p L.halt.idx) : BoxNewUninitC env p i need := by
  intro live own τ
  refine HoldsTH.of_forall (fun x => run hp hL hD hn hae hF hH x live τ)
    fun _ _ _ _ ⟨hpre, g, hat, hown, hτ⟩ => ?_
  subst hpre
  exact ⟨g, ⟨⟨hat⟩, hτ⟩, fun _ _ h => h, fun _ h => h, fun _ _ h => h⟩

end Rv64mc.ProofF.Runtime.BoxNewUninit

/-- info: 'Rv64mc.ProofF.Runtime.BoxNewUninit.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Runtime.BoxNewUninit.total
