/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PErr

  **A free on `verify_layer`'s error paths**: one block `b` of the call's own `bs` freed by a drop site
  (`deallocate`, then the inlined `used -= size`, `Heap/Step.lean`'s `dealloc_site`), and every cut's common part
  (`Base`) carried to the new memory with `bs.erase b` (`base_free`). The saved registers' slots and the frame lie
  above the callee's `sp`; the entry's blocks are not written (they are in use and not `b`).

  ## Main results

  * `base_free`, `base_slot`, `errSt_check1`, `errSt_free`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PT1
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.ModelE

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap

/-- **A drop site on an error path keeps `Base`** with the freed block off `bs`: from the allocator `g` in memory at
`M` with `bs` and the entry's blocks in use, the site's `deallocate` result (`hd`) and the allocator and frame after
the site (`hA`, `hF`, from `dealloc_site` with the callee entered at the frame's `sp`), the static data and the code
after the call. -/
theorem base_free {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {r r' : Reg → Word} {M M2 : MachineState} {g : LHeap} {b : Hole}
    {l' : HoleList} {used' : Nat} (hB : Base V bs spent r M) (hb : b ∈ bs)
    (hat : AllocAt V.env.alloc M g (bs ++ V.live)) (hhi : g.list.hi ≤ V.τ + spent)
    (hd : g.list.deallocate b.addr b.size = some l')
    (hA : AllocAt V.env.alloc M2 ⟨l', used'⟩ ((bs ++ V.live).erase b))
    (hF : FrameW (StepW V.env ((bs ++ V.live).erase b) V.sp) M M2) (hS : V.env.Static M2)
    (hc : M2.code = M.code) (h2 : r' .x2 = V.sp) : Base V (bs.erase b) spent r' M2 := by
  obtain ⟨-, hsv, hfr, -, hcode, hH⟩ := hB
  obtain ⟨-, hnd, hfs, hlvk⟩ := hH
  have hbl : b ∉ V.live := (hfs b hb).1
  have herase : (bs ++ V.live).erase b = bs.erase b ++ V.live := by
    rw [List.erase_append_left _ hb]
  rw [herase] at hA hF
  have hlvE : ∀ c ∈ V.live, c ∈ bs.erase b ++ V.live := fun c hc => List.mem_append_right _ hc
  have hfrm := hO.frame
  have hspn := sp_toNat hO
  have hss := V.env.stat_le_stack
  rw [hO.hae] at hss; simp only [AllocEnv.image] at hss
  have hW : ∀ off, off < 0x4e0 → M2.getMem (V.sl off) = M.getMem (V.sl off) := fun off ho => by
    have t : (V.sl off).toNat = V.top.toNat - 0x4e0 + off := sl_toNat hO ho
    exact hF _ fun hw => by rcases stepW_img hO hw with h | h | h <;> omega
  refine ⟨h2, fun j hj => ?_, FrameW.trans hfr hF (fun a h => StepW.heapW h (fun c hc _ => hlvE c hc)
    (by rw [hO.sp0]; omega)), hS, hc.trans hcode, ⟨⟨_, hA, le_trans (Canon.dealloc_hi hat.1.2.2.1 (b := b)
    (List.mem_append_left _ hb) hd) hhi⟩, hnd.erase b, fun c hc => hfs c ((List.erase_subset hc)),
    fun c hc a ha => ?_⟩⟩
  · have hj' : j < 13 := by simpa [savedRegs] using hj
    rw [hW _ (by omega)]; exact hsv j hj
  · refine (hF a fun hw => ?_).trans (hlvk c hc a ha)
    have hcb := hO.blk hc
    have ha' := ha
    simp only [Hole.Mem, Hole.stop] at ha' hcb
    rcases stepW_img hO hw with h | h | ⟨-, -, h⟩
    · omega
    · omega
    · exact h c (hlvE c hc) ha

/-- **A store into the result's slot keeps `Base`**: the slot is on the caller's stack (`VlPre`), above the frame,
the heap and the static data, inside the contract's `Out`. -/
theorem base_slot {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {r r' : Reg → Word} {M : MachineState} {a v : Word}
    (hB : Base V bs spent r M) (ha1 : V.res.toNat ≤ a.toNat) (ha2 : a.toNat < V.res.toNat + 88)
    (h2 : r' .x2 = V.sp) : Base V bs spent r' (M.setMem a v) := by
  obtain ⟨-, ⟨-, hle, -⟩, -⟩ := hO.vl
  rw [hO.sp0] at hle
  unfold Ent.res at ha1 ha2
  have hfrm := hO.frame
  have hspn := sp_toNat hO
  have hsl := hO.pre.2.stackLimit_ge
  have hss := V.env.stat_le_stack
  have hlay := V.env.layout
  rw [hO.hae] at hss; simp only [AllocEnv.image] at hss
  have hne : ∀ b : Word, b.toNat < V.top.toNat → (M.setMem a v).getMem b = M.getMem b := fun b hb =>
    MachineState.getMem_setMem_ne fun e => by rw [e] at hb; omega
  obtain ⟨-, hsv, hfr, hst, hcode, ⟨⟨h, hat, hhi⟩, hnd, hfs, hlv⟩⟩ := hB
  refine ⟨h2, fun j hj => ?_, hfr.setMem (HeapW.out (Or.inl ⟨ha1, ha2⟩)), V.env.static_setMem hst (by omega),
    by rw [MachineState.code_setMem]; exact hcode, ⟨⟨h, Drop.VecVecForm.allocAt_above hat fun b hb => hne b (by
      omega), hhi⟩, hnd, hfs, fun c hc b hb => ?_⟩⟩
  · have hj' : j < 13 := by simpa [savedRegs] using hj
    rw [hne _ (by have t := sl_toNat hO (off := 1240 - 8 * j) (by omega); unfold Ent.sl at t ⊢; omega)]
    exact hsv j hj
  · have hcb := hO.blk hc
    simp only [Hole.Mem, Hole.stop] at hb hcb
    rw [hne b (by omega)]; exact hlv c hc b hb

/-- **A drop site on an error path keeps the error state** with the freed block off `bs`, the result's slot (on the
caller's stack) and the frame's words as they were. -/
theorem errSt_free {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {r r' : Reg → Word} {M M2 : MachineState} {g : LHeap} {b : Hole}
    {l' : HoleList} {used' : Nat} (hE : ErrSt V bs spent r M) (hb : b ∈ bs)
    (hat : AllocAt V.env.alloc M g (bs ++ V.live)) (hhi : g.list.hi ≤ V.τ + spent)
    (hd : g.list.deallocate b.addr b.size = some l')
    (hA : AllocAt V.env.alloc M2 ⟨l', used'⟩ ((bs ++ V.live).erase b))
    (hF : FrameW (StepW V.env ((bs ++ V.live).erase b) V.sp) M M2) (hS : V.env.Static M2)
    (hc : M2.code = M.code) (h2 : r' .x2 = V.sp) :
    ErrSt V (bs.erase b) spent r' M2 ∧ ∀ off, off < 0x4e0 → M2.getMem (V.sl off) = M.getMem (V.sl off) := by
  obtain ⟨hrun, hnf, hB, hres⟩ := hE
  obtain ⟨-, ⟨-, hle, -⟩, -⟩ := hO.vl
  rw [hO.sp0] at hle
  have hle' : V.top.toNat ≤ V.res.toNat := hle
  have hfrm := hO.frame
  have hspn := sp_toNat hO
  have hss := V.env.stat_le_stack
  rw [hO.hae] at hss; simp only [AllocEnv.image] at hss
  refine ⟨⟨hrun, hnf, base_free hO hB hb hat hhi hd hA hF hS hc h2, ?_⟩, fun off ho => ?_⟩
  · rw [hF _ fun hw => by rcases stepW_img hO hw with h | h | h <;> omega]; exact hres
  · have t : (V.sl off).toNat = V.top.toNat - 0x4e0 + off := sl_toNat hO ho
    exact hF _ fun hw => by rcases stepW_img hO hw with h | h | h <;> omega

/-- **The product's check failed**: the layer's Model is `none`, with no panic. -/
theorem errSt_check1 {V : Ent} {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole}
    {M : MachineState} (hPr : Prod V product t1 pcap pptr bP M) (hck : V.t.checked = true)
    (hne : Model.projectedRust V.c.mu product + Model.iotaRust V.shape V.step V.c * Model.sumRust V.c.mu ≠
      V.c.value) :
    (Model.verifyLayerRust V.shape V.step V.c).run V.t = none ∧ ¬ vlFail V.shape V.step V.c V.t :=
  ⟨vl_none_check1 hPr.1 hck hne, not_vlFail_check1 hPr.1 hck hne⟩

end Rv64mc.ProofF.Keccak.VerifyLayer

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.base_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.base_free
