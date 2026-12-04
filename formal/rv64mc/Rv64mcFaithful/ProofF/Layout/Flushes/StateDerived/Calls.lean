/-
  Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Calls

  **Calls of heap contracts before the pushes** (`state_derived`'s `col`s; `counted`'s calls owning nothing): a call
  owning nothing whose `Out` is a frame slot keeps `Base` with its new blocks added at the bound raised by its drift
  (`base_call`), and keeps the frame slots outside its `Out` and every word of a block in use (`KpO`). `col_call`
  makes a `col` call into a frame slot through `ContractTH.call`, the callee's `HeapStop` mapped to `Stops`. As
  `Layout/Tables/Call.lean`, for this file's `Base`.

  ## Main definitions

  * `KpO`

  ## Main results

  * `saved_slots`, `Base.live_sub`, `heapW_img`, `kpO_of_frame`, `base_call`, `col_call`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Facts
import Rv64mcFaithful.ProofF.Layout.Concat.Defs
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec

namespace Rv64mc.ProofF.Layout.StateDerived

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Flushes.StateDerived (Link tmpl)

variable {V : Ent} {L : Link} {needC needG : Nat} {f : Flushes} {npc nfp : Form} {ebs nbs fbs : List Hole}

/-- **The frame slots outside `[o, o + n)` and the words of the blocks in use `lv`** as in `Ms`: what a call whose
`Out` is those slots keeps. -/
def KpO (V : Ent) (lv : List Hole) (o n : Nat) (Ms M : MachineState) : Prop :=
  (∀ o', o' < 0x70 → (o' < o ∨ o + n ≤ o') → M.getMem (sl V.sp o') = Ms.getMem (sl V.sp o')) ∧
    ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = Ms.getMem a

/-- **The saves kept** by a memory agreeing on the frame's slots from `0x30`. -/
theorem saved_slots {M M' : MachineState} (hS : Saved V M)
    (hk : ∀ o', 0x30 ≤ o' → o' < 0x70 → M'.getMem (sl V.sp o') = M.getMem (sl V.sp o')) : Saved V M' := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hS
  exact ⟨(hk _ (by omega) (by omega)).trans s1, (hk _ (by omega) (by omega)).trans s2,
    (hk _ (by omega) (by omega)).trans s3, (hk _ (by omega) (by omega)).trans s4,
    (hk _ (by omega) (by omega)).trans s5, (hk _ (by omega) (by omega)).trans s6,
    (hk _ (by omega) (by omega)).trans s7, (hk _ (by omega) (by omega)).trans s8⟩

/-- **The entry's blocks are in use** at a cut whose `B` holds the owned ones. -/
theorem Base.live_sub {D : Nat} {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V D B r M g lv) (hown : ∀ b ∈ V.own, b ∈ B) : ∀ b ∈ V.live, b ∈ lv := fun b hb => by
  by_cases ho : b ∈ V.own
  · exact hB.heap.memB (hown b ho)
  · exact hB.heap.2.1.symm.subset (List.mem_append_right _ (List.mem_diff_of_mem hb ho))

/-- **A heap contract's write set on the image**, entered from the frame's `sp` owning nothing, its `Out` inside the
slots `[o, o + n)`: the stack below the frame, those slots, the allocator's static, the heap outside `lv`. -/
theorem heapW_img (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {lv : List Hole}
    {Out : (Reg → Word) → MachineState → Word → Prop} {regs : Reg → Word} {M : MachineState} {o n : Nat}
    (h2 : regs .x2 = V.sp) (hOut : ∀ a, Out regs M a → V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + n)
    {a : Word} (h : HeapW V.env lv [] Out regs M a) :
    (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat) ∨
      (V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + n) ∨
      (0xa0002008 ≤ a.toNat ∧ a.toNat < 0xa0002038) ∨
      (0x20000000 ≤ a.toNat ∧ a.toNat < 0x78000000 ∧ ∀ c ∈ lv, ¬ c.Mem a.toNat) := by
  have hae := hO.hae
  rcases h with h | h | h | ⟨h1, h3, hp⟩
  · rw [h2] at h; exact .inl h
  · exact .inr (.inl (hOut a h))
  · rw [hae] at h; simp only [AllocEnv.image] at h; exact .inr (.inr (.inl h))
  · rw [hae] at h1 h3; simp only [AllocEnv.image] at h1 h3
    exact .inr (.inr (.inr ⟨h1, h3, fun c hc hm => hp ⟨c, hc, by simp, hm⟩⟩))

/-- **What such a call keeps**: the frame slots outside its `Out`, every word of a block in use. -/
theorem kpO_of_frame (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {lv : List Hole}
    {Out : (Reg → Word) → MachineState → Word → Prop} {regs : Reg → Word} {M M' : MachineState} {g : LHeap}
    {o n : Nat} (h2 : regs .x2 = V.sp)
    (hOut : ∀ a, Out regs M a → V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + n)
    (hA : AllocAt V.env.alloc M g lv) (hf : FrameW (HeapW V.env lv [] Out regs M) M M') : KpO V lv o n M M' := by
  have hfr := hO.fr
  have hss := V.env.stat_le_stack
  rw [hO.hae] at hss; simp only [AllocEnv.image] at hss
  refine ⟨fun o' ho' hw => hf _ fun h => ?_, fun c hc a ha => hf _ fun h => ?_⟩
  · have := sl_toNat hO ho'
    rcases heapW_img hO h2 hOut h with h | h | h | h <;> omega
  · have hb := blk_heap hO hA hc
    have ha' := ha
    simp only [Hole.Mem, Hole.stop] at ha'
    rcases heapW_img hO h2 hOut h with h | h | h | ⟨-, -, h⟩
    · omega
    · omega
    · omega
    · exact h c hc ha

/-- **`Base` after a call** owning nothing, entered at `τ + D` from the frame's `sp`, its `Out` inside the slots
`[o, o + n)` below the saves, its live set its new blocks `bufs` and the entry's, at drift `c`: `Base` at `D + c`
with `bufs` added, and `KpO`. -/
theorem base_call (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {D c : Nat} {B bufs : List Hole}
    {r r' : Reg → Word} {M M' : MachineState} {g g' : LHeap} {lv lv' : List Hole} {regs : Reg → Word}
    {Out : (Reg → Word) → MachineState → Word → Prop} {o n : Nat} (hB : Base V D B r M g lv)
    (hlv : ∀ b ∈ V.live, b ∈ lv) (h2 : regs .x2 = V.sp)
    (hOut : ∀ a, Out regs M a → V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + n) (ho : o + n ≤ 0x30)
    (hA' : AllocAt V.env.alloc M' g' lv') (hrel : PostRel lv [] (V.τ + D) c lv')
    (hperm : lv'.Perm (bufs ++ lv)) (hfresh : ∀ b ∈ bufs, b ∉ lv)
    (hfr : FrameW (HeapW V.env lv [] Out regs M) M M') (hst : V.env.Static M') (hcode : M'.code = M.code)
    (h2' : r' .x2 = V.sp) (hks : KS V r') :
    Base V (D + c) (B ++ bufs) r' M' g' lv' ∧ KpO V lv o n M M' := by
  obtain ⟨-, hsv, -, ⟨hA, hp, hbs, hhi⟩, hF, -, hcd⟩ := hB
  have hfr0 := hO.fr
  have hK := kpO_of_frame hO h2 hOut hA hfr
  have hp' : lv'.Perm (B ++ bufs ++ V.live.diff V.own) := by
    refine hperm.trans (List.perm_iff_count.2 fun x => ?_)
    have := (List.perm_iff_count.1 hp) x
    simp only [List.count_append] at this ⊢
    omega
  have hnew : ∀ b ∈ lv', b ∉ V.live → b.stop ≤ V.τ + (D + c) := fun b hb hbl => by
    by_cases hbl' : b ∈ lv
    · rcases List.mem_append.1 (hp.subset hbl') with h | h
      · rcases hbs b h with h' | ⟨-, h'⟩
        · exact absurd (hO.hheap.choose_spec.2.1 b h') hbl
        · omega
      · exact absurd (List.diff_subset _ _ h) hbl
    · have := hrel.2 b hb hbl'; omega
  obtain ⟨h0, hA0, -, hτ0⟩ := hO.hheap
  refine ⟨⟨h2', saved_slots hsv fun o' h1 h3 => hK.1 o' h3 (by omega), hks,
    ⟨hA', hp', fun b hb => ?_, Concat.hi_le_new V.env.alloc_ok.2.1 hA0 hτ0 hA' hnew
      fun b _ hbl => hA0.1.2.2.1.stop_le_hi hbl |>.trans hτ0⟩,
    FrameW.trans hF hfr fun a hw => ?_, hst, hcode.trans hcd⟩, hK⟩
  · rcases List.mem_append.1 hb with hb | hb
    · rcases hbs b hb with h | ⟨h, h'⟩
      · exact .inl h
      · exact .inr ⟨h, by omega⟩
    · by_cases ho : b ∈ V.own
      · exact .inl ho
      · exact .inr ⟨fun hl => hfresh b hb (hlv b hl),
          hnew b (hperm.symm.subset (List.mem_append_left _ hb)) fun hl => hfresh b hb (hlv b hl)⟩
  · have hss := V.env.stat_le_stack
    have hae := hO.hae
    rcases heapW_img hO h2 hOut hw with h | h | h | ⟨h1, h3, h4⟩
    · exact StepW.stack h.1 (by omega)
    · exact StepW.stack (by omega) (by omega)
    · exact StepW.static (by rw [hae]; simp only [AllocEnv.image]; omega)
        (by rw [hae]; simp only [AllocEnv.image]; omega)
    · exact StepW.free (by rw [hae]; simp only [AllocEnv.image]; omega)
        (by rw [hae]; simp only [AllocEnv.image]; omega) fun b hb => h4 b (hlv b hb)

/-- **A `col` call** (`ColC`): `col(a1, a2)` into the slot `sp + o` below the saves; from `Base` at `D`, the
continuation at `pc + 1` gets `Base` at `D + colP` with the column's blocks added, the column at the slot, the
callee-saved registers, and `KpO`; the callee's `HeapStop` is the method's `Stops` at any `P ≥ D + colP`. -/
theorem col_call (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hB : Base V D B r M g lv)
    (hlv : ∀ b ∈ V.live, b ∈ lv) {pc : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r tgt = some L.col.idx) {o : Nat}
    (ho : o + 24 ≤ 0x30) (ho8 : o % 8 = 0) (h10 : r .x10 = sl V.sp o)
    (hk : ∀ r' M' g' lv' bc, Base V (D + colP) (B ++ bc) r' M' g' lv' →
      FormAtH M' (sl V.sp o) (colRust (r .x11).toNat (r .x12).toNat) bc → AbiRegs V.sp r r' →
      KpO V lv o 24 M M' → At V (pc + 1) r' M') :
    At V pc r M := by
  have hfr := hO.fr
  have hal := hO.al
  have hstk := hO.stkC
  have h2 := hB.hsp
  have u2 : updReg r .x1 rv .x2 = V.sp := (Concat.upd_ne (by decide)).trans h2
  have u10 : updReg r .x1 rv .x10 = sl V.sp o := (Concat.upd_ne (by decide)).trans h10
  have e10 := sl_toNat hO (o := o) (by omega)
  have hOut : ∀ a, Layout.FormOut (updReg r .x1 rv) M a → V.sp.toNat + o ≤ a.toNat ∧
      a.toNat < V.sp.toNat + o + 24 := fun a ha => by
    unfold Layout.FormOut at ha; rw [u10, e10] at ha; simp only [GenF.Layouts.Form.byteSize] at ha; omega
  unfold At
  refine ContractTH.call hO.hcol (live := lv) (own := []) (τ := V.τ + D) hO.hp hi hc (by rw [h2]; omega) hB.static
    (by rw [h2]; omega) (by rw [h2]; exact (hO.win.after hB.code).callee (by omega)) hB.heap.1 (by simp)
    hB.heap.2.2.2 ⟨rfl, ?_⟩ ?_ ?_
  · rw [u2, u10, e10]
    have := hO.al
    exact ⟨by omega, .inl ⟨by omega, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩
  · intro fr st r' m' ⟨h10', hr⟩
    exact hS fr st r' m' ⟨h10', fun hroom => hr (by unfold Room at *; omega)⟩
  · intro r' m' g' live' hA' hrel ⟨bufs, hF, hperm, hfresh⟩ habi hfr' hst' hcode'
    rw [u10] at hF
    rw [h2] at habi
    have habi' := Concat.abiRegs_upd habi
    obtain ⟨a2, -, -, -, -, -, -, -, a23, a24, a25, a26, a27⟩ := id habi'
    obtain ⟨k23, k24, k25, k26, k27⟩ := hB.ks
    obtain ⟨hB', hK⟩ := base_call hO hB hlv u2 hOut ho hA' hrel hperm hfresh hfr' hst' hcode' a2
      ⟨a23.trans k23, a24.trans k24, a25.trans k25, a26.trans k26, a27.trans k27⟩
    refine hk r' m' g' live' bufs hB' ?_ habi' hK
    rwa [Concat.upd_ne (r := .x11) (by decide), Concat.upd_ne (r := .x12) (by decide)] at hF

end Rv64mc.ProofF.Layout.StateDerived
