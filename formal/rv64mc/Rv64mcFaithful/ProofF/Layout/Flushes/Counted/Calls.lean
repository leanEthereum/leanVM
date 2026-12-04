/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Counted.Calls

  **`counted`'s cuts before the pushes**: a call owning nothing whose `Out` is a frame slot keeps `Cut` with its new
  blocks added at the bound raised by its drift (`cut_call`), and keeps the frame slots outside its `Out` and every
  word of a block in use (`KpC`); `col_callC` and `concat_callC` make the calls through `ContractTH.call`, the
  callee's `HeapStop` mapped to `Stops`. Stores into the frame's slots below the saves keep `Cut` (`Cut.store`), and
  `Cut` is `PC` (`Cut.toPC`). As `StateDerived/Calls.lean`, for this frame and write set.

  ## Main definitions

  * `KpC`

  ## Main results

  * `savedC_slots`, `heapW_imgC`, `kpC_of_frame`, `hdrH_cut`, `srcH_cut`, `cut_call`, `col_callC`, `concat_callC`
  * `Cut.store`, `Cut.regs`, `Cut.toPC`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Counted.Push
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec

namespace Rv64mc.ProofF.Layout.Counted

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Auto (allocAt_frame keepA_out keepA_live)
open Rv64mc.ProofF.Layout.StateDerived (Ent At Stops HA Img blk_img)
open Rv64mc.GenF.Verifier.Layout.Flushes.Counted (Link tmpl)

variable {V : Ent} {L : Link} {nK nD nC nG : Nat} {A : Args}

/-- **The frame slots outside `[o, o + n)` and the words of the blocks in use `lv`** as in `Ms`: what a call whose
`Out` is those slots keeps. -/
def KpC (V : Ent) (lv : List Hole) (o n : Nat) (Ms M : MachineState) : Prop :=
  (∀ o', o' < 0xd0 → (o' < o ∨ o + n ≤ o') → M.getMem (spC V + BitVec.ofNat 64 o') =
    Ms.getMem (spC V + BitVec.ofNat 64 o')) ∧
    ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = Ms.getMem a

/-- **The saves kept** by a memory agreeing on the frame's slots from `0x78`. -/
theorem savedC_slots {M M' : MachineState} (hS : Saved V M)
    (hk : ∀ o', 0x78 ≤ o' → o' < 0xd0 →
      M'.getMem (spC V + BitVec.ofNat 64 o') = M.getMem (spC V + BitVec.ofNat 64 o')) : Saved V M' := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := hS
  exact ⟨(hk 0xc8 (by omega) (by omega)).trans s1, (hk 0xc0 (by omega) (by omega)).trans s2,
    (hk 0xb8 (by omega) (by omega)).trans s3, (hk 0xb0 (by omega) (by omega)).trans s4,
    (hk 0xa8 (by omega) (by omega)).trans s5, (hk 0xa0 (by omega) (by omega)).trans s6,
    (hk 0x98 (by omega) (by omega)).trans s7, (hk 0x90 (by omega) (by omega)).trans s8,
    (hk 0x88 (by omega) (by omega)).trans s9, (hk 0x80 (by omega) (by omega)).trans s10,
    (hk 0x78 (by omega) (by omega)).trans s11⟩

/-- **A heap contract's write set on the image**, entered from the frame's `sp` owning nothing, its `Out` inside the
slots `[o, o + n)`: the stack below the frame, those slots, the allocator's static, the heap outside `lv`. -/
theorem heapW_imgC (hO : Ok V L nK nD nC nG A) {lv : List Hole}
    {Out : (Reg → Word) → MachineState → Word → Prop} {regs : Reg → Word} {M : MachineState} {o n : Nat}
    (h2 : regs .x2 = spC V)
    (hOut : ∀ a, Out regs M a → (spC V).toNat + o ≤ a.toNat ∧ a.toNat < (spC V).toNat + o + n)
    {a : Word} (h : HeapW V.env lv [] Out regs M a) :
    (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (spC V).toNat) ∨
      ((spC V).toNat + o ≤ a.toNat ∧ a.toNat < (spC V).toNat + o + n) ∨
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
theorem kpC_of_frame (hO : Ok V L nK nD nC nG A) {lv : List Hole}
    {Out : (Reg → Word) → MachineState → Word → Prop} {regs : Reg → Word} {M M' : MachineState} {g : LHeap}
    {o n : Nat} (h2 : regs .x2 = spC V)
    (hOut : ∀ a, Out regs M a → (spC V).toNat + o ≤ a.toNat ∧ a.toNat < (spC V).toNat + o + n)
    (hA : AllocAt V.env.alloc M g lv) (hf : FrameW (HeapW V.env lv [] Out regs M) M M') : KpC V lv o n M M' := by
  have hfr := hO.fr
  have hss := V.env.stat_le_stack
  rw [hO.hae] at hss; simp only [AllocEnv.image] at hss
  refine ⟨fun o' ho' hw => hf _ fun h => ?_, fun c hc a ha => hf _ fun h => ?_⟩
  · have := slC_toNat hO ho'
    rcases heapW_imgC hO h2 hOut h with h | h | h | h <;> omega
  · have hb := blkC hO hA hc
    have ha' := ha
    simp only [Hole.Mem, Hole.stop] at ha'
    rcases heapW_imgC hO h2 hOut h with h | h | h | ⟨-, -, h⟩
    · omega
    · omega
    · omega
    · exact h c hc ha

/-- **A header of the entry for a callee owning nothing**, entered from the frame's `sp`, the entry's unowned blocks
in use. -/
theorem hdrH_cut (hO : Ok V L nK nD nC nG A) {lv : List Hole} (hlv : ∀ b ∈ V.live, b ∉ V.own → b ∈ lv) {a n : Nat}
    (h : HdrH V.live V.own V.top a n) : HdrH lv [] (spC V) a n := by
  have hf := hO.fr
  obtain ⟨h8, h | ⟨b, hb, hbo, h1, h2⟩⟩ := h
  · exact ⟨h8, .inl ⟨by omega, h.2⟩⟩
  · exact ⟨h8, .inr ⟨b, hlv b hb hbo, by simp, h1, h2⟩⟩

/-- **A borrowed slice of the entry for a callee owning nothing.** -/
theorem srcH_cut (hO : Ok V L nK nD nC nG A) {lv : List Hole} (hlv : ∀ b ∈ V.live, b ∉ V.own → b ∈ lv) {a n : Nat}
    (h : SrcH V.live V.own V.top a n) : SrcH lv [] (spC V) a n :=
  h.imp id (hdrH_cut hO hlv)

/-- **`Cut` after a call** owning nothing, entered at `τ + D` from the frame's `sp`, its `Out` inside the slots
`[o, o + n)` below the saves, its live set its new blocks `bufs` and the entry's, at drift `c`: `Cut` at `D + c`
with `bufs` added, and `KpC`. -/
theorem cut_call (hO : Ok V L nK nD nC nG A) {D c : Nat} {B bufs : List Hole}
    {r r' : Reg → Word} {M M' : MachineState} {g g' : LHeap} {lv lv' : List Hole} {regs : Reg → Word}
    {Out : (Reg → Word) → MachineState → Word → Prop} {o n : Nat} (hB : Cut V A.cbs D B r M g lv)
    (hlv : ∀ b ∈ V.live, b ∉ A.cbs → b ∈ lv) (h2 : regs .x2 = spC V)
    (hOut : ∀ a, Out regs M a → (spC V).toNat + o ≤ a.toNat ∧ a.toNat < (spC V).toNat + o + n) (ho : o + n ≤ 0x78)
    (hA' : AllocAt V.env.alloc M' g' lv') (hrel : PostRel lv [] (V.τ + D) c lv')
    (hperm : lv'.Perm (bufs ++ lv)) (hfresh : ∀ b ∈ bufs, b ∉ lv)
    (hfr : FrameW (HeapW V.env lv [] Out regs M) M M') (hst : V.env.Static M') (hcode : M'.code = M.code)
    (h2' : r' .x2 = spC V) (hks : KS V r') :
    Cut V A.cbs (D + c) (B ++ bufs) r' M' g' lv' ∧ KpC V lv o n M M' := by
  obtain ⟨-, hsv, -, ⟨hA, hp, hbs, hhi⟩, hF, -, hcd⟩ := hB
  have hfr0 := hO.fr
  have hK := kpC_of_frame hO h2 hOut hA hfr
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
  refine ⟨⟨h2', savedC_slots hsv fun o' h1 h3 => hK.1 o' h3 (by omega), hks,
    ⟨hA', hp', fun b hb => ?_, Concat.hi_le_new V.env.alloc_ok.2.1 hA0 hτ0 hA' hnew
      fun b _ hbl => hA0.1.2.2.1.stop_le_hi hbl |>.trans hτ0⟩,
    FrameW.trans hF hfr fun a hw => ?_, hst, hcode.trans hcd⟩, hK⟩
  · rcases List.mem_append.1 hb with hb | hb
    · rcases hbs b hb with h | ⟨h, h'⟩
      · exact .inl h
      · exact .inr ⟨h, by omega⟩
    · by_cases ho : b ∈ V.own
      · exact .inl ho
      · have hnl : b ∉ V.live := fun hl => hfresh b hb (hp.symm.subset
          (List.mem_append_right _ (hO.toImg.mem_diff hl ho)))
        exact .inr ⟨hnl, hnew b (hperm.symm.subset (List.mem_append_left _ hb)) hnl⟩
  · have hss := V.env.stat_le_stack
    have hae := hO.hae
    rcases heapW_imgC hO h2 hOut hw with h | h | h | ⟨h1, h3, h4⟩
    · exact .inl ⟨h.1, by omega⟩
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inr (.inl (by rw [hae]; simp only [AllocEnv.image]; omega)))
    · refine .inr (.inr (.inr ⟨by rw [hae]; simp only [AllocEnv.image]; omega,
        by rw [hae]; simp only [AllocEnv.image]; omega, fun ⟨b, hb, hbc, hm⟩ => h4 b (hlv b hb hbc) hm⟩))

/-- **A `col` call** (`ColC`): `col(a1, a2)` into the slot `sp + o` below the saves; from `Cut` at `D`, the
continuation at `pc + 1` gets `Cut` at `D + colP` with the column's blocks added, the column at the slot, the
callee-saved registers, `KpC`, the blocks fresh; the callee's `HeapStop` is the method's `Stops` at any
`P ≥ D + colP`. -/
theorem col_callC (hO : Ok V L nK nD nC nG A) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hB : Cut V A.cbs D B r M g lv)
    (hlv : ∀ b ∈ V.live, b ∉ A.cbs → b ∈ lv) {pc : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r tgt = some L.col.idx) {o : Nat}
    (ho : o + 24 ≤ 0x78) (ho8 : o % 8 = 0) (h10 : r .x10 = spC V + BitVec.ofNat 64 o)
    (hk : ∀ r' M' g' lv' bc, Cut V A.cbs (D + colP) (B ++ bc) r' M' g' lv' →
      FormAtH M' (spC V + BitVec.ofNat 64 o) (colRust (r .x11).toNat (r .x12).toNat) bc → AbiRegs (spC V) r r' →
      KpC V lv o 24 M M' → (∀ b ∈ bc, b ∉ lv) → lv'.Perm (bc ++ lv) → At V (pc + 1) r' M') :
    At V pc r M := by
  have hfr := hO.fr
  have hal := hO.al
  have hstk := hO.stkC
  have h2 := hB.hsp
  have u2 : updReg r .x1 rv .x2 = spC V := (Concat.upd_ne (by decide)).trans h2
  have u10 : updReg r .x1 rv .x10 = spC V + BitVec.ofNat 64 o := (Concat.upd_ne (by decide)).trans h10
  have e10 := slC_toNat hO (o := o) (by omega)
  have hOut : ∀ a, Layout.FormOut (updReg r .x1 rv) M a → (spC V).toNat + o ≤ a.toNat ∧
      a.toNat < (spC V).toNat + o + 24 := fun a ha => by
    unfold Layout.FormOut at ha; rw [u10, e10] at ha; simp only [GenF.Layouts.Form.byteSize] at ha; omega
  unfold At
  refine ContractTH.call hO.hcol (live := lv) (own := []) (τ := V.τ + D) hO.hp hi hc (by rw [h2]; omega) hB.static
    (by rw [h2]; omega) (by rw [h2]; exact (hO.win.after hB.code).callee (by omega)) hB.heap.1 (by simp)
    hB.heap.2.2.2 ⟨rfl, ?_⟩ ?_ ?_
  · rw [u2, u10, e10]
    exact ⟨by omega, .inl ⟨by omega, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩
  · intro fr st r' m' ⟨h10', hr⟩
    exact hS fr st r' m' ⟨h10', fun hroom => hr (by unfold Room at *; omega)⟩
  · intro r' m' g' live' hA' hrel ⟨bufs, hF, hperm, hfresh⟩ habi hfr' hst' hcode'
    rw [u10] at hF
    rw [h2] at habi
    have habi' := Concat.abiRegs_upd habi
    obtain ⟨a2, -, -, -, -, -, -, -, -, -, -, a26, a27⟩ := id habi'
    obtain ⟨k26, k27⟩ := hB.ks
    obtain ⟨hB', hK⟩ := cut_call hO hB hlv u2 hOut ho hA' hrel hperm hfresh hfr' hst' hcode' a2
      ⟨a26.trans k26, a27.trans k27⟩
    refine hk r' m' g' live' bufs hB' ?_ habi' hK hfresh hperm
    rwa [Concat.upd_ne (r := .x11) (by decide), Concat.upd_ne (r := .x12) (by decide)] at hF

/-- **A `concat` call** (`ConcatFormC`) on the three slices at `sp + 0x30`, into the slot `sp + o` below the
saves; from `Cut` at `D`, the continuation at `pc + 1` gets `Cut` at `D + concatP ss` with the result's blocks
added, the result at the slot, the callee-saved registers, `KpC`, the blocks fresh; the callee's `HeapStop` is the
method's `Stops` at any `P ≥ D + concatP ss`. -/
theorem concat_callC (hO : Ok V L nK nD nC nG A) {ss : List (List Form)} {D P : Nat} (hP : D + concatP ss ≤ P)
    (hS : Stops V P) {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Cut V A.cbs D B r M g lv) (hlv : ∀ b ∈ V.live, b ∉ A.cbs → b ∈ lv) {pc : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some L.concat.idx) {o : Nat} (ho : o + 24 ≤ 0x30) (ho8 : o % 8 = 0)
    (h10 : r .x10 = spC V + BitVec.ofNat 64 o) (h11 : r .x11 = spC V + 48#64) (h3 : ss.length = 3)
    (hss : ∀ k (h : k < ss.length),
      M.getMem (spC V + 48#64 + BitVec.ofNat 64 (16 * k + 8)) = BitVec.ofNat 64 ss[k].length ∧
      SrcH lv [] (spC V) (M.getMem (spC V + 48#64 + BitVec.ofNat 64 (16 * k + 0))).toNat (24 * ss[k].length) ∧
      ∃ sbs, FormSliceAtH M (M.getMem (spC V + 48#64 + BitVec.ofNat 64 (16 * k + 0))) ss[k] sbs ∧ ∀ b ∈ sbs, b ∈ lv)
    (hk : ∀ r' M' g' lv' bc, Cut V A.cbs (D + concatP ss) (B ++ bc) r' M' g' lv' →
      FormsAtH M' (spC V + BitVec.ofNat 64 o) ss.flatten bc → AbiRegs (spC V) r r' →
      KpC V lv o 24 M M' → (∀ b ∈ bc, b ∉ lv) → lv'.Perm (bc ++ lv) → At V (pc + 1) r' M') :
    At V pc r M := by
  have hfr := hO.fr
  have hal := hO.al
  have hstk := hO.stkK
  have h2 := hB.hsp
  have u2 : updReg r .x1 rv .x2 = spC V := (Concat.upd_ne (by decide)).trans h2
  have u10 : updReg r .x1 rv .x10 = spC V + BitVec.ofNat 64 o := (Concat.upd_ne (by decide)).trans h10
  have u11 : updReg r .x1 rv .x11 = spC V + 48#64 := (Concat.upd_ne (by decide)).trans h11
  have e10 := slC_toNat hO (o := o) (by omega)
  have e11 := slC_toNat hO (o := 48) (by omega)
  have hOut : ∀ a, Layout.FormOut (updReg r .x1 rv) M a → (spC V).toNat + o ≤ a.toNat ∧
      a.toNat < (spC V).toNat + o + 24 := fun a ha => by
    unfold Layout.FormOut at ha; rw [u10, e10] at ha; simp only [GenF.Layouts.Form.byteSize] at ha; omega
  unfold At
  refine ContractTH.call (hO.hcat ss) (live := lv) (own := []) (τ := V.τ + D) hO.hp hi hc (by rw [h2]; omega)
    hB.static (by rw [h2]; omega) (by rw [h2]; exact (hO.win.after hB.code).callee (by omega)) hB.heap.1 (by simp)
    hB.heap.2.2.2 ⟨rfl, h3, ?_, ?_, ?_⟩ ?_ ?_
  · rw [u2, u10, e10]
    exact ⟨by omega, .inl ⟨by omega, by simp only [GenF.Layouts.Vec.byteSize]; omega⟩⟩
  · rw [u2, u11]
    exact ⟨by have := slC_al hO (o := 48) (by omega) (by omega); exact this, .inl ⟨by rw [e11]; omega,
      by rw [e11]; simp only [GenF.Layouts.SliceE.byteSize]; omega⟩⟩
  · intro k hk'
    rw [u2, u11]
    exact hss k hk'
  · intro fr st r' m' ⟨h10', hr⟩
    exact hS fr st r' m' ⟨h10', fun hroom => hr (by unfold Room at *; omega)⟩
  · intro r' m' g' live' hA' hrel ⟨bufs, hF, hperm, hfresh⟩ habi hfr' hst' hcode'
    rw [u10] at hF
    rw [h2] at habi
    have habi' := Concat.abiRegs_upd habi
    obtain ⟨a2, -, -, -, -, -, -, -, -, -, -, a26, a27⟩ := id habi'
    obtain ⟨k26, k27⟩ := hB.ks
    obtain ⟨hB', hK⟩ := cut_call hO hB hlv u2 hOut (by omega) hA' hrel hperm hfresh hfr' hst' hcode' a2
      ⟨a26.trans k26, a27.trans k27⟩
    exact hk r' m' g' live' bufs hB' hF habi' hK hfresh hperm

/-- **A cut's registers swapped** for others with the same `sp` and callee-saved registers. -/
theorem Cut.regs {cbs : List Hole} {D : Nat} {B : List Hole} {r r' : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (h : Cut V cbs D B r M g lv) (h2 : r' .x2 = spC V) (hks : KS V r') : Cut V cbs D B r' M g lv :=
  ⟨h2, h.saved, hks, h.heap, h.frame, h.static, h.code⟩

/-- **`Cut` after stores** into the frame's slots below the saves. -/
theorem Cut.store (hO : Ok V L nK nD nC nG A) {cbs : List Hole} {D : Nat} {B : List Hole} {r r' : Reg → Word}
    {M M' : MachineState} {g : LHeap} {lv : List Hole} (hB : Cut V cbs D B r M g lv)
    (hF : ∀ a : Word, ¬((spC V).toNat ≤ a.toNat ∧ a.toNat < (spC V).toNat + 0x78) → M'.getMem a = M.getMem a)
    (hcode : M'.code = M.code) (h2 : r' .x2 = spC V) (hks : KS V r') : Cut V cbs D B r' M' g lv := by
  have hfr0 := hO.fr
  have hl := V.env.layout
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hO.win
  have hF' : FrameW (fun a : Word => (spC V).toNat ≤ a.toNat ∧ a.toNat < (spC V).toNat + 0x78) M M' := hF
  refine ⟨h2, savedC_slots hB.saved fun o' h1 h3 => hF _ ?_, hks, ⟨allocAt_frame hB.heap.1 hF' fun a ha =>
    keepA_out hB.heap.1.1 ⟨by omega, by omega⟩, hB.heap.2⟩, FrameW.trans hB.frame hF' fun a ha => .inl ⟨by omega,
    by omega⟩, EnvH.static_frameW hB.static hF' fun a ha => .inr (by omega), hcode.trans hB.code⟩
  have := slC_toNat hO (o := o') (by omega)
  omega

/-- **`Cut` is `PC`**: `counter`'s blocks are owned, so `Wc` lies in the contract's `HeapW`. -/
theorem Cut.toPC (hO : Ok V L nK nD nC nG A) {D : Nat} {B : List Hole} {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (hB : Cut V A.cbs D B r M g lv) : PC V D B r M g lv := by
  have hco : ∀ b ∈ A.cbs, b ∈ V.own := fun b hb => by rw [hO.pre.1]; exact List.mem_append_right _ hb
  refine ⟨hB.hsp, hB.saved, hB.ks, hB.heap, fun a ha => hB.frame a fun h => ha ?_, hB.static, hB.code⟩
  rcases h with h | h | h | ⟨h1, h3, hp⟩
  · exact .inl (by rw [hO.hsp]; exact h)
  · exact h.elim
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h1, h3, fun ⟨b, hb, hbo, hm⟩ => hp ⟨b, hb, fun hc => hbo (hco b hc), hm⟩⟩))

/-- A frame slot from the frame's top. -/
theorem slC_top (V : Ent) (o : Nat) :
    spC V + BitVec.ofNat 64 o = V.top + BitVec.ofNat 64 (2 ^ 64 - 0xd0 + o) := by
  unfold spC
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **The memory after the prologue**: `ra`, `s0`, `s1`, `s2` to `s9` stored below `top`. -/
abbrev memPC (V : Ent) : MachineState :=
  ((((((((((V.m0.setMem (V.top + 18446744073709551608#64) V.ret).setMem (V.top + 18446744073709551600#64)
    (V.R0 .x8)).setMem (V.top + 18446744073709551592#64) (V.R0 .x9)).setMem (V.top + 18446744073709551584#64)
    (V.R0 .x18)).setMem (V.top + 18446744073709551576#64) (V.R0 .x19)).setMem (V.top + 18446744073709551568#64)
    (V.R0 .x20)).setMem (V.top + 18446744073709551560#64) (V.R0 .x21)).setMem (V.top + 18446744073709551552#64)
    (V.R0 .x22)).setMem (V.top + 18446744073709551544#64) (V.R0 .x23)).setMem (V.top + 18446744073709551536#64)
    (V.R0 .x24)).setMem (V.top + 18446744073709551528#64) (V.R0 .x25)

set_option hygiene false in
/-- Two words below the frame's top apart (with `hs` and the word's bounds in scope). -/
local macro "nevC" : tactic => `(tactic| (
  apply Tactic.ne_of_toNat
  first
  | rw [hs _ (by decide) (by decide), hs _ (by decide) (by decide)]; simp only [BitVec.toNat_ofNat]; omega
  | rw [hs _ (by decide) (by decide)]; simp only [BitVec.toNat_ofNat]; omega))

/-- **`Cut` after the prologue**, owning the entry's owned blocks. -/
theorem cut_entry (hO : Ok V L nK nD nC nG A) {r : Reg → Word} (h2 : r .x2 = spC V) (hks : KS V r) :
    ∃ g, Cut V A.cbs 0 V.own r (memPC V) g V.live ∧
      ∀ a : Word, ¬(V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat) →
        (memPC V).getMem a = V.m0.getMem a := by
  have hfr := hO.fr
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hO.win
  have hl := V.env.layout
  obtain ⟨g, hA, hown, hτ⟩ := hO.hheap
  have hs : ∀ c : Word, 18446744073709551408 ≤ c.toNat → c.toNat ≤ 18446744073709551608 →
      (V.top + c).toNat = V.top.toNat - (2 ^ 64 - c.toNat) := fun c h1 h2 => toNat_neg (by omega) (by omega)
  have hk : ∀ a : Word, ¬(V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat) →
      (memPC V).getMem a = V.m0.getMem a := fun a ha => by
    unfold memPC
    simp (disch := nevC) only [MachineState.getMem_setMem_ne]
  have hF : FrameW (fun a => V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat) V.m0 (memPC V) := hk
  refine ⟨g, ⟨h2, ?_, hks, ⟨allocAt_frame hA hF fun a h => keepA_out hA.1 ⟨by omega, by omega⟩,
    (List.subperm_append_diff_self_of_count_le (List.subperm_ext_iff.1 (hO.pre.2.1.subperm hown))).symm,
    fun b hb => .inl hb, by omega⟩, fun a ha => hk a fun h => ha (.inl h),
    EnvH.static_frameW hO.st hF fun a h => .inr (by omega), by simp only [MachineState.code_setMem]⟩, hk⟩
  unfold Saved memPC
  simp only [slC_top V 0xc8, slC_top V 0xc0, slC_top V 0xb8, slC_top V 0xb0, slC_top V 0xa8, slC_top V 0xa0,
    slC_top V 0x98, slC_top V 0x90, slC_top V 0x88, slC_top V 0x80, slC_top V 0x78]
  simp (disch := nevC) only [Nat.reducePow, Nat.reduceSub, Nat.reduceAdd, MachineState.getMem_setMem_ne,
    MachineState.getMem_setMem_eq, and_self]

end Rv64mc.ProofF.Layout.Counted
