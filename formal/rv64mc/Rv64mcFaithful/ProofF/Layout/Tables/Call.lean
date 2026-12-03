/-
  Rv64mcFaithful.ProofF.Layout.Tables.Call

  **Calls of heap contracts inside `tables`**, for the parts that call `col` or `prod` (and later parts' other
  `ContractTH` callees). A call owning nothing whose `Out` is a frame slot keeps `Base` with its new blocks added at
  the bound raised by its drift (`base_call`), and keeps the frame slots outside its `Out` and every word of a block in
  use (`KpO`). `fresh_call` makes a call of a contract returning a fresh `Form` into a frame slot (`ColC`'s and
  `ProdC`'s shape) through `ContractTH.call`, the callee's `HeapStop` mapped to the part's `Stops`; `col_call` and
  `prod_call` are its two instances. `base_storeB` keeps `Base` through stores into a block it lists.

  ## Main definitions

  * `KpO`: the frame slots outside `[o, o + n)` and the words of the blocks in use as in a starting memory

  ## Main results

  * `blk_lo`, `heapW_img`, `kpO_of_frame`, `KpO.form`, `KpO.flushes`, `KpO.arr`
  * `base_call`, `fresh_call`, `col_call`, `prod_call`, `stops_mono`, `base_storeB`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.Free
import Rv64mcFaithful.ProofF.Layout.Concat.Defs

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

/-- **The frame slots outside `[o, o + n)` and the words of the blocks in use `lv`** as in `Ms`: what a call whose
`Out` is those slots keeps. -/
def KpO (V : Ent) (lv : List Hole) (o n : Nat) (Ms M : MachineState) : Prop :=
  (∀ o', o' < 0x600 → (o' < o ∨ o + n ≤ o') → M.getMem (sl V.sp o') = Ms.getMem (sl V.sp o')) ∧
    ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = Ms.getMem a

/-- **A block in use lies in the image's heap**, from `0x20000000` to `0x78000000`. -/
theorem blk_lo (hO : Ok V L need) {M : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) {b : Hole} (hb : b ∈ lv) :
    0x20000000 ≤ b.addr ∧ b.addr + b.size ≤ 0x78000000 := by
  have hk := hA.1.2.2.1.block b hb
  have hbot := hA.1.1
  have htp := hA.1.2.1
  rw [hO.fx.hae] at hbot htp
  simp only [AllocEnv.image, Hole.stop] at hbot htp hk
  omega

/-- **A heap contract's write set on the image**, entered from the frame's `sp` owning nothing, its `Out` inside
the slots `[o, o + n)`: the stack below the frame, those slots, the allocator's static, the heap outside `lv`. -/
theorem heapW_img (hO : Ok V L need) {lv : List Hole} {Out : (Reg → Word) → MachineState → Word → Prop}
    {regs : Reg → Word} {M : MachineState} {o n : Nat} (h2 : regs .x2 = V.sp)
    (hOut : ∀ a, Out regs M a → V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + n) {a : Word}
    (h : HeapW V.env lv [] Out regs M a) :
    (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat) ∨
      (V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + n) ∨
      (0xa0002008 ≤ a.toNat ∧ a.toNat < 0xa0002038) ∨
      (0x20000000 ≤ a.toNat ∧ a.toNat < 0x78000000 ∧ ∀ c ∈ lv, ¬ c.Mem a.toNat) := by
  have hae := hO.fx.hae
  rcases h with h | h | h | ⟨h1, h3, hp⟩
  · rw [h2] at h; exact .inl h
  · exact .inr (.inl (hOut a h))
  · rw [hae] at h; simp only [AllocEnv.image] at h; exact .inr (.inr (.inl h))
  · rw [hae] at h1 h3; simp only [AllocEnv.image] at h1 h3
    exact .inr (.inr (.inr ⟨h1, h3, fun c hc hm => hp ⟨c, hc, by simp, hm⟩⟩))

/-- **What such a call keeps**: the frame slots outside its `Out`, every word of a block in use. -/
theorem kpO_of_frame (hO : Ok V L need) {lv : List Hole} {Out : (Reg → Word) → MachineState → Word → Prop}
    {regs : Reg → Word} {M M' : MachineState} {g : LHeap} {o n : Nat} (h2 : regs .x2 = V.sp)
    (hOut : ∀ a, Out regs M a → V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + n)
    (hA : AllocAt V.env.alloc M g lv) (hf : FrameW (HeapW V.env lv [] Out regs M) M M') : KpO V lv o n M M' := by
  have hfr := hO.fr
  have hss := V.env.stat_le_stack
  rw [hO.fx.hae] at hss; simp only [AllocEnv.image] at hss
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

theorem KpO.form {lv : List Hole} {o n : Nat} {Ms M : MachineState} (hK : KpO V lv o n Ms M) {a : Nat}
    (ha : a + 24 ≤ 0x600) (hw : a + 24 ≤ o ∨ o + n ≤ a) {f : Form} {bs : List Hole}
    (hF : FormAtH Ms (sl V.sp a) f bs) (hbs : ∀ b ∈ bs, b ∈ lv) : FormAtH M (sl V.sp a) f bs :=
  hF.keep (frameW_ne Ms M) (fun k hk h => h (by rw [Layout.addN]; exact hK.1 _ (by omega) (by omega)))
    fun b hb x h1 h2 h => h (hK.2 b (hbs b hb) x ⟨h1, h2⟩)

theorem KpO.flushes {lv : List Hole} {o n : Nat} {Ms M : MachineState} (hK : KpO V lv o n Ms M) {a : Nat}
    (ha : a + 48 ≤ 0x600) (hw : a + 48 ≤ o ∨ o + n ≤ a) {f : Flushes} {bs : List Hole}
    (hF : FlushesAtH Ms (sl V.sp a) f bs) (hbs : ∀ b ∈ bs, b ∈ lv) : FlushesAtH M (sl V.sp a) f bs :=
  flushes_keepG (frameW_ne Ms M) (fun k hk h => h (by rw [Layout.addN]; exact hK.1 _ (by omega) (by omega))) hF
    fun b hb x h1 h2 h => h (hK.2 b (hbs b hb) x ⟨h1, h2⟩)

/-- **An array of `Form`s inside a block in use**, its elements' blocks in use, is kept. -/
theorem KpO.arr {lv : List Hole} {o n : Nat} {Ms M : MachineState} (hK : KpO V lv o n Ms M) {p : Word}
    {xs : List Form} {ebs : List (List Hole)} (h : Layout.ArrH 24 FormAtH Ms p xs ebs)
    (hp : p.toNat + 24 * xs.length < 2 ^ 64) {b : Hole} (hb : b ∈ lv) (h1 : b.addr ≤ p.toNat)
    (h3 : p.toNat + 24 * xs.length ≤ b.addr + b.size) (hbs : ∀ c ∈ ebs.flatten, c ∈ lv) :
    Layout.ArrH 24 FormAtH M p xs ebs :=
  Layout.ArrH.keepF h hp fun y hy => by
    rcases hy with hy | ⟨c, hc, hm⟩
    · exact hK.2 b hb y (by simp only [Hole.Mem, Hole.stop]; omega)
    · exact hK.2 c (hbs c hc) y hm

/-- **`Base` after a call** owning nothing, entered at `τ + D` from the frame's `sp`, its `Out` inside the slots
`[o, o + n)`, its live set its new blocks `bufs` and the entry's, at drift `c`: `Base` at `D + c` with `bufs` added,
and `KpO`. -/
theorem base_call (hO : Ok V L need) {D c : Nat} {B bufs : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    {g g' : LHeap} {lv lv' : List Hole} {regs : Reg → Word} {Out : (Reg → Word) → MachineState → Word → Prop}
    {o n : Nat} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) (h2 : regs .x2 = V.sp)
    (hOut : ∀ a, Out regs M a → V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + n) (ho1 : 0x18 ≤ o)
    (ho2 : o + n ≤ 0x598) (hA' : AllocAt V.env.alloc M' g' lv') (hrel : PostRel lv [] (V.τ + D) c lv')
    (hperm : lv'.Perm (bufs ++ lv)) (hfresh : ∀ b ∈ bufs, b ∉ lv)
    (hfr : FrameW (HeapW V.env lv [] Out regs M) M M') (hst : V.env.Static M') (hcode : M'.code = M.code)
    (h2' : r' .x2 = V.sp) :
    Base V.env V.sp V.R0 V.m0 V.live V.τ (D + c) (B ++ bufs) r' M' g' lv' ∧ KpO V lv o n M M' := by
  obtain ⟨-, hsv, hsr, ⟨hA, hp, hbs, hhi⟩, hF, -, hcd⟩ := hB
  have hfr0 := hO.fr
  have hK := kpO_of_frame hO h2 hOut hA hfr
  have hlv : ∀ b ∈ V.live, b ∈ lv := fun b hb => hp.symm.subset (List.mem_append_right _ hb)
  have e : ∀ o', o' < 0x600 → (o' < 0x18 ∨ 0x598 ≤ o') → M'.getMem (sl V.sp o') = M.getMem (sl V.sp o') :=
    fun o' h1 h3 => hK.1 o' h1 (by omega)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := hsv
  have hp' : lv'.Perm (B ++ bufs ++ V.live) :=
    hperm.trans ((hp.append_left bufs).trans (by
      rw [← List.append_assoc]; exact List.perm_append_comm.append_right _))
  have hnew : ∀ b ∈ lv', b ∉ V.live → b.stop ≤ V.τ + (D + c) := fun b hb hbl => by
    by_cases hbl' : b ∈ lv
    · rcases List.mem_append.1 (hp.subset hbl') with h | h
      · have := (hbs b h).2; omega
      · exact absurd h hbl
    · have := hrel.2 b hb hbl'; omega
  obtain ⟨h0, hA0, -, hτ0⟩ := hO.fx.hheap
  refine ⟨⟨h2', ⟨(e _ (by decide) (by decide)).trans s1, (e _ (by decide) (by decide)).trans s2,
    (e _ (by decide) (by decide)).trans s3, (e _ (by decide) (by decide)).trans s4,
    (e _ (by decide) (by decide)).trans s5, (e _ (by decide) (by decide)).trans s6,
    (e _ (by decide) (by decide)).trans s7, (e _ (by decide) (by decide)).trans s8,
    (e _ (by decide) (by decide)).trans s9, (e _ (by decide) (by decide)).trans s10,
    (e _ (by decide) (by decide)).trans s11, (e _ (by decide) (by decide)).trans s12,
    (e _ (by decide) (by decide)).trans s13⟩, (e _ (by decide) (by decide)).trans hsr,
    ⟨hA', hp', fun b hb => ?_, Concat.hi_le_new V.env.alloc_ok.2.1 hA0 hτ0 hA' hnew
      fun b _ hbl => hA0.1.2.2.1.stop_le_hi hbl |>.trans hτ0⟩,
    FrameW.trans hF hfr fun a hw => ?_, hst, hcode.trans hcd⟩, hK⟩
  · rcases List.mem_append.1 hb with hb | hb
    · have := hbs b hb; exact ⟨this.1, by omega⟩
    · exact ⟨fun hl => hfresh b hb (hlv b hl),
        hnew b (hperm.symm.subset (List.mem_append_left _ hb)) fun hl => hfresh b hb (hlv b hl)⟩
  · have hss := V.env.stat_le_stack
    have hae := hO.fx.hae
    rw [sp_add]
    rcases heapW_img hO h2 hOut hw with h | h | h | ⟨h1, h3, h4⟩
    · exact StepW.stack h.1 (by omega)
    · exact StepW.stack (by omega) (by omega)
    · exact StepW.static (by rw [hae]; simp only [AllocEnv.image]; omega)
        (by rw [hae]; simp only [AllocEnv.image]; omega)
    · exact StepW.free (by rw [hae]; simp only [AllocEnv.image]; omega)
        (by rw [hae]; simp only [AllocEnv.image]; omega) fun b hb => h4 b (hlv b hb)

/-- **A part's stop at a lower bound.** -/
theorem stops_mono {P P' : Nat} (h : Stops V P) (hP : P' ≤ P) : Stops V P' :=
  fun fr st r' m' ⟨h10, hr⟩ => h fr st r' m' ⟨h10, fun hroom => hr (by unfold Room at *; omega)⟩

/-- **A call of a contract returning a fresh `Form` into a frame slot** (`ColC`'s and `ProdC`'s shape: owning
nothing, the slot `sp + o` in `a0`, peak and drift `c`): from `Base` at `D`, the continuation at `pc + 1` gets `Base`
at `D + c` with the `Form`'s blocks added, the `Form` at the slot, the callee-saved registers, and `KpO`; the callee's
`HeapStop` is the part's `Stops` at any `P ≥ D + c`. -/
theorem fresh_call (hO : Ok V L need) {f nC c : Nat} {F : (Reg → Word) → Form}
    (hC : ContractTH V.env V.p f nC
      (fun live own _ regs _ => own = [] ∧ HdrH live own (regs .x2) (regs .x10).toNat GenF.Layouts.Form.byteSize)
      (fun live _ _ regs _ _ m' live' => FreshForm (F regs) live regs m' live') Layout.FormOut (fun _ _ => c)
      (fun _ _ => c))
    (hn : 0x600 + nC ≤ need) {D P : Nat} (hP : D + c ≤ P) (hS : Stops V P)
    {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) {pc : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r tgt = some f) {o : Nat}
    (ho1 : 0x18 ≤ o) (ho2 : o + 24 ≤ 0x598) (ho8 : o % 8 = 0) (h10 : r .x10 = sl V.sp o)
    (hk : ∀ r' M' g' lv' bc, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + c) (B ++ bc) r' M' g' lv' →
      FormAtH M' (sl V.sp o) (F (updReg r .x1 rv)) bc → AbiRegs V.sp r r' → KpO V lv o 24 M M' →
      At V (pc + 1) r' M') :
    At V pc r M := by
  have hfr := hO.fr
  have hal := hO.fx.al
  have hstk := hO.fx.stk
  rw [sp_add] at hal hstk
  have h2 := hB.hsp
  have u2 : updReg r .x1 rv .x2 = V.sp := (Concat.upd_ne (by decide)).trans h2
  have u10 : updReg r .x1 rv .x10 = sl V.sp o := (Concat.upd_ne (by decide)).trans h10
  have e10 := sl_toNat hO (o := o) (by omega)
  have hOut : ∀ a, Layout.FormOut (updReg r .x1 rv) M a → V.sp.toNat + o ≤ a.toNat ∧
      a.toNat < V.sp.toNat + o + 24 := fun a ha => by
    unfold Layout.FormOut at ha; rw [u10, e10] at ha; simp only [GenF.Layouts.Form.byteSize] at ha; omega
  unfold At
  refine ContractTH.call hC (live := lv) (own := []) (τ := V.τ + D) hO.fx.hp hi hc (by rw [h2]; omega) hB.static
    (by rw [h2]; omega) (by rw [h2]; exact (hO.pre.2.after hB.code).callee (by omega)) hB.heap.1 (by simp)
    hB.heap.2.2.2 ⟨rfl, ?_⟩ ?_ ?_
  · rw [u2, u10, e10]
    exact ⟨by omega, .inl ⟨by omega, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩
  · intro fr st r' m' ⟨h10', hr⟩
    exact hS fr st r' m' ⟨h10', fun hroom => hr (by unfold Room at *; omega)⟩
  · intro r' m' g' live' hA' hrel ⟨bufs, hF, hperm, hfresh⟩ habi hfr' hst' hcode'
    rw [u10] at hF
    rw [h2] at habi
    obtain ⟨hB', hK⟩ := base_call hO hB u2 hOut ho1 ho2 hA' hrel hperm hfresh hfr' hst' hcode' habi.1
    exact hk r' m' g' live' bufs hB' hF (Concat.abiRegs_upd habi) hK

/-- **A `col` call** (`ColC`): `col(a1, a2)` into the slot `sp + o`, at `D + colP`. -/
theorem col_call (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) {pc : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r tgt = some L.col.idx) {o : Nat}
    (ho1 : 0x18 ≤ o) (ho2 : o + 24 ≤ 0x598) (ho8 : o % 8 = 0) (h10 : r .x10 = sl V.sp o)
    (hk : ∀ r' M' g' lv' bc, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + colP) (B ++ bc) r' M' g' lv' →
      FormAtH M' (sl V.sp o) (colRust (r .x11).toNat (r .x12).toNat) bc → AbiRegs V.sp r r' →
      KpO V lv o 24 M M' → At V (pc + 1) r' M') :
    At V pc r M := by
  obtain ⟨nC, hC, hn⟩ := hO.callees.col
  refine fresh_call hO (F := fun regs => colRust (regs .x11).toNat (regs .x12).toNat) hC hn hP hS hB hi hc ho1 ho2
    ho8 h10 fun r' M' g' lv' bc h1 h3 h4 h5 => hk r' M' g' lv' bc h1 ?_ h4 h5
  rwa [Concat.upd_ne (r := .x11) (by decide), Concat.upd_ne (r := .x12) (by decide)] at h3

/-- **A `prod` call** (`ProdC`): `prod(a1, a2, a3)` into the slot `sp + o`, at `D + prodP`. -/
theorem prod_call (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P)
    {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) {pc : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r tgt = some L.prod.idx) {o : Nat}
    (ho1 : 0x18 ≤ o) (ho2 : o + 24 ≤ 0x598) (ho8 : o % 8 = 0) (h10 : r .x10 = sl V.sp o)
    (hk : ∀ r' M' g' lv' bc, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + prodP) (B ++ bc) r' M' g' lv' →
      FormAtH M' (sl V.sp o) (prodRust (r .x11).toNat (r .x12).toNat (r .x13).toNat) bc → AbiRegs V.sp r r' →
      KpO V lv o 24 M M' → At V (pc + 1) r' M') :
    At V pc r M := by
  obtain ⟨nC, hC, hn⟩ := hO.callees.prod
  refine fresh_call hO (F := fun regs => prodRust (regs .x11).toNat (regs .x12).toNat (regs .x13).toNat) hC hn hP hS
    hB hi hc ho1 ho2 ho8 h10 fun r' M' g' lv' bc h1 h3 h4 h5 => hk r' M' g' lv' bc h1 ?_ h4 h5
  rwa [Concat.upd_ne (r := .x11) (by decide), Concat.upd_ne (r := .x12) (by decide),
    Concat.upd_ne (r := .x13) (by decide)] at h3

/-- **`Base` through stores into a block it lists** (a buffer the part fills). -/
theorem base_storeB (hO : Ok V L need) {D : Nat} {B : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    {g : LHeap} {lv : List Hole} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) {b : Hole} (hb : b ∈ B)
    (hf : FrameW (fun a => b.Mem a.toNat) M M') (hc : M'.code = M.code) (h2 : r' .x2 = V.sp) :
    Base V.env V.sp V.R0 V.m0 V.live V.τ D B r' M' g lv := by
  obtain ⟨-, hsv, hsr, ⟨hA, hp, hbs, hhi⟩, hF, hst, hcd⟩ := hB
  have hfr := hO.fr
  have hbl : b ∈ lv := hp.symm.subset (List.mem_append_left _ hb)
  have hbn : b ∉ V.live := (hbs b hb).1
  have hk := hA.1.2.2.1.block b hbl
  have hbot := hA.1.1
  have htp := hA.1.2.1
  have hlay := V.env.layout
  have hok := V.env.alloc_ok.2.2.2.2
  have hss := V.env.stat_le_stack
  have hae := hO.fx.hae
  rw [hae] at hss; simp only [AllocEnv.image] at hss
  simp only [Hole.stop, minSize] at hk
  have hbh := blk_heap hO hA hbl
  have e : ∀ o, o < 0x600 → M'.getMem (sl V.sp o) = M.getMem (sl V.sp o) := fun o ho =>
    hf _ fun hm => by have := sl_toNat hO ho; simp only [Hole.Mem, Hole.stop] at hm; omega
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := hsv
  refine ⟨h2, ⟨(e _ (by decide)).trans s1, (e _ (by decide)).trans s2, (e _ (by decide)).trans s3,
    (e _ (by decide)).trans s4, (e _ (by decide)).trans s5, (e _ (by decide)).trans s6, (e _ (by decide)).trans s7,
    (e _ (by decide)).trans s8, (e _ (by decide)).trans s9, (e _ (by decide)).trans s10,
    (e _ (by decide)).trans s11, (e _ (by decide)).trans s12, (e _ (by decide)).trans s13⟩,
    (e _ (by decide)).trans hsr, ⟨allocAt_keep' hA hf fun a ha => ⟨?_, fun h hh hm => ?_⟩, hp, hbs, hhi⟩,
    FrameW.trans hF hf fun a ha => ?_, V.env.static_frameW hst hf fun a ha => ?_, hc.trans hcd⟩
  · simp only [Hole.Mem, Hole.stop] at ha; rw [hae]; simp only [AllocEnv.image]; omega
  · exact (hole_free hA.1 hh hm).2.2 b hbl ha
  · simp only [Hole.Mem, Hole.stop] at ha
    refine StepW.free (by omega) (by omega) fun c hc hm => ?_
    have hd := Layout.live_disj hA hbl (hp.symm.subset (List.mem_append_right _ hc))
      (fun h => hbn (h ▸ hc))
    simp only [Disj, Hole.Mem, Hole.stop] at hd hm
    omega
  · simp only [Hole.Mem, Hole.stop] at ha; omega

end Rv64mc.ProofF.Layout.Tables
