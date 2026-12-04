/-
  Rv64mcFaithful.ProofF.Layout.Frame.Call

  **Calls of heap contracts, for any frame** (`Tables/Call.lean` and `Tables/CallAS.lean` over `BaseG`). A call owning
  the blocks `own` of `BaseG`, its `Out` inside scratch slots, keeps `BaseG` with `own` replaced by its new blocks at
  the bound raised by its drift (`base_callO`; `base_call` owning nothing), and keeps the frame slots outside its `Out`
  and every word of a block in use it does not own (`KpO`). `fresh_call` makes a call of a contract returning a fresh
  `Form` into a frame slot (`ColC`'s and `ProdC`'s shape) through `ContractTH.call`, the callee's `HeapStop` mapped to
  the part's `Stops`; `col_call` and `prod_call` are its instances. `addScaled_call` makes a `Form + Form` call.
  Each call lemma takes the callee's contract and its stack need, so that any function's `Ok` instantiates it.

  ## Main definitions

  * `KpO`: the frame slots outside `[o, o + n)` and the words of the blocks in use as in a starting memory

  ## Main results

  * `heapW_imgO`, `kpO_of_frameO`, `KpO.form`, `KpO.flushes`, `KpO.arr`, `KpO.mono`, `Kp.kpO`
  * `base_callO`, `base_call`, `base_storeB`
  * `fresh_call`, `col_call`, `prod_call`, `addScaled_call`
-/

import Rv64mcFaithful.ProofF.Layout.Frame.Free
import Rv64mcFaithful.ProofF.Layout.Tables.CallAS

namespace Rv64mc.ProofF.Layout.Frame

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl flushes_keepG frameW_ne diff_append_self asP addScaledP_le_asP
  ofLimbsW_one)

variable {Λ : Lay} {V : Ent} {need : Nat} {fd : Lfundef (Op Reg) Reg}

/-- **The frame slots outside `[o, o + n)` and the words of the blocks in use `lv`** as in `Ms`: what a call whose
`Out` is those slots keeps. -/
def KpO (Λ : Lay) (V : Ent) (lv : List Hole) (o n : Nat) (Ms M : MachineState) : Prop :=
  (∀ o', o' < Λ.fs → (o' < o ∨ o + n ≤ o') → M.getMem (sl V.sp o') = Ms.getMem (sl V.sp o')) ∧
    ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = Ms.getMem a

/-- **A heap contract's write set on the image**, entered from the frame's `sp` owning `own`, its `Out` inside the
slots `[o, o + n)`: the stack below the frame, those slots, the allocator's static, the heap outside the blocks in
use it does not own. -/
theorem heapW_imgO (hC : Ctx Λ V need fd) {lv own : List Hole}
    {Out : (Reg → Word) → MachineState → Word → Prop}
    {regs : Reg → Word} {M : MachineState} {o n : Nat} (h2 : regs .x2 = V.sp)
    (hOut : ∀ a, Out regs M a → V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + n) {a : Word}
    (h : HeapW V.env lv own Out regs M a) :
    (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat) ∨
      (V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + n) ∨
      (0xa0002008 ≤ a.toNat ∧ a.toNat < 0xa0002038) ∨
      (0x20000000 ≤ a.toNat ∧ a.toNat < 0x78000000 ∧ ∀ c ∈ lv, c ∉ own → ¬ c.Mem a.toNat) := by
  have hae := hC.hae
  rcases h with h | h | h | ⟨h1, h3, hp⟩
  · rw [h2] at h; exact .inl h
  · exact .inr (.inl (hOut a h))
  · rw [hae] at h; simp only [AllocEnv.image] at h; exact .inr (.inr (.inl h))
  · rw [hae] at h1 h3; simp only [AllocEnv.image] at h1 h3
    exact .inr (.inr (.inr ⟨h1, h3, fun c hc hco hm => hp ⟨c, hc, hco, hm⟩⟩))

/-- **What a call owning `own` keeps**: the frame slots outside its `Out`, every word of a block in use it does not
own. -/
theorem kpO_of_frameO (hC : Ctx Λ V need fd) {lv own lk : List Hole}
    {Out : (Reg → Word) → MachineState → Word → Prop}
    {regs : Reg → Word} {M M' : MachineState} {g : LHeap} {o n : Nat} (h2 : regs .x2 = V.sp)
    (hOut : ∀ a, Out regs M a → V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + n)
    (hA : AllocAt V.env.alloc M g lv) (hlk : ∀ c ∈ lk, c ∈ lv ∧ c ∉ own)
    (hf : FrameW (HeapW V.env lv own Out regs M) M M') : KpO Λ V lk o n M M' := by
  have hfr := hC.fr
  have hss := V.env.stat_le_stack
  rw [hC.hae] at hss; simp only [AllocEnv.image] at hss
  refine ⟨fun o' ho' hw => hf _ fun h => ?_, fun c hc a ha => hf _ fun h => ?_⟩
  · have := sl_toNat hC ho'
    rcases heapW_imgO hC h2 hOut h with h | h | h | h <;> omega
  · have hb := blk_heap hC hA (hlk c hc).1
    have ha' := ha
    simp only [Hole.Mem, Hole.stop] at ha'
    rcases heapW_imgO hC h2 hOut h with h | h | h | ⟨-, -, h⟩
    · omega
    · omega
    · omega
    · exact h c (hlk c hc).1 (hlk c hc).2 ha

theorem KpO.form {lv : List Hole} {o n : Nat} {Ms M : MachineState} (hK : KpO Λ V lv o n Ms M) {a : Nat}
    (ha : a + 24 ≤ Λ.fs) (hw : a + 24 ≤ o ∨ o + n ≤ a) {f : Form} {bs : List Hole}
    (hF : FormAtH Ms (sl V.sp a) f bs) (hbs : ∀ b ∈ bs, b ∈ lv) : FormAtH M (sl V.sp a) f bs :=
  hF.keep (frameW_ne Ms M) (fun k hk h => h (by rw [Layout.addN]; exact hK.1 _ (by omega) (by omega)))
    fun b hb x h1 h2 h => h (hK.2 b (hbs b hb) x ⟨h1, h2⟩)

theorem KpO.flushes {lv : List Hole} {o n : Nat} {Ms M : MachineState} (hK : KpO Λ V lv o n Ms M) {a : Nat}
    (ha : a + 48 ≤ Λ.fs) (hw : a + 48 ≤ o ∨ o + n ≤ a) {f : Flushes} {bs : List Hole}
    (hF : FlushesAtH Ms (sl V.sp a) f bs) (hbs : ∀ b ∈ bs, b ∈ lv) : FlushesAtH M (sl V.sp a) f bs :=
  flushes_keepG (frameW_ne Ms M) (fun k hk h => h (by rw [Layout.addN]; exact hK.1 _ (by omega) (by omega))) hF
    fun b hb x h1 h2 h => h (hK.2 b (hbs b hb) x ⟨h1, h2⟩)

/-- **An array of `Form`s inside a block in use**, its elements' blocks in use, is kept. -/
theorem KpO.arr {lv : List Hole} {o n : Nat} {Ms M : MachineState} (hK : KpO Λ V lv o n Ms M) {p : Word}
    {xs : List Form} {ebs : List (List Hole)} (h : Layout.ArrH 24 FormAtH Ms p xs ebs)
    (hp : p.toNat + 24 * xs.length < 2 ^ 64) {b : Hole} (hb : b ∈ lv) (h1 : b.addr ≤ p.toNat)
    (h3 : p.toNat + 24 * xs.length ≤ b.addr + b.size) (hbs : ∀ c ∈ ebs.flatten, c ∈ lv) :
    Layout.ArrH 24 FormAtH M p xs ebs :=
  Layout.ArrH.keepF h hp fun y hy => by
    rcases hy with hy | ⟨c, hc, hm⟩
    · exact hK.2 b hb y (by simp only [Hole.Mem, Hole.stop]; omega)
    · exact hK.2 c (hbs c hc) y hm

/-- `KpO` for fewer blocks. -/
theorem KpO.mono {lv lv' : List Hole} {o n : Nat} {Ms M : MachineState} (h : KpO Λ V lv o n Ms M)
    (hs : ∀ b ∈ lv', b ∈ lv) : KpO Λ V lv' o n Ms M :=
  ⟨h.1, fun c hc => h.2 c (hs c hc)⟩

theorem Kp.kpO {lv : List Hole} {Ms M : MachineState} (h : Kp Λ V lv Ms M) (o n : Nat) : KpO Λ V lv o n Ms M :=
  ⟨fun o' ho' _ => h.1 o' ho', h.2⟩

/-- **`BaseG` after a call owning the blocks `own` of `BaseG`** (`Bo ++ own`), entered at `τ + D` from the frame's
`sp`, its `Out` inside the scratch slots `[o, o + n)`, its live set its blocks `bufs` and the entry's without `own`,
at drift `c`: `BaseG` at `D + c` with `own` replaced by `bufs`, and `KpO` for the other blocks. -/
theorem base_callO (hC : Ctx Λ V need fd) {D c : Nat} {Bo own bufs : List Hole} {r r' : Reg → Word}
    {M M' : MachineState} {g g' : LHeap} {lv lv' : List Hole} {regs : Reg → Word}
    {Out : (Reg → Word) → MachineState → Word → Prop} {o n : Nat}
    (hB : BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D (Bo ++ own) r M g lv) (h2 : regs .x2 = V.sp)
    (hOut : ∀ a, Out regs M a → V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + n) (ho1 : Λ.lo ≤ o)
    (ho2 : o + n ≤ Λ.hi) (hA' : AllocAt V.env.alloc M' g' lv') (hrel : PostRel lv own (V.τ + D) c lv')
    (hperm : lv'.Perm (bufs ++ lv.diff own)) (hfresh : ∀ b ∈ bufs, b ∉ lv ∨ b ∈ own)
    (hfr : FrameW (HeapW V.env lv own Out regs M) M M') (hst : V.env.Static M') (hcode : M'.code = M.code)
    (h2' : r' .x2 = V.sp) (hkr : Λ.Kr V.R0 r') :
    BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ (D + c) (Bo ++ bufs) r' M' g' lv' ∧ KpO Λ V Bo o n M M' := by
  obtain ⟨-, hkm, -, ⟨hA, hp, hbs, hhi⟩, hF, -, hcd⟩ := hB
  have hfr0 := hC.fr
  have hh := hC.hifs
  have hnd : (Bo ++ own ++ V.live).Nodup := hp.nodup_iff.1 (canon_nodup hA.1.2.2.1)
  have hdj : ∀ b ∈ Bo, b ∉ own := fun b hb ho =>
    (List.nodup_append.1 (List.nodup_append.1 hnd).1).2.2 b hb b ho rfl
  have hBl : ∀ b ∈ Bo ++ own, b ∈ lv := fun b hb => hp.symm.subset (List.mem_append_left _ hb)
  have hlv : ∀ b ∈ V.live, b ∈ lv := fun b hb => hp.symm.subset (List.mem_append_right _ hb)
  have hdiff : (lv.diff own).Perm (Bo ++ V.live) := by
    have h1 : lv.Perm (own ++ (Bo ++ V.live)) := hp.trans (by
      rw [← List.append_assoc]; exact List.perm_append_comm.append_right _)
    simpa only [diff_append_self] using h1.diff_right own
  have hp' : lv'.Perm (Bo ++ bufs ++ V.live) :=
    hperm.trans ((hdiff.append_left bufs).trans (by
      rw [← List.append_assoc]; exact List.perm_append_comm.append_right _))
  have hnew : ∀ b ∈ lv', b ∉ V.live → b.stop ≤ V.τ + (D + c) := fun b hb hbl => by
    by_cases hbl' : b ∈ lv
    · rcases List.mem_append.1 (hp.subset hbl') with h | h
      · have := (hbs b h).2; omega
      · exact absurd h hbl
    · have := hrel.2 b hb hbl'; omega
  have hK := kpO_of_frameO hC h2 hOut hA (fun c hc => ⟨hBl c (List.mem_append_left _ hc), hdj c hc⟩) hfr
  obtain ⟨h0, hA0, -, hτ0⟩ := hC.hheap
  refine ⟨⟨h2', hC.km M M' (fun o' h1 h3 => hK.1 o' h1 (by omega)) hkm, hkr,
    ⟨hA', hp', fun b hb => ?_, Concat.hi_le_new V.env.alloc_ok.2.1 hA0 hτ0 hA' hnew
      fun b _ hbl => hA0.1.2.2.1.stop_le_hi hbl |>.trans hτ0⟩,
    FrameW.trans hF hfr fun a hw => ?_, hst, hcode.trans hcd⟩, hK⟩
  · rcases List.mem_append.1 hb with hb | hb
    · have := hbs b (List.mem_append_left _ hb); exact ⟨this.1, by omega⟩
    · have hnl : b ∉ V.live := by
        rcases hfresh b hb with h | h
        · exact fun hl => h (hlv b hl)
        · exact (hbs b (List.mem_append_right _ h)).1
      exact ⟨hnl, hnew b (hperm.symm.subset (List.mem_append_left _ hb)) hnl⟩
  · have hss := V.env.stat_le_stack
    have hae := hC.hae
    rw [hC.top]
    rcases heapW_imgO hC h2 hOut hw with h | h | h | ⟨h1, h3, h4⟩
    · exact StepW.stack h.1 (by omega)
    · exact StepW.stack (by omega) (by omega)
    · exact StepW.static (by rw [hae]; simp only [AllocEnv.image]; omega)
        (by rw [hae]; simp only [AllocEnv.image]; omega)
    · exact StepW.free (by rw [hae]; simp only [AllocEnv.image]; omega)
        (by rw [hae]; simp only [AllocEnv.image]; omega)
        fun b hb => h4 b (hlv b hb) fun ho => (hbs b (List.mem_append_right _ ho)).1 hb

/-- **`BaseG` after a call owning nothing**, its `Out` inside the scratch slots `[o, o + n)`, its live set its new
blocks `bufs` and the entry's, at drift `c`: `BaseG` at `D + c` with `bufs` added, and `KpO`. -/
theorem base_call (hC : Ctx Λ V need fd) {D c : Nat} {B bufs : List Hole} {r r' : Reg → Word}
    {M M' : MachineState} {g g' : LHeap} {lv lv' : List Hole} {regs : Reg → Word}
    {Out : (Reg → Word) → MachineState → Word → Prop} {o n : Nat}
    (hB : BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) (h2 : regs .x2 = V.sp)
    (hOut : ∀ a, Out regs M a → V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + n) (ho1 : Λ.lo ≤ o)
    (ho2 : o + n ≤ Λ.hi) (hA' : AllocAt V.env.alloc M' g' lv') (hrel : PostRel lv [] (V.τ + D) c lv')
    (hperm : lv'.Perm (bufs ++ lv)) (hfresh : ∀ b ∈ bufs, b ∉ lv)
    (hfr : FrameW (HeapW V.env lv [] Out regs M) M M') (hst : V.env.Static M') (hcode : M'.code = M.code)
    (h2' : r' .x2 = V.sp) (hkr : Λ.Kr V.R0 r') :
    BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ (D + c) (B ++ bufs) r' M' g' lv' ∧ KpO Λ V lv o n M M' := by
  have hB0 : BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D (B ++ []) r M g lv := by rw [List.append_nil]; exact hB
  exact ⟨(base_callO hC hB0 h2 hOut ho1 ho2 hA' hrel (by rwa [List.diff_nil])
    (fun b hb => .inl (hfresh b hb)) hfr hst hcode h2' hkr).1,
    kpO_of_frameO hC h2 hOut hB.heap.1 (fun c hc => ⟨hc, List.not_mem_nil⟩) hfr⟩

/-- **`BaseG` through stores into a block it lists** (a buffer the part fills), the registers' invariant given. -/
theorem base_storeB (hC : Ctx Λ V need fd) {D : Nat} {B : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    {g : LHeap} {lv : List Hole} (hB : BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) {b : Hole} (hb : b ∈ B)
    (hf : FrameW (fun a => b.Mem a.toNat) M M') (hc : M'.code = M.code) (h2 : r' .x2 = V.sp)
    (hkr : Λ.Kr V.R0 r') : BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D B r' M' g lv := by
  obtain ⟨-, hkm, -, ⟨hA, hp, hbs, hhi⟩, hF, hst, hcd⟩ := hB
  have hfr := hC.fr
  have hbl : b ∈ lv := hp.symm.subset (List.mem_append_left _ hb)
  have hbn : b ∉ V.live := (hbs b hb).1
  have hk := hA.1.2.2.1.block b hbl
  have hbot := hA.1.1
  have htp := hA.1.2.1
  have hlay := V.env.layout
  have hok := V.env.alloc_ok.2.2.2.2
  have hss := V.env.stat_le_stack
  have hae := hC.hae
  rw [hae] at hss; simp only [AllocEnv.image] at hss
  simp only [Hole.stop, minSize] at hk
  have hbh := blk_heap hC hA hbl
  refine ⟨h2, hC.km M M' (fun o ho _ => hf _ fun hm => by
      have := sl_toNat hC ho; simp only [Hole.Mem, Hole.stop] at hm; omega) hkm, hkr,
    ⟨allocAt_keep' hA hf fun a ha => ⟨?_, fun h hh hm => ?_⟩, hp, hbs, hhi⟩,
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

/-- **A call of a contract returning a fresh `Form` into a frame slot** (`ColC`'s and `ProdC`'s shape: owning
nothing, the scratch slot `sp + o` in `a0`, peak and drift `c`): from `BaseG` at `D`, the continuation at `pc + 1`
gets `BaseG` at `D + c` with the `Form`'s blocks added, the `Form` at the slot, the callee-saved registers, and
`KpO`; the callee's `HeapStop` is the part's `Stops` at any `P ≥ D + c`. -/
theorem fresh_call (hC : Ctx Λ V need fd) {f nC c : Nat} {F : (Reg → Word) → Form}
    (hCC : ContractTH V.env V.p f nC
      (fun live own _ regs _ => own = [] ∧ HdrH live own (regs .x2) (regs .x10).toNat GenF.Layouts.Form.byteSize)
      (fun live _ _ regs _ _ m' live' => FreshForm (F regs) live regs m' live') Layout.FormOut (fun _ _ => c)
      (fun _ _ => c))
    (hn : Λ.fs + nC ≤ need) {D P : Nat} (hP : D + c ≤ P) (hS : Stops V P)
    {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) {pc : Nat} {rv : Word} {tgt : Target Reg}
    (hi : fd.body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r tgt = some f) {o : Nat}
    (ho1 : Λ.lo ≤ o) (ho2 : o + 24 ≤ Λ.hi) (ho8 : o % 8 = 0) (h10 : r .x10 = sl V.sp o)
    (hk : ∀ r' M' g' lv' bc, BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ (D + c) (B ++ bc) r' M' g' lv' →
      FormAtH M' (sl V.sp o) (F (updReg r .x1 rv)) bc → AbiRegs V.sp r r' → KpO Λ V lv o 24 M M' →
      At V (pc + 1) r' M') :
    At V pc r M := by
  have hfr := hC.fr
  have hal := hC.al
  have h16 := hC.fs16
  have hh := hC.hifs
  have h2 := hB.hsp
  have u2 : updReg r .x1 rv .x2 = V.sp := (Concat.upd_ne (by decide)).trans h2
  have u10 : updReg r .x1 rv .x10 = sl V.sp o := (Concat.upd_ne (by decide)).trans h10
  have e10 := sl_toNat hC (o := o) (by omega)
  have hOut : ∀ a, Layout.FormOut (updReg r .x1 rv) M a → V.sp.toNat + o ≤ a.toNat ∧
      a.toNat < V.sp.toNat + o + 24 := fun a ha => by
    unfold Layout.FormOut at ha; rw [u10, e10] at ha; simp only [GenF.Layouts.Form.byteSize] at ha; omega
  unfold At
  refine ContractTH.call hCC (live := lv) (own := []) (τ := V.τ + D) hC.hp hi hc (by rw [h2]; omega) hB.static
    (by rw [h2]; omega) (by rw [h2]; exact hC.winSp hB.code) hB.heap.1 (by simp)
    hB.heap.2.2.2 ⟨rfl, ?_⟩ ?_ ?_
  · rw [u2, u10, e10]
    exact ⟨by omega, .inl ⟨by omega, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩
  · intro fr st r' m' ⟨h10', hr⟩
    exact hS fr st r' m' ⟨h10', fun hroom => hr (by unfold Room at *; omega)⟩
  · intro r' m' g' live' hA' hrel ⟨bufs, hF, hperm, hfresh⟩ habi hfr' hst' hcode'
    rw [u10] at hF
    rw [h2] at habi
    have habi' := Concat.abiRegs_upd habi
    obtain ⟨hB', hK⟩ := base_call hC hB u2 hOut ho1 ho2 hA' hrel hperm hfresh hfr' hst' hcode' habi.1
      (hC.kr r r' habi' hB.kr)
    exact hk r' m' g' live' bufs hB' hF habi' hK

/-- **A `col` call** (`ColC`): `col(a1, a2)` into the scratch slot `sp + o`, at `D + colP`. -/
theorem col_call (hC : Ctx Λ V need fd) {f nC : Nat} (hCC : ColC V.env V.p f nC) (hn : Λ.fs + nC ≤ need)
    {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) {pc : Nat} {rv : Word} {tgt : Target Reg}
    (hi : fd.body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r tgt = some f) {o : Nat}
    (ho1 : Λ.lo ≤ o) (ho2 : o + 24 ≤ Λ.hi) (ho8 : o % 8 = 0) (h10 : r .x10 = sl V.sp o)
    (hk : ∀ r' M' g' lv' bc, BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ (D + colP) (B ++ bc) r' M' g' lv' →
      FormAtH M' (sl V.sp o) (colRust (r .x11).toNat (r .x12).toNat) bc → AbiRegs V.sp r r' →
      KpO Λ V lv o 24 M M' → At V (pc + 1) r' M') :
    At V pc r M := by
  refine fresh_call hC (F := fun regs => colRust (regs .x11).toNat (regs .x12).toNat) hCC hn hP hS hB hi hc ho1 ho2
    ho8 h10 fun r' M' g' lv' bc h1 h3 h4 h5 => hk r' M' g' lv' bc h1 ?_ h4 h5
  rwa [Concat.upd_ne (r := .x11) (by decide), Concat.upd_ne (r := .x12) (by decide)] at h3

/-- **A `prod` call** (`ProdC`): `prod(a1, a2, a3)` into the scratch slot `sp + o`, at `D + prodP`. -/
theorem prod_call (hC : Ctx Λ V need fd) {f nC : Nat} (hCC : ProdC V.env V.p f nC) (hn : Λ.fs + nC ≤ need)
    {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P)
    {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) {pc : Nat} {rv : Word} {tgt : Target Reg}
    (hi : fd.body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r tgt = some f) {o : Nat}
    (ho1 : Λ.lo ≤ o) (ho2 : o + 24 ≤ Λ.hi) (ho8 : o % 8 = 0) (h10 : r .x10 = sl V.sp o)
    (hk : ∀ r' M' g' lv' bc, BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ (D + prodP) (B ++ bc) r' M' g' lv' →
      FormAtH M' (sl V.sp o) (prodRust (r .x11).toNat (r .x12).toNat (r .x13).toNat) bc → AbiRegs V.sp r r' →
      KpO Λ V lv o 24 M M' → At V (pc + 1) r' M') :
    At V pc r M := by
  refine fresh_call hC (F := fun regs => prodRust (regs .x11).toNat (regs .x12).toNat (regs .x13).toNat) hCC hn hP
    hS hB hi hc ho1 ho2 ho8 h10 fun r' M' g' lv' bc h1 h3 h4 h5 => hk r' M' g' lv' bc h1 ?_ h4 h5
  rwa [Concat.upd_ne (r := .x11) (by decide), Concat.upd_ne (r := .x12) (by decide),
    Concat.upd_ne (r := .x13) (by decide)] at h3

/-- **A `+` of two `Form`s at frame slots** (`add_scaled(&mut self, &other, ONE)`, `AddScaledC`): `self`, `f` with
`lf` terms at the scratch slot `sp + o`, its blocks `bs` the last of `BaseG`'s, owned by the call; `other`, `g` with
one term of degree `deg` at the slot `sp + o2`, its blocks among the others `Bo`. The continuation at `pc + 1` gets
`BaseG` at `D + asP lf deg` with `bs` replaced by the sum's blocks, `addRust f g` at `sp + o`, the callee-saved
registers, and `KpO` for `Bo`; the callee's `HeapStop` is the part's `Stops` at any `P ≥ D + asP lf deg`. -/
theorem addScaled_call (hC : Ctx Λ V need fd) {fi nC : Nat} (hCC : AddScaledC V.env V.p fi nC)
    (hn : Λ.fs + nC ≤ need) {f g : Form} {t : List Nat × LeanVM.Parameters.E} {lf deg : Nat}
    (hlf : f.terms.length = lf) (hg : g.terms = [t]) (hd : t.1.length = deg) {D P : Nat}
    (hP : D + asP lf deg ≤ P) (hS : Stops V P) {Bo bs gbs : List Hole} {r : Reg → Word} {M : MachineState}
    {gh : LHeap} {lv : List Hole} (hB : BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D (Bo ++ bs) r M gh lv) {pc : Nat}
    {rv : Word} {tgt : Target Reg} (hi : fd.body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some fi) {o o2 : Nat} (ho1 : Λ.lo ≤ o) (ho2 : o + 24 ≤ Λ.hi)
    (ho8 : o % 8 = 0) (hq2 : o2 + 24 ≤ Λ.fs) (hq8 : o2 % 8 = 0) (h10 : r .x10 = sl V.sp o)
    (h11 : r .x11 = sl V.sp o2) (h12 : r .x12 = 1#64) (h13 : r .x13 = 0#64) (hF : FormAtH M (sl V.sp o) f bs)
    (hG : FormAtH M (sl V.sp o2) g gbs) (hgb : ∀ b ∈ gbs, b ∈ Bo)
    (hk : ∀ r' M' g' lv' bufs,
      BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ (D + asP lf deg) (Bo ++ bufs) r' M' g' lv' →
      FormAtH M' (sl V.sp o) (addRust f g) bufs → AbiRegs V.sp r r' → KpO Λ V Bo o 24 M M' →
      At V (pc + 1) r' M') :
    At V pc r M := by
  have hfr := hC.fr
  have hal := hC.al
  have h16 := hC.fs16
  have hh := hC.hifs
  have h2 := hB.hsp
  have hA := hB.heap.1
  have u2 : updReg r .x1 rv .x2 = V.sp := (Concat.upd_ne (by decide)).trans h2
  have u10 : updReg r .x1 rv .x10 = sl V.sp o := (Concat.upd_ne (by decide)).trans h10
  have u11 : updReg r .x1 rv .x11 = sl V.sp o2 := (Concat.upd_ne (by decide)).trans h11
  have u12 : updReg r .x1 rv .x12 = 1#64 := (Concat.upd_ne (by decide)).trans h12
  have u13 : updReg r .x1 rv .x13 = 0#64 := (Concat.upd_ne (by decide)).trans h13
  have e10 := sl_toNat hC (o := o) (by omega)
  have e11 := sl_toNat hC (o := o2) (by omega)
  have hOut : ∀ a : Word, (updReg r .x1 rv .x10).toNat ≤ a.toNat ∧
      a.toNat < (updReg r .x1 rv .x10).toNat + GenF.Layouts.Form.byteSize →
      V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + 24 := fun a ha => by
    rw [u10, e10] at ha; simp only [GenF.Layouts.Form.byteSize] at ha; omega
  have hlv : ∀ b ∈ Bo ++ bs, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hnd : (Bo ++ bs).Nodup :=
    (List.nodup_append.1 (hB.heap.2.1.nodup_iff.1 (canon_nodup hA.1.2.2.1))).1
  obtain ⟨cap, -, -, -, hcap0, -, -, hcl, hcap, -⟩ := id hF
  simp only [GenF.Layouts.Form.terms, GenF.Layouts.Vec.cap, BitVec.add_zero] at hcap0
  have hmem : memNat M (updReg r .x1 rv .x10).toNat = cap := by
    rw [u10]; unfold memNat
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hcap0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap]
  have hle := addScaledP_le_asP hlf (hlf ▸ hcl) hg hd
  unfold At
  refine ContractTH.call (hCC f g) (live := lv) (own := bs) (τ := V.τ + D) hC.hp hi hc (by rw [h2]; omega)
    hB.static (by rw [h2]; omega) (by rw [h2]; exact hC.winSp hB.code) hA
    (fun b hb => hlv b (List.mem_append_right _ hb)) hB.heap.2.2.2
    ⟨?_, by rw [u10]; exact hF, (List.nodup_append.1 hnd).2.1, ?_, gbs, by rw [u11]; exact hG, fun b hb =>
      ⟨hlv b (List.mem_append_left _ (hgb b hb)), fun ho => (List.nodup_append.1 hnd).2.2 b (hgb b hb) b ho rfl,
        ?_⟩⟩ ?_ ?_
  · rw [u2, u10, e10]
    exact ⟨by omega, .inl ⟨by omega, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩
  · rw [u2, u11, e11]
    exact ⟨by omega, .inl ⟨by omega, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩
  · have := blk_heap hC hA (hlv b (List.mem_append_left _ (hgb b hb)))
    rw [u10, e10]; exact .inr (by simp only [Hole.stop]; omega)
  · intro fr st r' m' ⟨h10', hr⟩
    exact hS fr st r' m' ⟨h10', fun hroom => hr (by unfold Room at *; rw [hmem]; omega)⟩
  · rintro r' m' g' live' hA' hrel ⟨bufs, hF', hperm, hfresh, -⟩ habi hfr' hst' hcode'
    rw [u10, u12, u13, ofLimbsW_one] at hF'
    rw [h2] at habi
    have habi' := Concat.abiRegs_upd habi
    have hrel' : PostRel lv bs (V.τ + D) (asP lf deg) live' :=
      ⟨hrel.1, fun b hb hn => by have := hrel.2 b hb hn; rw [hmem] at this; omega⟩
    obtain ⟨hB', hK⟩ := base_callO hC hB u2 hOut ho1 ho2 hA' hrel' hperm hfresh hfr' hst' hcode' habi.1
      (hC.kr r r' habi' hB.kr)
    exact hk r' m' g' live' bufs hB' hF' habi' hK

end Rv64mc.ProofF.Layout.Frame

/-- info: 'Rv64mc.ProofF.Layout.Frame.col_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Frame.col_call

/-- info: 'Rv64mc.ProofF.Layout.Frame.prod_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Frame.prod_call

/-- info: 'Rv64mc.ProofF.Layout.Frame.addScaled_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Frame.addScaled_call
