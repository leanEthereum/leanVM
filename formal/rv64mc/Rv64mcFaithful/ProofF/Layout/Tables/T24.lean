/-
  Rv64mcFaithful.ProofF.Layout.Tables.T24

  **T24 of `tables`** (`GT24`, labels 2076 to 2147): `DEREF`'s operands and `bytecode`. The operands' buffer (`0x78`
  bytes, the inlined `GlobalAlloc::alloc` into the slot `sp + 0xf0`, `halt` on `Err`, the part's stop), its pointer
  in `s8`; `col(O1, 0)` built in place in the buffer's first slot (`col_callH`), `col(O2, 0)`, `col(O3, 0)`,
  `col(F_PC, 0)`, `col(F_FP, 0)` into `sp + 0x4f0`, `0x568`, `0x580`, `0xf0` (`col_call`) and moved into the buffer;
  the `Vec<Form>` header `(5, s8, 5)` at `sp + 0x580`; then `bytecode` on `dF0` at `sp + 0x538` (`bytecode_call`),
  from `CD2 … dF0` to `CD2 … dF1`.

  ## Main definitions

  * `KpH`: what a call whose `Out` is inside a block in use keeps
  * `T24.TK`, `T24.RK`: the registers and the finished tables every state of the part keeps from `CD2`
  * `T24.Q1` to `T24.Q6`: the states after each call, and after the moves into the buffer

  ## Main results

  * `KpH.kpO`, `base_callH`, `col_callH`: a `col` call into a block in use
  * in `T24`: `allocF0`, `storeAt_keep`, `TK.keep`, `tailA`, `tail1` to `tail4`, `move`, `tailB`, `segA`, `seg1` to
    `seg4`, `seg5a`, `seg5b`
  * `gT24`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.T17
import Rv64mcFaithful.ProofF.Layout.Tables.T2
import Rv64mcFaithful.ProofF.Layout.Tables.CallBC

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr allocAt_frame keepA_out)

variable {V : Ent} {L : Link} {need : Nat}

/-! ## A `col` call into a block in use -/

/-- **What a call whose `Out` lies inside the block `ob` keeps**: every frame slot, and every word of a block in use
other than `ob`. -/
def KpH (V : Ent) (lv : List Hole) (ob : Hole) (Ms M : MachineState) : Prop :=
  (∀ o', o' < 0x600 → M.getMem (sl V.sp o') = Ms.getMem (sl V.sp o')) ∧
    ∀ c ∈ lv, c ≠ ob → ∀ a : Word, c.Mem a.toNat → M.getMem a = Ms.getMem a

theorem KpH.kpO {lv : List Hole} {ob : Hole} {Ms M : MachineState} (h : KpH V lv ob Ms M) {lk : List Hole}
    (hs : ∀ c ∈ lk, c ∈ lv ∧ c ≠ ob) : KpO V lk 0x600 0 Ms M :=
  ⟨fun o' ho _ => h.1 o' ho, fun c hc => h.2 c (hs c hc).1 (hs c hc).2⟩

/-- **`Base` after a call** owning nothing whose `Out` is the 24 bytes from `q` inside a block `ob` of `B`: `Base`
at `D + c` with the call's blocks added, and `KpH`. -/
theorem base_callH (hO : Ok V L need) {D c : Nat} {B bufs : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    {g g' : LHeap} {lv lv' : List Hole} {regs : Reg → Word} {Out : (Reg → Word) → MachineState → Word → Prop}
    {ob : Hole} {q : Nat} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) (h2 : regs .x2 = V.sp)
    (hob : ob ∈ B) (hq1 : ob.addr ≤ q) (hq2 : q + 24 ≤ ob.stop)
    (hOut : ∀ a, Out regs M a → q ≤ a.toNat ∧ a.toNat < q + 24)
    (hA' : AllocAt V.env.alloc M' g' lv') (hrel : PostRel lv [] (V.τ + D) c lv')
    (hperm : lv'.Perm (bufs ++ lv)) (hfresh : ∀ b ∈ bufs, b ∉ lv)
    (hfr : FrameW (HeapW V.env lv [] Out regs M) M M') (hst : V.env.Static M') (hcode : M'.code = M.code)
    (h2' : r' .x2 = V.sp) :
    Base V.env V.sp V.R0 V.m0 V.live V.τ (D + c) (B ++ bufs) r' M' g' lv' ∧ KpH V lv ob M M' := by
  obtain ⟨-, hsv, hsr, ⟨hA, hp, hbs, hhi⟩, hF, -, hcd⟩ := hB
  have hfr0 := hO.fr
  have hae := hO.fx.hae
  have hss := V.env.stat_le_stack
  rw [hae] at hss; simp only [AllocEnv.image] at hss
  have hlv : ∀ b ∈ V.live, b ∈ lv := fun b hb => hp.symm.subset (List.mem_append_right _ hb)
  have hobl : ob ∈ lv := hp.symm.subset (List.mem_append_left _ hob)
  have hobh := blk_heap hO hA hobl
  have hobn : ob ∉ V.live := (hbs ob hob).1
  simp only [Hole.stop] at hq2
  have hW : ∀ a, HeapW V.env lv [] Out regs M a →
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat) ∨ (q ≤ a.toNat ∧ a.toNat < q + 24) ∨
      (0xa0002008 ≤ a.toNat ∧ a.toNat < 0xa0002038) ∨
      (0x20000000 ≤ a.toNat ∧ a.toNat < 0x78000000 ∧ ∀ c ∈ lv, ¬ c.Mem a.toNat) := fun a h => by
    rcases h with h | h | h | ⟨h1, h3, hp'⟩
    · rw [h2] at h; exact .inl h
    · exact .inr (.inl (hOut a h))
    · rw [hae] at h; simp only [AllocEnv.image] at h; exact .inr (.inr (.inl h))
    · rw [hae] at h1 h3; simp only [AllocEnv.image] at h1 h3
      exact .inr (.inr (.inr ⟨h1, h3, fun c hc hm => hp' ⟨c, hc, by simp, hm⟩⟩))
  have hK : KpH V lv ob M M' := by
    refine ⟨fun o' ho' => hfr _ fun h => ?_, fun c hc hne a ha => hfr _ fun h => ?_⟩
    · have := sl_toNat hO ho'
      rcases hW _ h with h | h | h | h <;> omega
    · have hb := blk_heap hO hA hc
      have ha' := ha
      simp only [Hole.Mem, Hole.stop] at ha'
      rcases hW _ h with h | h | h | ⟨-, -, h⟩
      · omega
      · have hd := Layout.live_disj hA hc hobl hne
        simp only [Disj, Hole.stop] at hd
        omega
      · omega
      · exact h c hc ha
  have e : ∀ o', o' < 0x600 → (o' < 0x18 ∨ 0x598 ≤ o') → M'.getMem (sl V.sp o') = M.getMem (sl V.sp o') :=
    fun o' h1 _ => hK.1 o' h1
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
  · rw [sp_add]
    rcases hW _ hw with h | h | h | ⟨h1, h3, h4⟩
    · exact StepW.stack h.1 (by omega)
    · have hk := hA.1.2.2.1.block ob hobl
      have hbot := hA.1.1
      have htp := hA.1.2.1
      simp only [Hole.stop, minSize] at hk
      refine StepW.free (by omega) (by omega) fun b hb hm => ?_
      have hd := Layout.live_disj hA hobl (hlv b hb) (fun he => hobn (he ▸ hb))
      simp only [Disj, Hole.Mem, Hole.stop] at hd hm
      omega
    · exact StepW.static (by rw [hae]; simp only [AllocEnv.image]; omega)
        (by rw [hae]; simp only [AllocEnv.image]; omega)
    · exact StepW.free (by rw [hae]; simp only [AllocEnv.image]; omega)
        (by rw [hae]; simp only [AllocEnv.image]; omega) fun b hb => h4 b (hlv b hb)

/-- **A `col` call into a block in use** (`ColC`): `col(a1, a2)` into the 24 bytes at `a0`, inside the block `ob` of
`B`, at `D + colP`; the continuation gets `KpH`. -/
theorem col_callH (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) {pc : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r tgt = some L.col.idx) {ob : Hole}
    (hob : ob ∈ B) (hq1 : ob.addr ≤ (r .x10).toNat) (hq2 : (r .x10).toNat + 24 ≤ ob.stop)
    (hq8 : (r .x10).toNat % 8 = 0)
    (hk : ∀ r' M' g' lv' bc, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + colP) (B ++ bc) r' M' g' lv' →
      FormAtH M' (r .x10) (colRust (r .x11).toNat (r .x12).toNat) bc → AbiRegs V.sp r r' →
      KpH V lv ob M M' → At V (pc + 1) r' M') :
    At V pc r M := by
  obtain ⟨nC, hC, hn⟩ := hO.callees.col
  have hfr := hO.fr
  have hal := hO.fx.al
  have hstk := hO.fx.stk
  rw [sp_add] at hal hstk
  have h2 := hB.hsp
  have u2 : updReg r .x1 rv .x2 = V.sp := (Concat.upd_ne (by decide)).trans h2
  have u10 : updReg r .x1 rv .x10 = r .x10 := Concat.upd_ne (by decide)
  have hobl : ob ∈ lv := hB.heap.2.1.symm.subset (List.mem_append_left _ hob)
  have hOut : ∀ a, Layout.FormOut (updReg r .x1 rv) M a → (r .x10).toNat ≤ a.toNat ∧
      a.toNat < (r .x10).toNat + 24 := fun a ha => by
    unfold Layout.FormOut at ha; rw [u10] at ha; simp only [GenF.Layouts.Form.byteSize] at ha; omega
  unfold At
  refine ContractTH.call hC (live := lv) (own := []) (τ := V.τ + D) hO.fx.hp hi hc (by rw [h2]; omega) hB.static
    (by rw [h2]; omega) (by rw [h2]; exact (hO.pre.2.after hB.code).callee (by omega)) hB.heap.1 (by simp)
    hB.heap.2.2.2 ⟨rfl, ?_⟩ ?_ ?_
  · rw [u10]
    exact ⟨hq8, .inr ⟨ob, hobl, by simp, hq1, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩
  · intro fr st r' m' ⟨h10', hr⟩
    exact hS fr st r' m' ⟨h10', fun hroom => hr (by unfold Room at *; omega)⟩
  · intro r' m' g' live' hA' hrel ⟨bufs, hF, hperm, hfresh⟩ habi hfr' hst' hcode'
    rw [u10, Concat.upd_ne (r := .x11) (by decide), Concat.upd_ne (r := .x12) (by decide)] at hF
    rw [h2] at habi
    obtain ⟨hB', hK⟩ := base_callH hO hB u2 hob hq1 hq2 hOut hA' hrel hperm hfresh hfr' hst' hcode' habi.1
    exact hk r' m' g' live' bufs hB' hF (Concat.abiRegs_upd habi) hK

namespace T24

/-- The callee-saved registers `TK` reads: the allocator's, `s2`, `s3`, `s4`, `s5`, `s6`, `s9`, `s10`, `s11`. -/
def RK (r r' : Reg → Word) : Prop :=
  r' .x8 = r .x8 ∧ r' .x9 = r .x9 ∧ r' .x18 = r .x18 ∧ r' .x19 = r .x19 ∧ r' .x20 = r .x20 ∧ r' .x21 = r .x21 ∧
    r' .x22 = r .x22 ∧ r' .x25 = r .x25 ∧ r' .x26 = r .x26 ∧ r' .x27 = r .x27

/-- **What every state of the part keeps from `CD2`**: the allocator's registers, the result's buffer and `KECCAK`'s
table, `XOR`, `MUL`, `SET` built, and `store`. -/
def TK (V : Ent) (r : Reg → Word) (M : MachineState) (bK bT bS : List Hole) : Prop :=
  Alc r ∧ Kept V.sp r M bK ∧ Fin3 V.sp M bT ∧ StoreAt V.sp r M bS

/-- **After `col(O1, 0)`** (label 2094): in the buffer's first slot. -/
def Q1 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT bS bF ob c0, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ bS ++ bF ++ [ob] ++ c0) r M g lv ∧
    TK V r M bK bT bS ∧ FlushesAtH M (sl V.sp 0x538) dF0 bF ∧ OpBuf (r .x24) ob ∧
    Layout.ArrH 24 FormAtH M (r .x24) (dOps.take 1) [c0]

/-- **After `col(O2, 0)`** (label 2099). -/
def Q2 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT bS bF ob c0 c1, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ bS ++ bF ++ [ob] ++ c0 ++ c1) r M g lv ∧
    TK V r M bK bT bS ∧ FlushesAtH M (sl V.sp 0x538) dF0 bF ∧ OpBuf (r .x24) ob ∧
    Layout.ArrH 24 FormAtH M (r .x24) (dOps.take 1) [c0] ∧ FormAtH M (sl V.sp 0x4f0) (dOps.getD 1 {}) c1

/-- **After `col(O3, 0)`** (label 2104). -/
def Q3 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT bS bF ob c0 c1 c2,
    Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ bS ++ bF ++ [ob] ++ c0 ++ c1 ++ c2) r M g lv ∧
    TK V r M bK bT bS ∧ FlushesAtH M (sl V.sp 0x538) dF0 bF ∧ OpBuf (r .x24) ob ∧
    Layout.ArrH 24 FormAtH M (r .x24) (dOps.take 1) [c0] ∧ FormAtH M (sl V.sp 0x4f0) (dOps.getD 1 {}) c1 ∧
    FormAtH M (sl V.sp 0x568) (dOps.getD 2 {}) c2

/-- **After `col(F_PC, 0)`** (label 2110): `s7 = 5`. -/
def Q4 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT bS bF ob c0 c1 c2 c3,
    Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ bS ++ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ c3) r M g lv ∧
    TK V r M bK bT bS ∧ FlushesAtH M (sl V.sp 0x538) dF0 bF ∧ OpBuf (r .x24) ob ∧ r .x23 = 5#64 ∧
    Layout.ArrH 24 FormAtH M (r .x24) (dOps.take 1) [c0] ∧ FormAtH M (sl V.sp 0x4f0) (dOps.getD 1 {}) c1 ∧
    FormAtH M (sl V.sp 0x568) (dOps.getD 2 {}) c2 ∧ FormAtH M (sl V.sp 0x580) (dOps.getD 3 {}) c3

/-- **After `col(F_FP, 0)`** (label 2115). -/
def Q5 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT bS bF ob c0 c1 c2 c3 c4,
    Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ bS ++ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ c3 ++ c4) r M g lv ∧
    TK V r M bK bT bS ∧ FlushesAtH M (sl V.sp 0x538) dF0 bF ∧ OpBuf (r .x24) ob ∧ r .x23 = 5#64 ∧
    Layout.ArrH 24 FormAtH M (r .x24) (dOps.take 1) [c0] ∧ FormAtH M (sl V.sp 0x4f0) (dOps.getD 1 {}) c1 ∧
    FormAtH M (sl V.sp 0x568) (dOps.getD 2 {}) c2 ∧ FormAtH M (sl V.sp 0x580) (dOps.getD 3 {}) c3 ∧
    FormAtH M (sl V.sp 0xf0) (dOps.getD 4 {}) c4

/-- **The operands moved into the buffer** (label 2139). -/
def Q6 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT bS bF ob es,
    Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ bS ++ bF ++ [ob] ++ es.flatten) r M g lv ∧
    TK V r M bK bT bS ∧ FlushesAtH M (sl V.sp 0x538) dF0 bF ∧ OpBuf (r .x24) ob ∧ r .x23 = 5#64 ∧
    Layout.ArrH 24 FormAtH M (r .x24) dOps es

theorem RK.of_abi {sp : Word} {r r' : Reg → Word} (h : AbiRegs sp r r') : RK r r' := by
  obtain ⟨-, a8, a9, a18, a19, a20, a21, a22, -, -, a25, a26, a27⟩ := h
  exact ⟨a8, a9, a18, a19, a20, a21, a22, a25, a26, a27⟩

theorem RK.refl (r : Reg → Word) : RK r r := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem RK.trans {r r' r'' : Reg → Word} (h : RK r r') (h' : RK r' r'') : RK r r'' := by
  obtain ⟨a8, a9, a18, a19, a20, a21, a22, a25, a26, a27⟩ := h
  obtain ⟨b8, b9, b18, b19, b20, b21, b22, b25, b26, b27⟩ := h'
  exact ⟨b8.trans a8, b9.trans a9, b18.trans a18, b19.trans a19, b20.trans a20, b21.trans a21, b22.trans a22,
    b25.trans a25, b26.trans a26, b27.trans a27⟩

/-- **`store` kept** by a call or a run that keeps the frame outside `[o, o + n)` and `store`'s blocks. -/
theorem storeAt_keep {lk : List Hole} {o n : Nat} {Ms M : MachineState} {r r' : Reg → Word} {bs : List Hole}
    (h : StoreAt V.sp r Ms bs) (hK : KpO V lk o n Ms M) (hw : 0x4f0 ≤ o ∨ o + n ≤ 0x4c0)
    (hbs : ∀ b ∈ bs, b ∈ lk) (hr : RK r r') : StoreAt V.sp r' M bs := by
  obtain ⟨b0, b1, h0, h1, rfl, e27, e20, e22, e25, e18, e26⟩ := h
  obtain ⟨-, -, r18, -, r20, -, r22, r25, r26, r27⟩ := hr
  refine ⟨b0, b1, hK.form (by decide) (by omega) h0 fun b hb => hbs b (List.mem_append_left _ hb),
    hK.form (by decide) (by omega) h1 fun b hb => hbs b (List.mem_append_right _ hb), rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r27, hK.1 _ (by decide) (by omega)]; exact e27
  · rw [r20, hK.1 _ (by decide) (by omega)]; exact e20
  · rw [r22, hK.1 _ (by decide) (by omega)]; exact e22
  · rw [r25, hK.1 _ (by decide) (by omega)]; exact e25
  · rw [r18, hK.1 _ (by decide) (by omega)]; exact e18
  · rw [r26, hK.1 _ (by decide) (by omega)]; exact e26

/-- **`TK` kept** by a call, an allocation or a run that keeps the frame slots below `0xf0` and in
`[0x4c0, 0x4f0)`, and the tables' and `store`'s blocks. -/
theorem TK.keep {lk : List Hole} {o n : Nat} {Ms M : MachineState} {r r' : Reg → Word} {bK bT bS : List Hole}
    (h : TK V r Ms bK bT bS) (hK : KpO V lk o n Ms M) (hw : 0xf0 ≤ o) (hw' : 0x4f0 ≤ o ∨ o + n ≤ 0x4c0)
    (hbs : ∀ b ∈ bK ++ bT ++ bS, b ∈ lk) (hr : RK r r') : TK V r' M bK bT bS := by
  obtain ⟨⟨h9, h8⟩, hKe, hF3, hSt⟩ := h
  have hr' := hr
  obtain ⟨r8, r9, -, r19, -, r21, -⟩ := hr'
  exact ⟨⟨r9.trans h9, r8.trans h8⟩, hK.kept (by omega) hKe (fun b hb => hbs b (by simp [hb])) r21 r19,
    hK.fin3 (by omega) hF3 (fun b hb => hbs b (by simp [hb])),
    storeAt_keep hSt hK hw' (fun b hb => hbs b (by simp [hb])) hr⟩

/-- **An inlined allocation of `s` bytes, its result in the slot `sp + 0xf0`** (`T17.alloc460` at that slot), `used`
updated after it: `Base` at `D + alignSize s` with the block added, and `KpO` for the blocks in use before. -/
theorem allocF0 (hO : Ok V L need) {D s : Nat} {B : List Hole} {r r' : Reg → Word} {M m1 : MachineState}
    {g g' : LHeap} {lv : List Hole} {q : Nat} {v : Word}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv)
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 240#64 ∨ a = V.sp + 240#64 + 8 ∨
      a = V.sp + 240#64 + 16) M m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) s 8 q g' (m1.setMem 2684362760#64 v))
    (hst : V.env.Static (m1.setMem 2684362760#64 v)) (hc : m1.code = M.code) (h2 : r' .x2 = V.sp) :
    Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize s) (B ++ [⟨q, alignSize s⟩]) r' (m1.setMem 2684362760#64 v)
      g' (⟨q, alignSize s⟩ :: lv) ∧ KpO V lv 0xf0 24 M (m1.setMem 2684362760#64 v) := by
  have hfr := hO.fr
  have hae := hO.fx.hae
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  have e0 : (V.sp + 240#64).toNat = V.sp.toNat + 0xf0 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 240#64 + 8).toNat = V.sp.toNat + 0xf8 := by
    rw [BitVec.toNat_add, e0]; simp; omega
  have e16 : (V.sp + 240#64 + 16).toNat = V.sp.toNat + 0x100 := by
    rw [BitVec.toNat_add, e0]; simp; omega
  have hx2 := hB.hsp
  have hFr : FrameW (HeapW V.env lv [] (fun _ _ a => V.sp.toNat + 0xf0 ≤ a.toNat ∧
      a.toNat < V.sp.toNat + 0xf0 + 24) r M) M (m1.setMem 2684362760#64 v) := by
    refine (hf1.mono fun a ha => ?_).setMem ?_
    · rcases ha with h | rfl | rfl | rfl
      · exact h.heapW (fun b hb _ => hb) (by rw [hx2])
      · exact .inr (.inl ⟨by omega, by omega⟩)
      · exact .inr (.inl ⟨by omega, by omega⟩)
      · exact .inr (.inl ⟨by omega, by omega⟩)
    · exact .inr (.inr (.inl ⟨by rw [i1]; rfl, by rw [i1, i2]; decide⟩))
  exact base_call hO hB (regs := r) (bufs := [⟨q, alignSize s⟩]) hx2 (fun a ha => ha) (by decide) (by decide)
    hD.mem (hD.postRel []) (by simp) (by simpa using hD.fresh) hFr hst
    (by simp only [MachineState.code_setMem, hc]) h2

theorem dOps_take1 : (dOps.take 1).length = 1 := rfl

/-! ## The tails, from each call -/

/-- **Label 2093**: after the operands' buffer, `col(O1, 0)` into its first slot (`col_callH`), to `Q1`. -/
theorem tailA (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P) {bK bT bS bF : List Hole}
    {ob : Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ bS ++ bF ++ [ob]) r M g lv)
    (hT : TK V r M bK bT bS) (hFl : FlushesAtH M (sl V.sp 0x538) dF0 bF) (hob : OpBuf (r .x24) ob)
    (h10 : r .x10 = r .x24) (h11 : r .x11 = 2#64) (h12 : r .x12 = 0#64) {pc pc' : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some L.col.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, Q1 V (D + colP) r M g lv → At V pc' r M) : At V pc r M := by
  subst hpc
  obtain ⟨hoa, hos, h8⟩ := hob
  have hA := hB.heap.1
  have hin : ∀ b ∈ bK ++ bT ++ bS ++ bF ++ [ob], b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hnd : (bK ++ bT ++ bS ++ bF ++ [ob]).Nodup :=
    (List.nodup_append.1 (hB.heap.2.1.nodup_iff.1 (canon_nodup hA.1.2.2.1))).1
  have hobl : ob ∈ lv := hin ob (by simp)
  have hal := le_alignSize' 0x78
  have hbh := blk_heap hO hA hobl
  refine col_callH hO hP hS hB hi hc (ob := ob) (by simp) (by rw [h10]; omega)
    (by rw [h10]; simp only [Hole.stop]; omega) (by rw [h10]; exact h8)
    fun r' M' g' lv' bc hB' hF' habi hK => ?_
  have hK' := hK.kpO (lk := bK ++ bT ++ bS ++ bF) fun c hc =>
    ⟨hin c (List.mem_append_left _ hc), fun he => (List.nodup_append.1 hnd).2.2 c hc ob (by simp) he⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, a24, -, -, -⟩ := id habi
  refine k r' M' g' lv' ⟨bK, bT, bS, bF, ob, bc, hB',
    hT.keep hK' (by decide) (.inl (by decide)) (fun b hb => List.mem_append_left _ hb) (RK.of_abi habi),
    hK'.flushes (by decide) (by decide) hFl (fun b hb => List.mem_append_right _ hb),
    ⟨by rw [a24]; exact hoa, hos, by rw [a24]; exact h8⟩, ?_⟩
  rw [a24]
  show Layout.ArrH 24 FormAtH M' (r .x24) ([] ++ [colRust 2 0]) ([] ++ [bc])
  refine Layout.ArrH.nil.snoc ?_
  rw [h11, h12, h10] at hF'
  have e : r .x24 + BitVec.ofNat 64 (24 * ([] : List Form).length) = r .x24 := by simp
  rw [e]
  exact hF'

/-- **Label 2098**: `col(O2, 0)` into `sp + 0x4f0`, to `Q2`. -/
theorem tail1 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : Q1 V D r M g lv) {r1 : Reg → Word} (h2 : r1 .x2 = V.sp)
    (hr : RK r r1) (h24 : r1 .x24 = r .x24) (h10 : r1 .x10 = sl V.sp 0x4f0) (h11 : r1 .x11 = 3#64)
    (h12 : r1 .x12 = 0#64) {pc pc' : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r1 tgt = some L.col.idx)
    (hpc : pc + 1 = pc') (k : ∀ r M g lv, Q2 V (D + colP) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  obtain ⟨bK, bT, bS, bF, ob, c0, hB, hT, hFl, ⟨hoa, hos, h8⟩, hE⟩ := hC
  have hin : ∀ b ∈ bK ++ bT ++ bS ++ bF ++ [ob] ++ c0, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hobl : ob ∈ lv := hin ob (by simp)
  have hal := le_alignSize' 0x78
  have hbh := blk_heap hO hB.heap.1 hobl
  refine col_call hO hP hS { hB with hsp := h2 } hi hc (o := 0x4f0) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => ?_
  obtain ⟨-, -, -, -, -, -, -, -, -, a24, -, -, -⟩ := id habi
  refine k r' M' g' lv' ⟨bK, bT, bS, bF, ob, c0, bc, hB',
    hT.keep hK (by decide) (.inl (by decide)) (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto))
      (hr.trans (RK.of_abi habi)),
    hK.flushes (by decide) (by decide) hFl (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)),
    ⟨by rw [a24, h24]; exact hoa, hos, by rw [a24, h24]; exact h8⟩, ?_, ?_⟩
  · rw [a24, h24]
    exact hK.arr hE (by rw [dOps_take1]; omega) hobl (by omega) (by rw [dOps_take1]; omega)
      fun b hb => hin b (by simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hb; simp [hb])
  · rw [h11, h12] at hF'; exact hF'

/-- **Label 2103**: `col(O3, 0)` into `sp + 0x568`, to `Q3`. -/
theorem tail2 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : Q2 V D r M g lv) {r1 : Reg → Word} (h2 : r1 .x2 = V.sp)
    (hr : RK r r1) (h24 : r1 .x24 = r .x24) (h10 : r1 .x10 = sl V.sp 0x568) (h11 : r1 .x11 = 4#64)
    (h12 : r1 .x12 = 0#64) {pc pc' : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r1 tgt = some L.col.idx)
    (hpc : pc + 1 = pc') (k : ∀ r M g lv, Q3 V (D + colP) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  obtain ⟨bK, bT, bS, bF, ob, c0, c1, hB, hT, hFl, ⟨hoa, hos, h8⟩, hE, hc1⟩ := hC
  have hin : ∀ b ∈ bK ++ bT ++ bS ++ bF ++ [ob] ++ c0 ++ c1, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hobl : ob ∈ lv := hin ob (by simp)
  have hal := le_alignSize' 0x78
  have hbh := blk_heap hO hB.heap.1 hobl
  refine col_call hO hP hS { hB with hsp := h2 } hi hc (o := 0x568) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => ?_
  obtain ⟨-, -, -, -, -, -, -, -, -, a24, -, -, -⟩ := id habi
  refine k r' M' g' lv' ⟨bK, bT, bS, bF, ob, c0, c1, bc, hB',
    hT.keep hK (by decide) (.inl (by decide)) (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto))
      (hr.trans (RK.of_abi habi)),
    hK.flushes (by decide) (by decide) hFl (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)),
    ⟨by rw [a24, h24]; exact hoa, hos, by rw [a24, h24]; exact h8⟩, ?_,
    hK.form (by decide) (by decide) hc1 (fun b hb => hin b (List.mem_append_right _ hb)), ?_⟩
  · rw [a24, h24]
    exact hK.arr hE (by rw [dOps_take1]; omega) hobl (by omega) (by rw [dOps_take1]; omega)
      fun b hb => hin b (by simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hb; simp [hb])
  · rw [h11, h12] at hF'; exact hF'

/-- **Label 2109**: `col(F_PC, 0)` into `sp + 0x580`, `s7 = 5`, to `Q4`. -/
theorem tail3 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : Q3 V D r M g lv) {r1 : Reg → Word} (h2 : r1 .x2 = V.sp)
    (hr : RK r r1) (h24 : r1 .x24 = r .x24) (h23 : r1 .x23 = 5#64) (h10 : r1 .x10 = sl V.sp 0x580)
    (h11 : r1 .x11 = 5#64) (h12 : r1 .x12 = 0#64) {pc pc' : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r1 tgt = some L.col.idx)
    (hpc : pc + 1 = pc') (k : ∀ r M g lv, Q4 V (D + colP) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  obtain ⟨bK, bT, bS, bF, ob, c0, c1, c2, hB, hT, hFl, ⟨hoa, hos, h8⟩, hE, hc1, hc2⟩ := hC
  have hin : ∀ b ∈ bK ++ bT ++ bS ++ bF ++ [ob] ++ c0 ++ c1 ++ c2, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hobl : ob ∈ lv := hin ob (by simp)
  have hal := le_alignSize' 0x78
  have hbh := blk_heap hO hB.heap.1 hobl
  refine col_call hO hP hS { hB with hsp := h2 } hi hc (o := 0x580) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => ?_
  obtain ⟨-, -, -, -, -, -, -, -, a23, a24, -, -, -⟩ := id habi
  refine k r' M' g' lv' ⟨bK, bT, bS, bF, ob, c0, c1, c2, bc, hB',
    hT.keep hK (by decide) (.inl (by decide)) (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto))
      (hr.trans (RK.of_abi habi)),
    hK.flushes (by decide) (by decide) hFl (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)),
    ⟨by rw [a24, h24]; exact hoa, hos, by rw [a24, h24]; exact h8⟩, by rw [a23, h23], ?_,
    hK.form (by decide) (by decide) hc1 (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)),
    hK.form (by decide) (by decide) hc2 (fun b hb => hin b (List.mem_append_right _ hb)), ?_⟩
  · rw [a24, h24]
    exact hK.arr hE (by rw [dOps_take1]; omega) hobl (by omega) (by rw [dOps_take1]; omega)
      fun b hb => hin b (by simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hb; simp [hb])
  · rw [h11, h12] at hF'; exact hF'

/-- **Label 2114**: `col(F_FP, 0)` into `sp + 0xf0`, to `Q5`. -/
theorem tail4 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : Q4 V D r M g lv) {r1 : Reg → Word} (h2 : r1 .x2 = V.sp)
    (hr : RK r r1) (h24 : r1 .x24 = r .x24) (h23 : r1 .x23 = r .x23) (h10 : r1 .x10 = sl V.sp 0xf0)
    (h11 : r1 .x11 = 6#64) (h12 : r1 .x12 = 0#64) {pc pc' : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r1 tgt = some L.col.idx)
    (hpc : pc + 1 = pc') (k : ∀ r M g lv, Q5 V (D + colP) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  obtain ⟨bK, bT, bS, bF, ob, c0, c1, c2, c3, hB, hT, hFl, ⟨hoa, hos, h8⟩, h5, hE, hc1, hc2, hc3⟩ := hC
  have hin : ∀ b ∈ bK ++ bT ++ bS ++ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ c3, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hobl : ob ∈ lv := hin ob (by simp)
  have hal := le_alignSize' 0x78
  have hbh := blk_heap hO hB.heap.1 hobl
  refine col_call hO hP hS { hB with hsp := h2 } hi hc (o := 0xf0) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => ?_
  obtain ⟨-, -, -, -, -, -, -, -, a23, a24, -, -, -⟩ := id habi
  refine k r' M' g' lv' ⟨bK, bT, bS, bF, ob, c0, c1, c2, c3, bc, hB',
    hT.keep hK (by decide) (.inr (by decide)) (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto))
      (hr.trans (RK.of_abi habi)),
    hK.flushes (by decide) (by decide) hFl (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)),
    ⟨by rw [a24, h24]; exact hoa, hos, by rw [a24, h24]; exact h8⟩, by rw [a23, h23, h5], ?_,
    hK.form (by decide) (by decide) hc1 (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)),
    hK.form (by decide) (by decide) hc2 (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)),
    hK.form (by decide) (by decide) hc3 (fun b hb => hin b (List.mem_append_right _ hb)), ?_⟩
  · rw [a24, h24]
    exact hK.arr hE (by rw [dOps_take1]; omega) hobl (by omega) (by rw [dOps_take1]; omega)
      fun b hb => hin b (by simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hb; simp [hb])
  · rw [h11, h12] at hF'; exact hF'

/-! ## The segments, up to each call -/

set_option rv_sym.heap true in
/-- **Labels 2076 to 2092**: the operands' buffer allocated (halting on `Err`, the part's stop), its pointer in
`s8`, `used` updated, `col(O1, 0)`'s arguments. -/
theorem segA (hO : Ok V L need) {D P : Nat} (hP : D + alignSize 0x78 + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : V.on CD2 D 0x538 dF0 r M g lv)
    (k : ∀ r M g lv, Q1 V (D + alignSize 0x78 + colP) r M g lv → At V 4188 r M) : At V 4152 r M := by
  obtain ⟨bK, bT, bS, bF, hB, hAlc, hKe, hF3, hSt, hFl⟩ := hC
  have hT : TK V r M bK bT bS := ⟨hAlc, hKe, hF3, hSt⟩
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hae := hO.fx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 240#64).toNat = V.sp.toNat + 0xf0 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 248#64).toNat = (V.sp + 240#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 256#64).toNat = (V.sp + 240#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [4187] with [hL] using [ha, hH]
  · exact hB.static
  · intro fr st r' m' h10 hacc
    have hn := AffErr.of_eq hret1_16 e8 hc
    refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩ hacc
    unfold Room at hr ⊢
    rw [show (120#64 : Word).toNat = 120 from rfl]
    omega
  · obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    have hq := hN.ptr (V.sp + 240#64) rfl
    have hD := hN.done (V.sp + 256#64) e16
    simp only [show (120#64 : Word).toNat = 120 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
    have hal8 := hD.al8
    subst hq
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    have hst := V.env.static_setMem hret1_15 (a := 2684362760#64)
      (v := MachineState.getMem m1 2684362760#64 + MachineState.getMem m1 (V.sp + 256#64)) (by rw [eA]; omega)
    obtain ⟨hB', hK⟩ := allocF0 hO hB hret1_14 hD hst hret1_17 (Tactic.rf_get_x2 ..)
    have hin : ∀ b ∈ bK ++ bT ++ bS ++ bF, b ∈ lv := fun b hb =>
      hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
    exact tailA hO hP hS hB' (hT.keep hK (by decide) (.inr (by decide)) (fun b hb => hin b (List.mem_append_left _ hb))
        ⟨(Tactic.rf_get_x8 ..).trans hAlc.2.symm, (Tactic.rf_get_x9 ..).trans hAlc.1.symm, Tactic.rf_get_x18 ..,
          Tactic.rf_get_x19 .., Tactic.rf_get_x20 .., Tactic.rf_get_x21 .., Tactic.rf_get_x22 ..,
          Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩)
      (hK.flushes (by decide) (by decide) hFl (fun b hb => hin b (List.mem_append_right _ hb)))
      ⟨by rw [Tactic.rf_get_x24 ..], rfl, by rw [Tactic.rf_get_x24 ..]; exact hal8⟩
      ((Tactic.rf_get_x10 ..).trans (Tactic.rf_get_x24 ..).symm) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..)
      (by body_at) (callee_site hL.col hL.s129 (Tactic.rf_get_x1 ..)) rfl k

/-! ## The other four `col`s -/

set_option rv_sym.heap true in
/-- **Labels 2094 to 2097**: `col(O2, 0)`'s arguments. -/
theorem seg1 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : Q1 V D r M g lv)
    (k : ∀ r M g lv, Q2 V (D + colP) r M g lv → At V 4198 r M) : At V 4188 r M := by
  obtain ⟨_, _, _, _, _, _, hB, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [4197]
  exact tail1 hO hP hS hC (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 ..,
      Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩
    (Tactic.rf_get_x24 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (by body_at)
    (callee_site hL.col hL.s130 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 2099 to 2102**: `col(O3, 0)`'s arguments. -/
theorem seg2 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : Q2 V D r M g lv)
    (k : ∀ r M g lv, Q3 V (D + colP) r M g lv → At V 4208 r M) : At V 4198 r M := by
  obtain ⟨_, _, _, _, _, _, _, hB, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [4207]
  exact tail2 hO hP hS hC (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 ..,
      Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩
    (Tactic.rf_get_x24 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (by body_at)
    (callee_site hL.col hL.s131 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 2104 to 2108**: `col(F_PC, 0)`'s arguments, `s7 = 5`. -/
theorem seg3 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : Q3 V D r M g lv)
    (k : ∀ r M g lv, Q4 V (D + colP) r M g lv → At V 4220 r M) : At V 4208 r M := by
  obtain ⟨_, _, _, _, _, _, _, _, hB, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [4219]
  exact tail3 hO hP hS hC (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 ..,
      Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩
    (Tactic.rf_get_x24 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..)
    (Tactic.rf_get_x12 ..) (by body_at) (callee_site hL.col hL.s132 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 2110 to 2113**: `col(F_FP, 0)`'s arguments. -/
theorem seg4 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : Q4 V D r M g lv)
    (k : ∀ r M g lv, Q5 V (D + colP) r M g lv → At V 4230 r M) : At V 4220 r M := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hB, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [4229]
  exact tail4 hO hP hS hC (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 ..,
      Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩
    (Tactic.rf_get_x24 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..)
    (Tactic.rf_get_x12 ..) (by body_at) (callee_site hL.col hL.s133 (Tactic.rf_get_x1 ..)) rfl k

/-! ## The moves into the buffer, the header, `bytecode` -/

/-- **A `Form` at a frame slot moved to the buffer's slot `j`** by its header's three words. -/
theorem mv {M M1 : MachineState} {p : Word} {a j : Nat} {f : Form} {bs : List Hole}
    (hF : FormAtH M (sl V.sp a) f bs) (w0 : M1.getMem (p + BitVec.ofNat 64 (24 * j)) = M.getMem (sl V.sp a))
    (w8 : M1.getMem (p + BitVec.ofNat 64 (24 * j + 8)) = M.getMem (sl V.sp (a + 8)))
    (w16 : M1.getMem (p + BitVec.ofNat 64 (24 * j + 16)) = M.getMem (sl V.sp (a + 16)))
    (hk : ∀ y, Layout.InBlocks bs y → M1.getMem y = M.getMem y) :
    FormAtH M1 (p + BitVec.ofNat 64 (24 * j)) f bs := by
  refine Layout.formAtH_move hF w0 ?_ ?_ hk
  · rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, Layout.addN, w8, sl_add8]
  · rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, Layout.addN, w16, sl, Layout.addN]

/-- **Labels 2115 to 2138's stores**: from `Q5` at `M`, the four `Form`s at frame slots moved into the buffer's slots
1 to 4 (the memory `M1` differing from `M` only there), to `Q6`. -/
theorem move (hO : Ok V L need) {D : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : Q5 V D r M g lv) {r1 : Reg → Word} {M1 : MachineState}
    (hf : FrameW (fun a => (r .x24).toNat + 0x18 ≤ a.toNat ∧ a.toNat < (r .x24).toNat + 0x78) M M1)
    (w10 : M1.getMem (r .x24 + BitVec.ofNat 64 (24 * 1)) = M.getMem (sl V.sp 0x4f0))
    (w18 : M1.getMem (r .x24 + BitVec.ofNat 64 (24 * 1 + 8)) = M.getMem (sl V.sp 0x4f8))
    (w116 : M1.getMem (r .x24 + BitVec.ofNat 64 (24 * 1 + 16)) = M.getMem (sl V.sp 0x500))
    (w20 : M1.getMem (r .x24 + BitVec.ofNat 64 (24 * 2)) = M.getMem (sl V.sp 0x568))
    (w28 : M1.getMem (r .x24 + BitVec.ofNat 64 (24 * 2 + 8)) = M.getMem (sl V.sp 0x570))
    (w216 : M1.getMem (r .x24 + BitVec.ofNat 64 (24 * 2 + 16)) = M.getMem (sl V.sp 0x578))
    (w30 : M1.getMem (r .x24 + BitVec.ofNat 64 (24 * 3)) = M.getMem (sl V.sp 0x580))
    (w38 : M1.getMem (r .x24 + BitVec.ofNat 64 (24 * 3 + 8)) = M.getMem (sl V.sp 0x588))
    (w316 : M1.getMem (r .x24 + BitVec.ofNat 64 (24 * 3 + 16)) = M.getMem (sl V.sp 0x590))
    (w40 : M1.getMem (r .x24 + BitVec.ofNat 64 (24 * 4)) = M.getMem (sl V.sp 0xf0))
    (w48 : M1.getMem (r .x24 + BitVec.ofNat 64 (24 * 4 + 8)) = M.getMem (sl V.sp 0xf8))
    (w416 : M1.getMem (r .x24 + BitVec.ofNat 64 (24 * 4 + 16)) = M.getMem (sl V.sp 0x100))
    (hcode : M1.code = M.code) (h2 : r1 .x2 = V.sp) (hr : RK r r1) (h24 : r1 .x24 = r .x24)
    (h23 : r1 .x23 = r .x23) : Q6 V D r1 M1 g lv := by
  obtain ⟨bK, bT, bS, bF, ob, c0, c1, c2, c3, c4, hB, hT, hFl, ⟨hoa, hos, h8⟩, h5, hE, hc1, hc2, hc3, hc4⟩ := hC
  have hfr := hO.fr
  have hA := hB.heap.1
  have hp := hB.heap.2.1
  have hin : ∀ b ∈ bK ++ bT ++ bS ++ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ c3 ++ c4, b ∈ lv := fun b hb =>
    hp.symm.subset (List.mem_append_left _ hb)
  have hnd : (bK ++ bT ++ bS ++ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ c3 ++ c4).Nodup :=
    (List.nodup_append.1 (hp.nodup_iff.1 (canon_nodup hA.1.2.2.1))).1
  have hob : ob ∈ bK ++ bT ++ bS ++ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ c3 ++ c4 := by simp
  have hobl := hin ob hob
  have hbh := blk_heap hO hA hobl
  have hal := le_alignSize' 0x78
  -- the blocks other than `ob`
  have hno : ob ∉ bK ++ bT ++ bS ++ bF ++ (c0 ++ c1 ++ c2 ++ c3 ++ c4) := by
    have : (bK ++ bT ++ bS ++ bF ++ ob :: (c0 ++ c1 ++ c2 ++ c3 ++ c4)).Nodup := by
      simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hnd
    exact (List.nodup_cons.1 (List.nodup_middle.1 this)).1
  have hne : ∀ b, b ∈ bK ++ bT ++ bS ++ bF ++ (c0 ++ c1 ++ c2 ++ c3 ++ c4) →
      b ∈ bK ++ bT ++ bS ++ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ c3 ++ c4 ∧ b ≠ ob := fun b hb =>
    ⟨by
      simp only [List.mem_append] at hb ⊢
      rcases hb with ((((h | h) | h) | h) | ((((h | h) | h) | h) | h)) <;> simp [h], fun he => hno (he ▸ hb)⟩
  have hapart : ∀ b, b ∈ bK ++ bT ++ bS ++ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ c3 ++ c4 → b ≠ ob →
      ∀ y : Word, b.Mem y.toNat →
      ¬ ((r .x24).toNat + 0x18 ≤ y.toNat ∧ y.toNat < (r .x24).toNat + 0x78) := fun b hb hne' y hy hw => by
    have hd := Layout.live_disj hA hobl (hin b hb) (Ne.symm hne')
    simp only [Disj, Hole.Mem, Hole.stop] at hd hy
    omega
  have hfo : FrameW (fun a => ob.Mem a.toNat) M M1 :=
    hf.mono fun a ha => by simp only [Hole.Mem, Hole.stop]; omega
  have hB1 := base_storeB hO hB hob hfo hcode h2
  have hK1 : KpO V (bK ++ bT ++ bS ++ bF ++ (c0 ++ c1 ++ c2 ++ c3 ++ c4)) 0x600 0 M M1 :=
    ⟨fun o' ho' _ => hf _ fun hw => by have := sl_toNat hO ho'; omega, fun c hc y hy => by
      have h' := hne c hc
      exact hf y (hapart c h'.1 h'.2 y hy)⟩
  have hkc : ∀ cs, (∀ c ∈ cs, c ∈ c0 ++ c1 ++ c2 ++ c3 ++ c4) → ∀ y, Layout.InBlocks cs y →
      M1.getMem y = M.getMem y := fun cs hcs y ⟨c, hc, hm⟩ =>
    hK1.2 c (List.mem_append_right _ (hcs c hc)) y hm
  have m0 : Layout.ArrH 24 FormAtH M1 (r .x24) [colRust 2 0] [c0] :=
    Layout.ArrH.keepF hE (by simp only [List.length_singleton]; omega) fun y hy => by
      rcases hy with hy | hy
      · simp only [List.length_singleton] at hy; exact hf y (by omega)
      · exact hkc c0 (fun c hc => by simp [hc]) y (by simpa using hy)
  have m1 := mv (j := 1) hc1 w10 w18 w116 (hkc c1 fun c hc => by simp [hc])
  have m2 := mv (j := 2) hc2 w20 w28 w216 (hkc c2 fun c hc => by simp [hc])
  have m3 := mv (j := 3) hc3 w30 w38 w316 (hkc c3 fun c hc => by simp [hc])
  have m4 := mv (j := 4) hc4 w40 w48 w416 (hkc c4 fun c hc => by simp [hc])
  have eB : bK ++ bT ++ bS ++ bF ++ [ob] ++ ([c0] ++ [c1] ++ [c2] ++ [c3] ++ [c4]).flatten =
      bK ++ bT ++ bS ++ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ c3 ++ c4 := by simp
  refine ⟨bK, bT, bS, bF, ob, [c0] ++ [c1] ++ [c2] ++ [c3] ++ [c4], by rw [eB]; exact hB1,
    hT.keep hK1 (by decide) (.inl (by decide)) (fun b hb => List.mem_append_left _ (List.mem_append_left _ hb)) hr,
    hK1.flushes (by decide) (by decide) hFl (fun b hb => by simp [hb]), ⟨by rw [h24]; exact hoa, hos,
    by rw [h24]; exact h8⟩, by rw [h23]; exact h5, ?_⟩
  rw [h24]
  exact (((m0.snoc m1).snoc m2).snoc m3).snoc m4

theorem dOps_length : dOps.length = 5 := rfl

/-- **The header `(s7, s8, s7)` and `bytecode`**: from `Q6` at `M`, the header stored at `sp + 0x580` (the memory
`M2` differing from `M` only in `[0x580, 0x598)`), `bytecode(&mut sp[0x538], CNT_BC, 3, sp[0x580])`, to `CD2 …
dF1`. -/
theorem tailB (hO : OkP V L need) {D P : Nat}
    (hP : D + bytecodeP dF0.push.length dF0.pull.length DerefCol.cntBc 3 dOps ≤ P)
    (hS : Stops V P) {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hQ : Q6 V D r M g lv)
    {r1 : Reg → Word} {M2 : MachineState} (hf : FrameW (FW V 0x580 0x598) M M2)
    (hh0 : M2.getMem (sl V.sp 0x580) = r .x23) (hh8 : M2.getMem (sl V.sp 0x588) = r .x24)
    (hh16 : M2.getMem (sl V.sp 0x590) = r .x23) (hcode : M2.code = M.code) (h2 : r1 .x2 = V.sp)
    (hr : RK r r1) (h10 : r1 .x10 = sl V.sp 0x538) (h11 : r1 .x11 = 13#64) (h12 : r1 .x12 = 3#64)
    (h13 : r1 .x13 = sl V.sp 0x580) {pc pc' : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r1 tgt = some L.bytecode.idx)
    (hpc : pc + 1 = pc')
    (k : From V (V.on CD2 (D + bytecodeP dF0.push.length dF0.pull.length DerefCol.cntBc 3 dOps) 0x538 dF1) pc') :
    At V pc r1 M2 := by
  subst hpc
  have hO' := hO.toOk
  have hfr := hO'.fr
  obtain ⟨bK, bT, bS, bF, ob, es, hB, hT, hFl, ⟨hoa, hos, h8⟩, h5, hE⟩ := hQ
  have hA := hB.heap.1
  have hin : ∀ b ∈ bK ++ bT ++ bS ++ bF ++ [ob] ++ es.flatten, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hobl : ob ∈ lv := hin ob (by simp)
  have hbh := blk_heap hO' hA hobl
  have hal := le_alignSize' 0x78
  have hB2 := base_keep hO' hB hf (by decide) (by decide) hcode h2
  have hK2 : KpO V lv 0x580 24 M M2 :=
    ⟨fun o' ho' hw => fw_out hO' hf ho' (by omega), fun c hc a ha => hf a (fw_blk hO' hA hc a (by
      simp only [Hole.Mem, Hole.stop] at ha; exact ha.2))⟩
  have hT2 := hT.keep hK2 (by decide) (.inl (by decide))
    (fun b hb => hin b (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb)))) (RK.refl r)
  have hF2 := hK2.flushes (by decide) (by decide) hFl fun b hb => hin b (by simp [hb])
  have hE2 : Layout.ArrH 24 FormAtH M2 (r .x24) dOps es :=
    Layout.ArrH.keepF hE (by rw [dOps_length]; omega) fun y hy => hf y fun hw => by
      unfold FW at hw
      rcases hy with hy | ⟨b, hb, hm⟩
      · rw [dOps_length] at hy; omega
      · have := blk_heap hO' hA (hin b (by simp [hb])); simp only [Hole.Mem, Hole.stop] at hm; omega
  have hV : FormsAtH M2 (sl V.sp 0x580) dOps ([ob] ++ es.flatten) := by
    refine Layout.VecAtH.of_arr (cap := 5) ?_ ?_ ?_ (by rw [dOps_length]) (by decide)
      (by simp only [GenF.Layouts.Form.byteSize]; omega) (.inr ⟨by decide, ob, rfl, hoa, by rw [hos]; rfl⟩) hE2
    · rw [sl, Layout.addN]; exact hh0.trans h5
    · rw [sl, Layout.addN]; exact hh8
    · rw [sl, Layout.addN, dOps_length]; exact hh16.trans h5
  refine bytecode_call hO hP hS hB2 (Bo := bK ++ bT ++ bS) (List.Perm.of_eq (by simp)) hi hc (o := 0x538)
    (ov := 0x580) (by decide) (by decide) (by decide) (by decide) (by decide) h10 (by rw [h11]; rfl)
    (by rw [h12]; rfl) h13 hF2 hV fun r' M' g' lv' bs hB' hF' habi hK => ?_
  obtain ⟨hA', hKe, hF3, hSt⟩ := hT2.keep hK (by decide) (.inl (by decide)) (fun b hb => hb)
    (hr.trans (RK.of_abi habi))
  exact k r' M' g' lv' ⟨bK, bT, bS, bs, hB', hA', hKe, hF3, hSt, hF'⟩

set_option rv_sym.heap true in
/-- **Labels 2115 to 2138**: the four `Form`s at frame slots moved into the buffer. -/
theorem seg5a (hO : Ok V L need) {D : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : Q5 V D r M g lv) (k : ∀ r M g lv, Q6 V D r M g lv → At V 4278 r M) : At V 4230 r M := by
  obtain ⟨_, _, _, _, ob, _, _, _, _, _, hB, -, -, ⟨hoa, hos, h8⟩, -⟩ := id hC
  have hp := hO.fx.hp
  have hfr := hO.fr
  have h2 := hB.hsp
  have hbh := blk_lo hO hB.heap.1 (hB.heap.2.1.symm.subset (List.mem_append_left _ (by simp)) : ob ∈ lv)
  have hal := le_alignSize' 0x78
  have hx24 : 0x20000000 ≤ (r .x24).toNat ∧ (r .x24).toNat + 0x78 ≤ 0x78000000 := by omega
  have e24 : ∀ o, o < 0x78 → (r .x24 + BitVec.ofNat 64 o).toNat = (r .x24).toNat + o := fun o ho =>
    toNat_add_ofNat (by omega)
  unfold At
  rv_introT h2
  rv_symTH hp stop [4278]
  all_goals try refine nc_heap hO (by simp only [MachineState.code_setMem, hB.code]) ?_ ?_ <;>
    (rw [e24 _ (by decide)]; omega)
  refine k _ _ _ _ (move hO hC ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp only [MachineState.code_setMem])
    (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 ..,
      Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩
    (Tactic.rf_get_x24 ..) (Tactic.rf_get_x23 ..))
  t2_mem e24

set_option rv_sym.heap true in
/-- **Labels 2139 to 2146**: the header, `bytecode`'s arguments. -/
theorem seg5b (hO : OkP V L need) {D P : Nat}
    (hP : D + bytecodeP dF0.push.length dF0.pull.length DerefCol.cntBc 3 dOps ≤ P)
    (hS : Stops V P) {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hQ : Q6 V D r M g lv)
    (k : From V (V.on CD2 (D + bytecodeP dF0.push.length dF0.pull.length DerefCol.cntBc 3 dOps) 0x538 dF1) 4296) :
    At V 4278 r M := by
  have hO' := hO.toOk
  obtain ⟨_, _, _, _, _, _, hB, -⟩ := id hQ
  have hp := hO'.fx.hp
  have hL := hO'.fx.hL
  have hfr := hO'.fr
  have h2 := hB.hsp
  have hWs : WindowsH V.env V.sp M := (hO'.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT h2
  rv_symTH hp stop [4295]
  refine tailB hO hP hS hQ ?_ ?_ ?_ ?_ (by simp only [MachineState.code_setMem]) (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 ..,
      Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..)
    (by body_at) (callee_site hL.bytecode hL.s134 (Tactic.rf_get_x1 ..)) rfl k
  · repeat refine FrameW.setMem ?_ ?_
    all_goals first
      | exact FrameW.refl _ _
      | exact fw_sl hO' (by decide) (by decide) (by decide)
  all_goals simp (disch := decide) only [sl, getMem_sl_ne, MachineState.getMem_setMem_eq]

end T24

open T24 in
theorem gT24 : GT24 cT24 := by
  intro V L need hO D hS hk r M g lv hC
  have hO' := hO.toOk
  refine T24.segA hO' (by unfold cT24; omega) hS hC fun r M g lv h => ?_
  refine T24.seg1 hO' (by unfold cT24; omega) hS h fun r M g lv h => ?_
  refine T24.seg2 hO' (by unfold cT24; omega) hS h fun r M g lv h => ?_
  refine T24.seg3 hO' (by unfold cT24; omega) hS h fun r M g lv h => ?_
  refine T24.seg4 hO' (by unfold cT24; omega) hS h fun r M g lv h => ?_
  refine T24.seg5a hO' h fun r M g lv h => ?_
  refine T24.seg5b hO (by unfold cT24; omega) hS h ?_
  have e : D + alignSize 0x78 + colP + colP + colP + colP + colP +
      bytecodeP dF0.push.length dF0.pull.length DerefCol.cntBc 3 dOps = D + cT24 := by unfold cT24; omega
  rw [e]
  exact hk

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT24
