/-
  Rv64mcFaithful.ProofF.Layout.Tables.T14

  **T14 of `tables`** (`GT14`, labels 806 to 858): side 1 past cell 0, after the counter's second `+`: the right
  operand `prod(flag, count, 0)` at `sp + 0x538` dropped (its monomial, then its terms' buffer of capacity one),
  `constant(GEN)` built inline (a 40-byte terms' buffer through the inlined `GlobalAlloc::alloc`, `halt` on `Err`, the
  part's stop) with its header at `sp + 0x538`, the address's header at `sp + 0x550` from its terms' buffer, then
  `Flushes::counted` on the `Flushes` at `sp + 0x4c0` (`counted_call`), to `CC1`.

  ## Main definitions

  * `T14.EK`: what every state of T14 keeps from its cut
  * `T14.SD`: the state while the right operand's blocks are freed
  * `nev`, `rd`: the word disequalities and reads of `fin`'s stores

  ## Main results

  * in `T14`: `slice2`, `termAtH_const`, `formAtH_of_termBuf`, `EK.keepK`, `EK.keepO`, `alloc_base`, `d1`, `d2`,
    `callA`, `fin`, `segA`
  * `gT14`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.T11
import Rv64mcFaithful.ProofF.Layout.Tables.CallL2
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mcFaithful.ProofF.Layout.FormLemmas
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr allocAt_frame keepA_out)

namespace T14

/-- **What every state of T14 keeps from its cut**: the cell's `Flushes`, the side's slots, the lane tables, the
`values`, the address's terms' buffer at `ap` and the counter at `sp + 0xf0`. -/
def EK (V : Ent) (c : Nat) (bF bv ba bc : List Hole) (ap : Word) (M : MachineState) : Prop :=
  c < keccakCellsRust ∧ ap.toNat + 40 ≤ 0x78000000 ∧ FlushesAtH M (sl V.sp 0x4c0) (kfCell 1 c) bF ∧
    SideSlots V.sp M 1 ∧ LaneTabs V.sp M ∧ Vals V.sp M 1 c bv ∧ TermBufH M ap (kAddr 1 c) ba ∧
    FormAtH M (sl V.sp 0xf0) (kCounter 1 c) bc

/-- **While the right operand's blocks are freed**: the blocks `B`, the loop registers, the cell and the count, the
operand's terms' buffer in `s7`, the address's in `s6`, the words kept against `Ms`. -/
def SD (V : Ent) (D c : Nat) (Ms : MachineState) (B : List Hole) (kp ap : Word) (r : Reg → Word)
    (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv ∧ LoopRegs V.sp r ∧ r .x19 = BitVec.ofNat 64 c ∧
    r .x26 = BitVec.ofNat 64 (kCount 1 c) ∧ r .x23 = kp ∧ r .x22 = ap ∧ Kp V lv Ms M

variable {V : Ent} {L : Link} {need : Nat}

/-- `EK` kept across frees (`Kp`). -/
theorem EK.keepK {c : Nat} {bF bv ba bc lv : List Hole} {ap : Word} {Ms M : MachineState}
    (h : EK V c bF bv ba bc ap Ms) (hK : Kp V lv Ms M) (hbs : ∀ b ∈ bF ++ bv ++ ba ++ bc, b ∈ lv) :
    EK V c bF bv ba bc ap M := by
  obtain ⟨hc, hap, hF, hSS, hLT, ⟨b0, b1, h0, h1, rfl⟩, ⟨t, b, bt, ht, rfl, hba, hbz, hT⟩, hC⟩ := h
  refine ⟨hc, hap, hK.flushes (by decide) hF fun x hx => hbs x (by simp [hx]), hK.sideSlots hSS, hK.laneTabs hLT,
    ⟨b0, b1, hK.form (by decide) h0 fun x hx => hbs x (by simp [hx]),
      hK.form (by decide) h1 fun x hx => hbs x (by simp [hx]), rfl⟩,
    ⟨t, b, bt, ht, rfl, hba, hbz, termAtH_congr hT (by omega) (fun y h1 h2 => hK.2 b (hbs b (by simp)) y ?_)
      fun y ⟨x, hx, hm⟩ => hK.2 x (hbs x (by simp [hx])) y hm⟩,
    hK.form (by decide) hC fun x hx => hbs x (by simp [hx])⟩
  have : alignSize 40 = 40 := by decide
  simp only [Hole.Mem, Hole.stop]; omega

/-- `EK` kept across a call or stores writing only the slots `[o, o + n)` within `[0x538, 0x568)` (`KpO`). -/
theorem EK.keepO {c : Nat} {bF bv ba bc lk : List Hole} {ap : Word} {o n : Nat} {Ms M : MachineState}
    (h : EK V c bF bv ba bc ap Ms) (hK : KpO V lk o n Ms M) (ho : 0x538 ≤ o ∧ o + n ≤ 0x568)
    (hbs : ∀ b ∈ bF ++ bv ++ ba ++ bc, b ∈ lk) : EK V c bF bv ba bc ap M := by
  obtain ⟨hc, hap, hF, ⟨a1, a2, a3, a4, a5, a6, a7⟩, hLT, ⟨b0, b1, h0, h1, rfl⟩, ⟨t, b, bt, ht, rfl, hba, hbz, hT⟩,
    hC⟩ := h
  have k : ∀ o', o' < 0x600 → (o' < o ∨ o + n ≤ o') → M.getMem (sl V.sp o') = Ms.getMem (sl V.sp o') := hK.1
  refine ⟨hc, hap, hK.flushes (by decide) (by omega) hF fun x hx => hbs x (by simp [hx]),
    ⟨(k _ (by decide) (by omega)).trans a1, (k _ (by decide) (by omega)).trans a2,
      (k _ (by decide) (by omega)).trans a3, (k _ (by decide) (by omega)).trans a4,
      (k _ (by decide) (by omega)).trans a5, (k _ (by decide) (by omega)).trans a6,
      optU_keep (k _ (by decide) (by omega)) (by rw [sl_add8]; exact k _ (by decide) (by omega)) a7⟩,
    laneTabs_keep (fun o' h1 h2 => k o' (by omega) (by omega)) hLT,
    ⟨b0, b1, hK.form (by decide) (by omega) h0 fun x hx => hbs x (by simp [hx]),
      hK.form (by decide) (by omega) h1 fun x hx => hbs x (by simp [hx]), rfl⟩,
    ⟨t, b, bt, ht, rfl, hba, hbz, termAtH_congr hT (by omega) (fun y h1 h2 => hK.2 b (hbs b (by simp)) y ?_)
      fun y ⟨x, hx, hm⟩ => hK.2 x (hbs x (by simp [hx])) y hm⟩,
    hK.form (by decide) (by omega) hC fun x hx => hbs x (by simp [hx])⟩
  have : alignSize 40 = 40 := by decide
  simp only [Hole.Mem, Hole.stop]; omega

/-- **Two `Form`s side by side** are a slice of two. -/
theorem slice2 {M : MachineState} {a : Word} {f0 f1 : Form} {b0 b1 : List Hole} (ha : a.toNat + 48 < 2 ^ 64)
    (h0 : FormAtH M a f0 b0) (h1 : FormAtH M (a + 24#64) f1 b1) : FormSliceAtH M a [f0, f1] (b0 ++ b1) := by
  refine ⟨[b0, b1], by simpa [GenF.Layouts.Form.byteSize] using ha, rfl, fun k hk _ => ?_, by simp⟩
  obtain rfl | rfl : k = 0 ∨ k = 1 := by simp at hk; omega
  · simpa using h0
  · simpa [GenF.Layouts.Form.byteSize] using h1

/-- **`constant(c)`'s one term** at `q`: the empty monomial (capacity `0`, any pointer, length `0`) and `c`'s limbs. -/
theorem termAtH_const {M : MachineState} {q w : Word} {c : LeanVM.Parameters.E} (h0 : M.getMem q = 0#64)
    (h8 : M.getMem (q + 8#64) = w) (h16 : M.getMem (q + 16#64) = 0#64) (h24 : M.getMem (q + 24#64) = (limbs c).1)
    (h32 : M.getMem (q + 32#64) = (limbs c).2) : TermAtH M q ([], c) [] := by
  refine ⟨⟨0, w, [], [], ?_, ?_, ?_, le_rfl, by decide, by simpa using w.isLt, .inl ⟨rfl, rfl⟩, rfl,
    fun k h => absurd h (by simp), rfl⟩, ?_, ?_⟩
  · simpa [GenF.Layouts.VecUsizeE.f0, GenF.Layouts.Vec.cap] using h0
  · simpa [GenF.Layouts.VecUsizeE.f0, GenF.Layouts.Vec.ptr] using h8
  · simpa [GenF.Layouts.VecUsizeE.f0, GenF.Layouts.Vec.len] using h16
  · simpa [GenF.Layouts.VecUsizeE.f1, GenF.Layouts.E.c0] using h24
  · simpa [GenF.Layouts.VecUsizeE.f1, GenF.Layouts.E.c1, BitVec.add_assoc] using h32

/-- **A one-term `Form`'s header `(1, p, 1)` at `a`** over its terms' buffer at `p`. -/
theorem formAtH_of_termBuf {M : MachineState} {a p : Word} {f : Form} {bs : List Hole} (hb : TermBufH M p f bs)
    (hp : p.toNat + 40 < 2 ^ 64) (h0 : M.getMem a = 1#64) (h8 : M.getMem (a + 8#64) = p)
    (h16 : M.getMem (a + 16#64) = 1#64) : FormAtH M a f bs := by
  obtain ⟨t, b, bt, ht, rfl, hba, hbz, hT⟩ := hb
  refine ⟨1, p, [b], [bt], ?_, ?_, ?_, by simp [ht], by decide, by simpa using hp,
    .inr ⟨by decide, b, rfl, hba, by simpa using hbz⟩, by simp [ht], fun k hk _ => ?_, by simp⟩
  · simpa [GenF.Layouts.Form.terms, GenF.Layouts.Vec.cap] using h0
  · simpa [GenF.Layouts.Form.terms, GenF.Layouts.Vec.ptr] using h8
  · simpa [GenF.Layouts.Form.terms, GenF.Layouts.Vec.len, ht] using h16
  · simp only [ht, List.length_cons, List.length_nil] at hk
    obtain rfl : k = 0 := by omega
    simpa [ht] using hT

/-- **An inlined allocation of `s` bytes, its result in the slot `sp + 0x538`, then stores into the new block, into
the slots `[0x538, 0x568)` and below the frame**: `Base` at `D + alignSize s` with the block added, and `KpO` for the
blocks in use before. -/
theorem alloc_base (hO : Ok V L need) {D s : Nat} {B : List Hole} {r r' : Reg → Word} {M m1 M' : MachineState}
    {g g' : LHeap} {lv : List Hole} {q : Nat} {v : Word}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv)
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 1336#64 ∨ a = V.sp + 1336#64 + 8 ∨
      a = V.sp + 1336#64 + 16) M m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) s 8 q g' (m1.setMem 2684362760#64 v))
    (hf2 : FrameW (fun a => (q ≤ a.toNat ∧ a.toNat < q + alignSize s) ∨ FW V 0x538 0x568 a ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat)) (m1.setMem 2684362760#64 v) M')
    (hst : V.env.Static M') (hc : M'.code = M.code) (h2 : r' .x2 = V.sp) :
    Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize s) (B ++ [⟨q, alignSize s⟩]) r' M' g'
      (⟨q, alignSize s⟩ :: lv) ∧ KpO V lv 0x538 0x30 M M' := by
  have hfr := hO.fr
  have hae := hO.fx.hae
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  have hss := V.env.stat_le_stack
  have hlo := hD.lo
  have hhi := hD.hi
  have e0 : (V.sp + 1336#64).toNat = V.sp.toNat + 0x538 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 1336#64 + 8).toNat = V.sp.toNat + 0x540 := by
    rw [BitVec.toNat_add, e0]; simp; omega
  have e16 : (V.sp + 1336#64 + 16).toNat = V.sp.toNat + 0x548 := by
    rw [BitVec.toNat_add, e0]; simp; omega
  have hblk : ∀ a : Word, q ≤ a.toNat → a.toNat < q + alignSize s → (⟨q, alignSize s⟩ : Hole).Mem a.toNat :=
    fun a h1 h3 => by simp only [Hole.Mem, Hole.stop]; omega
  have hA' : AllocAt V.env.alloc M' g' (⟨q, alignSize s⟩ :: lv) := allocAt_frame hD.mem hf2 fun a ha => by
    rcases ha with ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact hD.keepA (hblk a h1 h3)
    · exact keepA_out hD.mem.1 (by omega)
    · exact keepA_out hD.mem.1 (by omega)
  have hx2 := hB.hsp
  have hFr : FrameW (HeapW V.env lv [] (fun _ _ a => V.sp.toNat + 0x538 ≤ a.toNat ∧
      a.toNat < V.sp.toNat + 0x538 + 0x30) r M) M M' := by
    refine FrameW.trans ((hf1.mono fun a ha => ?_).setMem ?_) hf2 fun a ha => ?_
    · rcases ha with h | rfl | rfl | rfl
      · exact h.heapW (fun b hb _ => hb) (by rw [hx2])
      · exact .inr (.inl ⟨by omega, by omega⟩)
      · exact .inr (.inl ⟨by omega, by omega⟩)
      · exact .inr (.inl ⟨by omega, by omega⟩)
    · exact .inr (.inr (.inl ⟨by rw [i1]; rfl, by rw [i1, i2]; decide⟩))
    · rcases ha with ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩
      · exact (hD.stepW (sp := V.sp) (hblk a h1 h3)).heapW (fun b hb _ => hb) (by rw [hx2])
      · exact .inr (.inl ⟨by omega, by omega⟩)
      · exact .inl ⟨h1, by rw [hx2]; exact h3⟩
  exact base_call hO hB (regs := r) (bufs := [⟨q, alignSize s⟩]) hx2 (fun a ha => ha) (by decide) (by decide) hA'
    (hD.postRel []) (by simp) (by simpa using hD.fresh) hFr hst hc h2

set_option rv_sym.heap true in
/-- **Labels 806 to 816**: the right operand's monomial freed where its capacity is not zero. -/
theorem d1 (hO : Ok V L need) {D c : Nat} {Ms : MachineState} {P Q mb : List Hole} {kp ap tp : Word} {tc : Nat}
    (hk1 : 0x20000000 ≤ kp.toNat) (hk2 : kp.toNat + 16 ≤ 0x78000000) (hk3 : kp.toNat % 8 = 0)
    (htw : tp.toNat + 8 * tc < 2 ^ 64) (hmb : BufH tp (8 * tc) mb)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : SD V D c Ms (P ++ mb ++ Q) kp ap r M g lv) (h0 : M.getMem kp = BitVec.ofNat 64 tc)
    (h8 : M.getMem (kp + 8#64) = tp)
    (k : ∀ r M g lv, SD V D c Ms (P ++ Q) kp ap r M g lv → At V 1634 r M) : At V 1612 r M := by
  obtain ⟨hB, ⟨⟨h9, h8'⟩, h18, h24, h25, h27⟩, h19, h26, rfl, h22, hK⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨tp.toNat, alignSize (8 * tc)⟩
  have hR := And.intro h2 (And.intro h9 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1634] with [hL, hnD] using [hFree]
  · obtain rfl : tc = 0 := by
      have := congrArg BitVec.toNat (h0.symm.trans hc); rw [BitVec.toNat_ofNat] at this; simp at this; omega
    rw [hmb.zero, List.append_nil] at hB
    exact k _ _ _ _ ⟨{ hB with hsp := rfl }, ⟨⟨rfl, rfl⟩, h18, h24, h25, h27⟩, h19, h26, rfl, h22, hK⟩
  · exact hB.static
  all_goals
    have htc0 : tc ≠ 0 := fun e => hc (by rw [h0, e])
    have hbb := buf_blk (sz := 8) hmb (by decide) htc0
    subst hbb
    have hbl : (⟨tp.toNat, alignSize (8 * tc)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize' (8 * tc)
    have hsh : (M.getMem (r .x23) <<< 3).toNat = 8 * tc := by
      rw [h0, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h8]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨tp.toNat, alignSize (8 * tc)⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h8])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    rw [show P ++ [(⟨tp.toNat, alignSize (8 * tc)⟩ : Hole)] ++ Q = P ++ ⟨tp.toNat, alignSize (8 * tc)⟩ :: Q by
      simp] at hB2
    exact k _ _ _ _ ⟨{ base_perm hB2 erase_mid with hsp := rfl }, ⟨⟨rfl, rfl⟩, h18, h24, h25, h27⟩, h19, h26, rfl,
      h22, hK2⟩

set_option rv_sym.heap true in
/-- **Labels 817 to 825**: the right operand's terms' buffer (capacity one, 40 bytes) freed. -/
theorem d2 (hO : Ok V L need) {D c : Nat} {Ms : MachineState} {P : List Hole} {kp ap : Word}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : SD V D c Ms (P ++ [⟨kp.toNat, alignSize 40⟩]) kp ap r M g lv)
    (k : ∀ r M g lv, SD V D c Ms P kp ap r M g lv → At V 1652 r M) : At V 1634 r M := by
  obtain ⟨hB, ⟨⟨h9, h8'⟩, h18, h24, h25, h27⟩, h19, h26, rfl, h22, hK⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨(r .x23).toNat, alignSize 40⟩
  have hbl : (⟨(r .x23).toNat, alignSize 40⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
  have hR := And.intro h2 (And.intro h9 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1652] with [hL, hnD] using [hFree]
  · exact hB.static
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl
  · obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨(r .x23).toNat, alignSize 40⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl) hret1_14 hret1_16 hret1_15
      hret1_17
    rw [show P ++ [(⟨(r .x23).toNat, alignSize 40⟩ : Hole)] = P ++ ⟨(r .x23).toNat, alignSize 40⟩ :: [] by
      simp] at hB2
    have hB3 := base_perm hB2 erase_mid
    rw [List.append_nil] at hB3
    exact k _ _ _ _ ⟨{ hB3 with hsp := rfl }, ⟨⟨rfl, rfl⟩, h18, h24, h25, h27⟩, h19, h26, rfl, h22, hK2⟩

/-- The count fits a word. -/
theorem kCount_lt {c : Nat} (hc : c < keccakCellsRust) : kCount 1 c < 2 ^ 64 := by
  have : keccakCntRust = 65 := by decide
  unfold kCount; simp only [keccakCellsRust, this] at hc ⊢; omega

/-- The suffix is two `Form`s. -/
theorem kLimbs_length (s c : Nat) : (kLimbs s c).length = 2 := rfl

/-- **`counted`'s call** (label 858) from its arguments in place: `constant(GEN)` at `sp + 0x538` in its new
block, the address at `sp + 0x550`, to `CC1`. -/
theorem callA (hO : OkP V L need) {D c : Nat} (hS : Stops V (D + cT14 c))
    (k : From V (V.on CC1 (D + cT14 c) c) 1718) {bF bv ba bc : List Hole} {q ap : Word} {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 40)
      (bF ++ bv ++ ba ++ bc ++ [⟨q.toNat, alignSize 40⟩]) r M g lv)
    (hE : EK V c bF bv ba bc ap M)
    (hK0 : FormAtH M (sl V.sp 0x538) (constantRust gen) [⟨q.toNat, alignSize 40⟩])
    (p0 : M.getMem (sl V.sp 0x538) = 1#64) (p8 : M.getMem (sl V.sp 0x540) = q)
    (hA0 : FormAtH M (sl V.sp 0x550) (kAddr 1 c) ba) (a0 : M.getMem (sl V.sp 0x550) = 1#64)
    (a8 : M.getMem (sl V.sp 0x558) = ap)
    (hLR : LoopRegs V.sp r) (h19 : r .x19 = BitVec.ofNat 64 c) (h22 : r .x22 = ap) (h23 : r .x23 = q)
    (h10 : r .x10 = sl V.sp 0x4c0) (h11 : r .x11 = sl V.sp 0x538) (h12 : r .x12 = sl V.sp 0xf0)
    (h13 : r .x13 = BitVec.ofNat 64 (kCount 1 c)) (h14 : r .x14 = sl V.sp 0x508) (h15 : r .x15 = 2#64)
    {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[1717]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some L.counted.idx) : At V 1717 r M := by
  unfold cT14 at hS k
  rw [← Nat.add_assoc] at hS k
  have hO' := hO.toOk
  have hfr := hO'.fr
  obtain ⟨hcc, hap, hF, hSS, hLT, ⟨b0, b1, hv0, hv1, rfl⟩, -, hCt⟩ := hE
  have e1 := sl_toNat hO' (o := 0x538) (by decide)
  have e2 := sl_toNat hO' (o := 0x508) (by decide)
  have hlv : ∀ b ∈ bF ++ (b0 ++ b1) ++ ba ++ bc ++ [⟨q.toNat, alignSize 40⟩], b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine counted_call hO (f := kfCell 1 c) (pre := [constantRust gen, kAddr 1 c]) (counter := kCounter 1 c)
    (suffix := kLimbs 1 c) (cnt := kCount 1 c) (Bo := (b0 ++ b1) ++ ([⟨q.toNat, alignSize 40⟩] ++ ba))
    (bF := bF) (cbs := bc) le_rfl hS hB ?_ hi hc (o := 0x4c0) (op := 0x538) (oc := 0xf0) (os := 0x508)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [kLimbs_length]; decide) (by decide) h10 h11 h12
    (by rw [h13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (kCount_lt hcc)]) h14 (by rw [h15, kLimbs_length]) hF rfl
    (slice2 (by rw [e1]; omega) hK0 (by rw [show sl V.sp 0x538 + 24#64 = sl V.sp 0x550 from addN _ _ _]; exact hA0))
    (fun b hb => List.mem_append_right _ hb) hCt
    (slice2 (by rw [e2]; omega) hv0 (by rw [show sl V.sp 0x508 + 24#64 = sl V.sp 0x520 from addN _ _ _]; exact hv1))
    (fun b hb => List.mem_append_left _ hb) fun r' M' g' lv' bs hB' hF' habi hK => ?_
  · refine List.perm_iff_count.2 fun a => ?_
    simp only [List.count_append]; omega
  obtain ⟨-, a8', a9', a18, a19, -, -, a22, a23, a24, a25, -, a27⟩ := habi
  obtain ⟨⟨h9, h8⟩, h18, h24, h25, h27⟩ := hLR
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hSS
  have kk : ∀ o', o' < 0x600 → (o' < 0x4c0 ∨ 0x4f0 ≤ o') → M'.getMem (sl V.sp o') = M.getMem (sl V.sp o') :=
    fun o' h1 h2 => hK.1 o' h1 (by omega)
  refine k r' M' g' lv' ⟨b0 ++ b1, [⟨q.toNat, alignSize 40⟩], ba, ⟨by decide, hcc, bs, base_perm hB' ?_,
    ⟨a9'.trans h9, a8'.trans h8⟩, a18.trans h18, a19.trans h19, by rw [kfCell_succ 1 c (by decide)]; exact hF',
    ⟨(kk _ (by decide) (by omega)).trans s1, (kk _ (by decide) (by omega)).trans s2,
      (kk _ (by decide) (by omega)).trans s3, (kk _ (by decide) (by omega)).trans s4,
      (kk _ (by decide) (by omega)).trans s5, (kk _ (by decide) (by omega)).trans s6,
      optU_keep (kk _ (by decide) (by omega)) (by rw [sl_add8]; exact kk _ (by decide) (by omega)) s7⟩,
    laneTabs_keep (fun o' h1 h2 => kk o' (by omega) (by omega)) hLT, fun t h1 h2 => absurd h2 (by omega)⟩,
    a27.trans h27, fun _ => ⟨a24.trans h24, a25.trans h25⟩,
    ⟨b0, b1, hK.form (by decide) (by decide) hv0 fun b hb => List.mem_append_left _ (List.mem_append_left _ hb),
      hK.form (by decide) (by decide) hv1 fun b hb => List.mem_append_left _ (List.mem_append_right _ hb), rfl⟩,
    hK.form (by decide) (by decide) hK0 (fun b hb => List.mem_append_right _ (List.mem_append_left _ hb)),
    (kk _ (by decide) (by omega)).trans p0,
    a23.trans (h23.trans (p8.symm.trans (kk _ (by decide) (by omega)).symm)),
    hK.form (by decide) (by decide) hA0 (fun b hb => List.mem_append_right _ (List.mem_append_right _ hb)),
    (kk _ (by decide) (by omega)).trans a0,
    a22.trans (h22.trans (a8.symm.trans (kk _ (by decide) (by omega)).symm))⟩
  refine List.perm_iff_count.2 fun a => ?_
  simp only [List.count_append, List.count_cons, List.count_nil]; omega

set_option hygiene false in
/-- Two words apart, by their numbers: the stores' addresses of `fin`'s run, through the facts named in it. -/
macro "nev" : tactic =>
  `(tactic| (
    intro hh
    have hh2 := congrArg BitVec.toNat hh
    try simp only [q8, q16, q24, q32, e0, e8, e16, e24, e32, e40, ea] at hh2
    omega))

set_option hygiene false in
/-- A word read back from `fin`'s run: past the stores elsewhere (`nev`), to the store at the address. -/
macro "rd" : tactic =>
  `(tactic| (
    rw [hM]
    repeat rw [MachineState.getMem_setMem_ne (by nev)]
    rw [MachineState.getMem_setMem_eq]))

/-- **`counted`'s arguments from labels 826 to 857's run**: the terms' block allocated at `Q`, the constant's term
stored in it, the two headers stored at `sp + 0x538` and `sp + 0x550`. -/
theorem fin (hO : OkP V L need) {D c : Nat} (hS : Stops V (D + cT14 c))
    (k : From V (V.on CC1 (D + cT14 c) c) 1718) {bF bv ba bc : List Hole} {ap : Word}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ bv ++ ba ++ bc) r M g lv) (hE : EK V c bF bv ba bc ap M)
    (h18 : r .x18 = 1#64) (h24 : r .x24 = 2#64) (h25 : r .x25 = 8#64) (h22 : r .x22 = ap)
    {m1 : MachineState} {Q v : Word} {g' : LHeap}
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 1336#64 ∨ a = V.sp + 1336#64 + 8 ∨
      a = V.sp + 1336#64 + 16) M m1) (hst1 : V.env.Static m1) (hcd1 : m1.code = M.code)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) 40 8 Q.toNat g' (m1.setMem 2684362760#64 v))
    {M' : MachineState} (hM : M' = (((((((((((m1.setMem (Q + 32#64) 0#64).setMem 2684362760#64 v).setMem Q 0#64).setMem
      (Q + 8#64) (r .x25)).setMem (Q + 16#64) 0#64).setMem (Q + 24#64) (r .x24)).setMem (V.sp + 1336#64)
      (r .x18)).setMem (V.sp + 1344#64) Q).setMem (V.sp + 1352#64) (r .x18)).setMem (V.sp + 1360#64)
      (r .x18)).setMem (V.sp + 1368#64) (r .x22)).setMem (V.sp + 1376#64) (r .x18))
    {r' : Reg → Word} (h2' : r' .x2 = V.sp) (hLR : LoopRegs V.sp r') (h19 : r' .x19 = BitVec.ofNat 64 c)
    (h22' : r' .x22 = ap) (h23 : r' .x23 = Q)
    (h10 : r' .x10 = sl V.sp 0x4c0) (h11 : r' .x11 = sl V.sp 0x538) (h12 : r' .x12 = sl V.sp 0xf0)
    (h13 : r' .x13 = BitVec.ofNat 64 (kCount 1 c)) (h14 : r' .x14 = sl V.sp 0x508) (h15 : r' .x15 = 2#64)
    {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[1717]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r' tgt = some L.counted.idx) : At V 1717 r' M' := by
  have hO' := hO.toOk
  have hfr := hO'.fr
  have hae := hO'.fx.hae
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  have hlo := hD.lo
  have hhi := hD.hi
  have a40 : alignSize 40 = 40 := by decide
  rw [i11] at hlo
  rw [i12, a40] at hhi
  have hWs : WindowsH V.env V.sp M := (hO'.pre.2.after hB.code).callee (by omega)
  have hwf := hWs.winFacts
  unfold WinFacts at hwf
  rw [i1] at hwf
  have q8 : (Q + 8#64).toNat = Q.toNat + 8 := toNat_add_ofNat (by omega)
  have q16 : (Q + 16#64).toNat = Q.toNat + 16 := toNat_add_ofNat (by omega)
  have q24 : (Q + 24#64).toNat = Q.toNat + 24 := toNat_add_ofNat (by omega)
  have q32 : (Q + 32#64).toNat = Q.toNat + 32 := toNat_add_ofNat (by omega)
  have e0 : (V.sp + 1336#64).toNat = V.sp.toNat + 1336 := sl_toNat hO' (by decide)
  have e8 : (V.sp + 1344#64).toNat = V.sp.toNat + 1344 := sl_toNat hO' (by decide)
  have e16 : (V.sp + 1352#64).toNat = V.sp.toNat + 1352 := sl_toNat hO' (by decide)
  have e24 : (V.sp + 1360#64).toNat = V.sp.toNat + 1360 := sl_toNat hO' (by decide)
  have e32 : (V.sp + 1368#64).toNat = V.sp.toNat + 1368 := sl_toNat hO' (by decide)
  have e40 : (V.sp + 1376#64).toNat = V.sp.toNat + 1376 := sl_toNat hO' (by decide)
  have ea : (2684362760#64 : Word).toNat = 2684362760 := rfl
  -- the run's frame: `used`, the new block, the slots `[0x538, 0x568)`
  have hf2o : FrameW (fun a => a = 2684362760#64 ∨ (Q.toNat ≤ a.toNat ∧ a.toNat < Q.toNat + 40) ∨
      FW V 0x538 0x568 a) m1 M' := by
    rw [hM]
    iterate 12 refine FrameW.setMem ?_ ?_
    · exact FrameW.refl _ _
    · exact .inr (.inl ⟨by omega, by omega⟩)
    · exact .inl rfl
    · exact .inr (.inl ⟨by omega, by omega⟩)
    · exact .inr (.inl ⟨by omega, by omega⟩)
    · exact .inr (.inl ⟨by omega, by omega⟩)
    · exact .inr (.inl ⟨by omega, by omega⟩)
    all_goals exact .inr (.inr (fw_sl hO' (by decide) (by decide) (by decide)))
  have hAv : M'.getMem 2684362760#64 = v := by rd
  have hf2 : FrameW (fun a => (Q.toNat ≤ a.toNat ∧ a.toNat < Q.toNat + alignSize 40) ∨ FW V 0x538 0x568 a ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat)) (m1.setMem 2684362760#64 v) M' := fun a ha => by
    by_cases hA : a = 2684362760#64
    · subst hA; rw [hAv, MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne hA]
      refine hf2o a fun h => ?_
      rcases h with h | h | h
      · exact hA h
      · exact ha (.inl (by rw [a40]; exact h))
      · exact ha (.inr (.inl h))
  have hst : V.env.Static M' := V.env.static_frameW hst1 hf2o fun a ha => by
    rcases ha with rfl | ha | ha
    · simp only [BitVec.toNat_ofNat]; omega
    · omega
    · unfold FW at ha; omega
  have hcd : M'.code = M.code := by rw [hM]; simp only [MachineState.code_setMem, hcd1]
  obtain ⟨hB', hK⟩ := alloc_base hO' hB hf1 hD hf2 hst hcd h2'
  have hlv : ∀ b ∈ bF ++ bv ++ ba ++ bc, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hE' := hE.keepO hK ⟨le_refl _, by decide⟩ hlv
  obtain ⟨-, hap, -, -, -, -, hTa, -⟩ := hE'
  -- the words read back
  have w0 : M'.getMem Q = 0#64 := by rd
  have w8 : M'.getMem (Q + 8#64) = 8#64 := by rd; exact h25
  have w16 : M'.getMem (Q + 16#64) = 0#64 := by rd
  have w24 : M'.getMem (Q + 24#64) = (limbs gen).1 := by rw [limbs_gen]; rd; exact h24
  have w32 : M'.getMem (Q + 32#64) = 0#64 := by rd
  have s0 : M'.getMem (V.sp + 1336#64) = 1#64 := by rd; exact h18
  have s8 : M'.getMem (V.sp + 1344#64) = Q := by rd
  have s16 : M'.getMem (V.sp + 1352#64) = 1#64 := by rd; exact h18
  have t0 : M'.getMem (V.sp + 1360#64) = 1#64 := by rd; exact h18
  have t8 : M'.getMem (V.sp + 1368#64) = ap := by rd; exact h22
  have t16 : M'.getMem (V.sp + 1376#64) = 1#64 := by rd; exact h18
  have hTB : TermBufH M' Q (constantRust gen) [⟨Q.toNat, alignSize 40⟩] :=
    ⟨([], gen), ⟨Q.toNat, alignSize 40⟩, [], rfl, rfl, rfl, rfl,
      termAtH_const w0 w8 w16 w24 (w32.trans (by rw [limbs_gen]; rfl))⟩
  refine callA hO hS k hB' (hE.keepO hK ⟨le_refl _, by decide⟩ hlv)
    (formAtH_of_termBuf hTB (by omega) s0 (by rw [sl_add8]; exact s8)
      (by rw [show sl V.sp 0x538 + 16#64 = sl V.sp 0x548 from addN _ _ _]; exact s16)) s0 s8
    (formAtH_of_termBuf hTa (by omega) t0 (by rw [sl_add8]; exact t8)
      (by rw [show sl V.sp 0x550 + 16#64 = sl V.sp 0x560 from addN _ _ _]; exact t16)) t0 t8
    hLR h19 h22' h23 h10 h11 h12 h13 h14 h15 hi hc

set_option rv_sym.heap true in
/-- **Labels 826 to 857**: `constant(GEN)`'s terms' 40 bytes allocated (halting on `Err`, the part's stop), its term
and header stored, the address's header, `counted`'s arguments; then the call, to `CC1`. -/
theorem segA (hO : OkP V L need) {D c : Nat} (hS : Stops V (D + cT14 c))
    (k : From V (V.on CC1 (D + cT14 c) c) 1718) {bF bv ba bc : List Hole} {ap : Word}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ bv ++ ba ++ bc) r M g lv) (hLR : LoopRegs V.sp r)
    (h19 : r .x19 = BitVec.ofNat 64 c) (h26 : r .x26 = BitVec.ofNat 64 (kCount 1 c)) (h22 : r .x22 = ap)
    (hE : EK V c bF bv ba bc ap M) : At V 1652 r M := by
  obtain ⟨⟨h9, h8⟩, h18, h24, h25, h27⟩ := hLR
  have hO' := hO.toOk
  have hp := hO'.fx.hp
  have hL := hO'.fx.hL
  have hfr := hO'.fr
  have h2 := hB.hsp
  have hae := hO'.fx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO'.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO'.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO'.pre.2.after hB.code).callee (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 1336#64).toNat = V.sp.toNat + 0x538 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 1344#64).toNat = (V.sp + 1336#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 1352#64).toNat = (V.sp + 1336#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hR := And.intro h2 (And.intro h9 h8)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1717] with [hL] using [ha, hH]
  · exact hB.static
  all_goals try
    (intro fr st r' m' h10 hacc
     have hn := AffErr.of_eq hret1_16 e8 (by assumption)
     refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩
       hacc
     unfold Room at hr ⊢
     unfold cT14 at hr
     rw [show (40#64 : Word).toNat = 40 from rfl]
     omega)
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    have hq := hN.ptr (V.sp + 1336#64) rfl
    have hD := hN.done (V.sp + 1352#64) e16
    subst hq
    simp only [show (40#64 : Word).toNat = 40 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    have a40 : alignSize 40 = 40 := by decide
    have hq8 : ∀ k, k < 40 → (m1.getMem (V.sp + 1336#64) + BitVec.ofNat 64 k).toNat =
        (m1.getMem (V.sp + 1336#64)).toNat + k := fun k hk => toNat_add_ofNat (by omega)
    have q8 := hq8 8 (by decide)
    have q16 := hq8 16 (by decide)
    have q24 := hq8 24 (by decide)
    have q32 := hq8 32 (by decide)
  all_goals try first
    | exact inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
    | omega
    | exact (hO'.pre.2.after (by simp only [MachineState.code_setMem, hret1_17, hB.code])).noCodeAt
        (inWindow_iff.2 (.inl ⟨by omega, by omega⟩)) (by decide)
  exact fin hO hS k hB hE h18 h24 h25 h22 hret1_14 hret1_15 hret1_17 hD rfl (Tactic.rf_get_x2 ..)
    ⟨⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩, (Tactic.rf_get_x18 ..).trans h18, (Tactic.rf_get_x24 ..).trans h24,
      (Tactic.rf_get_x25 ..).trans h25, (Tactic.rf_get_x27 ..).trans h27⟩ ((Tactic.rf_get_x19 ..).trans h19)
    ((Tactic.rf_get_x22 ..).trans h22) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..)
    (Tactic.rf_get_x12 ..) ((Tactic.rf_get_x13 ..).trans h26) (Tactic.rf_get_x14 ..) (Tactic.rf_get_x15 ..)
    (by body_at) (callee_site hL.counted hL.s47 (Tactic.rf_get_x1 ..))

end T14

/-- **The blocks of `CM2`'s cut, in the order T14 frees them.** -/
theorem perm14 (bF bv ba bc mb : List Hole) (kb : Hole) :
    (bF ++ (bv ++ ba ++ bc ++ kb :: mb)).Perm (bF ++ bv ++ ba ++ bc ++ mb ++ [kb]) := by
  rw [List.perm_iff_count]; intro a
  simp only [List.count_append, List.count_cons, List.count_nil]; omega

/-- **T14**: from `CM2` at label 806 to `CC1` at label 859. -/
theorem gT14 : GT14 cT14 := by
  intro V L need hO D c hS k r M g lv hC
  obtain ⟨-, bv, ba, bc, br, ⟨hs, hcc, bF, hB, -, h18, h19, hF, hSS, hLT, -⟩, hLR, h26, hV, hT, hCt, hFr, h538,
    h23⟩ := hC
  have hO' := hO.toOk
  obtain ⟨kp, tc, tp, mb, hkp, rfl, h0, h8, htw, htb⟩ := one_term hFr (t := _) rfl h538
  rw [sl_add8] at hkp
  have hal := le_alignSize' 40
  obtain ⟨k1, k2, -, k4⟩ := blk_bd hO' hB.heap.1 (b := ⟨kp.toNat, alignSize 40⟩)
    (hB.heap.2.1.symm.subset (by simp))
  obtain ⟨t, b, bt, ht, rfl, hba, hbz, hTa⟩ := hT
  obtain ⟨-, a2, -, -⟩ := blk_bd hO' hB.heap.1 (b := b) (hB.heap.2.1.symm.subset (by simp))
  simp only at k1 k2 k4
  have hE : T14.EK V c bF bv (b :: bt) bc (r .x22) M :=
    ⟨hcc, by rw [← hba]; omega, hF, hSS, hLT, hV, ⟨t, b, bt, ht, rfl, hba, hbz, hTa⟩, hCt⟩
  refine T14.d1 hO' k1 (by omega) k4 htw htb (P := bF ++ bv ++ (b :: bt) ++ bc) (Q := [⟨kp.toNat, alignSize 40⟩])
    ⟨base_perm hB (perm14 _ _ _ _ _ _), hLR, h19, h26, h23.trans hkp, rfl, Kp.refl _ _⟩ h0 h8
    fun r1 M1 g1 lv1 hS1 => T14.d2 hO' hS1 fun r2 M2 g2 lv2 hS2 => ?_
  obtain ⟨hB2, hLR2, h192, h262, -, h222, hK2⟩ := hS2
  exact T14.segA hO hS k hB2 hLR2 h192 h262 h222
    (hE.keepK hK2 fun x hx => hB2.heap.2.1.symm.subset (List.mem_append_left _ hx))

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT14
