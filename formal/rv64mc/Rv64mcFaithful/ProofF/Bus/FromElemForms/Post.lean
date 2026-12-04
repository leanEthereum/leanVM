/-
  Rv64mcFaithful.ProofF.Bus.FromElemForms.Post

  **`from_elem::<Vec<Form>>`'s postcondition for `n ≠ 0`** (wave B2): from the memory at the last row (`C247`), the
  element's header moved into the last row and the result's header `{n, B, n}` at `a0` (`Mf`) give the frame, the
  static data, the code and the heap post: the live set `rowsB k cs ++ B :: live` (up to order), owning `B`, the
  clones' buffers and the element's blocks.

  ## Main definitions

  * `Mf`

  ## Main results

  * `mf_keep`, `post_frame`, `post_static`, `post_code`, `post_heap`
-/

import Rv64mcFaithful.ProofF.Bus.FromElemForms.Cuts
import Rv64mcFaithful.ProofF.Shared.Lemmas.Layout

namespace Rv64mc.ProofF.Bus.FromElemForms

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending
open LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Auto (KeepA keepA_out keepA_live allocAt_frame)
open Rv64mc.GenF.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal (Link tmpl)

/-- **The memory at the return**: the element's header in the last row, the result's header at `a0`. -/
def Mf (M : MachineState) (B : Word) (regs : Reg → Word) (m : MachineState) : MachineState :=
  (((((M.setMem (B + BitVec.ofNat 64 (24 * ((regs .x12).toNat - 1))) (m.getMem (regs .x11))).setMem
    (B + BitVec.ofNat 64 (24 * ((regs .x12).toNat - 1)) + 8#64) (m.getMem (regs .x11 + 8#64))).setMem
    (B + BitVec.ofNat 64 (24 * ((regs .x12).toNat - 1)) + 16#64) (m.getMem (regs .x11 + 16#64))).setMem
    (regs .x10) (regs .x12)).setMem (regs .x10 + 8#64) B).setMem (regs .x10 + 16#64) (regs .x12)

section Post

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
  {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
  {fs : List Form} {be : List Hole} {B : Word} {cs : List Nat} {R : Reg → Word} {M : MachineState}

/-- **The numbers at the return**: the rows' buffer in the heap, the last row and `a0` as numbers. -/
theorem post_facts (F : Fx env p i L need Q ret top rest regs m live τ fs be)
    (hC : C247 env live τ top ret regs m fs.length B cs R M) :
    env.alloc.bottom ≤ B.toNat ∧ B.toNat + alignSize (24 * (regs .x12).toNat) ≤ env.alloc.top ∧
      24 * (regs .x12).toNat ≤ alignSize (24 * (regs .x12).toNat) ∧
      (∀ o, o < 24 → (B + BitVec.ofNat 64 (24 * ((regs .x12).toNat - 1)) + BitVec.ofNat 64 o).toNat =
        B.toNat + 24 * ((regs .x12).toNat - 1) + o) ∧
      (B + BitVec.ofNat 64 (24 * ((regs .x12).toNat - 1))).toNat = B.toNat + 24 * ((regs .x12).toNat - 1) ∧
      (∀ o, o < 24 → (regs .x10 + BitVec.ofNat 64 o).toNat = (regs .x10).toNat + o) := by
  have hx2 := F.x2
  obtain ⟨-, -, h10a, h10b, -⟩ := F.pre
  obtain ⟨-, hn, -, -, hMm, -⟩ := hC
  obtain ⟨hB1, hB2, -⟩ := hMm.blk8 (List.mem_append_right _ (List.mem_cons_self ..))
  dsimp only at hB1 hB2
  have hBa := le_alignSize (24 * (regs .x12).toNat)
  have hlay := env.layout
  have hsl := env.stackLimit.isLt
  exact ⟨hB1, hB2, hBa, fun o ho => by
    rw [toNat_add_lt (by rw [toNat_add_lt (by omega)]; omega), toNat_add_lt (by omega)], toNat_add_lt (by omega),
    fun o ho => toNat_add_lt (by omega)⟩

/-- **`Mf` keeps every word** outside the last row and `a0`'s header. -/
theorem mf_keep (F : Fx env p i L need Q ret top rest regs m live τ fs be)
    (hC : C247 env live τ top ret regs m fs.length B cs R M) {y : Word}
    (h1 : y.toNat < B.toNat + 24 * ((regs .x12).toNat - 1) ∨ B.toNat + 24 * ((regs .x12).toNat - 1) + 24 ≤ y.toNat)
    (h2 : y.toNat < (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ y.toNat) :
    (Mf M B regs m).getMem y = M.getMem y := by
  obtain ⟨-, -, -, eB, eB0, eA⟩ := post_facts F hC
  have eA0 : (regs .x10 + 0#64).toNat = (regs .x10).toNat := by rw [BitVec.add_zero]
  unfold Mf
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA 16 (by omega)]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA 8 (by omega)]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eB 16 (by omega)]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eB 8 (by omega)]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eB0]; omega))]

/-- **The frame**: the last row is in the rows' buffer, new since the entry; `a0`'s header is `Out`. -/
theorem post_frame (F : Fx env p i L need Q ret top rest regs m live τ fs be)
    (hC : C247 env live τ top ret regs m fs.length B cs R M) :
    FrameW (HeapW env live be FromElemFormsOut regs m) m (Mf M B regs m) := by
  have hx2 := F.x2
  obtain ⟨-, -, h10a, h10b, -⟩ := F.pre
  obtain ⟨hB1, hB2, hBa, eB, eB0, eA⟩ := post_facts F hC
  have hMm := hC.2.2.2.2.1
  have hn := hC.2.1
  have hlay := env.layout
  have hBl : (⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ : Hole) ∈
      (rowsB fs.length cs).reverse ++ ⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ :: live :=
    List.mem_append_right _ (List.mem_cons_self ..)
  have hBn : (⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ : Hole) ∉ live :=
    (List.nodup_cons.1 (List.nodup_append.1 hMm.nodup).2.1).1
  intro a ha
  have h1 : a.toNat < B.toNat + 24 * ((regs .x12).toNat - 1) ∨
      B.toNat + 24 * ((regs .x12).toNat - 1) + 24 ≤ a.toNat := by
    by_contra hc
    refine ha (.inr (.inr (.inr ⟨by omega, by omega, fun ⟨b, hb, _, hm⟩ => hBn ?_⟩)))
    have e := hMm.ne_of_blk (List.mem_append_right _ (List.mem_cons_of_mem _ hb)) hBl
    by_cases hbB : b = ⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩
    · exact hbB ▸ hb
    · exact absurd rfl (e hbB hm (x := a) (y := a) (by simp only [Hole.Mem, Hole.stop]; omega))
  have h2 : a.toNat < (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ a.toNat := by
    by_contra hc
    exact ha (.inr (.inl ⟨by omega, by omega⟩))
  rw [mf_keep F hC h1 h2]
  refine hMm.2.1 a fun hw => ha ?_
  rcases hw with h | h | h | ⟨h3, h4, h5⟩
  · exact .inl h
  · exact h.elim
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h3, h4, fun ⟨b, hb, _, hm⟩ => h5 ⟨b, hb, by simp, hm⟩⟩))

/-- **The static data** are kept: the six words are in the heap or on the caller's stack. -/
theorem post_static (F : Fx env p i L need Q ret top rest regs m live τ fs be)
    (hC : C247 env live τ top ret regs m fs.length B cs R M) : env.Static (Mf M B regs m) := by
  have hx2 := F.x2
  have hlim := F.lim
  obtain ⟨-, -, h10a, h10b, -⟩ := F.pre
  rw [hx2] at h10a
  obtain ⟨hB1, hB2, hBa, eB, eB0, eA⟩ := post_facts F hC
  have hMm := hC.2.2.2.2.1
  have hn := hC.2.1
  have hlay := env.layout
  unfold Mf
  refine EnvH.static_setMem (EnvH.static_setMem (EnvH.static_setMem (EnvH.static_setMem (EnvH.static_setMem
    (EnvH.static_setMem hMm.2.2.2.1 (BusLayout.static_heap (by rw [eB0]; omega)))
    (BusLayout.static_heap (by rw [eB 8 (by omega)]; omega))) (BusLayout.static_heap (by rw [eB 16 (by omega)]; omega)))
    (.inr (by omega))) (.inr (by rw [eA 8 (by omega)]; omega))) (.inr (by rw [eA 16 (by omega)]; omega))

/-- **The code** is kept. -/
theorem post_code (hC : C247 env live τ top ret regs m fs.length B cs R M) : (Mf M B regs m).code = m.code := by
  unfold Mf; simp only [MachineState.code_setMem]; exact hC.2.2.2.2.1.2.2.2.2.2

/-- **Singletons flattened.** -/
theorem flatten_single {f : Nat → Hole} : ∀ l : List Nat, (l.map fun c => [f c]).flatten = l.map f
  | [] => rfl
  | c :: l => by simp [flatten_single l]

set_option maxHeartbeats 120000 in -- the heap post's eight parts over the six stores
/-- **The heap post**: the live set at the last row, the rows and the result's header. -/
theorem post_heap (F : Fx env p i L need Q ret top rest regs m live τ fs be)
    (hC : C247 env live τ top ret regs m fs.length B cs R M) (r' : Reg → Word) :
    HeapPost env.alloc live be τ (fromElemFormsP (regs .x12).toNat fs.length)
      (FromElemFormsPost fs be live be τ regs m r' (Mf M B regs m)) (Mf M B regs m) := by
  have hx2 := F.x2
  have hlim := F.lim
  obtain ⟨-, hnd, h10a, h10b, h10c, h11a, h11b, h11c, hap, hfa, hnt, hn24, hk24⟩ := F.pre
  rw [hx2] at h10a h11a
  simp only [GenF.Layouts.Vec.byteSize, GenF.Layouts.Form.byteSize] at hn24 hk24
  obtain ⟨hB1, hB2, hBa, eB, eB0, eA⟩ := post_facts F hC
  have hn := hC.2.1
  have hcs := hC.2.2.1
  have hMm := hC.2.2.2.2.1
  have hRows := hC.2.2.2.2.2
  have hlay := env.layout
  have hsl := env.stackLimit.isLt
  have f2 := env.alloc_ok.2.2.1
  have fst := env.stat_le_stack
  obtain ⟨⟨g, hA, hg⟩, -⟩ := id hMm
  have hBl : (⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ : Hole) ∈
      (rowsB fs.length cs).reverse ++ ⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ :: live :=
    List.mem_append_right _ (List.mem_cons_self ..)
  have hnd' := List.nodup_append.1 hMm.nodup
  have hBn : (⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ : Hole) ∉ live := (List.nodup_cons.1 hnd'.2.1).1
  have hlnd : live.Nodup := (List.nodup_cons.1 hnd'.2.1).2
  have hll : ∀ b ∈ live, b ∈ (rowsB fs.length cs).reverse ++
      ⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ :: live := fun b hb =>
    List.mem_append_right _ (List.mem_cons_of_mem _ hb)
  have hsub := F.sub
  -- `Mf` on the other blocks in use
  have kc : ∀ b ∈ (rowsB fs.length cs).reverse ++ ⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ :: live,
      b ≠ ⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ → ∀ y : Word, b.Mem y.toNat →
      (Mf M B regs m).getMem y = M.getMem y := fun b hb hbB y hy => by
    have hbb := hMm.blk hb
    have hy' := hy
    simp only [Hole.Mem, Hole.stop] at hy'
    refine mf_keep F hC ?_ (.inl (by omega))
    by_contra hc
    exact hMm.ne_of_blk hb hBl hbB hy (y := y) (by simp only [Hole.Mem, Hole.stop]; omega) rfl
  -- the six words
  have rA0 : (Mf M B regs m).getMem (regs .x10) = regs .x12 := by
    unfold Mf
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA 16 (by omega)]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA 8 (by omega)]; omega)),
      MachineState.getMem_setMem_eq]
  have rA8 : (Mf M B regs m).getMem (regs .x10 + 8#64) = B := by
    unfold Mf
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA 16 (by omega), eA 8 (by omega)]; omega)),
      MachineState.getMem_setMem_eq]
  have rL0 : (Mf M B regs m).getMem (B + BitVec.ofNat 64 (24 * ((regs .x12).toNat - 1))) =
      m.getMem (regs .x11) := by
    unfold Mf
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA 16 (by omega), eB0]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA 8 (by omega), eB0]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eB0]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eB 16 (by omega), eB0]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eB 8 (by omega), eB0]; omega)),
      MachineState.getMem_setMem_eq]
  have rL8 : (Mf M B regs m).getMem (B + BitVec.ofNat 64 (24 * ((regs .x12).toNat - 1)) + 8#64) =
      m.getMem (regs .x11 + 8#64) := by
    unfold Mf
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA 16 (by omega), eB 8 (by omega)]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA 8 (by omega), eB 8 (by omega)]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eB 8 (by omega)]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eB 16 (by omega), eB 8 (by omega)]; omega)),
      MachineState.getMem_setMem_eq]
  have rL16 : (Mf M B regs m).getMem (B + BitVec.ofNat 64 (24 * ((regs .x12).toNat - 1)) + 16#64) =
      m.getMem (regs .x11 + 16#64) := by
    unfold Mf
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA 16 (by omega), eB 16 (by omega)]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA 8 (by omega), eB 16 (by omega)]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eB 16 (by omega)]; omega)),
      MachineState.getMem_setMem_eq]
  -- the rows before the last, in `Mf`
  have rowM : ∀ j < (regs .x12).toNat - 1, ∀ o, o < 24 →
      (Mf M B regs m).getMem (B + BitVec.ofNat 64 (24 * j + o)) = M.getMem (B + BitVec.ofNat 64 (24 * j + o)) :=
    fun j hj o ho => mf_keep F hC (.inl (by rw [toNat_add_lt (by omega)]; omega))
      (.inl (by rw [toNat_add_lt (by omega)]; omega))
  -- the element's buffer
  obtain ⟨cap0, ptr0, buf0, ebs0, hc0, hp0, hl0, hle0, hclt0, hpw0, hbuf0, hebs0, hel0, hbs0⟩ := id hfa
  have hp0' : m.getMem (regs .x11 + 8#64) = ptr0 := hp0
  have elem : ∀ t < fs.length, ∀ o, o < 24 →
      (Mf M B regs m).getMem (ptr0 + BitVec.ofNat 64 (24 * t) + BitVec.ofNat 64 o) =
        m.getMem (ptr0 + BitVec.ofNat 64 (24 * t) + BitVec.ofNat 64 o) := fun t ht o ho => by
    rcases hbuf0 with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · simp only [GenF.Layouts.Form.byteSize] at h0; omega
    have hbe : b ∈ be := by rw [hbs0]; simp
    have hal := le_alignSize (GenF.Layouts.Form.byteSize * cap0)
    simp only [GenF.Layouts.Form.byteSize] at hal hpw0
    have h24 := Nat.mul_le_mul_left 24 (show t + 1 ≤ cap0 by omega)
    have hy : b.Mem (ptr0 + BitVec.ofNat 64 (24 * t) + BitVec.ofNat 64 o).toNat := by
      simp only [Hole.Mem, Hole.stop, hba, hbs]
      rw [toNat_add_lt (by rw [toNat_add_lt (by omega)]; omega), toNat_add_lt (by omega)]
      simp only [GenF.Layouts.Form.byteSize]; omega
    rw [kc b (hll b (hsub b hbe)) (fun e => hBn (e ▸ hsub b hbe)) _ hy]
    exact hMm.inLive (hsub b hbe) (hll b (hsub b hbe)) hy
  refine ⟨g, _, allocAt_frame hA (W := fun a => (B.toNat + 24 * ((regs .x12).toNat - 1) ≤ a.toNat ∧
      a.toNat < B.toNat + 24 * ((regs .x12).toNat - 1) + 24) ∨
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24))
    (fun a ha => mf_keep F hC (by omega) (by omega)) fun a ha => ?_,
    ⟨fun b hb _ => hll b hb, fun b hb _ => le_trans (hA.1.2.2.1.stop_le_hi hb) hg⟩, ?_⟩
  · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact keepA_live hA.1 (by omega) hBl (by simp only [Hole.Mem, Hole.stop]; omega)
    · exact keepA_out hA.1 ⟨by omega, by omega⟩
  -- the spec: the buffers, the result's header, the last row
  have rA16 : (Mf M B regs m).getMem (regs .x10 + 16#64) = regs .x12 := by unfold Mf; rw [MachineState.getMem_setMem_eq]
  have eN : BitVec.ofNat 64 (regs .x12).toNat = regs .x12 := BitVec.eq_of_toNat_eq (by simp)
  have hlast : FormsAtH (Mf M B regs m) (B + BitVec.ofNat 64 (24 * ((regs .x12).toNat - 1))) fs be := by
    unfold FormsAtH at hfa ⊢
    refine Layout.VecAtH.move (sz := GenF.Layouts.Form.byteSize) (El := FormAtH) (M := m) (M' := Mf M B regs m)
      (a := regs .x11) (a' := B + BitVec.ofNat 64 (24 * ((regs .x12).toNat - 1))) (xs := fs) (bs := be)
      (fun M₁ M₂ q x eb he hq hk hb => by
        simp only [GenF.Layouts.Form.byteSize] at hq hk
        exact Layout.formAtH_congr he (fun o ho => hk _ (by rw [toNat_add_lt (by omega)]; omega)
          (by rw [toNat_add_lt (by omega)]; omega)) hb) (by decide) hfa
      ?_ ?_ ?_ fun y ⟨b, hb, hy⟩ => ?_
    · simp only [GenF.Layouts.Vec.cap, BitVec.add_zero]; exact rL0
    · exact rL8
    · exact rL16
    · rw [kc b (hll b (hsub b hb)) (fun e => hBn (e ▸ hsub b hb)) _ hy]
      exact hMm.inLive (hsub b hb) (hll b (hsub b hb)) hy
  have hperm : ((rowsB fs.length cs).reverse ++ ⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ :: live).Perm
      ((⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ :: (rowsB fs.length cs ++ be)) ++ live.diff be) :=
    (List.perm_middle.trans (((List.reverse_perm _).append_right live).cons _)).trans
      (((((perm_append_diff hnd hlnd hsub).symm).append_left _).cons _).trans (List.Perm.of_eq (by simp)))
  have hfresh : ∀ b ∈ (⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ : Hole) :: (rowsB fs.length cs ++ be),
      b ∉ live ∨ b ∈ be := fun b hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact .inl hBn
    rcases List.mem_append.1 hb with hb | hb
    · exact .inl fun hbl => hnd'.2.2 b (List.mem_reverse.2 hb) b (List.mem_cons_of_mem _ hbl) rfl
    · exact .inr hb
  have hrowW : ∀ j < (regs .x12).toNat - 1,
      (Mf M B regs m).getMem (B + BitVec.ofNat 64 (24 * j)) = BitVec.ofNat 64 fs.length ∧
      (Mf M B regs m).getMem (B + BitVec.ofNat 64 (24 * j) + 8#64) =
        (if fs.length = 0 then 8#64 else BitVec.ofNat 64 (cs.getD j 0)) ∧
      (Mf M B regs m).getMem (B + BitVec.ofNat 64 (24 * j) + 16#64) = BitVec.ofNat 64 fs.length := fun j hj => by
    obtain ⟨w0, w8, w16, -⟩ := hRows j hj
    have r0 := rowM j hj 0 (by omega)
    simp only [Nat.add_zero] at r0
    rw [Layout.addN B (24 * j) 8, Layout.addN B (24 * j) 16,
      r0, rowM j hj 8 (by omega), rowM j hj 16 (by omega)]
    exact ⟨w0, w8, w16⟩
  have hbufB : BufH B (GenF.Layouts.Vec.byteSize * (regs .x12).toNat)
      [⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩] :=
    .inr ⟨by simp only [GenF.Layouts.Vec.byteSize]; omega, _, rfl, rfl, rfl⟩
  have hcl : fs.length ≠ 0 → ∀ j < (regs .x12).toNat - 1,
      cblk fs.length (cs.getD j 0) ∈ (rowsB fs.length cs).reverse ++
        ⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ :: live ∧
      cblk fs.length (cs.getD j 0) ≠ ⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ := fun hk j hj => by
    have hcs' : cs.length = (regs .x12).toNat - 1 := by simpa [hk] using hcs
    have h1 := cblk_mem (k := fs.length) (X := (⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ : Hole) :: live)
      (by omega : j < cs.length)
    have hr : rowsB fs.length cs = cs.map (cblk fs.length) := by simp [rowsB, hk]
    rw [hr]
    refine ⟨h1, fun e => ?_⟩
    have h2 := List.mem_reverse.1 (List.mem_append.1 h1 |>.resolve_right fun h => ?_)
    · exact hnd'.2.2 _ (by rw [hr]; exact List.mem_reverse.2 h2) _ (List.mem_cons_self ..) e
    · rw [List.mem_cons] at h
      rcases h with h | h
      · exact hnd'.2.2 _ (by rw [hr]; exact List.mem_reverse.2 (List.mem_map_of_mem
          (List.getElem_mem (by omega : j < cs.length)) |> fun h' => by
            rwa [List.getD_eq_getElem _ _ (by omega)])) _ (List.mem_cons_self ..) e
      · exact hBn (e ▸ h)
  -- a clone's empty form, kept
  have hfe : ∀ j < (regs .x12).toNat - 1, ∀ t < fs.length, ∀ o, o < 24 →
      (Mf M B regs m).getMem (BitVec.ofNat 64 (cs.getD j 0) + BitVec.ofNat 64 (24 * t) + BitVec.ofNat 64 o) =
        M.getMem (BitVec.ofNat 64 (cs.getD j 0) + BitVec.ofNat 64 (24 * t) + BitVec.ofNat 64 o) :=
    fun j hj t ht o ho => by
      obtain ⟨hcb, hne⟩ := hcl (by omega) j hj
      have hb := hMm.blk hcb
      have hal' := le_alignSize (24 * fs.length)
      simp only at hb
      have eC : (BitVec.ofNat 64 (cs.getD j 0)).toNat = cs.getD j 0 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine kc _ hcb hne _ ?_
      simp only [Hole.Mem, Hole.stop, GenF.Layouts.Form.byteSize]
      rw [toNat_add_lt (by rw [toNat_add_lt (by rw [eC]; omega), eC]; omega), toNat_add_lt (by rw [eC]; omega), eC]
      have := Nat.mul_le_mul_left 24 (show t + 1 ≤ fs.length by omega)
      omega
  refine ⟨_ :: (rowsB fs.length cs ++ be), ⟨hperm, hfresh⟩, ?_, fun h => absurd h hn,
    fun _ b hb => List.mem_cons_of_mem _ (List.mem_append_right _ hb), ?_, fun j hj => ?_, fun j hj t ht => ?_⟩
  -- the vector of rows
  · by_cases hk : fs.length = 0
    · have hfs : fs = [] := List.eq_nil_of_length_eq_zero hk
      have hcs0 : cs = [] := by simpa [hk] using hcs
      refine ⟨(regs .x12).toNat, B, _, List.replicate ((regs .x12).toNat - 1) [] ++ [be],
        by simp only [GenF.Layouts.Vec.cap, BitVec.add_zero]; rw [rA0]; exact eN.symm, rA8,
        by rw [List.length_replicate]; exact rA16.trans eN.symm, by simp, BitVec.isLt _,
        by simp only [GenF.Layouts.Vec.byteSize]; omega, hbufB, by simp; omega, fun j hj hj' => ?_,
        by simp [rowsB, hk]⟩
      simp only [List.length_replicate] at hj
      rw [List.getElem_replicate, List.getElem_append]
      split
      · rename_i hjl
        simp only [List.length_replicate] at hjl
        rw [List.getElem_replicate, hfs]
        obtain ⟨w0, -, w16⟩ := hrowW j hjl
        refine FormsAtH.nil ?_ ?_
        · exact w0.trans (by rw [hk])
        · exact w16.trans (by rw [hk])
      · rename_i hjl
        simp only [List.length_replicate] at hjl
        have hj1 : j = (regs .x12).toNat - 1 := by omega
        subst hj1
        simpa using hlast
    · have hcs' : cs.length = (regs .x12).toNat - 1 := by simpa [hk] using hcs
      refine ⟨(regs .x12).toNat, B, _, cs.map (fun c => [cblk fs.length c]) ++ [be],
        by simp only [GenF.Layouts.Vec.cap, BitVec.add_zero]; rw [rA0]; exact eN.symm, rA8,
        by rw [List.length_replicate]; exact rA16.trans eN.symm, by simp, BitVec.isLt _,
        by simp only [GenF.Layouts.Vec.byteSize]; omega, hbufB, by simp; omega, fun j hj hj' => ?_,
        by simp [rowsB, hk, List.flatten_append, flatten_single]⟩
      simp only [List.length_replicate] at hj
      rw [List.getElem_replicate, List.getElem_append]
      split
      · rename_i hjl
        simp only [List.length_map] at hjl
        rw [List.getElem_map]
        have hjl' : j < (regs .x12).toNat - 1 := by omega
        have ec : cs[j] = cs.getD j 0 := (List.getD_eq_getElem _ _ hjl).symm
        rw [ec]
        obtain ⟨w0, w8, w16⟩ := hrowW j hjl'
        obtain ⟨-, -, -, wf⟩ := hRows j hjl'
        obtain ⟨hcb, hne⟩ := hcl hk j hjl'
        have hb := hMm.blk hcb
        have hal' := le_alignSize (24 * fs.length)
        simp only at hb
        have eC : (BitVec.ofNat 64 (cs.getD j 0)).toNat = cs.getD j 0 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        refine ⟨fs.length, BitVec.ofNat 64 (cs.getD j 0), [cblk fs.length (cs.getD j 0)],
          List.replicate fs.length [], by simp only [GenF.Layouts.Vec.cap, BitVec.add_zero]; exact w0,
          w8.trans (ite_eq_right_iff.2 fun h => absurd h hk), w16, le_refl _, by omega,
          by rw [eC]; simp only [GenF.Layouts.Form.byteSize]; omega,
          .inr ⟨by simp only [GenF.Layouts.Form.byteSize]; omega, _, rfl, eC.symm, rfl⟩, by simp,
          fun t ht ht' => ?_, by simp⟩
        rw [List.getElem_replicate]
        have hft : fs[t] = ⟨[]⟩ := by
          have := hnt _ (List.getElem_mem ht)
          cases h : fs[t]
          simp_all
        rw [hft]
        obtain ⟨g0, -, g16⟩ := wf t ht
        have f0 := hfe j hjl' t ht 0 (by omega)
        rw [BitVec.add_zero] at f0
        exact FormAtH.nil (f0.trans g0) ((hfe j hjl' t ht 16 (by omega)).trans g16)
      · rename_i hjl
        simp only [List.length_map] at hjl
        have hj1 : j = (regs .x12).toNat - 1 := by omega
        subst hj1
        simpa [hcs'] using hlast
  -- the result's capacity
  · simp only [GenF.Layouts.Vec.cap, BitVec.add_zero]; exact rA0
  -- the rows' capacities
  · simp only [GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.byteSize, BitVec.add_zero]
    rw [rA8]
    split
    · rename_i h
      have hj1 : j = (regs .x12).toNat - 1 := by omega
      subst hj1
      exact rL0
    · exact (hrowW j (by omega)).1
  -- the forms' terms capacities
  · simp only [GenF.Layouts.Form.terms, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.byteSize,
      GenF.Layouts.Form.byteSize, Nat.add_zero, BitVec.add_zero]
    rw [rA8]
    split
    · rename_i h
      have hj1 : j = (regs .x12).toNat - 1 := by omega
      subst hj1
      rw [rL8, hp0']
      have := elem t ht 0 (by omega)
      rwa [BitVec.add_zero] at this
    · rw [(hrowW j (by omega)).2.1, ite_eq_right_iff.2 fun h => absurd h (by omega)]
      obtain ⟨-, -, -, wf⟩ := hRows j (by omega)
      have f0 := hfe j (by omega) t ht 0 (by omega)
      rw [BitVec.add_zero] at f0
      exact f0.trans (wf t ht).1

end Post

end Rv64mc.ProofF.Bus.FromElemForms
