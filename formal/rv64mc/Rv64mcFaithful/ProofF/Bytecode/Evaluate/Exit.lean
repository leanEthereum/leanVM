/-
  Rv64mcFaithful.ProofF.Bytecode.Evaluate.Exit

  **`Bytecode::evaluate`'s exit** (labels 691 to 719, 674 to 688): `Ok` stored at the slot, the high table's buffer
  freed (`exit1`), then the low table's (`exit2`), the epilogue (`epi`). Between them the memory is `Mx`: the
  allocator with the tables' buffers and the entry's blocks in use, the words outside the entry's write set and the
  saves kept.

  ## Main definitions

  * `FB`, `SlotIn`, `Mx`, `ResOk`, `XC`, `X2`, `Ep`

  ## Main results

  * `exit1`, `exit2`, `epi`
-/

import Rv64mcFaithful.ProofF.Bytecode.Evaluate.Cuts
import Rv64mcFaithful.ProofF.Bus.FromElemForms.Basic
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mcFaithful.ProofF.Shared.Lemmas.Store

namespace Rv64mc.ProofF.Bytecode.Evaluate

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Auto (AllocAtS allocFacts free_hi keepA_out keepA_live allocAt_setMem)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.Evaluate (Link tmpl)

/-- **A table's buffer** `b` by its capacity word at `ac` and pointer word at `ap`: nonempty. -/
def FB (M : MachineState) (ac ap : Word) (b : Hole) : Prop :=
  (M.getMem ap).toNat = b.addr ∧ (M.getMem ac).toNat ≠ 0 ∧ 16 * (M.getMem ac).toNat < 2 ^ 64 ∧
    b.size = alignSize (16 * (M.getMem ac).toNat)

/-- **The result's slot** at `a`: on the caller's stack, or inside a block in use. -/
def SlotIn (env : EnvH) (live : List Hole) (top a : Word) : Prop :=
  (top.toNat ≤ a.toNat ∧ a.toNat + 24 ≤ 0xc0000000) ∨
    ∃ b ∈ live, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr ≤ a.toNat ∧
      a.toNat + 24 ≤ b.addr + b.size

/-- **The memory on the exit path**: the allocator `g` with `lv` in use; the words outside the entry's write set
kept; the saves; the static data and the code. -/
def Mx (env : EnvH) (live lv : List Hole) (g : LHeap) (top ret : Word) (regs : Reg → Word) (m M : MachineState) :
    Prop :=
  AllocAt env.alloc M g lv ∧
  (∀ y, ¬ HeapW env live [] (SlotOut GenF.Layouts.ResultE.byteSize) regs m y → M.getMem y = m.getMem y) ∧
  (∀ y : Word, top.toNat - 104 ≤ y.toNat → y.toNat < top.toNat →
    M.getMem y = (Bus.FromElemForms.mem0 m top ret regs).getMem y) ∧
  env.Static M ∧ M.code = m.code

/-- The result `Ok(v)` at `a`. -/
def ResOk (M : MachineState) (a : Word) (v : E) : Prop :=
  M.getMem a = 0#64 ∧ M.getMem (a + 8#64) = (Model.limbs v).1 ∧ M.getMem (a + 16#64) = (Model.limbs v).2

theorem heapW_slot {env : EnvH} {live : List Hole} {regs : Reg → Word} {m : MachineState} {y : Word}
    (h : HeapW env live [] (fun _ _ _ => False) regs m y) :
    HeapW env live [] (SlotOut GenF.Layouts.ResultE.byteSize) regs m y := by
  rcases h with h | h | h | h
  · exact .inl h
  · exact h.elim
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

theorem Mx.of_mm {env : EnvH} {live lv : List Hole} {τ' : Nat} {top ret : Word} {regs : Reg → Word}
    {m M : MachineState} (h : Bus.FromElemForms.Mm env live lv τ' top ret regs m M) :
    ∃ g, Mx env live lv g top ret regs m M :=
  ⟨h.1.choose, h.1.choose_spec.1, fun y hy => h.2.1 y fun hw => hy (heapW_slot hw), h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.2⟩

section
variable {env : EnvH} {live lv : List Hole} {g : LHeap} {top ret : Word} {regs : Reg → Word} {m M : MachineState}

/-- **A store into the slot keeps `Mx`.** -/
theorem Mx.store (h : Mx env live lv g top ret regs m M) (hl : ∀ b ∈ live, b ∈ lv)
    (hs : SlotIn env live top (regs .x10)) (hlim : env.stackLimit.toNat + 104 ≤ top.toNat) {y : Word}
    (hy1 : (regs .x10).toNat ≤ y.toNat) (hy2 : y.toNat + 8 ≤ (regs .x10).toNat + 24) (v : Word) :
    Mx env live lv g top ret regs m (M.setMem y v) := by
  obtain ⟨hA, hFr, hSv, hSt, hcd⟩ := h
  have hlay := env.layout
  have hok := env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hout : top.toNat ≤ y.toNat ∨ ∃ b ∈ live, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧
      b.Mem y.toNat := by
    rcases hs with h | ⟨b, hb, h1, h2, h3, h4⟩
    · exact .inl (by omega)
    · exact .inr ⟨b, hb, h1, h2, by simp only [Hole.Mem, Hole.stop]; omega⟩
  refine ⟨allocAt_setMem hA ?_, fun z hz => ?_, fun z h1 h2 => ?_, EnvH.static_setMem hSt ?_,
    by rw [MachineState.code_setMem]; exact hcd⟩
  · rcases hout with h | ⟨b, hb, h1, h2, hm⟩
    · exact keepA_out hA.1 ⟨by omega, by omega⟩
    · simp only [Hole.Mem, Hole.stop] at hm
      exact keepA_live hA.1 (by omega) (hl b hb) (by simp only [Hole.Mem, Hole.stop]; omega)
  · rw [MachineState.getMem_setMem_ne fun e => hz (by
      subst e; exact .inr (.inl ⟨hy1, by simp only [GenF.Layouts.ResultE.byteSize]; omega⟩))]
    exact hFr z hz
  · rw [MachineState.getMem_setMem_ne fun e => by
      subst e
      rcases hout with h | ⟨b, hb, h1, h2, hm⟩
      · omega
      · simp only [Hole.Mem, Hole.stop] at hm; omega]
    exact hSv z h1 h2
  · rcases hout with h | ⟨b, hb, h1, h2, hm⟩
    · right; omega
    · simp only [Hole.Mem, Hole.stop] at hm; left; omega

/-- **A word above `sp` or in a block left in use** is kept by a free and the store to `used`. -/
theorem free_keep {rest : List Hole} {sp A v : Word} {m1 : MachineState}
    (hf : ∀ a, ¬ StepW env rest sp a → m1.getMem a = M.getMem a) (hA : A.toNat = env.alloc.heap)
    (hsp : env.stackLimit.toNat ≤ sp.toNat) {y : Word}
    (hy : sp.toNat ≤ y.toNat ∨ ∃ b ∈ rest, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧
      b.Mem y.toNat) : (m1.setMem A v).getMem y = M.getMem y := by
  have hlay := env.layout
  have hok := env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hs0 : 0 < env.alloc.statSize := by
    have := (env.alloc_fields.2.2.1 env.alloc.firstSizeOff (List.mem_cons_self ..)).2; omega
  rw [MachineState.getMem_setMem_ne fun e => by
    subst e
    rcases hy with h | ⟨b, -, h1, h2, hm⟩
    · omega
    · simp only [Hole.Mem, Hole.stop] at hm; omega]
  refine hf y fun h => ?_
  rcases h with h | h | h | ⟨h1, h2, hp⟩
  · rcases hy with hy | ⟨b, -, hb1, hb2, hm⟩
    · omega
    · simp only [Hole.Mem, Hole.stop] at hm; omega
  · exact h
  · rcases hy with hy | ⟨b, -, hb1, hb2, hm⟩
    · omega
    · simp only [Hole.Mem, Hole.stop] at hm; omega
  · rcases hy with hy | ⟨b, hb, -, -, hm⟩
    · omega
    · exact hp ⟨b, hb, by simp, hm⟩

/-- **A free and the store to `used` keep `Mx`**, the freed block out of the live set. -/
theorem Mx.free (h : Mx env live lv g top ret regs m M) (hx2 : regs .x2 = top) {rest : List Hole}
    (hl : ∀ b ∈ live, b ∈ rest) {sp A v : Word} {m1 : MachineState} {g' : LHeap}
    (hsp : env.stackLimit.toNat ≤ sp.toNat) (hsp2 : sp.toNat + 104 ≤ top.toNat)
    (hf : ∀ a, ¬ StepW env rest sp a → m1.getMem a = M.getMem a) (hAh : A.toNat = env.alloc.heap)
    (hA : AllocAt env.alloc (m1.setMem A v) g' rest) (hs : env.Static m1) (hc : m1.code = M.code) :
    Mx env live rest g' top ret regs m (m1.setMem A v) := by
  obtain ⟨-, hFr, hSv, -, hcd⟩ := h
  have hlay := env.layout
  have hok := env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hs0 : 0 < env.alloc.statSize := by
    have := (env.alloc_fields.2.2.1 env.alloc.firstSizeOff (List.mem_cons_self ..)).2; omega
  refine ⟨hA, fun y hy => ?_, fun y h1 h2 => ?_, EnvH.static_setMem hs (by rw [hAh]; omega),
    by rw [MachineState.code_setMem, hc, hcd]⟩
  · rw [MachineState.getMem_setMem_ne fun e => hy (by subst e; exact HeapW.static (by omega) (by omega)),
      hf y fun hw => hy (StepW.heapW hw (fun b hb _ => hl b hb) (by rw [hx2]; omega))]
    exact hFr y hy
  · rw [free_keep hf hAh hsp (.inl (by omega))]
    exact hSv y h1 h2

end

/-- **The exit** (label 691): the value in `(a4, a3)`, the slot's address at `0x010`, both tables' buffers by their
capacity and pointer words, in use. -/
def XC (env : EnvH) (live : List Hole) (top ret : Word) (regs : Reg → Word) (m : MachineState) (v : E)
    (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551152#64 ∧ r .x14 = (Model.limbs v).1 ∧ r .x13 = (Model.limbs v).2 ∧
    M.getMem (top + 18446744073709551168#64) = regs .x10 ∧
    ∃ bH bL lv g, FB M (top + 18446744073709551152#64) (top + 18446744073709551192#64) bH ∧
      FB M (top + 18446744073709551160#64) (top + 18446744073709551248#64) bL ∧ lv.Perm (bH :: bL :: live) ∧
      Mx env live lv g top ret regs m M

/-- **After the high table's free** (label 708): `Ok(v)` at the slot, the low table's buffer in use. -/
def X2 (env : EnvH) (live : List Hole) (top ret : Word) (regs : Reg → Word) (m : MachineState) (v : E)
    (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551152#64 ∧ (r .x8).toNat = env.alloc.heap ∧ ResOk M (regs .x10) v ∧
    ∃ bL lv g, FB M (top + 18446744073709551160#64) (top + 18446744073709551248#64) bL ∧ lv.Perm (bL :: live) ∧
      Mx env live lv g top ret regs m M

/-- The slot's facts from `SlotH` and the allocator. -/
theorem slotIn {env : EnvH} {live lv : List Hole} {g : LHeap} {top a : Word} {M : MachineState}
    (h : SlotH live [] top a GenF.Layouts.ResultE.byteSize) (hA : AllocAt env.alloc M g lv)
    (hl : ∀ b ∈ live, b ∈ lv) : SlotIn env live top a := by
  obtain ⟨-, hw, h | ⟨b, hb, -, h1, h2⟩⟩ := h
  · exact .inl h
  · obtain ⟨b1, b2, -⟩ := allocAt_block hA (hl b hb)
    exact .inr ⟨b, hb, b1, b2, h1, h2⟩

/-- The three words `Ok(v)` stores at the slot. -/
theorem resOk_st3 {M : MachineState} {a x y : Word} (h : a.toNat + 24 ≤ 2 ^ 64) :
    (((M.setMem a 0#64).setMem (a + 8#64) x).setMem (a + 16#64) y).getMem a = 0#64 ∧
    (((M.setMem a 0#64).setMem (a + 8#64) x).setMem (a + 16#64) y).getMem (a + 8#64) = x ∧
    (((M.setMem a 0#64).setMem (a + 8#64) x).setMem (a + 16#64) y).getMem (a + 16#64) = y := by
  have e8 : (a + 8#64).toNat = a.toNat + 8 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have e16 : (a + 16#64).toNat = a.toNat + 16 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have n08 : a ≠ a + 8#64 := Tactic.ne_of_toNat (by omega)
  have n016 : a ≠ a + 16#64 := Tactic.ne_of_toNat (by omega)
  have n816 : a + 8#64 ≠ a + 16#64 := Tactic.ne_of_toNat (by omega)
  refine ⟨?_, ?_, MachineState.getMem_setMem_eq⟩
  · rw [MachineState.getMem_setMem_ne n016, MachineState.getMem_setMem_ne n08,
      MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne n816, MachineState.getMem_setMem_eq]

/-- **A free at the exit**, from `Mx`: `Mx` without the block, the frame above `sp` and the slot kept. -/
theorem free_step {env : EnvH} {live lv : List Hole} {g : LHeap} {top ret : Word} {regs : Reg → Word}
    {m M : MachineState} (hM : Mx env live lv g top ret regs m M) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 0x1d0 ≤ top.toNat) (hs : SlotIn env live top (regs .x10)) {b : Hole}
    (hl' : ∀ c ∈ live, c ∈ lv.erase b) {A v : Word} {m1 : MachineState} {g' : LHeap}
    (hAh : A.toNat = env.alloc.heap)
    (h14 : ∀ a, ¬ StepW env (lv.erase b) (top + 18446744073709551152#64) a → m1.getMem a = M.getMem a)
    (h15 : env.Static m1) (h18 : AllocAtS env (m1.setMem A v) g' (lv.erase b)) (h19 : m1.code = M.code)
    (hsb : (regs .x10).toNat + 24 ≤ 2 ^ 64) :
    Mx env live (lv.erase b) g' top ret regs m (m1.setMem A v) ∧
    (∀ y : Word, top.toNat - 464 ≤ y.toNat → y.toNat < top.toNat → (m1.setMem A v).getMem y = M.getMem y) ∧
    (∀ o, o + 8 ≤ 24 → (m1.setMem A v).getMem (regs .x10 + BitVec.ofNat 64 o) =
      M.getMem (regs .x10 + BitVec.ofNat 64 o)) := by
  have t152 : (top + 18446744073709551152#64).toNat = top.toNat - 464 := toNat_neg rfl (by omega)
  have hsp : env.stackLimit.toNat ≤ (top + 18446744073709551152#64).toNat := by omega
  refine ⟨hM.free hx2 hl' hsp (by omega) h14 hAh h18.get h15 h19, fun y h1 h2 =>
    free_keep h14 hAh hsp (.inl (by omega)), fun o ho => free_keep h14 hAh hsp ?_⟩
  have eo : (regs .x10 + BitVec.ofNat 64 o).toNat = (regs .x10).toNat + o := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  rcases hs with h | ⟨c, hc, hc1, hc2, hc3, hc4⟩
  · exact .inl (by omega)
  · exact .inr ⟨c, hl' c hc, hc1, hc2, by simp only [Hole.Mem, Hole.stop]; omega⟩

set_option rv_sym.heap true in
/-- **Labels 691 to 707**: `Ok(v)` stored, the high table's buffer freed. -/
theorem exit1 {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR.addr = 0xa0002008#64) (hDe : DeallocSpecTC env p L.deallocate.idx 80)
    (hroom : env.stackLimit.toNat + 0x1d0 + 80 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : WindowsH env top m) (hx2 : regs .x2 = top)
    (hsl : SlotH live [] top (regs .x10) GenF.Layouts.ResultE.byteSize) {v : E} {r : Reg → Word}
    {M : MachineState} (hX : XC env live top ret regs m v r M)
    (hk : ∀ r' M', X2 env live top ret regs m v r' M' → At p i Q ret top rest 1416 r' M') :
    At p i Q ret top rest 1382 r M := by
  obtain ⟨h2, h14, h13, hres, bH, bL, lv, g, hFH, hFL, hperm, hM⟩ := hX
  have hb : bH ∈ lv := hperm.mem_iff.2 (List.mem_cons_self ..)
  have hl : ∀ b ∈ live, b ∈ lv := fun b hb => hperm.mem_iff.2 (by simp [hb])
  have hpe : (lv.erase bH).Perm (bL :: live) := by
    have := hperm.erase bH; rwa [List.erase_cons_head] at this
  have hl' : ∀ b ∈ live, b ∈ lv.erase bH := fun b hb => hpe.mem_iff.2 (by simp [hb])
  have hA := hM.1
  have hcd := hM.2.2.2.2
  have hs := slotIn hsl hA hl
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env (hW.after hcd)
  obtain ⟨i1, -⟩ := imgFacts hae
  have hlay := env.layout
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hL.d_ALLOCATOR, hDA, i1]; rfl
  obtain ⟨l', hd, -⟩ := deallocate_canon _ _ bH hA.1.2.2.1 hb
  have ha := hDe.site hae hb rfl hd eA
  have hsb : (regs .x10).toNat + 24 ≤ 2 ^ 64 := by
    rcases hs with h | ⟨b, -, -, h2, -, h4⟩ <;> omega
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have hM3 := ((hM.store hl hs hlim (y := regs .x10) le_rfl (by omega) 0#64).store hl hs hlim
    (y := regs .x10 + 8#64) (by omega) (by omega) (r .x14)).store hl hs hlim (y := regs .x10 + 16#64)
    (by omega) (by omega) (r .x13)
  have hA' := AllocAtS.intro hM3.1
  have hw24 := hsl.2.1
  rw [inWindow_iff] at hw24
  simp only [GenF.Layouts.ResultE.byteSize] at hw24
  have hnot : ∀ y : Word, env.stackLimit.toNat ≤ y.toNat → y.toNat < top.toNat → ∀ o, o + 8 ≤ 24 →
      (regs .x10).toNat ≤ (regs .x10).toNat + o → y ≠ regs .x10 + BitVec.ofNat 64 o := fun y h1 h2 o ho _ e => by
    have eo : (regs .x10 + BitVec.ofNat 64 o).toNat = (regs .x10).toNat + o := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    rw [← e] at eo
    rcases hs with h | ⟨b, -, -, hb2, hb3, hb4⟩ <;> omega
  have hst3 : ∀ y : Word, env.stackLimit.toNat ≤ y.toNat → y.toNat < top.toNat →
      (((M.setMem (regs .x10) 0#64).setMem (regs .x10 + 8#64) (r .x14)).setMem (regs .x10 + 16#64)
        (r .x13)).getMem y = M.getMem y := fun y h1 h2 => by
    have n0 := hnot y h1 h2 0 (by omega) (by omega)
    have n8 := hnot y h1 h2 8 (by omega) (by omega)
    have n16 := hnot y h1 h2 16 (by omega) (by omega)
    simp only [BitVec.add_zero] at n0
    rw [MachineState.getMem_setMem_ne n16, MachineState.getMem_setMem_ne n8, MachineState.getMem_setMem_ne n0]
  have t152 : (top + 18446744073709551152#64).toNat = top.toNat - 464 := toNat_neg rfl (by omega)
  have t192 : (top + 18446744073709551192#64).toNat = top.toNat - 424 := toNat_neg rfl (by omega)
  have t160 : (top + 18446744073709551160#64).toNat = top.toNat - 456 := toNat_neg rfl (by omega)
  have t248 : (top + 18446744073709551248#64).toNat = top.toNat - 368 := toNat_neg rfl (by omega)
  have hR := h2
  unfold At
  rv_introT hR
  rv_symTH hp stop [1416] with [hL] using [ha]
  all_goals try simp only [hres]
  all_goals try first | exact hM3.2.2.2.1 | exact hA'
  · simp only [hres] at hc
    rw [hst3 _ (by omega) (by omega)] at hc
    exact absurd (by rw [hc]; rfl) hFH.2.1
  · rw [Tactic.rf_set_x1, Tactic.rf_get_x11, hst3 _ (by omega) (by omega)]; exact hFH.1
  · rw [Tactic.rf_set_x1, Tactic.rf_get_x13, hst3 _ (by omega) (by omega), shl4 (by have := hFH.2.2.1; omega)]
    exact hFH.2.2.2.symm
  · simp only [hres] at hret1_14 hret1_19
    obtain ⟨hM', hfr, hsw⟩ := free_step hM3 hx2 (by omega) hs hl' eA hret1_14 hret1_15 hret1_18 hret1_19 hsb
    refine hk _ _ ⟨Tactic.rf_get_x2 .., by rw [Tactic.rf_get_x8, eA], ?_, bL, lv.erase bH, _,
      ⟨?_, ?_, ?_, ?_⟩, hpe, hM'⟩
    · obtain ⟨o0, o8, o16⟩ := resOk_st3 (M := M) hsb
      have s0 := hsw 0 (by omega)
      simp only [BitVec.add_zero] at s0
      refine ⟨s0.trans o0, (hsw 8 (by omega)).trans (o8.trans h14),
        (hsw 16 (by omega)).trans (o16.trans h13)⟩
    · rw [hfr _ (by omega) (by omega), hst3 _ (by omega) (by omega)]; exact hFL.1
    · rw [hfr _ (by omega) (by omega), hst3 _ (by omega) (by omega)]; exact hFL.2.1
    · rw [hfr _ (by omega) (by omega), hst3 _ (by omega) (by omega)]; exact hFL.2.2.1
    · rw [hfr _ (by omega) (by omega), hst3 _ (by omega) (by omega)]; exact hFL.2.2.2

/-- **The epilogue** (label 674): the result at the slot, the live set back to the entry's. -/
def Ep (env : EnvH) (live : List Hole) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (pt : List E) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551152#64 ∧ (∃ lv g, lv.Perm live ∧ Mx env live lv g top ret regs m M) ∧
    ¬ EvaluateFail bc pt ∧ Spec.Transcript.ResultEAt M (regs .x10) (Model.evaluateRust bc pt) ∧
    (Model.evaluateRust bc pt = none → ErrWordOk M (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultE.Err.f0))

set_option linter.unusedVariables false in -- `hL`, read by the executor's `with`
set_option rv_sym.heap true in
/-- **Labels 674 to 688**: the saves restored, `EvaluatePost` with the live set the entry's. -/
theorem epi {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {bc : Model.BytecodeRust} {pt : List E}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hroom : env.stackLimit.toNat + 0x1d0 ≤ top.toNat)
    (hW : WindowsH env top m) (h16 : top.toNat % 16 = 0)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ 0
      (fun live' => live' = live ∧ EvaluatePost bc pt live τ regs m r' m') m')
      (HeapW env live [] (SlotOut GenF.Layouts.ResultE.byteSize)) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {r : Reg → Word} {M : MachineState} (hE : Ep env live top ret regs m bc pt r M) :
    At p i Q ret top rest 1348 r M := by
  obtain ⟨h2, ⟨lv, g, hperm, hA, hFr, hSv, hSt, hcd⟩, hnf, hres, herr⟩ := hE
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := (hW.after hcd).winFacts
  have hR := h2
  unfold At
  rv_introT hR
  rv_symTH hp with [hL]
  · rw [Tactic.rf_get_x1]
    exact (Bus.FromElemForms.mem0_read (by omega)).1
  · obtain ⟨-, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27⟩ :=
      Bus.FromElemForms.mem0_read (m := m) (ret := ret) (regs := regs) (top := top) (by omega)
    exact ⟨rfl, by rw [Tactic.rf_get_x8, r8], by rw [Tactic.rf_get_x9, r9], by rw [Tactic.rf_get_x18, r18],
      by rw [Tactic.rf_get_x19, r19], by rw [Tactic.rf_get_x20, r20], by rw [Tactic.rf_get_x21, r21],
      by rw [Tactic.rf_get_x22, r22], by rw [Tactic.rf_get_x23, r23], by rw [Tactic.rf_get_x24, r24],
      by rw [Tactic.rf_get_x25, r25], by rw [Tactic.rf_get_x26, r26], by rw [Tactic.rf_get_x27, r27]⟩
  · exact hFr
  · exact ⟨g, live, Rv64mc.ProofF.BytecodeNew.AllocAt.perm hA hperm,
      ⟨fun b hb _ => hb, fun b hb hbl => absurd hb hbl⟩, rfl, hnf, hres, herr⟩

/-- `Ok(v)`'s words as `ResultEAt`. -/
theorem resOk_at {M : MachineState} {a : Word} {v : E} (h : ResOk M a v) :
    Spec.Transcript.ResultEAt M a (some v) := by
  obtain ⟨h0, h8, h16⟩ := h
  simp only [Spec.Transcript.ResultEAt, Layouts.ResultE.tagOffset, Layouts.ResultE.Ok.tag, Layouts.ResultE.Ok.f0,
    EAt, Layouts.E.c0, Layouts.E.c1, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨h0, h8, h16⟩

set_option rv_sym.heap true in
/-- **Labels 708 to 719**: the low table's buffer freed, to the epilogue. -/
theorem exit2 {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole}
    {bc : Model.BytecodeRust} {pt : List E}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDe : DeallocSpecTC env p L.deallocate.idx 80)
    (hroom : env.stackLimit.toNat + 0x1d0 + 80 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : WindowsH env top m) (hx2 : regs .x2 = top)
    (hsl : SlotH live [] top (regs .x10) GenF.Layouts.ResultE.byteSize) {v : E}
    (hv : Model.evaluateRust bc pt = some v) (hnf : ¬ EvaluateFail bc pt)
    (hE : ∀ r' M', Ep env live top ret regs m bc pt r' M' → At p i Q ret top rest 1348 r' M')
    {r : Reg → Word} {M : MachineState} (hX : X2 env live top ret regs m v r M) : At p i Q ret top rest 1416 r M := by
  obtain ⟨h2, h8, hok, bL, lv, g, hFL, hperm, hM⟩ := hX
  have hb : bL ∈ lv := hperm.mem_iff.2 (List.mem_cons_self ..)
  have hl : ∀ b ∈ live, b ∈ lv := fun b hb => hperm.mem_iff.2 (by simp [hb])
  have hpe : (lv.erase bL).Perm live := by
    have := hperm.erase bL; rwa [List.erase_cons_head] at this
  have hl' : ∀ b ∈ live, b ∈ lv.erase bL := fun b hb => hpe.mem_iff.2 hb
  have hA := hM.1
  have hcd := hM.2.2.2.2
  have hs := slotIn hsl hA hl
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env (hW.after hcd)
  have hlay := env.layout
  obtain ⟨l', hd, -⟩ := deallocate_canon _ _ bL hA.1.2.2.1 hb
  have ha := hDe.site hae hb rfl hd h8
  have hA' := AllocAtS.intro hA
  have hsb : (regs .x10).toNat + 24 ≤ 2 ^ 64 := by
    rcases hs with h | ⟨b, -, -, h2, -, h4⟩ <;> omega
  have t160 : (top + 18446744073709551160#64).toNat = top.toNat - 456 := toNat_neg rfl (by omega)
  have t248 : (top + 18446744073709551248#64).toNat = top.toNat - 368 := toNat_neg rfl (by omega)
  have hR := h2
  unfold At
  rv_introT hR
  rv_symTH hp stop [1348] with [hL] using [ha]
  all_goals try first
    | exact hM.2.2.2.1
    | exact absurd (by rw [hc]; rfl) hFL.2.1
    | (rw [Tactic.rf_set_x1, Tactic.rf_get_x13, shl4 (by have := hFL.2.2.1; omega)]; exact hFL.2.2.2.symm)
  obtain ⟨hM', -, hsw⟩ := free_step hM hx2 (by omega) hs hl' h8 hret1_14 hret1_15 hret1_18 hret1_19 hsb
  refine hE _ _ ⟨Tactic.rf_get_x2 .., ⟨lv.erase bL, _, hpe, hM'⟩, hnf, ?_, fun h => by rw [hv] at h; cases h⟩
  rw [hv]
  obtain ⟨o0, o8, o16⟩ := hok
  have s0 := hsw 0 (by omega)
  simp only [BitVec.add_zero] at s0
  exact resOk_at ⟨s0.trans o0, (hsw 8 (by omega)).trans o8, (hsw 16 (by omega)).trans o16⟩

end Rv64mc.ProofF.Bytecode.Evaluate
