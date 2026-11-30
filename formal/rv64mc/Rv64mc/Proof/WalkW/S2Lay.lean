/-
  Rv64mc.Proof.WalkW.S2Lay

  `build_layout`'s result as the specification reads it (`BuiltLayoutAt`) moved, or kept, by a memory holding the same
  24 words at the new address (`b`) as the old memory at the old one (`a`), agreeing with it below its `NEXT`
  (`HeapKept`) and on the borrowed bytecode's 64-byte header: every buffer a `Layout` reads is live (below `NEXT`),
  so only its header words and the bytecode's header can change (`builtLayoutAt_move`). `walk` moves its `Layout`
  from the callees' slot `sp + 0x2c0` to `sp + 0x200`, and every later call keeps it (`builtLayoutAt_agree`, the
  bytecode's header owned by `walk`'s caller).

  ## Main results

  * `liveVecAt_move`, `tableAt_keep`, `formsAt_keep`, `blocksAt_move`, `builtLayoutAt_move`, `builtLayoutAt_agree`
-/

import Rv64mc.Proof.WalkW.Defs
import Rv64mc.Proof.WalkT.KeepPre
import Rv64mc.Proof.Layout.AddScaledVals
import Rv64mc.Proof.Layout.BuildLayoutF.TailOkLay

namespace Rv64mc.Proof.WalkW.S2P

open RiscvZkvm.Rv64 Rv64mc.Spec.Runtime
open Rv64mc.Spec.Transcript (LiveVecAt ArrayAt HeapKept live_sub keepWords keepEList)
open Rv64mc.Spec.Layout (UsizesAt OptPlacementAt FormIn)
open Rv64mc.Spec.Bus (TableAt BusBlockAt BlocksAt FormsAt LiveFormAt LayoutAt)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Proof.Layout.FormInKeep (vecAt_move formIn_keep)

variable {env : Env} {M X : MachineState}

/-- A word of a live object kept by `HeapKept`. -/
theorem word_keep (hH : HeapKept env M X) {a : Word} {n k : Nat} (hl : env.Live M a n) (hk : k + 8 ≤ n) :
    X.getMem (a + BitVec.ofNat 64 k) = M.getMem (a + BitVec.ofNat 64 k) :=
  hH.2 _ (by have := live_sub (j := 8) hl hk; unfold Env.Live at this; omega)

/-- **A live vector moved**: its header's three words copied, its elements kept. -/
theorem liveVecAt_move {α : Type} {size : Nat} {E : MachineState → Word → List α → Prop} {a b : Word} {xs : List α}
    (h : LiveVecAt env size E M a xs) (hH : HeapKept env M X)
    (hw : ∀ j, j < 3 → X.getMem (b + BitVec.ofNat 64 (8 * j)) = M.getMem (a + BitVec.ofNat 64 (8 * j)))
    (he : ∀ ptr, env.Live M ptr (size * xs.length) → E M ptr xs → E X ptr xs) : LiveVecAt env size E X b xs :=
  let ⟨ptr, cap, hv, hl⟩ := h
  ⟨ptr, cap, vecAt_move hv hw (he ptr hl), hH.live hl⟩

/-- A live vector kept, its header live. -/
theorem liveVecAt_keep {α : Type} {size : Nat} {E : MachineState → Word → List α → Prop} {a : Word} {xs : List α}
    (h : LiveVecAt env size E M a xs) (hH : HeapKept env M X) (ha : env.Live M a 24)
    (he : ∀ ptr, env.Live M ptr (size * xs.length) → E M ptr xs → E X ptr xs) : LiveVecAt env size E X a xs :=
  liveVecAt_move h hH (fun j hj => word_keep hH ha (by omega)) he

/-- **A table kept** where it is live. -/
theorem tableAt_keep (hH : HeapKept env M X) {a : Word} {t : Model.TableRust} (h : TableAt env M a t)
    (hl : env.Live M a 80) : TableAt env X a t := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [word_keep hH hl (by decide)]; exact h1, h2, liveVecAt_keep h3 hH (live_sub hl (by decide))
    fun _ hl' he => keepEList hH he hl'⟩

/-- **A live `Vec<Form>` kept** where its header is live. -/
theorem formsAt_keep (hH : HeapKept env M X) {a : Word} {fs : List LeanVM.Protocol.Verifier.Form}
    (h : FormsAt env M a fs) (ha : env.Live M a 24) : FormsAt env X a fs := by
  refine liveVecAt_keep h hH ha fun ptr hl he k hk => ?_
  have hle := ArrayAt.live_elem hl hk
  simp only [Layouts.Form.byteSize] at hle
  exact Layout.AddScaledVals.formIn_mono (formIn_keep (he k hk) (fun j hj => word_keep hH hle (by omega))
    fun x _ hx => hH.2 x hx) hH.1

/-- A bus block kept where it is live. -/
theorem busBlockAt_keep (hH : HeapKept env M X) {a : Word} {bl : LeanVM.Protocol.Verifier.BusBlock}
    (h : BusBlockAt env M a bl) (hl : env.Live M a 48) : BusBlockAt env X a bl := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨formsAt_keep hH h1 (live_sub hl (by decide)), ?_, h3, ?_, h5, ?_, h7⟩
  · rw [word_keep hH hl (by decide)]; exact h2
  · rw [word_keep hH hl (by decide)]; exact h4
  · rw [word_keep hH hl (by decide)]; exact h6

/-- **A side's blocks moved**: the header's three words copied. -/
theorem blocksAt_move {a b : Word} {bs : List LeanVM.Protocol.Verifier.BusBlock} (h : BlocksAt env M a bs)
    (hH : HeapKept env M X)
    (hw : ∀ j, j < 3 → X.getMem (b + BitVec.ofNat 64 (8 * j)) = M.getMem (a + BitVec.ofNat 64 (8 * j))) :
    BlocksAt env X b bs :=
  liveVecAt_move h hH hw fun _ hl he k hk => busBlockAt_keep hH (he k hk) (ArrayAt.live_elem hl hk)

/-- An optional placement kept where it is live. -/
theorem optPlacementAt_keep (hH : HeapKept env M X) {a : Word} {o : Option Model.PlacementRust}
    (h : OptPlacementAt M a o) (hl : env.Live M a 24) : OptPlacementAt X a o := by
  cases o with
  | none =>
    show X.getMem _ = _
    rw [word_keep hH hl (by decide)]; exact h
  | some q =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨by rw [word_keep hH hl (by decide)]; exact h1, by rw [word_keep hH hl (by decide)]; exact h2,
      by rw [word_keep hH hl (by decide)]; exact h3⟩

/-- The header words of a field at offset `o` of a 192-byte object, copied word for word. -/
theorem hdr_of {a b : Word} {o : Nat} (ho : o + 24 ≤ 192) (h8 : o % 8 = 0)
    (hwd : ∀ c : Nat, c + 8 ≤ 192 → c % 8 = 0 → X.getMem (b + BitVec.ofNat 64 c) = M.getMem (a + BitVec.ofNat 64 c)) :
    ∀ j, j < 3 → X.getMem (b + BitVec.ofNat 64 o + BitVec.ofNat 64 (8 * j)) =
      M.getMem (a + BitVec.ofNat 64 o + BitVec.ofNat 64 (8 * j)) := fun j hj => by
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact hwd _ (by omega) (by omega)

/-- **The `Layout` moved** from `a` in `M` to `b` in `X`: its 24 words copied, the heap kept below `NEXT`, the
    borrowed bytecode's header (at the word `+ 144`, aligned) kept. -/
theorem builtLayoutAt_move {a b : Word} {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (h : BuiltLayoutAt env M a l bc) (hH : HeapKept env M X)
    (hwd : ∀ c : Nat, c + 8 ≤ 192 → c % 8 = 0 → X.getMem (b + BitVec.ofNat 64 c) = M.getMem (a + BitVec.ofNat 64 c))
    (hpal : (M.getMem (a + BitVec.ofNat 64 144)).toNat % 8 = 0)
    (hpl : (M.getMem (a + BitVec.ofNat 64 144)).toNat + 64 < 2 ^ 64)
    (hbk : ∀ x : Word, (M.getMem (a + BitVec.ofNat 64 144)).toNat ≤ x.toNat →
      x.toNat < (M.getMem (a + BitVec.ofNat 64 144)).toNat + 64 → X.getMem x = M.getMem x) :
    BuiltLayoutAt env X b l bc := by
  obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩, hP, hS, hHt, hK1, hK2⟩ := h
  have hd : ∀ o : Nat, o + 24 ≤ 192 → o % 8 = 0 → ∀ j, j < 3 →
      X.getMem (b + BitVec.ofNat 64 o + BitVec.ofNat 64 (8 * j)) =
        M.getMem (a + BitVec.ofNat 64 o + BitVec.ofNat 64 (8 * j)) := fun o h1 h2 => hdr_of h1 h2 hwd
  refine ⟨⟨?_, b2, ?_, b4, ?_, blocksAt_move b6 hH (hd _ (by decide) (by decide)),
    blocksAt_move b7 hH (hd _ (by decide) (by decide)), blocksAt_move b8 hH (hd _ (by decide) (by decide)), ?_⟩, ?_, ?_,
    ?_,
    ?_, ?_⟩
  · rw [hwd _ (by decide) (by decide)]; exact b1
  · rw [hwd _ (by decide) (by decide)]; exact b3
  · exact liveVecAt_move b5 hH (hd _ (by decide) (by decide)) fun _ hl he k hk =>
      tableAt_keep hH (he k hk) (ArrayAt.live_elem hl hk)
  · rw [hwd _ (by decide) (by decide)]
    exact Layout.BuildLayoutF.bytecodeAt_keep b9 hpal hpl hH.1 fun x hx => by
      rcases hx with hx | hx
      · exact hH.2 x hx
      · exact hbk x hx.1 hx.2
  · exact liveVecAt_move hP hH (hd _ (by decide) (by decide)) fun _ hl he k hk =>
      optPlacementAt_keep hH (he k hk) (ArrayAt.live_elem hl hk)
  · rw [hwd _ (by decide) (by decide)]; exact hS
  · exact liveVecAt_move hHt hH (hd _ (by decide) (by decide)) fun _ hl he => keepWords hH he (by simpa using hl)
  · rw [hwd _ (by decide) (by decide)]; exact hK1
  · rw [hwd _ (by decide) (by decide)]; exact hK2

/-- **The `Layout` moved** from `a` to `b` by an agreeing memory holding its 24 words at `b`, its bytecode's header
    owned at `top`. -/
theorem builtLayoutAt_agree {top a b q : Word} {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (h : BuiltLayoutAt env M a l bc) (hA : WalkT.Agree env top M X)
    (hk : ∀ c : Nat, c + 8 ≤ 192 → c % 8 = 0 → X.getMem (b + BitVec.ofNat 64 c) = M.getMem (a + BitVec.ofNat 64 c))
    (hq : M.getMem (a + BitVec.ofNat 64 144) = q) (hqa : q.toNat % 8 = 0)
    (hqo : env.Owned M top q Layouts.Bytecode.byteSize) : BuiltLayoutAt env X b l bc := by
  have hl := hqo.2
  simp only [Layouts.Bytecode.byteSize] at hl
  refine builtLayoutAt_move h ⟨hA.next, hA.below⟩ hk (by rw [hq]; exact hqa) (by rw [hq]; exact hl) fun x h1 h2 => ?_
  rw [hq] at h1 h2
  rcases hqo.1 with ho | ho
  · exact hA.below x (by simp only [Layouts.Bytecode.byteSize] at ho; omega)
  · exact hA.above x (by omega)

end Rv64mc.Proof.WalkW.S2P

/-- info: 'Rv64mc.Proof.WalkW.S2P.builtLayoutAt_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkW.S2P.builtLayoutAt_move
