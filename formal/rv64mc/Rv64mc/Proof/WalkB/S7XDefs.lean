/-
  Rv64mc.Proof.WalkB.S7XDefs

  What `walk`'s part `S7X` (template labels 541 to 661, `DefsX.S7X`) carries besides `WalkT`'s inner cuts.

  **Claims against a Model layout.** A column claim fits a Model layout `l` (`ClaimM`) when its column is below the
  placements' count and, on a placement `Some p`, its point is `p.variables` long: this reads only the claim's two
  words, so it is kept by every memory keeping them, and at any memory where `l` is the `Layout` it is
  `extend_desugared`'s `ClaimOk` (`claimM_of_ok`, `claimOk_of_m`). The outputs' claim, on column `QKECCAK = 4`, fits
  every layout `build_layout` returns once its point is `log_steps + 6` long (`qk_ok`: `column_kappas`' fifth entry is
  `log_steps + slot_bits`, `slot_bits = 6` at depth `12`).

  **What the inner cuts carry** (`B7`): `TB` within the allowance so far, and a Model layout at `sp + 0x200` kept by
  every memory agreeing outside the column claims' buffer (`RelB`, as `H5B`), with `OodW` and the cut's shape facts
  (`PA`, `PO`, `PC`: the claims fitting it, the points' lengths). A memory keeping the heap, the words at or above
  `top`, the transcript's two words, the out-of-domain point's length and the `Layout` (`FK`) keeps them. The inner
  cuts `J559X` to `J632X` are `WalkT`'s with `B7`. The allowance `cS7` is split as `cG7` (`grow_one`), `cR7`
  (`ring_switch`), `cB7` (the box), each a closed bound over the checked sizes (`cS7_ok`).

  **Owed** (`HRsPt`): `ring_switch` moves its point argument into the weight, so the weight's point is as long as
  the argument's; `RingSwitchB`'s contract does not say it, and the ring claim's `StackClaimsOk` at `I661B` reads it.

  ## Main definitions

  * `ClaimM`, `ClaimsM`, `FK`, `B7`, `cG7`, `cR7`, `cB7`, `kA`, `kB`, `kC`, `RsPtB`, `HRsPt`, `PA`, `PO`, `PC`,
    `J559X`, `J569X`, `J585X`, `J606X`, `J632X`

  ## Main results

  * `placements_at`, `claimM_of_ok`, `claimOk_of_m`, `slotBits_ks`, `qk_ok`
  * `FK.relB`, `FK.tb`, `fk_set`, `FK.set`, `tb_of`, `ClaimsM.keep`, `B7.reloc`, `B7.keep`, `B7.imp`
  * the budget: `kC_k7` (`cG7 + cR7 + cB7 ≤ cS7`), `fit7`, `grow_fit`, `rs_fit`, `cS7_ok`
-/

import Rv64mc.Proof.WalkB.S6
import Rv64mc.Proof.WalkB.DefsX
import Rv64mc.Proof.WalkT.S7s
import Rv64mc.Proof.WalkB.KeepsNext
import Rv64mc.Proof.Whir.RingSwitchB
import Rv64mc.Proof.Runtime.GrowOneB
import Rv64mc.Proof.Runtime.BoxNewUninitB
import Rv64mc.Proof.Layout.CommittedT

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.ExtendDesugaredB (ClaimOk nOf)
open Rv64mc.Proof.Bus.OnStackBL (plAt)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Proof.Layout.LayoutOkB (LayoutOkI kappasOf)
open Rv64mc.Proof.WalkT (Inv Goes Ctx sp tr fw BaseM J559s J569s J585 J606 J632 R7 K)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Runtime.WinB (Placed)

variable {env : Env}

/-! ## Claims against a Model layout -/

/-- **The claim at `c` fits the Model layout `l`**: its column (`+ 24`) below the placements' count, and on a
    placement `Some p` its point's length (`+ 16`) `p.variables`. -/
def ClaimM (l : Model.LayoutRust) (c : Word) (M : MachineState) : Prop :=
  (M.getMem (c + 24#64)).toNat < l.placements.length ∧
    ∀ p, l.placements[(M.getMem (c + 24#64)).toNat]? = some (some p) →
      (M.getMem (c + 16#64)).toNat = p.variableCount

/-- The `n` claims from `q` fit `l`. -/
def ClaimsM (l : Model.LayoutRust) (q : Word) (n : Nat) (M : MachineState) : Prop :=
  ∀ j, j < n → ClaimM l (q + BitVec.ofNat 64 (48 * j)) M

/-- `ClaimM` kept by a memory keeping the claim's two words. -/
theorem ClaimM.of_words {l : Model.LayoutRust} {c : Word} {M X : MachineState} (h : ClaimM l c M)
    (h16 : X.getMem (c + 16#64) = M.getMem (c + 16#64)) (h24 : X.getMem (c + 24#64) = M.getMem (c + 24#64)) :
    ClaimM l c X := by
  unfold ClaimM at h ⊢; rw [h16, h24]; exact h

/-- **The placements' words** of a Model layout at `la`: the count at `la + 112`, element `k` at
    `ptr + 24 k`. -/
theorem placements_at {M : MachineState} {la : Word} {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (hB : BuiltLayoutAt env M la l bc) :
    M.getMem (la + 112#64) = BitVec.ofNat 64 l.placements.length ∧ l.placements.length < 2 ^ 63 ∧
      ∀ k (hk : k < l.placements.length),
        OptPlacementAt M (M.getMem (la + 104#64) + BitVec.ofNat 64 (24 * k)) l.placements[k] := by
  obtain ⟨ptr, cap, hV, -⟩ := hB.placements
  have e104 : M.getMem (la + 104#64) = ptr := by
    have := hV.ptr_eq
    rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc] at this
    exact this
  have e112 : M.getMem (la + 112#64) = BitVec.ofNat 64 l.placements.length := by
    have := hV.len_eq
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at this
    exact this
  refine ⟨e112, lt_of_le_of_lt hV.len_le hV.cap_lt, fun k hk => ?_⟩
  rw [e104]
  exact hV.elems k hk

/-- The claim's placement's address. -/
theorem plAt_eq (c la : Word) (M : MachineState) :
    plAt c la M = M.getMem (la + 104#64) + BitVec.ofNat 64 (24 * (M.getMem (c + 24#64)).toNat) := by
  unfold plAt; exact Layout.Committed.elem_addr _ _

/-- **`ClaimOk` gives `ClaimM`** of the Model layout at the address. -/
theorem claimM_of_ok {M : MachineState} {la c : Word} {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (hB : BuiltLayoutAt env M la l bc) (hOk : LayoutOkI l) (h : ClaimOk c la M) : ClaimM l c M := by
  obtain ⟨e112, hlt, hel⟩ := placements_at hB
  obtain ⟨h1, h2⟩ := h
  rw [e112, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
  refine ⟨h1, fun p hp => ?_⟩
  have hp' : l.placements[(M.getMem (c + 24#64)).toNat] = some p := by
    rw [List.getElem?_eq_getElem h1] at hp; exact Option.some_inj.1 hp
  have hv := hOk.ok.vars _ p (by rw [List.getElem?_eq_getElem h1, hp'])
  have hs := hOk.ok.stackLog.2
  have he := hel _ h1
  rw [hp'] at he
  simp only [OptPlacementAt, Layouts.OptionPlacement.tagOffset, Layouts.OptionPlacement.Some.tag,
    Layouts.OptionPlacement.Some.f0, Layouts.Placement.variables, Layouts.Placement.index, Nat.add_zero,
    BitVec.add_zero] at he
  rw [plAt_eq] at h2
  have := (h2 (by rw [he.1]; decide)).2
  rw [this, he.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **`ClaimM` gives `ClaimOk`** at a memory where `l` is the `Layout` at the address. -/
theorem claimOk_of_m {M : MachineState} {la c : Word} {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (hB : BuiltLayoutAt env M la l bc) (hOk : LayoutOkI l) (h : ClaimM l c M) : ClaimOk c la M := by
  obtain ⟨e112, hlt, hel⟩ := placements_at hB
  obtain ⟨h1, h2⟩ := h
  have hs := hOk.ok.stackLog.2
  refine ⟨by rw [e112, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h1, fun ht => ?_⟩
  have he := hel _ h1
  rw [plAt_eq] at ht ⊢
  have hnO : nOf la M = l.stackLog := by
    unfold nOf
    rw [show la + 168#64 = la + BitVec.ofNat 64 Layouts.Layout.stack_log from rfl, hB.stackLog,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hnO]
  cases hq : l.placements[(M.getMem (c + 24#64)).toNat] with
  | none =>
    rw [hq] at he
    simp only [OptPlacementAt, Layouts.OptionPlacement.tagOffset, Layouts.OptionPlacement.None.tag,
      BitVec.add_zero] at he
    rw [he] at ht
    exact absurd rfl ht
  | some p =>
    rw [hq] at he
    simp only [OptPlacementAt, Layouts.OptionPlacement.tagOffset, Layouts.OptionPlacement.Some.tag,
      Layouts.OptionPlacement.Some.f0, Layouts.Placement.variables, Layouts.Placement.index, Nat.add_zero,
      BitVec.add_zero] at he
    have hv := hOk.ok.vars _ p (by rw [List.getElem?_eq_getElem h1, hq])
    have hpv := h2 p (by rw [List.getElem?_eq_getElem h1, hq])
    rw [he.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hv, hpv⟩

/-! ## The outputs' claim, on `QKECCAK` -/

/-- A left fold appending to its accumulator keeps the accumulator's entries. -/
theorem foldl_append_getElem? {α β : Type} (f : β → List α) (ts : List β) :
    ∀ (init : List α) (k : Nat), k < init.length → (ts.foldl (fun a t => a ++ f t) init)[k]? = init[k]? ∧
      init.length ≤ (ts.foldl (fun a t => a ++ f t) init).length := by
  induction ts with
  | nil => intro init k _; exact ⟨rfl, le_refl _⟩
  | cons t ts ih =>
    intro init k hk
    obtain ⟨h1, h2⟩ := ih (init ++ f t) k (by rw [List.length_append]; omega)
    refine ⟨?_, ?_⟩
    · rw [List.foldl_cons, h1, List.getElem?_append_left hk]
    · rw [List.foldl_cons]; rw [List.length_append] at h2; omega

/-- **`slot_bits` at depth `12` is `6`.** -/
theorem slotBits_ks (h : List Nat) : (Model.keccakShapeOf h).slotBits = 6 := by
  unfold Model.KeccakShape.slotBits
  have := Model.segments_twelve (h.getD Model.opKeccakRust 0)
  simp only [Model.keccakShapeOf, Model.keccakDepthRust]
  rw [this, Model.keccakSegments_eq]
  decide

/-- **`QKECCAK`'s placement** (column `4`) in a layout `build_layout` returned: a column, and on `Some p`,
    `p.variables` is `log_steps + 6` and at most `stack_log`. -/
theorem qk_ok {l : Model.LayoutRust} (hOk : LayoutOkI l) :
    4 < l.placements.length ∧ ∀ p, l.placements[4]? = some (some p) →
      p.variableCount = l.keccak.logSteps + 6 ∧ p.variableCount ≤ l.stackLog := by
  have hk := foldl_append_getElem? (fun t : Model.TableRust =>
    List.replicate t.width (l.tableLogHeights.getD t.opcode 0)) Model.tablesRust
    [l.logMemory, l.logMemory, l.logMemory, l.logBytecode,
      (Model.keccakShapeOf l.tableLogHeights).logSteps + (Model.keccakShapeOf l.tableLogHeights).slotBits] 4
    (by simp)
  have ek : kappasOf l = Model.tablesRust.foldl (fun a t => a ++
      List.replicate t.width (l.tableLogHeights.getD t.opcode 0))
      [l.logMemory, l.logMemory, l.logMemory, l.logBytecode,
        (Model.keccakShapeOf l.tableLogHeights).logSteps + (Model.keccakShapeOf l.tableLogHeights).slotBits] := rfl
  rw [← ek] at hk
  have hc := hOk.ok.columns
  have hks := hOk.ok.keccak.1
  refine ⟨by rw [hc]; simp at hk; omega, fun p hp => ⟨?_, hOk.ok.vars 4 p hp⟩⟩
  have h4 := hOk.ok.kappa 4 p hp
  rw [hk.1, slotBits_ks, ← hks] at h4
  simp at h4
  exact h4.symm


/-! ## What a memory keeps of `S7`'s facts -/

/-- **`X` keeps what `S7`'s B facts read of `M`**: the heap below `NEXT` (`NEXT` no lower), the words at or above
    `top`, the transcript's ground and proof words, the out-of-domain point's length, the `Layout`'s 192 bytes. -/
def FK (env : Env) (top : Word) (M X : MachineState) : Prop :=
  HeapKept env M X ∧ (∀ b : Word, top.toNat ≤ b.toNat → X.getMem b = M.getMem b) ∧
    X.getMem (tr top) = M.getMem (tr top) ∧ X.getMem (tr top + 328#64) = M.getMem (tr top + 328#64) ∧
    X.getMem (top + 18446744073709550448#64) = M.getMem (top + 18446744073709550448#64) ∧ Keeps M X (lay top) 192

theorem FK.relB {top : Word} {M X : MachineState} (h : FK env top M X) (c q : Word) : RelB env top M X c q :=
  ⟨h.1.1, fun b hb _ => h.1.2 b hb, h.2.1, h.2.2.2.2.2⟩

theorem FK.trans {top : Word} {M X Y : MachineState} (h1 : FK env top M X) (h2 : FK env top X Y) : FK env top M Y :=
  ⟨⟨h1.1.1.trans h2.1.1, fun b hb => (h2.1.2 b (by have := h1.1.1; omega)).trans (h1.1.2 b hb)⟩,
    fun b hb => (h2.2.1 b hb).trans (h1.2.1 b hb), h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.1.trans h1.2.2.2.2.1, h1.2.2.2.2.2.trans h2.2.2.2.2.2⟩

/-- **A store into `walk`'s frame from `sp + 0x2c0` on keeps `FK`.** -/
theorem fk_set {top a v : Word} {M : MachineState} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (ha1 : top.toNat - 560 ≤ a.toNat) (ha2 : a.toNat + 8 ≤ top.toNat) :
    FK env top M (M.setMem a v) := by
  have hl := env.layout
  have ne : ∀ b : Word, b.toNat ≠ a.toNat → (M.setMem a v).getMem b = M.getMem b :=
    fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat hb)
  have etr : (tr top).toNat = top.toNat - 1112 := fw (by omega) rfl
  have e328 : (tr top + 328#64).toNat = top.toNat - 784 := by
    rw [toNat_add_ofNat (by have := top.isLt; omega), etr]; omega
  have eo : (top + 18446744073709550448#64).toNat = top.toNat - 1168 := fw (by omega) rfl
  have ea := lay_toNat (top := top) (by omega)
  refine ⟨⟨by rw [Env.next_setMem_stack (by omega)], fun b hb => ne b (by omega)⟩, fun b hb => ne b (by omega),
    ne _ (by omega), ne _ (by omega), ne _ (by omega), fun b hb => ne b ?_⟩
  unfold InRange at hb; rw [ea] at hb; omega

/-- **`TB` kept** by a memory keeping the heap below the entry's `NEXT`, the words at or above `top` and the
    transcript's two words, `NEXT` no lower and within `c'`. -/
theorem tb_of {top : Word} {regs : Reg → Word} {m M X : MachineState} {c c' : Nat} (hC : Ctx env top regs m)
    (h328 : M.getMem (tr top + 328#64) = regs .x13)
    (hT : TB env top m c M) (hnn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next m).toNat → X.getMem b = M.getMem b)
    (ht : ∀ b : Word, top.toNat ≤ b.toNat → X.getMem b = M.getMem b)
    (hg : X.getMem (tr top) = M.getMem (tr top)) (h3 : X.getMem (tr top + 328#64) = M.getMem (tr top + 328#64))
    (hn : (env.next X).toNat ≤ (env.next m).toNat + c') : TB env top m c' X := by
  obtain ⟨hG, hS, -⟩ := hT
  have hpO := hC.pO
  simp only [Env.Owned, Layouts.Proof.byteSize] at hpO
  have kp : ∀ j : Nat, j + 8 ≤ 48 →
      X.getMem (regs .x13 + BitVec.ofNat 64 j) = M.getMem (regs .x13 + BitVec.ofNat 64 j) := fun j hj => by
    have e : (regs .x13 + BitVec.ofNat 64 j).toNat = (regs .x13).toNat + j := toNat_add_ofNat (by omega)
    rcases hpO.1 with h | h
    · exact hk _ (by rw [e]; omega)
    · exact ht _ (by rw [e]; omega)
  refine ⟨?_, ?_, hn⟩
  · show X.getMem (tr top) = 0#64
    rw [hg]; exact hG
  · unfold StreamPlaced at hS ⊢
    rw [h3, h328]
    rw [h328] at hS
    rw [kp 16 (by decide), kp 8 (by decide)]
    rcases hS with h | h
    · exact .inl h
    · right
      unfold Placed at h ⊢
      omega

theorem FK.tb {top : Word} {regs : Reg → Word} {m M X : MachineState} {c c' : Nat} (h : FK env top M X)
    (hC : Ctx env top regs m) (hnm : (env.next m).toNat ≤ (env.next M).toNat)
    (h328 : M.getMem (tr top + 328#64) = regs .x13) (hT : TB env top m c M)
    (hn : (env.next X).toNat ≤ (env.next m).toNat + c') : TB env top m c' X :=
  tb_of hC h328 hT h.1.1 (fun b hb => h.1.2 b (by omega)) h.2.1 h.2.2.1 h.2.2.2.1 hn

/-- `FK` of a memory with itself. -/
theorem FK.refl {top : Word} {M : MachineState} : FK env top M M ∧ env.next M = env.next M :=
  ⟨⟨⟨le_refl _, fun _ _ => rfl⟩, fun _ _ => rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, rfl⟩

/-- **`FK` across one more store into `walk`'s frame from `sp + 0x2c0` on**, `NEXT` the same. -/
theorem FK.set {top a v : Word} {M X : MachineState} (h : FK env top M X ∧ env.next X = env.next M)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (ha1 : top.toNat - 560 ≤ a.toNat) (ha2 : a.toNat + 8 ≤ top.toNat) :
    FK env top M (X.setMem a v) ∧ env.next (X.setMem a v) = env.next M :=
  ⟨h.1.trans (fk_set hlim (by rw [h.2]; exact hnx) ha1 ha2),
    by rw [Env.next_setMem_stack (by have := env.layout; omega), h.2]⟩

/-- **`ClaimsM` kept** by a memory keeping the heap below `NEXT`, the claims below it. -/
theorem ClaimsM.keep {l : Model.LayoutRust} {q : Word} {n : Nat} {M X : MachineState} (h : ClaimsM l q n M)
    (hb : ∀ j, j < n → (q + BitVec.ofNat 64 (48 * j)).toNat + 48 ≤ (env.next M).toNat)
    (hK : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b) : ClaimsM l q n X := fun j hj => by
  have hq := hb j hj
  have := (env.next M).isLt
  exact (h j hj).of_words (hK _ (by rw [toNat_add_ofNat (by omega)]; omega))
    (hK _ (by rw [toNat_add_ofNat (by omega)]; omega))

/-- `TB` with a larger allowance. -/
theorem TB.mono {top : Word} {m M : MachineState} {c c' : Nat} (h : TB env top m c M) (hc : c ≤ c') :
    TB env top m c' M :=
  ⟨h.1, h.2.1, by have := h.2.2; omega⟩

/-! ## `S7`'s B facts -/

/-- **`S7`'s B facts at `M`**: `TB` within `k`, and a Model layout `l` at `sp + 0x200` (`LayoutOkI`, `RowsOk`) kept
    by every memory `RelB` to `M` outside the column claims' buffer `(c, q)`, with `OodW` and `P l`. -/
def B7 (env : Env) (top : Word) (m : MachineState) (k : Nat) (M : MachineState) (c q : Word)
    (P : Model.LayoutRust → Prop) : Prop :=
  TB env top m k M ∧ ∃ l bc, LayoutOkI l ∧ Bus.BusBalB.RowsOk l ∧ BuiltLayoutAt env M (lay top) l bc ∧
    (∀ X, RelB env top M X c q → BuiltLayoutAt env X (lay top) l bc) ∧ OodW top M l ∧ P l

/-- **`B7` moved** to a memory `RelB` to `M`, the buffer the same, empty or allocated since. -/
theorem B7.reloc {top : Word} {m Ms X : MachineState} {k k' : Nat} {c0 q0 c q : Word}
    {P P' : Model.LayoutRust → Prop} (h : B7 env top m k Ms c0 q0 P) (hr : RelB env top Ms X c0 q0)
    (hb : c.toNat = 0 ∨ (q = q0 ∧ c = c0) ∨ (env.next Ms).toNat ≤ q.toNat) (htb : TB env top m k' X)
    (hood : X.getMem (top + 18446744073709550448#64) = Ms.getMem (top + 18446744073709550448#64))
    (hP : ∀ l bc, LayoutOkI l → BuiltLayoutAt env X (lay top) l bc → P l → P' l) : B7 env top m k' X c q P' := by
  obtain ⟨-, l, bc, hOk, hR, -, hK, hO, hPl⟩ := h
  have hX := hK X hr
  refine ⟨htb, l, bc, hOk, hR, hX, fun Y hY => hK Y ⟨hr.1.trans hY.1,
    fun b b1 b2 => (hY.2.1 b (by have := hr.1; omega) ?_).trans (hr.2.1 b b1 b2),
    fun b hb' => (hY.2.2.1 b hb').trans (hr.2.2.1 b hb'), hr.2.2.2.trans hY.2.2.2⟩, ?_, hP l bc hOk hX hPl⟩
  · rcases hb with h0 | ⟨rfl, rfl⟩ | h0
    · omega
    · exact b2
    · omega
  · unfold OodW at hO ⊢; rw [hood]; exact hO

/-- **`B7` kept** by a memory `RelB` to `M`. -/
theorem B7.keep {top : Word} {m M X : MachineState} {k k' : Nat} {c q : Word} {P P' : Model.LayoutRust → Prop}
    (h : B7 env top m k M c q P) (hr : RelB env top M X c q) (htb : TB env top m k' X)
    (hood : X.getMem (top + 18446744073709550448#64) = M.getMem (top + 18446744073709550448#64))
    (hP : ∀ l bc, LayoutOkI l → BuiltLayoutAt env X (lay top) l bc → P l → P' l) : B7 env top m k' X c q P' :=
  h.reloc hr (.inr (.inl ⟨rfl, rfl⟩)) htb hood hP

/-- `B7` with a weaker property. -/
theorem B7.imp {top : Word} {m M : MachineState} {k : Nat} {c q : Word} {P P' : Model.LayoutRust → Prop}
    (h : B7 env top m k M c q P)
    (hP : ∀ l bc, LayoutOkI l → BuiltLayoutAt env M (lay top) l bc → P l → P' l) : B7 env top m k M c q P' := by
  obtain ⟨htb, l, bc, hOk, hR, hB, hK, hO, hPl⟩ := h
  exact ⟨htb, l, bc, hOk, hR, hB, hK, hO, hP l bc hOk hB hPl⟩

/-! ## The budget -/

/-- `grow_one` of the column claims at a capacity of at most `159`. -/
def cG7 : Nat := 30000
/-- `ring_switch` at `64` slices (`rsBudget`). -/
def cR7 : Nat := 70000
/-- The ring claim's box. -/
def cB7 : Nat := 100

/-- After `grow_one`. -/
def kA : Nat := k6 + cG7
/-- After `ring_switch`. -/
def kB : Nat := kA + cR7
/-- After the box. -/
def kC : Nat := kB + cB7

theorem kC_k7 : kC ≤ k7 := by
  have : cG7 + cR7 + cB7 ≤ cS7 := by norm_num [cG7, cR7, cB7, cS7]
  unfold kC kB kA k7; omega

theorem k7_wB : k7 ≤ wB := by
  unfold wB k9 k8; omega

/-- A call's budget `b` fits after `a` of the allowance when `a + b ≤ k7`. -/
theorem fit7 {N n0 H a b : Nat} (h1 : N ≤ n0 + a) (h2 : n0 + wB ≤ H) (h3 : a + b ≤ k7) : N + b ≤ H := by
  have := k7_wB; omega

theorem grow_fit {c : Nat} (hc : c ≤ 159) : (3 * c + 9) * 48 + 7 ≤ cG7 := by unfold cG7; omega

theorem rs_fit : 56820 + 64 * 64 ≤ cR7 := by unfold cR7; omega

/-- **`cS7` holds `S7`'s heap growth**: `grow_one` of the column claims at a capacity `c ≤ 159`
    (`growOneBudget`), `ring_switch` at `64` slices (`rsBudget`), `committed` (`0`), the box (`87`). -/
theorem cS7_ok {c : Nat} (hc : c ≤ 159) : (3 * c + 9) * 48 + 7 + (56820 + 64 * 64) + 0 + 87 ≤ cS7 := by
  have h1 := grow_fit hc
  have h2 := rs_fit
  have h3 : cG7 + cR7 + cB7 ≤ cS7 := by norm_num [cG7, cR7, cB7, cS7]
  have h4 : 87 ≤ cB7 := by norm_num [cB7]
  omega

/-! ## The owed contract of `ring_switch` -/

/-- **The ring weight's point is the argument's**: unless the slot holds `Err`, the weight's point's length
    (`a0 + 32`) is the argument point's (`a1 + 16`) at the entry (`ring_switch` moves the point into the weight). -/
def RsPtB (regs : Reg → Word) (m m' : MachineState) : Prop :=
  m'.getMem (regs .x10 + 16#64) ≠ 18446744073709551615#64 →
    m'.getMem (regs .x10 + 32#64) = m.getMem (regs .x11 + 16#64)

/-- **`hRsPt`'s statement** (owed by `ring_switch`'s track): from `RingSwitchT.PreT`, `RsPtB`, or the run ends. -/
def HRsPt (env : Env) (p : Lprog (Op Reg) Reg) (j need : Nat) : Prop :=
  HoldsT env p j need (Whir.RingSwitchT.PreT env) (fun regs m _ m' => RsPtB regs m m') Whir.RingSwitchT.Out
    (Stop := AbortStop)

/-! ## The inner cuts -/

/-- The claims' facts before the push: at most `159`, fitting `l`, the point's length (`sp + 0x450`)
    `log_steps + 6`. -/
def PA (n : Nat) (top : Word) (M : MachineState) (l : Model.LayoutRust) : Prop :=
  n ≤ 159 ∧ ClaimsM l (M.getMem (top + 18446744073709551328#64)) n M ∧
    (M.getMem (top + 18446744073709551456#64)).toNat = l.keccak.logSteps + 6

/-- The outputs' point's length (`sp + 0x438`) `log_steps + 6`. -/
def PO (top : Word) (M : MachineState) (l : Model.LayoutRust) : Prop :=
  (M.getMem (top + 18446744073709551432#64)).toNat = l.keccak.logSteps + 6

/-- The claims' facts after the push: at most `160`, fitting `l`. -/
def PC (n : Nat) (top : Word) (M : MachineState) (l : Model.LayoutRust) : Prop :=
  n ≤ 160 ∧ ClaimsM l (M.getMem (top + 18446744073709551328#64)) n M

/-- **`J559` with no abort** (label 559): the slices `64` long, `B7` within `k6` with `PA` and, unless `None`,
    `PO`. -/
def J559X : Inv := fun env ret top regs m R M =>
  J559s env ret top regs m R M ∧ (R .x13).toNat = 64 ∧
    B7 env top m k6 M (M.getMem (top + 18446744073709551320#64)) (M.getMem (top + 18446744073709551328#64))
      fun l => PA (R .x22).toNat top M l ∧ (R .x25 ≠ 18446744073709551615#64 → PO top M l)

/-- **`J569` with no abort** (label 569): `B7` within `kA` with `PA` and `PO`. -/
def J569X : Inv := fun env ret top regs m R M =>
  J569s env ret top regs m R M ∧ (R .x13).toNat = 64 ∧
    B7 env top m kA M (M.getMem (top + 18446744073709551320#64)) (M.getMem (top + 18446744073709551328#64))
      fun l => PA (R .x22).toNat top M l ∧ PO top M l

/-- **`J585` with no abort** (label 585): `B7` within `kA` with `PC` and the point's length. -/
def J585X : Inv := fun env ret top regs m R M =>
  J585 env ret top regs m R M ∧ (R .x13).toNat = 64 ∧
    B7 env top m kA M (M.getMem (top + 18446744073709551320#64)) (M.getMem (top + 18446744073709551328#64))
      fun l => PC (R .x22).toNat top M l ∧
        (M.getMem (top + 18446744073709551456#64)).toNat = l.keccak.logSteps + 6

/-- **`J606` with no abort** (label 606): the placements' slice the `Layout`'s words, `B7` within `kB` with `PC` and
    the ring weight's point's length (`sp + 0x428`) `log_steps + 6`. -/
def J606X : Inv := fun env ret top regs m R M =>
  J606 env ret top regs m R M ∧ R .x11 = M.getMem (top + 18446744073709550968#64) ∧
    R .x12 = M.getMem (top + 18446744073709550976#64) ∧
    B7 env top m kB M (M.getMem (top + 18446744073709551320#64)) (M.getMem (top + 18446744073709551328#64))
      fun l => PC (R .x22).toNat top M l ∧
        (M.getMem (top + 18446744073709551416#64)).toNat = l.keccak.logSteps + 6

/-- **`J632` with no abort** (label 632): as `J606X`, and `QKECCAK`'s variables (`s11`) `log_steps + 6`, at most
    `stack_log`. -/
def J632X : Inv := fun env ret top regs m R M =>
  J632 env ret top regs m R M ∧
    B7 env top m kB M (M.getMem (top + 18446744073709551320#64)) (M.getMem (top + 18446744073709551328#64))
      fun l => PC (R .x22).toNat top M l ∧
        (M.getMem (top + 18446744073709551416#64)).toNat = l.keccak.logSteps + 6 ∧
        (R .x27).toNat = l.keccak.logSteps + 6 ∧ l.keccak.logSteps + 6 ≤ l.stackLog

end Rv64mc.Proof.WalkB
