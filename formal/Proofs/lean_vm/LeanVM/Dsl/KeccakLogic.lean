/-
  LeanVM.Dsl.KeccakLogic

  The program logic's rules for the Keccak builtins: what the statements `LeanVM.Dsl.Keccak`
  emits say of a valuation that satisfies them.
-/

module

public import LeanVM.Dsl.Keccak
public import LeanVM.Dsl.Logic

/-!
# Rules for the Keccak builtins

* `spec_copyRun`: message cells copied into a fresh run hold their words (`Msg.eval`);
* `spec_setPadRun`, `padRun_run_none`, `padRun_run_some`: the padding run, set at its first use in
  a scope, holds `[0x01, 0, 0, 0, 0]`; a later use reads the same run and emits nothing;
* `SpecP`, `PadOk`: a builtin reading a literal zero, a zero capacity or value slot, or padding its message
  reads the padding run, which a statement before it may have set, so its rule carries the scope's invariant (the
  run, once set, holds its values) through the state: `SpecP.bind`, `SpecP.ofSpec`, `specP_padRun`,
  `specP_zeroSlot`, and `GFn.sem_of_specP` (a function starts with no run);
* `specP_keccakDuplex`: the duplex step (`keccak(a, b, out, tail=, state=)`) over eight message values and a
  frame state is one `KECCAK` of those values, the state's cells `8` to `12` and the zero value slots, writing
  the thirteen-cell destination;
* `specP_keccakPair`, `specP_keccakPair_two`: the two-to-one hash (the Merkle hash pair) is one
  `KECCAK` of the four message values and the padding (`pairBlock`), its 2-cell destination
  Keccak-f's first two output cells (`pairHash`).

Not given: `keccak_cells` over several blocks, a tail or `len=`, and `keccak_row`, whose rules are the same
composition over `absorbFrom`'s blocks, `xorByte`'s padding and `rowCell`'s cells, longer than one lemma each.
-/

namespace LeanVM.Dsl

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core
open Keccak

@[expose] public section

variable {C : CallRel} {rd : Reader}

/-- The word a message cell holds. -/
def Msg.eval (σ : Val) : Msg → E
  | .zero => 0
  | .const c => c
  | .cell o => σ o

/-- A `KECCAK`'s relation reads its cells' words only. -/
theorem keccak_holds_congr {ins ins' outs : List V} {f : KeccakFlags} {σ : Val}
    (h : ins.map σ = ins'.map σ) :
    (Atom.keccak ins outs f).Holds rd σ ↔ (Atom.keccak ins' outs f).Holds rd σ := by
  have hl : ins.length = ins'.length := by simpa using congrArg List.length h
  simp only [Atom.Holds, h, hl]

/-- A value of a run's `zipIdx` at its index. -/
theorem mem_zipIdx_getElem {α : Type} (l : List α) (k : Nat) (hk : k < l.length) :
    (l[k], k) ∈ l.zipIdx :=
  List.mem_zipIdx_iff_getElem?.mpr (by simp [hk])

/-- Message cells copied into a fresh run: each value the word of its cell. -/
theorem spec_copyRun (cells : List Msg) :
    Spec C rd (Keccak.copyRun cells) (fun t σ => t.map σ = cells.map (Msg.eval σ)) := by
  refine Spec.mono (Spec.bind (spec_freshRun cells.length .joined) fun t =>
    Spec.bind (Spec.forM (cells.zip t) (P := fun x σ => σ x.2 = Msg.eval σ x.1)
      fun x _ => ?_) fun _ => Spec.pure t) ?_
  · obtain ⟨c, d⟩ := x
    cases c <;> exact spec_atom _
  · rintro t σ ⟨_, hl, _, hall, rfl⟩
    refine List.ext_getElem (by simp [hl]) fun k h1 h2 => ?_
    have hk : k < cells.length := by simpa using h2
    have hk' : k < t.length := by simpa using h1
    simp only [List.getElem_map]
    exact hall (cells[k], t[k]) (List.mem_iff_getElem.mpr
      ⟨k, by simp [hl, hk], by simp⟩)

/-- The padding run set: its values hold `[0x01, 0, 0, 0, 0]`. -/
theorem spec_setPadRun : Spec C rd Keccak.setPadRun (fun o σ => o.map σ = padValues) := by
  refine Spec.mono (Spec.bind (spec_freshRun 5 .padRun) fun o =>
    Spec.bind (Spec.forM o.zipIdx (P := fun x σ => σ x.1 = padValues.getD x.2 0)
      fun x _ => ?_) fun _ =>
        Spec.bind (Spec.silent (m := modify fun st => { st with keccakPad := some o })
          fun _ => rfl) fun _ => Spec.pure o) ?_
  · obtain ⟨v, k⟩ := x
    exact Spec.mono (Spec.bind (spec_atom _) fun _ => spec_poolConst _)
      (by rintro _ σ ⟨_, h, -⟩; exact h)
  · rintro o σ ⟨_, hl, _, hall, _, -, rfl⟩
    refine List.ext_getElem (by simp [hl, padValues]) fun k h1 h2 => ?_
    have hk : k < o.length := by simpa using h1
    have e := hall _ (mem_zipIdx_getElem o k hk)
    simp only at e
    rw [List.getElem_map, e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    rfl

/-- The padding run's first use in a scope sets it. -/
theorem padRun_run_none {st : St} (h : st.keccakPad = none) :
    Keccak.padRun.run st = Keccak.setPadRun.run st := by
  simp [Keccak.padRun, h]

/-- A later use reads the run the scope set, emitting nothing. -/
theorem padRun_run_some {st : St} {o : List V} (h : st.keccakPad = some o) :
    Keccak.padRun.run st = (o, st) := by
  simp [Keccak.padRun, h]
  rfl

/-- Four message values, as a block's `tail` reads them: in place when they are one run, else copied into one. -/
theorem spongeRun_cells_eq (x0 x1 x2 x3 : V) :
    Keccak.spongeRun [.cell x0, .cell x1, .cell x2, .cell x3] =
      if Keccak.isRun [x0, x1, x2, x3] then pure [x0, x1, x2, x3]
      else Keccak.copyRun [.cell x0, .cell x1, .cell x2, .cell x3] := by
  by_cases h : Keccak.isRun [x0, x1, x2, x3] = true
  · simp [Keccak.spongeRun, Keccak.Msg.val?, h]
  · simp [Keccak.spongeRun, Keccak.Msg.val?, h, Keccak.padHead, Msg.isZero]

/-- Four message values, as a block's `tail` reads them: in place when they are one run, else copied into one. -/
theorem spec_spongeRun_cells (x0 x1 x2 x3 : V) :
    Spec C rd (Keccak.spongeRun [.cell x0, .cell x1, .cell x2, .cell x3])
      (fun t σ => t.map σ = [σ x0, σ x1, σ x2, σ x3]) := by
  rw [spongeRun_cells_eq]
  split
  · exact Spec.mono (Spec.pure _) (by rintro _ σ rfl; rfl)
  · exact Spec.mono (spec_copyRun _) (by rintro _ σ h; simpa [Msg.eval] using h)

/-! ## The padding run's invariant

`SpecP` is `Spec` carrying the scope's invariant `PadOk`: the padding run, once set, holds
`[0x01, 0, 0, 0, 0]`. An action reading the run (`specP_padRun`) gets its values from the
invariant when an earlier statement set it, and from its own statements otherwise; an action that
leaves the run alone keeps it (`SpecP.ofSpec`). -/

/-- The scope's padding run, if set, holds its values. -/
def PadOk (st : St) (σ : Val) : Prop := ∀ o, st.keccakPad = some o → o.map σ = padValues

/-- `Spec` from a state where `PadOk` holds, to one where it still does. -/
def SpecP {α : Type} (C : CallRel) (rd : Reader) (m : B α) (Q : α → Val → Prop) : Prop :=
  ∀ st : St, ∃ new : List Stmt, (m.run st).2.out.toList = st.out.toList ++ new ∧
    ∀ (σ : Val) (next : Prop) (kret : List E → Prop), PadOk st σ →
      Stmt.HoldsList C rd σ new next kret → (Q (m.run st).1 σ ∧ PadOk (m.run st).2 σ) ∧ next

theorem SpecP.mono {α : Type} {m : B α} {Q Q' : α → Val → Prop} (h : SpecP C rd m Q)
    (hq : ∀ a σ, Q a σ → Q' a σ) : SpecP C rd m Q' := by
  intro st
  obtain ⟨new, hn, hk⟩ := h st
  refine ⟨new, hn, fun σ next kret hp hh => ?_⟩
  obtain ⟨⟨hqa, hpa⟩, hna⟩ := hk σ next kret hp hh
  exact ⟨⟨hq _ _ hqa, hpa⟩, hna⟩

theorem SpecP.bind {α β : Type} {m : B α} {f : α → B β} {Q : α → Val → Prop}
    {R : α → β → Val → Prop} (hm : SpecP C rd m Q) (hf : ∀ a, SpecP C rd (f a) (R a)) :
    SpecP C rd (m >>= f) (fun b σ => ∃ a, Q a σ ∧ R a b σ) := by
  intro st
  obtain ⟨n1, h1, k1⟩ := hm st
  obtain ⟨n2, h2, k2⟩ := hf (m.run st).1 (m.run st).2
  refine ⟨n1 ++ n2, ?_, fun σ next kret hp h => ?_⟩
  · change ((f (m.run st).1).run (m.run st).2).2.out.toList = _
    rw [h2, h1, List.append_assoc]
  · rw [holdsList_append] at h
    obtain ⟨⟨hq, hp1⟩, h⟩ := k1 σ _ kret hp h
    obtain ⟨⟨hr, hp2⟩, hn⟩ := k2 σ next kret hp1 h
    exact ⟨⟨⟨_, hq, hr⟩, hp2⟩, hn⟩

/-- An action that leaves the padding run alone keeps the invariant. -/
theorem SpecP.ofSpec {α : Type} {m : B α} {Q : α → Val → Prop} (h : Spec C rd m Q)
    (hp : ∀ st, (m.run st).2.keccakPad = st.keccakPad) : SpecP C rd m Q := by
  intro st
  obtain ⟨new, hn, hk⟩ := h st
  refine ⟨new, hn, fun σ next kret hpad hh => ?_⟩
  obtain ⟨hq, hn'⟩ := hk σ next kret hh
  exact ⟨⟨hq, fun o ho => hpad o (by rw [← hp st]; exact ho)⟩, hn'⟩

/-- Setting the padding run makes it the scope's. -/
theorem setPadRun_sets (st : St) :
    (Keccak.setPadRun.run st).2.keccakPad = some (Keccak.setPadRun.run st).1 := by
  simp [Keccak.setPadRun]
  rfl

/-- **The padding run** holds `[0x01, 0, 0, 0, 0]`: set here, by its own statements; set before,
by the invariant. -/
theorem specP_padRun : SpecP C rd Keccak.padRun (fun o σ => o.map σ = padValues) := by
  intro st
  cases hs : st.keccakPad with
  | some o =>
    refine ⟨[], by rw [padRun_run_some hs]; simp, fun σ next kret hp hh => ?_⟩
    rw [padRun_run_some hs]
    exact ⟨⟨hp o hs, hp⟩, hh⟩
  | none =>
    obtain ⟨new, hn, hk⟩ := spec_setPadRun (C := C) (rd := rd) st
    refine ⟨new, by rw [padRun_run_none hs]; exact hn, fun σ next kret _ hh => ?_⟩
    obtain ⟨hv, hn'⟩ := hk σ next kret hh
    rw [padRun_run_none hs]
    refine ⟨⟨hv, fun o ho => ?_⟩, hn'⟩
    rw [setPadRun_sets] at ho
    cases ho
    exact hv

/-- Recording a constant leaves the padding run alone. -/
theorem poolConst_keccakPad (c : E) (st : St) :
    ((B.poolConst c).run st).2.keccakPad = st.keccakPad := by
  show (if st.consts.contains c then st else { st with consts := c :: st.consts }).keccakPad = _
  split <;> rfl

theorem specP_const (c : E) : SpecP C rd (B.const c) (fun r σ => σ r.v = c) :=
  SpecP.ofSpec (spec_const c) fun _ => poolConst_keccakPad c _

theorem specP_atom (a : Atom) : SpecP C rd (B.atom a) (fun _ σ => a.Holds rd σ) :=
  SpecP.ofSpec (spec_atom a) fun _ => rfl

theorem SpecP.pure {α : Type} (a : α) : SpecP C rd (Pure.pure a : B α) (fun b _ => b = a) :=
  SpecP.ofSpec (Spec.pure a) fun _ => rfl

/-- **The zero value slot**: two values holding `0`, the padding run's from its second. -/
theorem specP_zeroSlot : SpecP C rd Keccak.zeroSlot (fun z σ => z.map σ = [0, 0]) :=
  SpecP.mono (SpecP.bind specP_padRun fun p => SpecP.pure ((p.drop 1).take 2)) (by
    rintro _ σ ⟨p, hp, rfl⟩
    rw [List.map_take, List.map_drop, hp]
    rfl)

/-- A loop of actions that leave the padding run alone leaves it alone. -/
theorem forM_keccakPad {γ : Type} (xs : List γ) (f : γ → B PUnit)
    (hf : ∀ x st, ((f x).run st).2.keccakPad = st.keccakPad) (st : St) :
    ((xs.forM f).run st).2.keccakPad = st.keccakPad := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => exact (ih ((f x).run st).2).trans (hf x st)

/-- Copying message cells into a fresh run leaves the padding run alone. -/
theorem copyRun_keccakPad (cells : List Msg) (st : St) :
    ((Keccak.copyRun cells).run st).2.keccakPad = st.keccakPad :=
  forM_keccakPad _ _ (fun x _ => by obtain ⟨c, d⟩ := x; cases c <;> rfl) _

/-- Four message values copied into a run or used in place leave the padding run alone. -/
theorem spongeRun_cells_keccakPad (x0 x1 x2 x3 : V) (st : St) :
    ((Keccak.spongeRun [.cell x0, .cell x1, .cell x2, .cell x3]).run st).2.keccakPad = st.keccakPad := by
  rw [spongeRun_cells_eq]
  split
  · rfl
  · exact copyRun_keccakPad _ st

/-! ## The duplex step -/

/-- **The duplex step** (`keccak(a, b, out, tail=, state=)`) over eight message values and a thirteen-cell frame
state `cs`, into a frame destination `o`: one `KECCAK`, in the `state` write mode, of the message values, the
state's cells `8` to `12` and the zero value slots. -/
theorem specP_keccakDuplex (a0 a1 b0 b1 t0 t1 t2 t3 : V) (cs o : List V) (hcs : 9 ≤ cs.length) :
    SpecP C rd (B.keccak (.frame [a0, a1]) (.frame [b0, b1]) (.frame o) (some (.frame [t0, t1, t2, t3])) none
      (some (.frame cs)))
      (fun _ σ => ∃ ins : List V, ins.map σ = [σ a0, σ a1, σ b0, σ b1, σ t0, σ t1, σ t2, σ t3] ++
        (cs.drop 8).map σ ++ [0, 0, 0, 0] ∧ (Atom.keccak ins o (flagsOf { state := true })).Holds rd σ) := by
  obtain ⟨c8, rest, hc⟩ : ∃ c8 rest, cs.drop 8 = c8 :: rest := by
    cases h : cs.drop 8 with
    | nil => have := congrArg List.length h; simp at this; omega
    | cons c8 rest => exact ⟨c8, rest, rfl⟩
  have e : B.keccak (.frame [a0, a1]) (.frame [b0, b1]) (.frame o) (some (.frame [t0, t1, t2, t3])) none
      (some (.frame cs)) =
      (Keccak.spongeRun [.cell t0, .cell t1, .cell t2, .cell t3] >>= fun t =>
        Keccak.zeroSlot >>= fun z =>
        B.atom (.keccak ([a0, a1, b0, b1] ++ t ++ [c8] ++ rest ++ z ++ z) o (flagsOf { state := true })) >>=
          fun _ => Pure.pure ()) := by
    simp only [B.keccak, Keccak.resolve, Keccak.stateRun, Keccak.dest, Keccak.blockOperands, hc,
      Keccak.finish, blockCells]
    rfl
  rw [e]
  refine SpecP.mono (SpecP.bind (SpecP.ofSpec (spec_spongeRun_cells t0 t1 t2 t3)
      (spongeRun_cells_keccakPad t0 t1 t2 t3)) fun t =>
    SpecP.bind specP_zeroSlot fun z => SpecP.bind (specP_atom _) fun _ => SpecP.pure ()) ?_
  rintro _ σ ⟨t, ht, z, hz, _, h, -⟩
  refine ⟨_, ?_, h⟩
  simp [ht, hz, hc]

/-! ## The two-to-one hash -/

/-- The cells a two-to-one hash reads: the four message cells, the padding's first byte, zeros, its
closing byte, the zero capacity and the zero value slots. -/
def pairBlock (a0 a1 b0 b1 : E) : List E :=
  [a0, a1, b0, b1, keccakPadValue, 0, 0, 0, twoToOneClose, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The padding's first byte, at the start of the cell after a 64-byte message. -/
theorem byteWord_64 : byteWord 64 Protocol.KeccakHash.padFirst.toNat = keccakPadValue := rfl

/-- The padding's closing byte, at the end of a one-block message's last rate lane. -/
theorem byteWord_135 : byteWord 135 Protocol.KeccakHash.padLast.toNat = twoToOneClose := rfl

/-- The closing lane is not the padding's first byte. -/
theorem twoToOneClose_ne : (twoToOneClose == keccakPadValue) = false := by decide +kernel

/-- The flags of a two-to-one hash into two cells. -/
def pairFlags : KeccakFlags := flagsOf { two := true }

/-- The cells of a two-to-one hash's block: the message values, the padding's bytes. -/
def pairCells (a0 a1 b0 b1 : V) : List Msg :=
  [.cell a0, .cell a1, .cell b0, .cell b1, .const (byteWord 64 Protocol.KeccakHash.padFirst.toNat),
    .zero, .zero, .zero, .const (byteWord 135 Protocol.KeccakHash.padLast.toNat)]

set_option maxRecDepth 100000 in
attribute [local irreducible] Keccak.spongeRun Keccak.padRun Keccak.zeroSlot in
/-- `keccak(a, b, out)` over four message values into two cells, as the builtin unfolds: the padding cells
read from the scope's run, the closing lane a constant, the zero capacity and value slots the run's. -/
theorem keccak_pair_eq (a0 a1 b0 b1 o0 o1 : V) :
    B.keccak (.words [.cell a0, .cell a1]) (.words [.cell b0, .cell b1]) (.frame [o0, o1]) =
      ((Keccak.spongeRun [.const (byteWord 64 Protocol.KeccakHash.padFirst.toNat), .zero, .zero,
          .zero] >>= fun t =>
        Keccak.spongeCell (.const (byteWord 135 Protocol.KeccakHash.padLast.toNat)) >>= fun b8 =>
        (Keccak.padRun >>= fun p => Pure.pure (p.drop 1)) >>= fun cap =>
        Keccak.zeroSlot >>= fun z =>
        B.atom (.keccak ([a0, a1, b0, b1] ++ t ++ [b8] ++ cap ++ z ++ z) [o0, o1] pairFlags) >>= fun _ =>
        Pure.pure ()) >>= fun _ => Pure.pure ()) := by
  have h1 : B.keccak (.words [.cell a0, .cell a1]) (.words [.cell b0, .cell b1]) (.frame [o0, o1]) =
      (Keccak.absorb [.cell a0, .cell a1, .cell b0, .cell b1] (some 64) none [o0, o1] >>=
        fun _ => Pure.pure ()) := by
    simp [B.keccak, Keccak.resolve, Keccak.dest, Keccak.finish]
  have h2 : Keccak.absorb [.cell a0, .cell a1, .cell b0, .cell b1] (some 64) none [o0, o1] =
      Keccak.absorbFrom (pairCells a0 a1 b0 b1) 1 [o0, o1] 1 none 0 := by
    simp only [Keccak.absorb, Keccak.xorByte]
    rfl
  rw [h1, h2]
  rfl

/-- **The two-to-one hash** (`keccak(a, b, out)`, the Merkle hash pair) into two cells: one `KECCAK`, in the
`two` write mode, of the four message values, padded (`pairBlock`). -/
theorem specP_keccakPair (a0 a1 b0 b1 o0 o1 : V) :
    SpecP C rd (B.keccak (.words [.cell a0, .cell a1]) (.words [.cell b0, .cell b1]) (.frame [o0, o1]))
      (fun _ σ => ∃ ins : List V, ins.map σ = pairBlock (σ a0) (σ a1) (σ b0) (σ b1) ∧
        (Atom.keccak ins [o0, o1] pairFlags).Holds rd σ) := by
  have hrun : Keccak.spongeRun [.const (byteWord 64 Protocol.KeccakHash.padFirst.toNat), .zero,
      .zero, .zero] = (Keccak.padRun >>= fun p => Pure.pure (p.take 4)) := by
    simp [Keccak.spongeRun, Keccak.Msg.val?, List.filterMap_cons, List.filterMap_nil,
      Keccak.padHead, Msg.isZero, byteWord_64]
  have hcell : Keccak.spongeCell (.const (byteWord 135 Protocol.KeccakHash.padLast.toNat)) =
      (B.const twoToOneClose >>= fun w => Pure.pure w.v) := by
    simp only [Keccak.spongeCell, byteWord_135, twoToOneClose_ne]
    rfl
  rw [keccak_pair_eq, hrun, hcell]
  refine SpecP.mono (SpecP.bind (SpecP.bind (SpecP.bind specP_padRun fun p =>
      SpecP.pure (p.take 4)) fun t =>
    SpecP.bind (SpecP.bind (specP_const _) fun w => SpecP.pure w.v) fun b8 =>
    SpecP.bind (SpecP.bind specP_padRun fun p => SpecP.pure (p.drop 1)) fun cap =>
    SpecP.bind specP_zeroSlot fun z =>
    SpecP.bind (specP_atom _) fun _ => SpecP.pure ()) fun _ => SpecP.pure ()) ?_
  rintro _ σ ⟨_, ⟨t, ⟨p, hp, rfl⟩, b8, ⟨w, hw, rfl⟩, cap, ⟨q, hq, rfl⟩, z, hz, _, hk, -⟩, -⟩
  refine ⟨_, ?_, hk⟩
  simp only [List.map_append, List.map_take, List.map_drop, hp, hq, hz, List.map_cons,
    List.map_nil, hw]
  rfl

/-- Keccak-f's output cells of a two-to-one hash's cells, in the even layout (`0` if they are no input). -/
def pairHash (a0 a1 b0 b1 : E) (c : Fin 13) : E :=
  match keccakInput pairFlags (cellsOf (pairBlock a0 a1 b0 b1)) with
  | some input => cellsOfState (keccakF1600 input) false c
  | none => 0

/-- **The Merkle hash pair** into a 2-cell frame run: the digest's two cells. -/
theorem specP_keccakPair_two (a0 a1 b0 b1 o0 o1 : V) :
    SpecP C rd (B.keccak (.words [.cell a0, .cell a1]) (.words [.cell b0, .cell b1])
      (.frame [o0, o1]))
      (fun _ σ => σ o0 = pairHash (σ a0) (σ a1) (σ b0) (σ b1) 0 ∧
        σ o1 = pairHash (σ a0) (σ a1) (σ b0) (σ b1) 1) := by
  refine SpecP.mono (specP_keccakPair a0 a1 b0 b1 o0 o1) ?_
  intro _ σ h
  obtain ⟨ins, hins, h⟩ := h
  obtain ⟨-, -, input, hin, hw⟩ := h
  rw [hins] at hin
  have hp : pairFlags.place = none := rfl
  have hwr : pairFlags.written = 2 := rfl
  unfold KeccakWrites at hw
  rw [hp] at hw
  have h0 := hw 0 (by rw [hwr]; decide)
  have h1 := hw 1 (by rw [hwr]; decide)
  unfold pairHash
  rw [hin]
  exact ⟨h0, h1⟩

/-- **A function's relation from its body's `SpecP`**: a function starts with no padding run, so
the invariant holds at its start (`GFn.sem_of_spec` with the invariant). -/
theorem GFn.sem_of_specP {f : GFn} {Q : List Ret → Val → Prop}
    (h : SpecP C rd (f.body (params f.arity)) Q) {args rets : List E}
    (hs : f.core.Sem C rd args rets) (hw : f.run.1.1.all Ret.isPure = true := by decide +kernel) :
    ∃ σ : Val, (params f.arity).map σ = args ∧ ∃ rs, Q rs σ ∧ rets = rs.map (Ret.eval rd σ) := by
  obtain ⟨σ, hp, hb⟩ := hs
  let st0 : St := { name := f.name, faithful := f.faithful }
  obtain ⟨n1, h1, k1⟩ := h st0
  obtain ⟨n2, h2, k2⟩ := spec_retArea (C := C) (rd := rd) _ hw ((f.body (params f.arity)).run st0).2
  change Stmt.HoldsList C rd σ (f.run.2.out.toList ++ [.ret f.run.1.2]) False _ at hb
  have hout : f.run.2.out.toList = n1 ++ n2 := by
    refine h2.trans ?_
    rw [h1]
    rfl
  rw [hout, holdsList_append, holdsList_append] at hb
  obtain ⟨⟨hq, -⟩, hb⟩ := k1 σ _ _ (fun _ h => by cases h) hb
  obtain ⟨ha, hret⟩ := k2 σ _ _ hb
  refine ⟨σ, hp, _, hq, ?_⟩
  simp only [Stmt.HoldsList, Stmt.Holds] at hret
  exact hret.symm.trans ha

end
end LeanVM.Dsl
