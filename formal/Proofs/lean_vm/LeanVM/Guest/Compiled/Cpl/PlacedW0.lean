/-
  LeanVM.Guest.Compiled.Cpl.PlacedW0

  The executor's hypothesis (f) at the guest's world `W0`: a reference run's placed `KECCAK` writes' outputs not
  named before them are zero past the value, at every choice of the temporaries.
-/

module

public import LeanVM.Guest.CoreMode.Fam.Nodes
public import LeanVM.Guest.B1.Sig.PlacedZeroFns
public import LeanVM.Guest.B1.Sig.PlacedZeroK.Placed
public import LeanVM.Guest.Compiled.Cpl.Placed
public import LeanVM.Guest.Memory.DeadGuest
public import LeanVM.Compiler.Complete.RetempSteps
import LeanVM.Compiler.Complete.ExecInv
import LeanVM.Core.Memory.Atoms
import LeanVM.Guest.ExecHeapCheck

/-!
# Placed writes at the guest's world

`Tree.PlacedZero` asks, of each placed `KECCAK` step and each output not named before it (`Step.Named`), the
output's word zero past the value (`Guest.Memory.PastZero`). On a reference run (`EndExec.PRef`) whose dead values
are canonical (`Memory.DeadSlot`, `Memory.deadList`), `ref_placed`:

* only `main_loop3`, `main_loop4` and `sp_layer` have placed `KECCAK`s (`placedFns_core`, from
  `B1.Sig.PlacedZero.placedChunk`'s chunks);
* a dead output is a write at byte `0` (`Memory.atomDeadOk`) whose second cell the tree holds canonical;
* a bad value not dead (`B1.Sig.PlacedZero.badNonDead`) is named before its write
  (`B1.Sig.PlacedZero.named_loop2`, `named_loop3`, `named_spLayer`), so nothing is asked of it;
* any other output is at byte `0`, its second cell a canonical slot (`B1.Sig.PlacedZero.placedZero_insts`).

A write at byte `0` writes two cells, the first all value bytes but past them none (`pastZero_zero_zero`), the
second zero past its value when a canonical slot (`pastZero_zero_one`). `steps_at` finds the node of each step, and
`placedZero_of_alike` carries the property to every choice of the temporaries.
-/

namespace LeanVM.Guest.Compiled.Cpl

open LeanVM.Compiler LeanVM.Compiler.Complete LeanVM.Parameters LeanVM.Semantics LeanVM.Core
  LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.EndExec (PRef)
open LeanVM.Core.Value.Keccak (SlotTail)
open LeanVM.Guest.B1.Sig.PlacedZero (badList badNonDead bmOf has)

@[expose] public section

set_option linter.concreteInstances false

/-! ## A write at byte `0` -/

/-- A write at byte `0` leaves no byte of its first cell past its value. -/
theorem pastZero_zero_zero (w : E) : PastZero 0 0 w := fun _ _ hout ↦
  (hout ⟨by omega, by unfold keccakValueBytes; omega⟩).elim

/-- The bytes `4` to `7` of a lane below `2^32`. -/
theorem wordBytes_hi {L : UInt64} (h : L >>> 32 = 0) {q : ℕ} (hq : 4 ≤ q) (hq8 : q < 8) :
    (Protocol.KeccakHash.wordBytes L)[q]? = some 0 := by
  have hL : L.toNat < 2 ^ 32 := by
    have := congrArg UInt64.toNat h
    rw [UInt64.toNat_shiftRight] at this
    simp only [UInt64.toNat_ofNat, Nat.shiftRight_eq_div_pow] at this
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp (by simpa using this)
  simp only [Protocol.KeccakHash.wordBytes, List.getElem?_map, List.getElem?_range hq8, Option.map_some,
    Option.some.injEq]
  have hz : L >>> (8 * q).toUInt64 = 0 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    have h64 : (8 * q).toUInt64.toNat % 64 = 8 * q := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
    rw [h64, UInt64.toNat_zero, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]
    calc L.toNat < 2 ^ 32 := hL
      _ ≤ 2 ^ (8 * q) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [hz]
  rfl

/-- **A write at byte `0` whose second cell is a canonical slot** leaves zero past its value there. -/
theorem pastZero_zero_one {w : E} (h : SlotTail w) : PastZero 0 1 w := by
  intro p hp hout
  have h2 : 4 ≤ p := by unfold keccakValueBytes at hout; omega
  rw [Value.Keccak.cellBytes, h.2]
  have hl : (K.toBytes (w.limb 0)).length = 8 := by simp [K.toBytes, Protocol.KeccakHash.wordBytes]
  by_cases h8 : p < 8
  · rw [List.getElem?_append_left (by rw [hl]; exact h8)]
    exact wordBytes_hi h.1 h2 h8
  · rw [List.getElem?_append_right (by rw [hl]; omega), hl]
    have h0 : K.toBytes 0 = List.replicate 8 0 := by decide
    rw [h0, List.getElem?_replicate, ite_eq_left (by omega)]

/-- **A write at byte `0`'s cells are zero past its value**, its second a canonical slot. -/
theorem pastZero_of_zero {c : Fin 8} {outs : List V} {j : ℕ} {w : E} (h0 : c.val = 0)
    (hlen : outs.length = placedCells c) (hj : j < outs.length) (h1 : j = 1 → SlotTail w) : PastZero c.val j w := by
  have hj2 : j < 2 := by simpa [hlen, placedCells, placedCellsAt, h0, keccakValueBytes] using hj
  rw [h0]
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact pastZero_zero_zero w
  · exact pastZero_zero_one (h1 rfl)

/-! ## The node of a step -/

section Steps

variable {P : Core.Program} {C : Type} {kid : C → Tree → ℕ → C} {p : C → Tree → Prop} {Q : FnId → Val → Prop}

/-- **A step of a node** satisfying `p` and `Q`: at its valuation and parameters, its events before it and it a
prefix of its node's path. -/
def StepAt (P : Core.Program) (p : C → Tree → Prop) (Q : FnId → Val → Prop) (s : Step) : Prop :=
  ∃ c f σ bufs kids fn, p c (.node f σ bufs kids) ∧ Q f σ ∧ P.find? f = some fn ∧ s.σ = σ ∧
    s.params = fn.params ∧ s.pre ++ [s.ev] <+: pathEvs σ fn.body

mutual
/-- **Every step is a step of a node** of the tree. -/
theorem steps_at : ∀ (c : C) (t : Tree) (id : List ℕ), t.AllAt kid p c → t.Every Q →
    ∀ s ∈ t.steps P id, StepAt P p Q s
  | c, .node f σ bufs kids, id, hA, hE, s, hs => by
    simp only [Tree.AllAt] at hA
    rw [Tree.every_node] at hE
    simp only [Tree.steps] at hs
    cases hf : P.find? f with
    | none => simp [hf] at hs
    | some fn =>
      simp only [hf] at hs
      rcases weave_mem id σ fn.params (pathEvs σ fn.body) [] _ s hs with ⟨l, hl, hsl⟩ | ⟨-, h2, h3, h4⟩
      · exact stepsKids_at _ 0 kids id 0 hA.2 hE.2 l hl s hsl
      · exact ⟨c, f, σ, bufs, kids, fn, hA.1, hE.1, hf, h2, h3, by simpa using h4⟩
  | _, .phantom .., _, _, _, s, hs => by simp [Tree.steps] at hs

/-- `steps_at` for the callees. -/
theorem stepsKids_at : ∀ (k : ℕ → C) (i : ℕ) (ks : List Tree) (id : List ℕ) (c0 : ℕ),
    Tree.AllKidsAt kid p k i ks → Tree.EveryKids Q ks → ∀ l ∈ Tree.stepsKids P id c0 ks, ∀ s ∈ l, StepAt P p Q s
  | _, _, [], _, _, _, _, l, hl, _, _ => by simp [Tree.stepsKids] at hl
  | k, i, t :: ts, id, c0, hA, hE, l, hl, s, hs => by
    simp only [Tree.AllKidsAt] at hA
    rw [Tree.EveryKids] at hE
    simp only [Tree.stepsKids, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact steps_at (k i) t (id ++ [c0]) hA.1 hE.1 s hs
    · exact stepsKids_at k (i + 1) ts id (c0 + 1) hA.2 hE.2 l hl s hs
end

end Steps

/-! ## Alike steps -/

/-- **Alike steps have their placed writes alike**: the same events before, parameters and event, the valuations
agreeing on the event's outputs. -/
theorem placedZero_of_alike {L' L : List Step} (h : List.Forall₂ StepAlike L' L) (hz : ∀ s ∈ L, s.PlacedZero) :
    ∀ s ∈ L', s.PlacedZero := by
  intro s' hs' ins outs fl c hev hc j hj hnn
  obtain ⟨s, hs, -, hpar, hpre, hev', hσ⟩ := alike_exists (alike_symm h) hs'
  have hev0 : s.ev = .atom (.keccak ins outs fl) := hev'.trans hev
  have hnn0 : ¬ s.Named outs[j] := by
    unfold Step.Named at hnn ⊢
    rw [hpar, hpre]
    exact hnn
  rw [← hσ outs[j] (by rw [hev]; simp [Ev.uses, atomUses])]
  exact hz s hs ins outs fl c hev0 hc j hj hnn0

/-! ## The functions with placed writes -/

/-- A list of at most `k * m` elements passes `P` if each of its `m` chunks of `k` does. -/
private theorem all_chunks {α : Type} (P : α → Bool) (k : ℕ) : ∀ (m : ℕ) (l : List α), l.length ≤ k * m →
    (∀ i < m, ((l.drop (k * i)).take k).all P = true) → l.all P = true
  | 0, l, hl, _ => by
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    rfl
  | m + 1, l, hl, h => by
    rw [← List.take_append_drop k l, List.all_append, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), all_chunks P k m (l.drop k)
      (by rw [List.length_drop]; rw [Nat.mul_succ] at hl; omega)
      fun i hi ↦ ?_⟩
    have := h (i + 1) (by omega)
    rwa [List.drop_drop, show k + k * i = k * (i + 1) by ring]

/-- **Only `main_loop3`, `main_loop4` and `sp_layer` have placed `KECCAK`s**, from the checks of the chunks. -/
theorem placedFns_core : coreProgram.all (fun fn ↦ Nat.beq fn.id (fn_idx% «main_loop3») ||
    Nat.beq fn.id (fn_idx% «main_loop4») || Nat.beq fn.id (fn_idx% «sp_layer») ||
    (blockAtoms fn.body).all fun a ↦ !B1.Sig.PlacedZero.isPlaced a) = true := by
  have hc : ∀ i < 24, B1.Sig.PlacedZero.placedChunk i = true := fun i hi ↦
    match i, hi with
    | 0, _ => B1.Sig.PlacedZero.placed_c0
    | 1, _ => B1.Sig.PlacedZero.placed_c1
    | 2, _ => B1.Sig.PlacedZero.placed_c2
    | 3, _ => B1.Sig.PlacedZero.placed_c3
    | 4, _ => B1.Sig.PlacedZero.placed_c4
    | 5, _ => B1.Sig.PlacedZero.placed_c5
    | 6, _ => B1.Sig.PlacedZero.placed_c6
    | 7, _ => B1.Sig.PlacedZero.placed_c7
    | 8, _ => B1.Sig.PlacedZero.placed_c8
    | 9, _ => B1.Sig.PlacedZero.placed_c9
    | 10, _ => B1.Sig.PlacedZero.placed_c10
    | 11, _ => B1.Sig.PlacedZero.placed_c11
    | 12, _ => B1.Sig.PlacedZero.placed_c12
    | 13, _ => B1.Sig.PlacedZero.placed_c13
    | 14, _ => B1.Sig.PlacedZero.placed_c14
    | 15, _ => B1.Sig.PlacedZero.placed_c15
    | 16, _ => B1.Sig.PlacedZero.placed_c16
    | 17, _ => B1.Sig.PlacedZero.placed_c17
    | 18, _ => B1.Sig.PlacedZero.placed_c18
    | 19, _ => B1.Sig.PlacedZero.placed_c19
    | 20, _ => B1.Sig.PlacedZero.placed_c20
    | 21, _ => B1.Sig.PlacedZero.placed_c21
    | 22, _ => B1.Sig.PlacedZero.placed_c22
    | 23, _ => B1.Sig.PlacedZero.placed_c23
    | _ + 24, h => absurd h (by omega)
  refine all_chunks _ 64 24 coreProgram (by rw [coreProgram_length]; decide) fun i hi ↦ ?_
  simpa only [B1.Sig.PlacedZero.placedChunk] using hc i hi

/-! ## The reference run -/

variable [GuestChecks]

omit [GuestChecks] in
/-- A step's event among its node's path events `es`: its events before it, then it, then the rest. -/
theorem split_of_prefix {s : Step} {es : List Ev} (h : s.pre ++ [s.ev] <+: es) :
    ∃ post, es = s.pre ++ s.ev :: post := by
  obtain ⟨post, hpost⟩ := h
  exact ⟨post, by rw [← hpost]; simp⟩

omit [GuestChecks] in
/-- **A reference run whose dead values are canonical has its placed writes' fresh outputs zero past the
value.** -/
theorem ref_placed {r : PRef} (hr : r.Ok) (hd : r.T.Every (DeadSlot deadList)) : r.T.PlacedZero coreProgram := by
  have hA : r.T.AllAt (fun (_ : Unit) _ _ => ()) (fun _ t => (∃ J ∈ honestInsts coreProgram r.fs r.H r.hdr r.T,
      J.t = t) ∨ ∃ f σ, t = .phantom f σ) () :=
    EndExec.allAt_honest hr (G := fun _ _ => True) (by unfold Res.KidCtx; intros; trivial)
      (fun J hJ _ _ => Or.inl ⟨J, hJ, rfl⟩) (fun _ f σ => Or.inr ⟨f, σ, rfl⟩) (fun _ _ => trivial)
  intro s hs ins outs fl c hev hc j hj hnn
  obtain ⟨-, f, σ, bufs, kids, fn, hp, hQ, hf, hσ, hpar, hpre⟩ := steps_at _ _ _ hA hd s hs
  rw [hσ]
  rcases hp with ⟨J, hJ, hJt⟩ | ⟨_, _, hph⟩
  swap
  · cases hph
  rcases insts_good r.T _ r.hdr hr.valid J hJ with ⟨_, _, hv⟩ | ⟨_, _, hph⟩
  swap
  · rw [hJt] at hph; cases hph
  rw [hJt] at hv
  obtain ⟨fn', hf', -, es, vs, hw, -, hh, -⟩ := hv
  have hfe : fn = fn' := Option.some.inj (hf.symm.trans hf')
  subst hfe
  have hpe : pathEvs σ fn.body = es := by unfold pathEvs; rw [hw]
  rw [hpe] at hpre
  obtain ⟨post, hpost⟩ := split_of_prefix hpre
  rw [hev] at hpost
  have hmem : Ev.atom (.keccak ins outs fl) ∈ es := by rw [hpost]; simp
  have hlen : outs.length = placedCells c := by
    obtain ⟨-, hl, -⟩ := (hh _ hmem : (Atom.keccak ins outs fl).Holds _ σ)
    simpa [keccakOutCount, KeccakFlagBits.written, hc] using hl
  -- the function is one of the three
  have hid : fn.id = f := Program.id_of_find? hf
  have h3 : f = fn_idx% «main_loop3» ∨ f = fn_idx% «main_loop4» ∨ f = fn_idx% «sp_layer» := by
    have hc3 := List.all_eq_true.mp placedFns_core fn (List.mem_of_find?_eq_some hf)
    have hat : Atom.keccak ins outs fl ∈ blockAtoms fn.body := walk_blockAtoms (σ := σ) fn.body (by rw [hw]; exact hmem)
    rw [hid] at hc3
    simp only [Bool.or_eq_true, Nat.beq_eq, List.all_eq_true, Bool.not_eq_true'] at hc3
    rcases hc3 with ((h | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · have := h _ hat
      simp [B1.Sig.PlacedZero.isPlaced, hc] at this
  by_cases hdv : outs[j] ∈ deadList f
  · -- a dead output: a write at byte `0`, its second cell canonical on the tree
    have hok := atomDeadOk_of_walk deadOk_guest hf hw hmem
    simp only [atomDeadOk] at hok
    have h1 := List.all_eq_true.mp hok _ hdv
    rw [Bool.and_eq_true] at h1
    have h2 := h1.2
    rw [Bool.or_eq_true] at h2
    rcases h2 with h2 | h2
    · have hout : outs.contains outs[j] = true := List.elem_eq_true_of_mem (List.getElem_mem hj)
      rw [hout] at h2
      exact absurd h2 (by decide)
    · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h2
      have hc0 : c = 0 := Option.some.inj (hc.symm.trans (beq_iff_eq.mp h2.1.1.1))
      exact pastZero_of_zero (by rw [hc0]; rfl) hlen hj fun _ ↦ hQ _ hdv
  by_cases hbv : outs[j] ∈ badNonDead f
  · -- a bad value not dead: named before its write
    have hB : has (bmOf f) outs[j] = true := by
      rcases h3 with rfl | rfl | rfl
      · exact B1.Sig.PlacedZero.bmOf_loop2 _ hbv
      · exact B1.Sig.PlacedZero.bmOf_loop3 _ hbv
      · exact B1.Sig.PlacedZero.bmOf_spLayer _ hbv
    have hchk : B1.Sig.PlacedZero.nmB (bmOf f) fn = true := by
      rcases h3 with rfl | rfl | rfl
      · rw [Option.some.inj (hf.symm.trans B1.Sig.PlacedZero.loop2_found)]
        exact B1.Sig.PlacedZero.named_loop2
      · rw [Option.some.inj (hf.symm.trans B1.Sig.PlacedZero.loop3_found)]
        exact B1.Sig.PlacedZero.named_loop3
      · rw [Option.some.inj (hf.symm.trans B1.Sig.PlacedZero.spLayer_found)]
        exact B1.Sig.PlacedZero.named_spLayer
    have hn := B1.Sig.PlacedZero.nmB_sound hchk hw s.pre ins outs fl post hpost (by rw [hc]; rfl) _
      (List.getElem_mem hj) hB
    refine absurd ?_ hnn
    rw [List.nil_append] at hn
    unfold Step.Named
    rw [hpar]
    exact hn
  · -- any other output: a fresh slot
    have hnb : outs[j] ∉ badList f := fun hb ↦ hbv (List.mem_filter.mpr ⟨hb, by simpa using hdv⟩)
    have hev' : Ev.atom (.keccak ins outs fl) ∈ J.t.events coreProgram := by
      rw [hJt, B1.Sig.PlacedZero.events_node hf hw]
      exact hmem
    obtain ⟨h0, h1, -⟩ := B1.Sig.PlacedZero.placedZero_insts hr.valid hr.name B1.Sig.PlacedZero.spCallers_guest
      r.fs r.H (0, r.T.block r.fs coreProgram.loop) r.hdr J hJ f σ bufs kids hJt h3 ins outs fl c hev' hc j hj hnb
    exact pastZero_of_zero h0 hlen hj h1

end
end LeanVM.Guest.Compiled.Cpl
