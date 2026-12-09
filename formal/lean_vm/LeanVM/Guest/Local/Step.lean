/-
  LeanVM.Guest.Local.Step

  One instruction of a compiled function against the run, at a code offset: what holds when the
  run passes it and where the run goes on.
-/

module

public import LeanVM.Guest.Exec
public import LeanVM.Guest.LogicKeccak
import LeanVM.Parameters.Field

/-!
# Stepping at a code offset

The emitter's soundness proofs follow the run of the machine through a compiled function's code by
offsets, not by the executor's segments. At offset `w`, with `SafeReached k`
at `(g^(entry + w), fp)`:

* a plain instruction (not a `JUMP`) holds (`InsHolds`, a `KECCAK` at its row of the table `T`) and
  the run goes on at `w + 1` with `k - 1` steps left (`step_plain`);
* a `JUMP` reads three words of `K` and the run goes on at `w + 1` if the condition is `0`, at
  the registers it reads otherwise (`step_jump`); so a `JUMP` whose condition is known to be `0`
  falls through (`step_zero`), and one whose condition is known nonzero goes where its target
  registers say (`step_taken`), which the walk reads off the facts of the cells (`CellIs`): a
  branch inside the function (`regs_next`), a return (`regs_ret`), a call (`regs_call`, with the
  callee's return registers stored by the `DEREF`s before the jump, `call_extra`), or, in the
  executor's vocabulary, any `Kind` (`step_kind`).

`OffHolds w` is what the run passing `w` establishes about the final memory and the `KECCAK`
table `T`: since memory is write-once, it holds forever after.
-/

namespace LeanVM.Guest.Local

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec

@[expose] public section

section Defs

variable {κ : ℕ} (L : MemoryImage κ) (rd : Core.Reader) (fp : K)

/-- What an instruction at pc `pc` checks when the run passes it: a `JUMP`'s cells are words of
`K` (`Atom.jump`), any other instruction holds of the memory and the `KECCAK` table `rd` reads
(`InstrHolds`). -/
def InsHolds (pc : ℕ) : OffsetInstruction → Prop
  | .jump oc od of => (Exec.Atom.jump oc od of).Holds L rd fp
  | ins => InstrHolds L rd pc fp ins

/-- What offset `w` of a function at `entry` with code `code` checks when the run passes it. -/
def OffHolds (entry : ℕ) (code : List OffsetInstruction) (w : ℕ) : Prop :=
  ∀ ins, code[w]? = some ins → InsHolds L rd fp (entry + w) ins

end Defs

section Cells

variable {κ : ℕ} (L : MemoryImage κ) (fp : K)

/-- **A cell's known word**: `fp[o]` is the word `s` denotes (`Sym.val`). -/
def CellIs (o : ℕ) (s : Sym) : Prop := L.read (fp * addressOfIndex o) = some (s.val fp)

end Cells

section Lemmas

variable {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ} {fp : K}

/-- A one-entry environment of a known cell holds. -/
theorem envHolds_single {o : ℕ} {s : Sym} (h : CellIs L fp o s) :
    EnvHolds L fp ((Trie.nil : Trie Sym).set s envDepth o) :=
  EnvHolds.nil.set h

/-- A register read from a known cell. -/
theorem CellIs.tgt {o : ℕ} {s : Sym} (h : CellIs L fp o s) {d : E}
    (hd : L.read (fp * addressOfIndex o) = some d) (hdK : IsInK d) :
    (tgtOf (some s) o).Is L fp (d.limb 0) := by
  unfold CellIs at h
  obtain rfl := Option.some.inj (hd.symm.trans h)
  cases s with
  | zero => exact ⟨_, hd, hdK, rfl⟩
  | gp e => simp [tgtOf, Tgt.Is, Sym.val]
  | fpg e => simp [tgtOf, Tgt.Is, Sym.val]

end Lemmas

section Step

variable {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ} {R : KeccakRows} {fp : K} {entry : ℕ}
  {code : List OffsetInstruction}

/-- **A plain offset**: it holds, and the run goes on at the next one with a step fewer. -/
theorem step_plain (T : KeccakTable prog L R) (hf : Fetches prog entry code) {w k : ℕ}
    {ins : OffsetInstruction} (hw : code[w]? = some ins) (hj : ins.isJump = false)
    (h : SafeReached prog L k ⟨addressOfIndex (entry + w), fp⟩) :
    ∃ k', k = k' + 1 ∧ OffHolds L T.reader fp entry code w ∧
      SafeReached prog L k' ⟨addressOfIndex (entry + w + 1), fp⟩ := by
  obtain ⟨hfe, hpc⟩ := hf w ins hw
  have key : ∃ k', k = k' + 1 ∧ InsHolds L T.reader fp (entry + w) ins ∧
      SafeReached prog L k' ⟨addressOfIndex (entry + w + 1), fp⟩ := by
    obtain ⟨k', rfl, hh, hs⟩ := SafeReached.plain T hfe hpc hj h
    cases ins with
    | jump => simp [OffsetInstruction.isJump] at hj
    | _ => exact ⟨k', rfl, hh, hs⟩
  obtain ⟨k', rfl, hh, hs⟩ := key
  refine ⟨k', rfl, fun ins' hw' ↦ ?_, hs⟩
  obtain rfl := Option.some.inj (hw.symm.trans hw')
  exact hh

/-- **A plain offset**, a `KECCAK` read through the reader of the table `R` (`tableReader`): it
holds, and the run goes on at the next one with a step fewer. -/
theorem step_plainG (hT : KeccakTable prog L R) (hf : Fetches prog entry code) {w k : ℕ}
    {ins : OffsetInstruction} (hw : code[w]? = some ins) (hj : ins.isJump = false)
    (h : SafeReached prog L k ⟨addressOfIndex (entry + w), fp⟩) :
    ∃ k', k = k' + 1 ∧ OffHolds L (KeccakTable.tableReader prog L R) fp entry code w ∧
      SafeReached prog L k' ⟨addressOfIndex (entry + w + 1), fp⟩ :=
  step_plain hT hf hw hj h

/-- **A `JUMP` offset**: it holds, and the run goes on at the next offset if its condition is
`0`, at the registers it reads otherwise. -/
theorem step_jump {rd : Core.Reader} (hf : Fetches prog entry code) {w k oc od of : ℕ}
    (hw : code[w]? = some (.jump oc od of))
    (h : SafeReached prog L k ⟨addressOfIndex (entry + w), fp⟩) :
    ∃ k' c d f, k = k' + 1 ∧ OffHolds L rd fp entry code w ∧
      L.read (fp * addressOfIndex oc) = some c ∧ L.read (fp * addressOfIndex od) = some d ∧
      L.read (fp * addressOfIndex of) = some f ∧ IsInK c ∧ IsInK d ∧ IsInK f ∧
      SafeReached prog L k' (if c = 0 then ⟨addressOfIndex (entry + w + 1), fp⟩ else ⟨d.limb 0, f.limb 0⟩) := by
  obtain ⟨hfe, hpc⟩ := hf w _ hw
  obtain ⟨k', r, rfl, ⟨c, d, f, hc, hd, hf', hcK, hdK, hfK, rfl⟩, hs⟩ := h.jump hfe hpc
  refine ⟨k', c, d, f, rfl, fun ins' hw' ↦ ?_, hc, hd, hf', hcK, hdK, hfK, hs⟩
  obtain rfl := Option.some.inj (hw.symm.trans hw')
  exact ⟨c, d, f, hc, hd, hf', hcK, hdK, hfK⟩

/-- **A `JUMP` on a zero condition falls through.** -/
theorem step_zero {rd : Core.Reader} (hf : Fetches prog entry code) {w k oc od of : ℕ}
    (hw : code[w]? = some (.jump oc od of)) (h0 : L.read (fp * addressOfIndex oc) = some 0)
    (h : SafeReached prog L k ⟨addressOfIndex (entry + w), fp⟩) :
    ∃ k', k = k' + 1 ∧ OffHolds L rd fp entry code w ∧
      SafeReached prog L k' ⟨addressOfIndex (entry + w + 1), fp⟩ := by
  obtain ⟨k', c, d, f, rfl, hh, hc, -, -, -, -, -, hs⟩ := step_jump hf hw h
  obtain rfl : c = 0 := Option.some.inj (hc.symm.trans h0)
  exact ⟨k', rfl, hh, by simpa using hs⟩

/-- **A `JUMP` on a nonzero condition goes to the registers it reads.** -/
theorem step_taken {rd : Core.Reader} (hf : Fetches prog entry code) {w k oc od of : ℕ}
    (hw : code[w]? = some (.jump oc od of)) {c : E} (hc : L.read (fp * addressOfIndex oc) = some c)
    (hc0 : c ≠ 0) (h : SafeReached prog L k ⟨addressOfIndex (entry + w), fp⟩) :
    ∃ k' d f, k = k' + 1 ∧ OffHolds L rd fp entry code w ∧
      L.read (fp * addressOfIndex od) = some d ∧ L.read (fp * addressOfIndex of) = some f ∧
      IsInK d ∧ IsInK f ∧ SafeReached prog L k' ⟨d.limb 0, f.limb 0⟩ := by
  obtain ⟨k', c', d, f, rfl, hh, hc', hd, hf', -, hdK, hfK, hs⟩ := step_jump hf hw h
  obtain rfl := Option.some.inj (hc'.symm.trans hc)
  exact ⟨k', d, f, rfl, hh, hd, hf', hdK, hfK, by simpa [hc0] using hs⟩

/-- **A taken `JUMP` leaves by any exit kind its target registers satisfy** (`jumpKind_holds`'
argument, the kind read off the facts of the cells instead of the executor's environment). -/
theorem step_kind {rd : Core.Reader} (hf : Fetches prog entry code) {w k oc od of : ℕ}
    (hw : code[w]? = some (.jump oc od of)) {c : E} (hc : L.read (fp * addressOfIndex oc) = some c)
    (hc0 : c ≠ 0) (x : Kind)
    (hx : ∀ d f, L.read (fp * addressOfIndex od) = some d → L.read (fp * addressOfIndex of) = some f →
      IsInK d → IsInK f → x.Regs L fp entry ⟨d.limb 0, f.limb 0⟩)
    (h : SafeReached prog L k ⟨addressOfIndex (entry + w), fp⟩) :
    ∃ k' r, k = k' + 1 ∧ OffHolds L rd fp entry code w ∧ x.Regs L fp entry r ∧ SafeReached prog L k' r := by
  obtain ⟨k', d, f, rfl, hh, hd, hf', hdK, hfK, hs⟩ := step_taken hf hw hc hc0 h
  exact ⟨k', _, rfl, hh, hx d f hd hf' hdK hfK, hs⟩

/-! ### Target registers from the cells' facts -/

/-- A branch inside the function: `fp[od] = g^(entry + t)`, `fp[of] = fp`. -/
theorem regs_next {od of t : ℕ} (hd : CellIs L fp od (.gp (entry + t))) (hf : CellIs L fp of (.fpg 0))
    {d f : E} (hd' : L.read (fp * addressOfIndex od) = some d) (hf' : L.read (fp * addressOfIndex of) = some f) :
    (Kind.next t).Regs L fp entry ⟨d.limb 0, f.limb 0⟩ := by
  unfold CellIs at hd hf
  obtain rfl := Option.some.inj (hd'.symm.trans hd)
  obtain rfl := Option.some.inj (hf'.symm.trans hf)
  simp [Kind.Regs, Sym.val]

/-- A return: `JUMP _ 0 1` reads the frame's return registers. -/
theorem regs_ret {d f : E} (hd' : L.read (fp * addressOfIndex 0) = some d)
    (hf' : L.read (fp * addressOfIndex 1) = some f) : Kind.ret.Regs L fp entry ⟨d.limb 0, f.limb 0⟩ :=
  retRegs_eq_some_iff.mpr ⟨d, f, hd', hf', rfl⟩

/-- A call: `fp[od]` the callee's entry `g^e`, `fp[q]` the callee's frame. -/
theorem regs_call {od q e r : ℕ} (hd : CellIs L fp od (.gp e)) {d f : E}
    (hd' : L.read (fp * addressOfIndex od) = some d) (hf' : L.read (fp * addressOfIndex q) = some f)
    (hfK : IsInK f) : (Kind.call (.gp e) q r).Regs L fp entry ⟨d.limb 0, f.limb 0⟩ := by
  unfold CellIs at hd
  obtain rfl := Option.some.inj (hd'.symm.trans hd)
  exact ⟨f, addressOfIndex e, hf', hfK, rfl, by simp [Sym.val]⟩

/-- **A call's return registers**: `DEREF fp[q]·g^0 ← pc` at pc `pc` and `DEREF fp[q]·g^1 ← fp`
store `(g^(pc + 2), fp)` in the callee's frame, which returns there. -/
theorem call_extra {pc pc' q h0 h1 : ℕ} (hpc : Guest.Holds L pc fp (.deref q 0 h0 .pc))
    (hfp : Guest.Holds L pc' fp (.deref q 1 h1 .fp)) :
    ∃ p, L.read (fp * addressOfIndex q) = some p ∧ IsInK p ∧
      retRegs L (p.limb 0) = some ⟨addressOfIndex (pc + 2), fp⟩ := by
  obtain ⟨p, v3, hp, hpK, h3, hs⟩ := hpc
  obtain ⟨p', v3', hp', hpK', h3', hs'⟩ := hfp
  obtain rfl : p = p' := Option.some.inj (hp.symm.trans hp')
  rw [derefSource_pc] at hs
  rw [derefSource_fp] at hs'
  exact ⟨p, hp, hpK, retRegs_of_ofK hs hs'⟩

end Step

end

end LeanVM.Guest.Local
