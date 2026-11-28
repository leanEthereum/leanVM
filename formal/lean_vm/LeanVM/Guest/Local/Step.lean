/-
  LeanVM.Guest.Local.Step

  One instruction of a compiled function against the run, at a code offset: what holds when the
  run passes it and where the run goes on, for the local soundness walk.
-/

module

public import LeanVM.Guest.Exec

/-!
# Stepping at a code offset

The local soundness walk (`Local/Check.lean`) follows the run of the machine through a compiled
function's code by offsets, not by the executor's segments. At offset `w`, with `SafeReached k`
at `(g^(entry + w), fp)`:

* a plain instruction (not a `JUMP`) holds (`InsHolds`) and the run goes on at `w + 1` with
  `k - 1` steps left (`step_plain`);
* a `JUMP` reads three words of `K` and the run goes on at `w + 1` if the condition is `0`, at
  the registers it reads otherwise (`step_jump`); so a `JUMP` whose condition is known to be `0`
  falls through (`step_zero`), and one whose condition is known nonzero goes where its target
  registers say (`step_taken`), which the walk reads off the facts of the cells (`CellIs`): a
  branch inside the function (`regs_next`), a return (`regs_ret`), a call (`regs_call`, with the
  callee's return registers stored by the `DEREF`s before the jump, `call_extra`), or, in the
  executor's vocabulary, any `Kind` (`step_kind`).

`OffHolds w` is what the run passing `w` establishes about the final memory: since memory is
write-once, it holds forever after (the walk's `PathHolds`).
-/

namespace LeanVM.Guest.Local

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec

@[expose] public section

section Defs

variable {κ : ℕ} (L : MemoryImage κ) (fp : K)

/-- What an instruction at pc `pc` checks when the run passes it: a `JUMP`'s cells are words of
`K` (`Atom.jump`), any other instruction `Holds`. -/
def InsHolds (pc : ℕ) : OffsetInstruction → Prop
  | .jump oc od of => (Exec.Atom.jump oc od of).Holds L fp
  | .xor a b c => Guest.Holds L pc fp (.xor a b c)
  | .mul a b c => Guest.Holds L pc fp (.mul a b c)
  | .set o k0 k1 => Guest.Holds L pc fp (.set o k0 k1)
  | .deref o1 o2 o3 m => Guest.Holds L pc fp (.deref o1 o2 o3 m)
  | .keccak m0 m1 m2 m3 tail b8 cap out iO oO oC =>
    Guest.Holds L pc fp (.keccak m0 m1 m2 m3 tail b8 cap out iO oO oC)

/-- What offset `w` of a function at `entry` with code `code` checks when the run passes it. -/
def OffHolds (entry : ℕ) (code : List OffsetInstruction) (w : ℕ) : Prop :=
  ∀ ins, code[w]? = some ins → InsHolds L fp (entry + w) ins

/-- **A cell's known word**: `fp[o]` is the word `s` denotes (`Sym.val`). -/
def CellIs (o : ℕ) (s : Sym) : Prop := L.read (fp * addressOfIndex o) = some (s.val fp)

end Defs

section Lemmas

variable {κ : ℕ} {L : MemoryImage κ} {fp : K}

theorem insHolds_of_nonJump {pc : ℕ} {ins : OffsetInstruction} (hj : ins.isJump = false)
    (h : Guest.Holds L pc fp ins) : InsHolds L fp pc ins := by
  cases ins with
  | jump => simp [OffsetInstruction.isJump] at hj
  | _ => exact h

theorem holds_of_insHolds {pc : ℕ} {ins : OffsetInstruction} (hj : ins.isJump = false)
    (h : InsHolds L fp pc ins) : Guest.Holds L pc fp ins := by
  cases ins with
  | jump => simp [OffsetInstruction.isJump] at hj
  | _ => exact h

/-- A one-entry environment of a known cell holds. -/
theorem envHolds_single {o : ℕ} {s : Sym} (h : CellIs L fp o s) :
    EnvHolds L fp ((Trie.nil : Trie Sym).set s envDepth o) :=
  EnvHolds.nil.set h

theorem CellIs.of_env {env : Trie Sym} (h : EnvHolds L fp env) {o : ℕ} {s : Sym} (hs : env.get o = some s) :
    CellIs L fp o s :=
  h o s hs

/-- A `SET` that ran, of an immediate the powers name. -/
theorem CellIs.of_set {F : Facts} (hp : F.pows.Ok) {pc o k0 k1 : ℕ} {s : Sym}
    (hh : Guest.Holds L pc fp (.set o k0 k1)) (hs : F.symOf k0 k1 = some s) : CellIs L fp o s := by
  show L.read _ = _
  rw [← symOf_val hp hs fp]
  exact hh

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

variable {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ} {fp : K} {entry : ℕ}
  {code : List OffsetInstruction}

/-- **A plain offset**: it holds, and the run goes on at the next one with a step fewer. -/
theorem step_plain (hf : Fetches prog entry code) {w k : ℕ} {ins : OffsetInstruction}
    (hw : code[w]? = some ins) (hj : ins.isJump = false)
    (h : SafeReached prog L k ⟨addressOfIndex (entry + w), fp⟩) :
    ∃ k', k = k' + 1 ∧ OffHolds L fp entry code w ∧
      SafeReached prog L k' ⟨addressOfIndex (entry + w + 1), fp⟩ := by
  obtain ⟨hfe, hpc⟩ := hf w ins hw
  obtain ⟨k', rfl, hh, hs⟩ := h.fallThrough hfe hpc hj
  refine ⟨k', rfl, fun ins' hw' ↦ ?_, hs⟩
  obtain rfl := Option.some.inj (hw.symm.trans hw')
  exact insHolds_of_nonJump hj hh

/-- **A straight run of plain offsets**: from `a`, `n` offsets without a `JUMP` hold, and the run
goes on at `a + n` with `n` steps fewer. -/
theorem step_straight (hf : Fetches prog entry code) {a : ℕ} :
    ∀ (n : ℕ) {k : ℕ}, (∀ i < n, ∃ ins, code[a + i]? = some ins ∧ ins.isJump = false) →
      SafeReached prog L k ⟨addressOfIndex (entry + a), fp⟩ →
      ∃ k', k = k' + n ∧ (∀ i < n, OffHolds L fp entry code (a + i)) ∧
        SafeReached prog L k' ⟨addressOfIndex (entry + (a + n)), fp⟩
  | 0, k, _, h => ⟨k, rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero _), h⟩
  | n + 1, k, hp, h => by
    obtain ⟨k1, rfl, hh, hs⟩ := step_straight hf n (fun i hi ↦ hp i (by omega)) h
    obtain ⟨ins, hw, hj⟩ := hp n (by omega)
    obtain ⟨k2, rfl, hh2, hs2⟩ := step_plain hf hw hj hs
    refine ⟨k2, by omega, fun i hi ↦ ?_, by simpa [Nat.add_assoc] using hs2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact hh i hi
    · exact hh2

/-- **A `JUMP` offset**: it holds, and the run goes on at the next offset if its condition is
`0`, at the registers it reads otherwise. -/
theorem step_jump (hf : Fetches prog entry code) {w k oc od of : ℕ}
    (hw : code[w]? = some (.jump oc od of))
    (h : SafeReached prog L k ⟨addressOfIndex (entry + w), fp⟩) :
    ∃ k' c d f, k = k' + 1 ∧ OffHolds L fp entry code w ∧
      L.read (fp * addressOfIndex oc) = some c ∧ L.read (fp * addressOfIndex od) = some d ∧
      L.read (fp * addressOfIndex of) = some f ∧ IsInK c ∧ IsInK d ∧ IsInK f ∧
      SafeReached prog L k' (if c = 0 then ⟨addressOfIndex (entry + w + 1), fp⟩ else ⟨d.limb 0, f.limb 0⟩) := by
  obtain ⟨hfe, hpc⟩ := hf w _ hw
  obtain ⟨k', r, rfl, ⟨c, d, f, hc, hd, hf', hcK, hdK, hfK, rfl⟩, hs⟩ := h.jump hfe hpc
  refine ⟨k', c, d, f, rfl, fun ins' hw' ↦ ?_, hc, hd, hf', hcK, hdK, hfK, hs⟩
  obtain rfl := Option.some.inj (hw.symm.trans hw')
  exact ⟨c, d, f, hc, hd, hf', hcK, hdK, hfK⟩

/-- **A `JUMP` on a zero condition falls through.** -/
theorem step_zero (hf : Fetches prog entry code) {w k oc od of : ℕ}
    (hw : code[w]? = some (.jump oc od of)) (h0 : L.read (fp * addressOfIndex oc) = some 0)
    (h : SafeReached prog L k ⟨addressOfIndex (entry + w), fp⟩) :
    ∃ k', k = k' + 1 ∧ OffHolds L fp entry code w ∧
      SafeReached prog L k' ⟨addressOfIndex (entry + w + 1), fp⟩ := by
  obtain ⟨k', c, d, f, rfl, hh, hc, -, -, -, -, -, hs⟩ := step_jump hf hw h
  obtain rfl : c = 0 := Option.some.inj (hc.symm.trans h0)
  exact ⟨k', rfl, hh, by simpa using hs⟩

/-- **A `JUMP` on a nonzero condition goes to the registers it reads.** -/
theorem step_taken (hf : Fetches prog entry code) {w k oc od of : ℕ}
    (hw : code[w]? = some (.jump oc od of)) {c : E} (hc : L.read (fp * addressOfIndex oc) = some c)
    (hc0 : c ≠ 0) (h : SafeReached prog L k ⟨addressOfIndex (entry + w), fp⟩) :
    ∃ k' d f, k = k' + 1 ∧ OffHolds L fp entry code w ∧
      L.read (fp * addressOfIndex od) = some d ∧ L.read (fp * addressOfIndex of) = some f ∧
      IsInK d ∧ IsInK f ∧ SafeReached prog L k' ⟨d.limb 0, f.limb 0⟩ := by
  obtain ⟨k', c', d, f, rfl, hh, hc', hd, hf', -, hdK, hfK, hs⟩ := step_jump hf hw h
  obtain rfl := Option.some.inj (hc'.symm.trans hc)
  exact ⟨k', d, f, rfl, hh, hd, hf', hdK, hfK, by simpa [hc0] using hs⟩

/-- **A taken `JUMP` leaves by any exit kind its target registers satisfy** (`jumpKind_holds`'
argument, the kind read off the facts of the cells instead of the executor's environment). -/
theorem step_kind (hf : Fetches prog entry code) {w k oc od of : ℕ}
    (hw : code[w]? = some (.jump oc od of)) {c : E} (hc : L.read (fp * addressOfIndex oc) = some c)
    (hc0 : c ≠ 0) (x : Kind)
    (hx : ∀ d f, L.read (fp * addressOfIndex od) = some d → L.read (fp * addressOfIndex of) = some f →
      IsInK d → IsInK f → x.Regs L fp entry ⟨d.limb 0, f.limb 0⟩)
    (h : SafeReached prog L k ⟨addressOfIndex (entry + w), fp⟩) :
    ∃ k' r, k = k' + 1 ∧ OffHolds L fp entry code w ∧ x.Regs L fp entry r ∧ SafeReached prog L k' r := by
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

/-- `main`'s branch inside the function: `fp = 1`, so `fp[of] = g^0` is the frame. -/
theorem regs_next_one (hfp : fp = 1) {od of t : ℕ} (hd : CellIs L fp od (.gp (entry + t)))
    (hf : CellIs L fp of (.gp 0)) {d f : E} (hd' : L.read (fp * addressOfIndex od) = some d)
    (hf' : L.read (fp * addressOfIndex of) = some f) :
    (Kind.next t).Regs L fp entry ⟨d.limb 0, f.limb 0⟩ := by
  refine regs_next hd ?_ hd' hf'
  unfold CellIs at hf ⊢
  rw [hf]; simp [Sym.val, hfp]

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

theorem call_extra_kind {pc pc' q h0 h1 : ℕ} {t : Tgt} (hpc : Guest.Holds L pc fp (.deref q 0 h0 .pc))
    (hfp : Guest.Holds L pc' fp (.deref q 1 h1 .fp)) : (Kind.call t q (pc + 2)).Extra L fp := by
  obtain ⟨p, hp, -, hr⟩ := call_extra hpc hfp
  exact ⟨p, hp, hr⟩

end Step

end

end LeanVM.Guest.Local
