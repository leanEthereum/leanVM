module

public import X86.Sym.Facts
public import X86.Spec.Frame
public import X86.Sym.Walk

/-!
# A pilot's kit

What every pilot needs and used to restate: a frame below RSP (`below_*`), a region pointer at offset 0 (`ptr0`),
bytes kept by a frame (`SameOutside.bytesOf`), a byte apart from a range (`Apart.notIn0`), a literal's equality test
(`bv_beq_ofNat`), a callee's contract at its entry label (`Spec.at_entry`), a decided check split into named facts
(`ok_split`), and a walk's leaves printed for a first look (`probe`).
-/

namespace X86

open X86.Sym

@[expose] public section

/-! ## A frame below RSP: `x - c` with `c ≤ x` -/

theorem below_add (x : BitVec 64) (c : Nat) : x - BitVec.ofNat 64 c + BitVec.ofNat 64 c = x := BitVec.sub_add_cancel _ _

theorem toNat_below {x : BitVec 64} {c : Nat} (h : c ≤ x.toNat) : (x - BitVec.ofNat 64 c).toNat = x.toNat - c := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := x.isLt
  omega

/-- An offset into a frame below RSP, as a number. -/
theorem toNat_below_add {x : BitVec 64} {c o : Nat} (h : c ≤ x.toNat) (ho : o ≤ c) :
    (x - BitVec.ofNat 64 c + BitVec.ofNat 64 o).toNat = x.toNat - c + o := by
  rw [BitVec.toNat_add, toNat_below h, BitVec.toNat_ofNat]
  have := x.isLt
  omega

/-! ## Regions and bytes -/

/-- A region pointer at offset 0 is its base. -/
theorem ptr0 [Labels] {env : Env} {r : Nat} {b : BitVec 64} {sz : Nat} (h : env.regions[r]? = some (b, sz)) :
    (Sym.ptr r 0).eval env = b :=
  (eval_ptr h 0).trans (BitVec.add_zero _)

/-- Bytes a frame misses are kept. -/
theorem SameOutside.bytesOf {d d' : DataMem} {R : BitVec 64 → Prop} (hf : SameOutside d d' R) {a : BitVec 64}
    {n : Nat} (hR : ∀ i < n, ¬R (a + BitVec.ofNat 64 i)) : X86.bytesOf d' a n = X86.bytesOf d a n := by
  unfold X86.bytesOf
  exact List.map_congr_left fun i hi => by rw [hf _ (hR i (List.mem_range.mp hi))]

/-- A byte of a range apart from another is not in that other range, nor in a part of it (no offset). -/
theorem Apart.notIn0 {a b : BitVec 64} {N n n' : Nat} (h : Apart a N b n') (ha : NoWrap a N) (hb : NoWrap b n')
    {j : Nat} (hn : n ≤ N) (hj : j < n') : ¬InRange a n (b + BitVec.ofNat 64 j) := by
  have := h.notIn ha hb (o := 0) (w := n') (j := j) hn (by omega) hj
  rwa [BitVec.add_zero] at this

/-- A literal's equality test, as numbers. -/
theorem bv_beq_ofNat {x : Nat} (hx : x < 2 ^ 64) (y : BitVec 64) :
    (BitVec.ofNat 64 x == y) = decide (x = y.toNat) := by
  rcases h : decide (x = y.toNat) with _ | _
  · simp only [decide_eq_false_iff_not] at h
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro he
    exact h (by rw [← he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx])
  · simp only [decide_eq_true_eq] at h
    simp only [beq_iff_eq]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, h])

/-- **A walk's frame in one region, by ranges**: its writes, all in region `r`, miss every byte outside the ranges
`(lo, hi)` of `lim`; a caller's frame follows by `.mono` over `lim`'s members. -/
theorem Match.sameOutside_lim [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) (hwf : env.WF)
    {lim : List (Nat × Nat × Nat)} (h : writesWithin S lim = true) {r : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hnw : NoWrap b sz)
    (hlim : lim.all (fun p => p.1 == r && decide (p.2.2 ≤ sz)) = true) :
    SameOutside env.mem0 m.dmem (fun a => ∃ p ∈ lim, InRange (b + BitVec.ofNat 64 p.2.1) (p.2.2 - p.2.1) a) := by
  refine (hm.sameOutside_within hwf h).mono fun a ⟨p, hp, b', sz', hbq, h1, h2⟩ => ?_
  have hq := List.all_eq_true.mp hlim p hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
  obtain ⟨hr, hle⟩ := hq
  rw [hr, hb, Option.some.injEq, Prod.mk.injEq] at hbq
  obtain ⟨rfl, -⟩ := hbq
  unfold NoWrap at hnw
  refine ⟨p, hp, ?_⟩
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-! ## Contracts at entries -/

/-- A placed callee's contract at its entry label: `Spec.at_entry (F.placed h) F.entry_at (thm h)` in `Program.lean`. -/
theorem Spec.at_entry [XHostV] {F : List Directive} {k : Nat} {l : Label} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (hp : Placed F k) (he : F[0]? = some (.label l))
    (h : Spec (Host.addrOf k) P Q) : Spec (Labels.label l) P Q := by
  rw [hp.label he, Nat.add_zero]
  exact h

end

/-! ## A decided check, split -/

open Lean Elab Tactic in
/-- `ok_split t with h₁ … hₙ`: the decided check `t` (`(c₁ && … && cₙ) = true`, a `==` in each) as named facts
`h₁ : c₁`, …, `hₙ : cₙ`, left to right, without counting brackets. -/
elab "ok_split " t:term " with " xs:(ppSpace colGt ident)+ : tactic => do
  let h := mkIdent `ok_split_h
  evalTactic (← `(tactic| have $h:ident := $t))
  evalTactic (← `(tactic| simp only [Bool.and_eq_true, beq_iff_eq] at $h:ident))
  let n := xs.size
  for i in [0:n - 1] do
    let x := xs[n - 1 - i]!
    evalTactic (← `(tactic| obtain ⟨$h:ident, $x:ident⟩ := $h:ident))
  evalTactic (← `(tactic| have $(xs[0]!):ident := $h:ident))
  evalTactic (← `(tactic| clear $h:ident))

/-! ## A first look at a walk -/

namespace Sym

@[expose] public section

/-- The general-purpose registers, for `probe`. -/
def gprs : List Reg64 :=
  [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .rsp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- A walk's leaves in `walk_then`'s order: each one's stop, its state's name in `sym_walk`'s numbering (`S0`, `S1`,
...), its conditions (newest first, as `hc.1`, `hc.2.1`, ...), the registers it changed, its writes and regions.
`#eval IO.println (probe (run code jumps cuts i S))` in a scratch file; `#eval` of a `sym_walk` name crashes. -/
def probe (r : Option (List Leaf)) (regs : List Reg64 := gprs) : String :=
  match r with
  | none => "the walk failed (none)"
  | some lfs =>
    let states := lfs.foldl (fun acc lf => if acc.contains lf.S then acc else acc ++ [lf.S]) ([] : List SState)
    let one := fun (i : Nat) (lf : Leaf) =>
      let stop := match lf.stop with
        | .at j => s!"at {j}" | .call l j => s!"call {l} (back at {j})" | .ret a => s!"ret to {repr a}"
        | .out l => s!"out to {l}" | .stuck j => s!"stuck at {j}"
      let changed := regs.filterMap fun q => match lf.S.reg q with
        | some s => if s == .reg q then none else some s!"    {repr q} := {repr s}"
        | none => some s!"    {repr q} unknown"
      s!"leaf {i}: {stop}, state S{states.idxOf lf.S}\n  conds: {repr lf.conds}\n  regs:\n" ++
        "\n".intercalate changed ++ s!"\n  writes: {repr lf.S.mem}\n  regions: {lf.S.regions}"
    "\n".intercalate ((List.range lfs.length).zip lfs |>.map fun (i, lf) => one i lf)

end

end Sym

end X86
