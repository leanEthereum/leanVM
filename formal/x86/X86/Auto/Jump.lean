module

public import X86.Auto.Leaf
public import X86.Auto.Cases
public import X86.Auto.BytesOpKit

/-!
# Jump tables: every case's walk decided at once

A function dispatching through a table is walked once per case (`Cases.lean`: `jumpTo`, the case's entry knowing the
tag). `jumpAll` decides every case's walk in one kernel evaluation, each leaf of case `i` passing the case's check
`f i`; `At2H.jumpCase` continues the passing leaves of the case the state is in. A proof then states its leaf rules
once, generic in the case: no walk, step or leaf script per case.

`retOrNo` is the check of a function without loops or calls: each leaf a `ret` (`retOkW`, then the function's own
check `rk` on the leaf) or refuted by the case's conditions `asm` (`condsHit`: a condition the leaf took is the
negation of one the case fixes, as a tag past the table or an index past a byte table). `leafRetOrNo` is its rule.
`condsSub` reads a leaf's conditions as the function's own (a model's checks as the binary's compares), `gtLit` is the
compiler's `ja` against a literal.
-/

namespace X86.Auto

open X86 X86.Sym X86.Cfg

@[expose] public section

/-- A call leaf returns where the cut's walks return. -/
def stopRetOk (A : Cut2H) : Stop → Bool
  | .call _ i => i == A.ret
  | _ => true

/-- The walk from `A`: every leaf passes `f` and returns where `A`'s calls do. -/
def walkOk (code : List Directive) (jumps : List (Nat × Nat)) (stops : List Nat) (A : Cut2H) (f : Leaf → Bool) :
    Bool :=
  match run code jumps stops A.i A.toCut2.S with
  | some lv => lv.all fun lf => stopRetOk A lf.stop && f lf
  | none => false

/-- **Every case's walk**: case `i` from `C i` with the jumps `jt i`, its leaves passing `f i`. -/
def jumpAll {ι : Type} (code : List Directive) (stops : List Nat) (cs : List ι) (jt : ι → List (Nat × Nat))
    (C : ι → Cut2H) (f : ι → Leaf → Bool) : Bool :=
  cs.all fun i => walkOk code (jt i) stops (C i) (f i)

/-- A condition among `cs` is the negation of one in `asm`. -/
def condsHit (asm cs : List (SBool × Bool)) : Bool := cs.any fun p => asm.contains (p.1, !p.2)

/-- Every condition of `as` is among `cs`. -/
def condsSub (as cs : List (SBool × Bool)) : Bool := as.all cs.contains

/-- A `ret` leaf passing `retOkW` and `rk`, or a leaf refuted by `asm`. -/
def retOrNo (fsz : Nat) (A : Cut2H) (ws : List Nat) (asm : List (SBool × Bool)) (rk : Leaf → Bool) (lf : Leaf) :
    Bool :=
  condsHit asm lf.conds || match lf.stop with
    | .ret a => retOkW fsz A lf.S a ws && rk lf
    | _ => false

/-- The compiler's `ja` against a literal: neither below nor equal. -/
def gtLit (w : Width) (x : Sym) (c : Nat) : SBool :=
  (SBool.cmp .ult w x (.lit c)).not.and (SBool.cmp .eq w x (.lit c)).not

/-- A jump table's words, region `r` at its label: entry `j` the label `tgts[j]`. -/
def tableWords (r : Nat) (tgts : List Label) : List Write :=
  (List.range tgts.length).map fun j => ⟨r, 8 * j, 8, .label (tgts.getD j "")⟩

/-- **A case's entry**: `Cut2.entry` with its walk's call return under the case's jumps (`retOf`). -/
def caseEntry (code : List Directive) (jt : List (Nat × Nat)) (stops : List Nat) (fsz : Nat) (rest : List (Nat × Nat))
    (labs : List (Label × Nat)) (lw : List Write) : Cut2H :=
  { toCut2 := Cut2.entry fsz rest labs lw (retOf code jt stops { toCut2 := Cut2.entry fsz rest labs lw }) }

section
variable [Labels] {env : Env}

theorem condsOk_of_mem {cs : List (SBool × Bool)} (h : CondsOk env cs) {p : SBool × Bool} (hp : p ∈ cs) :
    p.1.eval env = p.2 :=
  mem_of_allOf h hp

theorem condsHit_false {asm cs : List (SBool × Bool)} (h : condsHit asm cs = true) (ha : CondsOk env asm)
    (hc : CondsOk env cs) : False := by
  obtain ⟨p, hp, hq⟩ := List.any_eq_true.mp h
  have h1 := condsOk_of_mem hc hp
  have h2 := condsOk_of_mem ha (List.contains_iff_mem.mp hq)
  rw [h1] at h2
  cases p.2 <;> simp at h2

theorem condsSub_ok {as cs : List (SBool × Bool)} (h : condsSub as cs = true) (hc : CondsOk env cs) :
    CondsOk env as :=
  allOf_of_forall fun p hp => condsOk_of_mem hc (List.contains_iff_mem.mp (List.all_eq_true.mp h p hp))

omit [Labels] in
theorem low_ofNat_toNat {w : Width} (hw : w = .W32 ∨ w = .W64) {a : Nat} (ha : a < 2 ^ 32) :
    (low w (BitVec.ofNat 64 a)).toNat = a := by
  rcases hw with rfl | rfl <;> simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits] <;> omega

omit [Labels] in
theorem cmpLit_ult {w : Width} (hw : w = .W32 ∨ w = .W64) {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    CmpOp.apply .ult w (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, BitVec.ult, low_ofNat_toNat hw ha, low_ofNat_toNat hw hb]

omit [Labels] in
theorem cmpLit_eq {w : Width} (hw : w = .W32 ∨ w = .W64) {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    CmpOp.apply .eq w (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply]
  by_cases h : a = b
  · subst h
    simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    exact fun e => h ((low_ofNat_toNat hw ha).symm.trans ((congrArg BitVec.toNat e).trans (low_ofNat_toNat hw hb)))

/-- **`ja` against a literal**, over a value below `2 ^ 32`. -/
theorem gtLit_eval {w : Width} (hw : w = .W32 ∨ w = .W64) {x : Sym} {n c : Nat}
    (hx : x.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 32) (hc : c < 2 ^ 32) :
    (gtLit w x c).eval env = decide (c < n) := by
  simp only [gtLit, SBool.eval, Sym.eval, hx, cmpLit_ult hw hn hc, cmpLit_eq hw hn hc]
  by_cases h : n < c
  · simp [h, show ¬ c < n by omega]
  · by_cases e : n = c
    · simp [e]
    · simp [h, e, show c < n by omega]

/-- **A jump table's bytes at a case's entry** (`At2.entry2`'s known words), from its words in memory. -/
theorem tableWords_get {d : DataMem} {r : Nat} {tgts : List Label} {T : BitVec 64} (hb : env.base r = T)
    (hm : Mapped d T (8 * tgts.length))
    (h : ∀ j < tgts.length, word d (T + BitVec.ofNat 64 (8 * j)) = (Labels.label (tgts.getD j "")).toBitVec) :
    ∀ w ∈ tableWords r tgts, ∀ i < w.n, d.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval env) i) := by
  intro w hw i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
  rw [List.mem_range] at hj
  show d.get? (env.base r + BitVec.ofNat 64 (8 * j + i)) =
    some (byteOf (Labels.label (tgts.getD j "")).toBitVec i)
  rw [hb, ← addr_add]
  exact get_of_wordN (fun q hq => by rw [addr_add]; exact hm _ (by omega)) (by decide) (h j hj) hi

/-- `x < c` as a compare against a literal, over a value below `2 ^ 32`. -/
theorem ultLit_eval {w : Width} (hw : w = .W32 ∨ w = .W64) {x : Sym} {n c : Nat}
    (hx : x.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 32) (hc : c < 2 ^ 32) :
    (SBool.cmp .ult w x (.lit c)).eval env = decide (n < c) := by
  simp only [SBool.eval, Sym.eval, hx, cmpLit_ult hw hn hc]

end

section
variable [XHostV] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A : Cut2H}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A walk whose leaves pass a decided check**, each passing leaf continued. -/
theorem At2H.walkOk {code : List Directive} {jt : List (Nat × Nat)} {stops : List Nat} (hp : Placed code k)
    (hA : At2H k m0 fsz O A P g st) {f : Leaf → Bool} (hw : walkOk code jt stops A f = true)
    {R : MachineState → Prop}
    (cont : ∀ lf, f lf = true → ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (stepX) R st') :
    Eventually (stepX) R st := by
  unfold X86.Auto.walkOk at hw
  split at hw
  · rename_i lv hr
    have hall := List.all_eq_true.mp hw
    refine At2H.walk hp hA hr (allOf_of_forall fun lf hl => ?_)
      (allOf_of_forall fun lf hl => cont lf (Bool.and_eq_true _ _ ▸ hall lf hl).2)
    have h := (Bool.and_eq_true _ _ ▸ hall lf hl).1
    obtain ⟨cs, S, s⟩ := lf
    cases s with
    | call l i =>
      simp only [stopRetOk, beq_iff_eq] at h
      subst h
      rfl
    | _ => trivial
  · cases hw

/-- **Case `i` of a jump table**: the state at case `i`'s entry, `i` among the decided cases. -/
theorem At2H.jumpCase {ι : Type} {code : List Directive} {stops : List Nat} {cs : List ι}
    {jt : ι → List (Nat × Nat)} {C : ι → Cut2H} {f : ι → Leaf → Bool} (hp : Placed code k)
    (hall : jumpAll code stops cs jt C f = true) {i : ι} (hi : i ∈ cs) (hA : At2H k m0 fsz O (C i) P g st)
    {R : MachineState → Prop}
    (cont : ∀ lf, f i lf = true → ∀ st', lf.Holds ((C i).envAt k g st.data) k st' → Eventually (stepX) R st') :
    Eventually (stepX) R st :=
  At2H.walkOk hp hA (List.all_eq_true.mp hall i hi) cont

/-- **A leaf of `retOrNo`**: refuted by the case's conditions `asm`, or a `ret` (`leafRetW`) passing `rk`. -/
theorem leafRetOrNo (hA : At2H k m0 fsz O A P g st) {ws : List Nat} {asm : List (SBool × Bool)}
    (hasm : CondsOk (A.envAt k g st.data) asm) {rk : Leaf → Bool} {lf : Leaf}
    (h : retOrNo fsz A ws asm rk lf = true) {Q : MachineState → Prop}
    (hQ : rk lf = true → ∀ st', Match (A.envAt k g st.data) lf.S st'.data →
      CondsOk (A.envAt k g st.data) lf.conds → st'.pc = X86.retOf m0 → rspOf st'.data = rspOf m0 + 8#64 →
      Saved m0 st'.data → SameOutside m0.dmem st'.data.dmem (fun a => Foot m0 fsz O (A.H k g st.data) a ∨
        ∃ r ∈ ws, ∃ b n, (A.regions g)[r]? = some (b, n) ∧ InRange b n a) → Q st') :
    ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (stepX) Q st' := by
  intro st' hl
  unfold retOrNo at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact (condsHit_false h hasm hl.2.1).elim
  · obtain ⟨cs, S, s⟩ := lf
    cases s with
    | ret a =>
      simp only [Bool.and_eq_true] at h
      exact leafRetW hA h.1 (fun st' hm hc h1 h2 h3 h4 => hQ h.2 st' hm hc h1 h2 h3 h4) st' hl
    | _ => simp at h

end

end

end X86.Auto
