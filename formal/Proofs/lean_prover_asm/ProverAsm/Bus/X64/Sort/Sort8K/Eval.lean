module

public import ProverAsm.Bus.X64.Sort.Sort8K.Sem
public import ProverAsm.Bus.X64.Coarsen.Facts
public import ProverAsm.Commit.X64.Merkle.Eval
public meta import Lean.Elab.Tactic

/-!
# Evaluating a `sort8_stable` monomorph's edges

What both monomorphs' `Sem` (`Sort8K.UUSem`, `Sort8K.RangeSem`) prove their edges by: a comparison as the code's
byte (`bitv`), an element's words as `elAt` has them, a copy of an element from its two writes (`copyW_of`, the
writes by `wrOk`), `sort4_stable`'s picks (`sigB_of`), and the tactics both use: `sort8_word` (an element's word),
`sort8_val` (a write's value), `sort8_wr` (a write the walk makes), `sort8_offs` (an offset in `v`),
`sort8_ghosts` (the merge's pointers), `sort8_aliases` (a merge cut's aliases) and `sort8_bits` (an equation of
offsets on each value of two comparisons).
-/

namespace ProverAsm.Bus.X64.Sort.Sort8K

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Bus.X64.Coarsen (add64 sub64)

@[expose] public section

/-- A comparison as the code's byte: `1` or `0`. -/
def bitv (p : Bool) : BitVec 64 := if p then BitVec.ofNat 64 1 else BitVec.ofNat 64 0

/-! ## Elements -/

theorem elAt_lt (E : Env) (r o : Nat) : (elAt E r o).1 < 2 ^ 64 ∧ (elAt E r o).2 < 2 ^ 64 :=
  ⟨BitVec.isLt _, BitVec.isLt _⟩

theorem load_fst (E : Env) (r o : Nat) : E.load r o 8 = BitVec.ofNat 64 (elAt E r o).1 := by
  simp [elAt]

theorem load_snd (E : Env) (r o : Nat) : E.load r (o + 8) 8 = BitVec.ofNat 64 (elAt E r o).2 := by
  simp [elAt]

/-- **A copy of an element**: its two words' writes, each the value of the source's word. -/
theorem copyW_of {S : SState} {r o : Nat} {src : Env → Nat × Nat} {v0 v1 : Sym}
    (h0 : ∀ t < 8, findWrite r (o + t) S.mem = some (v0, t))
    (h1 : ∀ t < 8, findWrite r (o + 8 + t) S.mem = some (v1, t))
    (e0 : ∀ [Kraken.Labels] (E : Env), v0.eval E = E.load (src E).1 (src E).2 8)
    (e1 : ∀ [Kraken.Labels] (E : Env), v1.eval E = E.load (src E).1 ((src E).2 + 8) 8) : CopyW S r o src := by
  intro w hw
  match w, hw with
  | 0, _ => exact ⟨v0, h0, e0⟩
  | 1, _ => exact ⟨v1, h1, e1⟩

theorem load_congr {E : Env} {r a b n : Nat} (h : a = b) : E.load r a n = E.load r b n := h ▸ rfl

/-- The 8-byte writes `ws` (offset, value) to region `r`, as `findWrite` finds them. -/
def wrOk (r : Nat) (S : SState) (ws : List (Nat × Sym)) : Bool :=
  ws.all fun q => (List.range 8).all fun t => findWrite r (q.1 + t) S.mem == some (q.2, t)

theorem wrOk_at {r : Nat} {S : SState} {ws : List (Nat × Sym)} (h : wrOk r S ws = true) {o : Nat} {v : Sym}
    (hq : (o, v) ∈ ws) : ∀ t < 8, findWrite r (o + t) S.mem = some (v, t) := by
  intro t ht
  have := List.all_eq_true.mp h _ hq
  simpa using List.all_eq_true.mp this t (List.mem_range.mpr ht)

/-- A flag's byte set in a register's low byte, tested: the flag. -/
theorem tst_merge [Kraken.Labels] {E : Env} {x : Sym} {c : SBool} :
    (SBool.not (.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 x (.ite c (.lit 1) (.lit 0)))
      (.bin .merge .W8 x (.ite c (.lit 1) (.lit 0)))) (.lit 0))).eval E = c.eval E := by
  cases h : c.eval E <;>
    simp only [SBool.eval, Sym.eval, h, BinOp.apply, CmpOp.apply, ProverAsm.Commit.X64.Merkle.low8_replaceLow,
      Bool.false_eq_true,
      ↓reduceIte] <;> decide

/-! ## Ghosts -/

theorem gOf_head [Kraken.Labels] {E : Env} {j : Nat} {s : Sym} {σ : List (Nat × Sym)} :
    gOf ((j, s) :: σ) E j = s.eval E := by
  simp [gOf, sv, List.lookup]

theorem gOf_tail [Kraken.Labels] {E : Env} {i j : Nat} {s : Sym} {σ : List (Nat × Sym)} (h : i ≠ j) :
    gOf ((i, s) :: σ) E j = gOf σ E j := by
  have : (j == i) = false := beq_false_of_ne (Ne.symm h)
  simp only [gOf, sv, List.lookup, this]

theorem gOf_nil [Kraken.Labels] {E : Env} {j : Nat} : gOf [] E j = E.vars j := rfl

/-! ## The cuts' environments -/

section
variable {s : Shape} {g : Nat → BitVec 64} {d : MachineData} {ret : BitVec 64}

theorem env_vars {c : Cut} {j : Nat} : (c.env g d ret).vars j = g j := rfl

theorem b2_base3 : ((b2 s).toCut.env g d ret).base 3 = g 3 := rfl
theorem cm_base2 {j : Nat} : ((cm s j).toCut.env g d ret).base 2 = g 3 := rfl
theorem cm_base3 {j : Nat} : ((cm s j).toCut.env g d ret).base 3 = g 26 := rfl
theorem cm_base4 {j : Nat} : ((cm s j).toCut.env g d ret).base 4 = g 27 := rfl
theorem cm_base5 {j : Nat} : ((cm s j).toCut.env g d ret).base 5 = g 28 := rfl
theorem cm_base6 {j : Nat} : ((cm s j).toCut.env g d ret).base 6 = g 29 := rfl

end

/-! ## Offsets -/

/-- An offset of one of two addresses. -/
theorem sub_ite [Kraken.Labels] {E : Env} {c : SBool} {p : Bool} {a b q : Sym} {X Y : BitVec 64}
    (hc : c.eval E = p) (ha : (Sym.bin .sub .W64 a q).eval E = X) (hb : (Sym.bin .sub .W64 b q).eval E = Y) :
    (Sym.bin .sub .W64 (.ite c a b) q).eval E = if p then X else Y := by
  cases p
  · simp only [Sym.eval, hc, Bool.false_eq_true, ↓reduceIte]; exact hb
  · simp only [Sym.eval, hc, ↓reduceIte]; exact ha

/-- A test of a negated comparison, as the test of the comparison. -/
theorem ite_bnot {α : Type} (b : Bool) (x y : α) : (if (!b) = true then x else y) = if b = true then y else x := by
  cases b <;> rfl

/-! ## `sort4_stable`'s picks -/

/-- The ghosts of the edge into `cb`: the offsets in `v` of `sort4_stable`'s picks from `a`, `b`, `c`, `d`, under
`c3` (`p3`), `c4` (`p4`) and `!c4` (`n4`) as the code tests them. -/
def σBOf (p3 p4 n4 : SBool) (A B C D : Sym) : List (Nat × Sym) :=
  [(22, .bin .sub .W64 (.ite p3 C A) (.ptr 1 0)), (23, .bin .sub .W64 (.ite n4 D B) (.ptr 1 0)),
    (24, .bin .sub .W64 (.ite p3 A (.ite p4 C B)) (.ptr 1 0)),
    (25, .bin .sub .W64 (.ite p4 D (.ite p3 B C)) (.ptr 1 0))]

/-- **`sort4_stable`'s picks.** -/
theorem sigB_of [Kraken.Labels] {lt : Nat × Nat → Nat × Nat → Bool} {E : Env} {i0 : Nat} {p3 p4 n4 : SBool}
    {A B C D : Sym} (h3 : p3.eval E = c3E lt E i0) (h4 : p4.eval E = c4E lt E i0) (hn : n4.eval E = !c4E lt E i0)
    (hA : (Sym.bin .sub .W64 A (.ptr 1 0)).eval E = oA E i0) (hB : (Sym.bin .sub .W64 B (.ptr 1 0)).eval E = oB E i0)
    (hC : (Sym.bin .sub .W64 C (.ptr 1 0)).eval E = oC E i0) (hD : (Sym.bin .sub .W64 D (.ptr 1 0)).eval E = oD E i0) :
    SigB lt (σBOf p3 p4 n4 A B C D) E i0 := by
  refine ⟨sub_ite h3 hC hA, ?_, sub_ite h3 hA (sub_ite h4 hC hB), sub_ite h4 hD (sub_ite h3 hB hC)⟩
  rw [show gOf (σBOf p3 p4 n4 A B C D) E 23 = (Sym.bin .sub .W64 (.ite n4 D B) (.ptr 1 0)).eval E from rfl,
    sub_ite hn hD hB]
  cases c4E lt E i0 <;> rfl

/-! ## The last walk -/

theorem allOf_mem {α : Type} {P : α → Prop} : ∀ {l : List α}, AllOf P l → ∀ {a : α}, a ∈ l → P a
  | _ :: _, h, _, .head _ => h.1
  | _ :: _, h, _, .tail _ m => allOf_mem h.2 m

/-- A leaf of the last walk: the return, its state writing `ws` to `dst`, or the panic block under one of `cs`. -/
def lastChk (s : Shape) (ws : List (Nat × Sym)) (cs : List SBool) (lf : Leaf) : Bool :=
  (decide (lf.stop = .ret (.var 16)) && exitOk 40 (cm s 3).toCut lf.S (.var 16) (frW ++ [(1, 48, 80)]) &&
      wrOk 1 lf.S ws) ||
    (decide (lf.stop = .at s.panic) && cs.any fun c => lf.conds.contains (c, true))

/-- **The last walk's leaves**, from `lastChk`: the writes `ws` the last steps', and each of `cs` contradicting
the ends' meeting. -/
theorem last_of {s : Shape} {lt : Nat × Nat → Nat × Nat → Bool} {ws : List (Nat × Sym)} {cs : List SBool}
    (hw : ∀ S, wrOk 1 S ws = true → UpW lt S 48 ∧ DownW lt S 64)
    (hc : ∀ c ∈ cs, ∀ [Kraken.Labels] (E : Env), AlHyp (cm s 3) E → c.eval E = true → ¬MetE lt E)
    {lv : List Leaf} (h : lv.all (lastChk s ws cs) = true) : ∀ lf ∈ lv, LastSem lt (s := s) lf := by
  intro lf hm
  have := List.all_eq_true.mp h lf hm
  simp only [lastChk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at this
  rcases this with ⟨⟨h1, h2⟩, h3⟩ | ⟨h1, c, hcm, h4⟩
  · exact .inl ⟨h1, h2, hw _ h3⟩
  · exact .inr ⟨h1, fun g d ret hal hok => hc c hcm _ hal (allOf_mem hok (by simpa using h4))⟩

end

/-! ## Tactics -/

/-- An element's word: `[r:o]` at the byte offset the model reads, `hs` unfolding the code's words. -/
syntax "sort8_word" "[" term,* "]" : tactic
macro_rules
  | `(tactic| sort8_word [$hs,*]) => do
    let ls ← hs.getElems.mapM fun h => `(Lean.Parser.Tactic.simpLemma| $h:term)
    `(tactic| (simp only [Sym.eval, $ls,*]; try exact load_congr (by omega)))

/-- A write's value (`copyW_of`): the word it copies, on each value of the comparisons, which `hs` evaluate. -/
syntax "sort8_val" "[" term,* "]" : tactic
macro_rules
  | `(tactic| sort8_val [$hs,*]) => do
    let ls ← hs.getElems.mapM fun h => `(Lean.Parser.Tactic.simpLemma| $h:term)
    `(tactic| (
      intro _ E
      simp only [Sym.eval, SBool.eval, ite_bnot, $ls,*]
      first | exact load_congr (by omega) | (split <;> exact load_congr (by omega))))

/-- A write the walk makes, from its `wrOk` check `h`, `hs` unfolding the list of writes. -/
syntax "sort8_wr" ident "[" term,* "]" : tactic
macro_rules
  | `(tactic| sort8_wr $h [$hs,*]) => do
    let ls ← hs.getElems.mapM fun h => `(Lean.Parser.Tactic.simpLemma| $h:term)
    `(tactic| exact wrOk_at $h (by simp +arith [$ls,*]))

/-- An offset in `v` (`oA`, ...), `hs` unfolding the code's address. -/
syntax "sort8_offs" "[" term,* "]" : tactic
macro_rules
  | `(tactic| sort8_offs [$hs,*]) => do
    let ls ← hs.getElems.mapM fun h => `(Lean.Parser.Tactic.simpLemma| $h:term)
    `(tactic| (simp (config := { decide := true }) only [oA, oB, oC, oD, reduceIte, $ls,*] <;>
      simp only [Sym.eval, add64, sub64, BitVec.ofInt_ofNat] <;> grind))

/-- An equation of offsets, on each value of the comparisons `a` and `b`. -/
syntax "sort8_bits" term "," term : tactic
macro_rules
  | `(tactic| sort8_bits $a, $b) => `(tactic| (cases $a:term <;> cases $b:term <;>
      simp only [Bool.toNat, Bool.not, cond] <;> grind))

/-- The merge's four pointers (`SigM1`, `SigM`), `hs` evaluating the edge's ghosts, on each value of the
comparisons `a` and `b`. -/
syntax "sort8_ghosts" "[" term,* "]" "on" term "," term : tactic
macro_rules
  | `(tactic| sort8_ghosts [$hs,*] on $a, $b) => do
    let ls ← hs.getElems.mapM fun h => `(Lean.Parser.Tactic.simpLemma| $h:term)
    `(tactic| (refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp (disch := decide) only [gOf_head, gOf_tail, Sym.eval, add64, sub64, BitVec.ofInt_ofNat, $ls,*] <;>
      sort8_bits $a, $b))

/-- A merge cut's aliases (`AlIn`, unfolded to its list), `hs` evaluating the edge's ghosts. -/
syntax "sort8_aliases" "[" term,* "]" : tactic
macro_rules
  | `(tactic| sort8_aliases [$hs,*]) => do
    let ls ← hs.getElems.mapM fun h => `(Lean.Parser.Tactic.simpLemma| $h:term)
    `(tactic| (simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] <;>
      repeat' apply And.intro) <;>
      simp (disch := decide) only [Sym.eval, add64, env_vars, b2_base3, cm_base2, cm_base3, cm_base4, cm_base5,
        cm_base6, gOf_head, gOf_tail, gOf_nil, BitVec.ofInt_ofNat, $ls,*] <;> grind)

end ProverAsm.Bus.X64.Sort.Sort8K
