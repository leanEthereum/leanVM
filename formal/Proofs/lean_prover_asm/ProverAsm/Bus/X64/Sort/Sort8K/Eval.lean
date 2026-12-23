module

public import ProverAsm.Bus.X64.Sort.Sort8K.Sem
public import ProverAsm.Bus.X64.Coarsen.Facts
public import ProverAsm.Commit.X64.Merkle.Eval

/-!
# Evaluating a `sort8_stable` monomorph's edges

What both monomorphs' `Sem` (`Sort8K.UU`, `Sort8K.Range`) prove their edges by: a comparison as the code's byte
(`bitv`), an element's words as `elAt` has them, a copy of an element from its two writes (`copyW_of`), and the
offsets' arithmetic.
-/

namespace ProverAsm.Bus.X64.Sort.Sort8K

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Bus.X64.Coarsen (add64 sub64)

@[expose] public section

/-- A comparison as the code's byte: `1` or `0`. -/
def bitv (p : Bool) : BitVec 64 := if p then BitVec.ofNat 64 1 else BitVec.ofNat 64 0

theorem ite_bitv [Kraken.Labels] {E : Env} {c : SBool} {p : Bool} (h : c.eval E = p) :
    (Sym.ite c (.lit 1) (.lit 0)).eval E = bitv p := by
  simp only [Sym.eval, h, bitv]

/-! ## Elements -/

theorem elAt_lt (E : Env) (r o : Nat) : (elAt E r o).1 < 2 ^ 64 ∧ (elAt E r o).2 < 2 ^ 64 :=
  ⟨BitVec.isLt _, BitVec.isLt _⟩

theorem load_fst (E : Env) (r o : Nat) : E.load r o 8 = BitVec.ofNat 64 (elAt E r o).1 := by
  simp [elAt]

theorem load_snd (E : Env) (r o : Nat) : E.load r (o + 8) 8 = BitVec.ofNat 64 (elAt E r o).2 := by
  simp [elAt]

/-- **A copy of an element**: its two words' writes, each the value of the source's word. -/
theorem copyW_of {S : SState} {r o : Nat} {src : Env → Nat × Nat} {v0 v1 : Sym}
    (h0 : ∀ t < 8, findWrite r (o + t) S.mem = some (v0, t)) (h1 : ∀ t < 8, findWrite r (o + 8 + t) S.mem = some (v1, t))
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

/-- A write choosing between two elements' words. -/
theorem ite_load [Kraken.Labels] {E : Env} {c : SBool} {p : Bool} {a b : Sym} {ra oa rb ob : Nat} (hc : c.eval E = p)
    (ha : a.eval E = E.load ra oa 8) (hb : b.eval E = E.load rb ob 8) :
    (Sym.ite c a b).eval E = E.load (if p then (ra, oa) else (rb, ob)).1 (if p then (ra, oa) else (rb, ob)).2 8 := by
  simp only [Sym.eval, hc, ha, hb]; cases p <;> rfl

/-- A word at an offset ghost: `[r:o+vj]`. -/
theorem loadx_eval [Kraken.Labels] {E : Env} {r o j : Nat} :
    (Sym.loadx r o (.var j) 8).eval E = E.load r ((E.vars j).toNat + o) 8 := by
  simp only [Sym.eval, Nat.add_comm o]

/-- A flag's byte set in a register's low byte, tested: the flag. -/
theorem tst_merge [Kraken.Labels] {E : Env} {x : Sym} {c : SBool} :
    (SBool.not (.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 x (.ite c (.lit 1) (.lit 0)))
      (.bin .merge .W8 x (.ite c (.lit 1) (.lit 0)))) (.lit 0))).eval E = c.eval E := by
  cases h : c.eval E <;>
    simp only [SBool.eval, Sym.eval, h, BinOp.apply, CmpOp.apply, ProverAsm.Commit.X64.Merkle.low8_replaceLow, Bool.false_eq_true,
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

theorem b2_base1 : ((b2 s).toCut.env g d ret).base 1 = g 5 := rfl
theorem b2_base3 : ((b2 s).toCut.env g d ret).base 3 = g 3 := rfl
theorem cm_base2 {j : Nat} : ((cm s j).toCut.env g d ret).base 2 = g 3 := rfl
theorem cm_base3 {j : Nat} : ((cm s j).toCut.env g d ret).base 3 = g 26 := rfl
theorem cm_base4 {j : Nat} : ((cm s j).toCut.env g d ret).base 4 = g 27 := rfl
theorem cm_base5 {j : Nat} : ((cm s j).toCut.env g d ret).base 5 = g 28 := rfl
theorem cm_base6 {j : Nat} : ((cm s j).toCut.env g d ret).base 6 = g 29 := rfl

end

/-! ## Offsets -/

theorem ptr0 [Kraken.Labels] {E : Env} {r : Nat} : (Sym.ptr r 0).eval E = E.base r := by
  simp only [Sym.eval]; exact BitVec.add_zero _

/-- An offset of one of two addresses. -/
theorem sub_ite [Kraken.Labels] {E : Env} {c : SBool} {p : Bool} {a b q : Sym} {X Y : BitVec 64}
    (hc : c.eval E = p) (ha : (Sym.bin .sub .W64 a q).eval E = X) (hb : (Sym.bin .sub .W64 b q).eval E = Y) :
    (Sym.bin .sub .W64 (.ite c a b) q).eval E = if p then X else Y := by
  cases p
  · simp only [Sym.eval, hc, Bool.false_eq_true, ↓reduceIte]; exact hb
  · simp only [Sym.eval, hc, ↓reduceIte]; exact ha

/-- An address in `v` less `v`. -/
theorem off_at (b x c : BitVec 64) : b + x + c - b = x + c := by
  rw [BitVec.add_assoc, BitVec.add_comm b, BitVec.add_sub_cancel]

theorem off_at' (b x c : BitVec 64) : c + (b + x) - b = x + c := by
  rw [BitVec.add_comm c, off_at]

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

end ProverAsm.Bus.X64.Sort.Sort8K
