module

public import ProverAsm.Bus.X64.LayoutTables.Leaf

/-!
# `size_hint`'s arithmetic, evaluated

`cval dv vs s`: the value of a symbolic value `s` in which every atom is known: the variables `vs`, and the length in
bytes of the slice iterator (its end minus its start, `isDiff`), which is `dv` whatever its two addresses. `cval_eval`:
it is the value in the environment. `stored S dv vs r o n` decides that a leaf stores the number `n` at offset `o` of
region `r` (`stored_at`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Hint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit

set_option Elab.async false

@[expose] public section

/-- The slice iterator's end minus its start, words 6 and 5 of the inner chain. -/
def isDiff : BinOp → Width → Sym → Sym → Bool
  | .sub, .W64, .load 2 48 8, .load 2 40 8 => true
  | _, _, _, _ => false

mutual

/-- A symbolic value's value, if each of its atoms is known. -/
def cval (dv : Option Nat) (vs : List (Nat × Nat)) : Sym → Option (BitVec 64)
  | .lit n => some (BitVec.ofNat 64 n)
  | .var i => (vs.lookup i).map (BitVec.ofNat 64)
  | .bin op w a b => if isDiff op w a b then dv.map (BitVec.ofNat 64) else match cval dv vs a, cval dv vs b with
    | some x, some y => some (op.apply w x y)
    | _, _ => none
  | .un op w a => (cval dv vs a).map (op.apply w)
  | .ite c a b => match cvalB dv vs c with
    | some true => cval dv vs a
    | some false => cval dv vs b
    | none => none
  | _ => none

/-- A symbolic boolean's value, if each of its atoms is known. -/
def cvalB (dv : Option Nat) (vs : List (Nat × Nat)) : SBool → Option Bool
  | .not b => (cvalB dv vs b).map (!·)
  | .cmp op w a b => match cval dv vs a, cval dv vs b with
    | some x, some y => some (op.apply w x y)
    | _, _ => none
  | _ => none

end

/-- The leaf stores the number `n` at offset `o` of region `r`. -/
def stored (S : SState) (dv : Option Nat) (vs : List (Nat × Nat)) (r o n : Nat) : Bool :=
  match findWrite r o S.mem with
  | some (v, _) => wrote S r o v && decide (cval dv vs v = some (BitVec.ofNat 64 n))
  | none => false

section
variable [Kraken.Labels] {dv : Option Nat} {vs : List (Nat × Nat)} {env : Env}

/-- The iterator's length in the environment. -/
def DiffOk (dv : Option Nat) (env : Env) : Prop :=
  ∀ n, dv = some n → env.load 2 48 8 - env.load 2 40 8 = BitVec.ofNat 64 n

theorem isDiff_eval (hd : DiffOk dv env) {op : BinOp} {w : Width} {a b : Sym} (h : isDiff op w a b = true)
    {x : BitVec 64} (hx : dv.map (BitVec.ofNat 64) = some x) : op.apply w (a.eval env) (b.eval env) = x := by
  obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hx
  unfold isDiff at h
  split at h
  · rw [← hd n hn]
    simp [BinOp.apply, low, ext, Sym.eval]
  · cases h

mutual

/-- **`cval` is the value** where the environment has the known atoms. -/
theorem cval_eval (hd : DiffOk dv env) (hv : ∀ i n, vs.lookup i = some n → env.vars i = BitVec.ofNat 64 n) :
    ∀ (s : Sym) {x : BitVec 64}, cval dv vs s = some x → s.eval env = x
  | .lit n, x, h => by
    simp only [cval, Option.some.injEq] at h
    exact h
  | .var i, x, h => by
    simp only [cval] at h
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hv i n hn
  | .bin op w a b, x, h => by
    simp only [cval] at h
    split at h
    · exact isDiff_eval hd ‹_› h
    · split at h
      · rename_i xa xb ha hb
        cases h
        show op.apply w (a.eval env) (b.eval env) = _
        rw [cval_eval hd hv a ha, cval_eval hd hv b hb]
      · cases h
  | .un op w a, x, h => by
    simp only [cval] at h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    show op.apply w (a.eval env) = _
    rw [cval_eval hd hv a hy]
  | .ite c a b, x, h => by
    simp only [cval] at h
    show (if c.eval env then a.eval env else b.eval env) = _
    split at h
    · rename_i hc
      rw [cvalB_eval hd hv c hc]
      exact cval_eval hd hv a h
    · rename_i hc
      rw [cvalB_eval hd hv c hc]
      exact cval_eval hd hv b h
    · cases h
  | .reg _, _, h | .ptr _ _, _, h | .label _, _, h | .load _ _ _, _, h | .loadx _ _ _ _, _, h
  | .retAddr, _, h | .vreg _ _, _, h | .tern _ _ _ _ _, _, h => by
    simp only [cval] at h
    cases h

/-- **`cvalB` is the value** where the environment has the known atoms. -/
theorem cvalB_eval (hd : DiffOk dv env) (hv : ∀ i n, vs.lookup i = some n → env.vars i = BitVec.ofNat 64 n) :
    ∀ (s : SBool) {x : Bool}, cvalB dv vs s = some x → s.eval env = x
  | .not b, x, h => by
    simp only [cvalB] at h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    show (!b.eval env) = _
    rw [cvalB_eval hd hv b hy]
  | .cmp op w a b, x, h => by
    simp only [cvalB] at h
    split at h
    · rename_i xa xb ha hb
      cases h
      show op.apply w (a.eval env) (b.eval env) = _
      rw [cval_eval hd hv a ha, cval_eval hd hv b hb]
    · cases h
  | .lit _, _, h | .and _ _, _, h | .or _ _, _, h | .beq _ _, _, h | .ite _ _ _, _, h | .msb _ _, _, h
  | .flagCF, _, h | .flagZF, _, h | .flagSF, _, h | .flagOF, _, h => by
    simp only [cvalB] at h
    cases h

end

/-- **A stored number** is in memory after the leaf. -/
theorem stored_at {Sy : SState} {d : MachineData} (hm : Match env Sy d) (hd : DiffOk dv env)
    (hv : ∀ i n, vs.lookup i = some n → env.vars i = BitVec.ofNat 64 n) {r o n : Nat}
    (h : stored Sy dv vs r o n = true) {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz))
    (ho : o + 8 ≤ sz) (hn : n < 2 ^ 64) : UsizeAt d.dmem (b + BitVec.ofNat 64 o) n := by
  unfold stored at h
  split at h
  · rename_i v t _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have := usize_leaf hm hb ho (wrote_spec h.1)
    rwa [cval_eval hd hv v h.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
  · cases h

end

end

end ProverAsm.Bus.X64.LayoutTables.Hint
