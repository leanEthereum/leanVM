module

public import ProverAsm.Bus.X64.LayoutTables.Tables.C.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.C.Cuts

/-!
# `tables`' phase C: KECCAK's padding row

`keccakPaddingRs` is `padOf` of the permuted zero state, `zeroLanes`, which the kernel computes once
(`keccakF_zero`). The last leaf of C writes the padding's entries 43 to 78 as expressions over the permuted state's
lanes (ghosts 101 to 125); `evalV` evaluates such an expression over values of those ghosts (`evalV_eval`), so the
kernel checks each written byte against `padRowBytes` without the walk's environment.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Semantics LeanVM.Parameters
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-- KECCAK's padding row over the permuted state `st`, as `keccakPaddingRs` builds it for `n` columns. -/
def padOf (st : KeccakState) (n : Nat) : List E :=
  (outputWordsRs st).zipIdx.foldl (fun padding (word, i) ↦ padding.set (keccakOutRs + i) (eNew word 0 0))
    (List.replicate n 0)

theorem keccakPadding_eq : keccakPaddingRs = padOf (keccakF1600 (Vector.replicate 25 0)) lenB := rfl

/-- Keccak-f[1600] of the zero state. -/
def zeroState : KeccakState :=
  #v[17376452488221285863, 9571781953733019530, 15391093639620504046, 13624874521033984333, 10027350355371872343,
    18417369716475457492, 10448040663659726788, 10113917136857017974, 12479658147685402012, 3500241080921619556,
    16959053435453822517, 12224711289652453635, 9342009439668884831, 4879704952849025062, 140226327413610143,
    424854978622500449, 7259519967065370866, 7004910057750291985, 13293599522548616907, 10105770293752443592,
    10668034807192757780, 1747952066141424100, 1654286879329379778, 8500057116360352059, 16929593379567477321]

theorem keccakF_zero : keccakF1600 (Vector.replicate 25 0) = zeroState := by decide +kernel

/-- `zeroState`'s lanes as words. -/
def zeroLanes : List (BitVec 64) := zeroState.toList.map UInt64.toBitVec

/-- The padding's bytes over the permuted state `st`. -/
def padRowBytes (st : KeccakState) : List UInt8 := (padOf st lenC).flatMap E.toBytes

/-- A walk's value over the ghosts from `j0` (`vs`, the ghost `j0 + i` the `i`-th): literals, those ghosts and
operators over them; anything else has no value. -/
def evalV (j0 : Nat) (vs : List (BitVec 64)) : Sym → Option (BitVec 64)
  | .lit n => some (BitVec.ofNat 64 n)
  | .var j => if j0 ≤ j then vs[j - j0]? else none
  | .bin op w a b => match evalV j0 vs a, evalV j0 vs b with
    | some x, some y => some (op.apply w x y)
    | _, _ => none
  | .un op w a => (evalV j0 vs a).map (op.apply w)
  | _ => none

/-- **`evalV` is the value** in an environment whose ghosts from `j0` are `vs`. -/
theorem evalV_eval [Kraken.Labels] {env : Env} {j0 : Nat} {vs : List (BitVec 64)}
    (hv : ∀ i (h : i < vs.length), env.vars (j0 + i) = vs[i]) :
    ∀ {s : Sym} {x : BitVec 64}, evalV j0 vs s = some x → s.eval env = x
  | .lit n, x, h => by simp only [evalV, Option.some.injEq] at h; subst h; rfl
  | .var j, x, h => by
    simp only [evalV] at h
    split at h
    · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
      have := hv (j - j0) hi
      rwa [show j0 + (j - j0) = j by omega] at this
    · cases h
  | .bin op w a b, x, h => by
    simp only [evalV] at h
    split at h
    · rename_i x' y' ha hb
      cases h
      show op.apply w (a.eval env) (b.eval env) = _
      rw [evalV_eval hv ha, evalV_eval hv hb]
    · cases h
  | .un op w a, x, h => by
    simp only [evalV, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    show op.apply w (a.eval env) = _
    rw [evalV_eval hv hy]
  | .reg _, _, h => by simp [evalV] at h
  | .ptr _ _, _, h => by simp [evalV] at h
  | .label _, _, h => by simp [evalV] at h
  | .load _ _ _, _, h => by simp [evalV] at h
  | .loadx _ _ _ _, _, h => by simp [evalV] at h
  | .retAddr, _, h => by simp [evalV] at h
  | .vreg _ _, _, h => by simp [evalV] at h
  | .tern _ _ _ _ _, _, h => by simp [evalV] at h
  | .ite _ _ _, _, h => by simp [evalV] at h

end

end ProverAsm.Bus.X64.LayoutTables.Tables
