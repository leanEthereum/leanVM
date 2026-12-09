/-
  LeanVM.Guest.B1.Shift.Body

  `verify_shift`'s body as `vc` computes it.
-/

module

public import LeanVM.Guest.B1.Fs.Templates
public import LeanVM.Guest.Pack.P11.Core
public import LeanVM.Guest.Data.NameStrings
public import Statement.Verifier.Lib
import LeanVM.Guest.B1.Common.Vc
import LeanVM.KernelRfl
import LeanVM.Guest.Vc
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_shift»

/-!
# `verify_shift`'s condition

`verify_shift(fs0, cursor, tau_g, chi, words, rho, weights, tabs)` (`guests/lean_ethereum.py`)
squeezes `shiftWordBits` challenges into `r_w` and reads them back; the equality table of the low
five (`vsLow`) and the top two's quarter weights (`vsQuarter`) weigh the claims' words, read quarter
by quarter (`vsQ`), into the batched claim (`vsClaimE`). It writes the first round record, runs the
rounds' loop, reads the last record's cursor, the word `I` there, the products `eq` and `next`,
writes the weights (`vsCs` on the output words, `vsIns` on the input words), and returns the token,
the cursor past `I`, `I` and the last claim plus `eq·I`.

`vc` computes its condition; `VsCond` is that condition written with recursive pieces (`VsSq` the
squeezes, `VsLd` a run of loads, `VsSt` a run of stores, `VsRestAt` the records, the loop and the
tail), which the kernel compares with the computed one (`kernel_rfl`, `verify_shift_cond`).

`vshSeed` is `verify_shift` with its two `HeapBuf`s' pointers as parameters after its own: its
condition `VsCondAt` is `VsCond` at those buffers (`vsh_seed_cond`), and a valuation satisfying it
satisfies `verify_shift` with those pointers (`vsh_seed_sem`), so a completeness proof chooses where
the buffers lie.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The guest's expressions -/

/-- A challenge's factor of an equality-table entry: `r` at a set bit, `1 + r` at a clear one. -/
def vsFac (b : Bool) (r : E) : E := if b then r else 1 + r

/-- Entry `i` of the equality table of the low five challenges, as the guest multiplies it. -/
def vsLow (rs : List E) (i : ℕ) : E :=
  (List.range' 1 4).foldl (fun a t ↦ a * vsFac (i.testBit t) (rs.getD t 0)) (vsFac (i.testBit 0) (rs.getD 0 0))

/-- Quarter `q`'s weight: the equality table of the top two challenges at `q`. -/
def vsQuarter (rs : List E) (q : ℕ) : E := vsFac (q.testBit 0) (rs.getD 5 0) * vsFac (q.testBit 1) (rs.getD 6 0)

/-- A sum as the guest adds it, from its first term. -/
def vsSumL : List E → E
  | [] => 0
  | a :: as => as.foldl (· + ·) a

/-- Quarter `q`'s claims, in the guest's order: the output words, the previous words, the input
words whose word index (`e`) lies in it; each its word index and its place among the claims'
words (output, previous, input). -/
def vsQ (q : ℕ) : List (ℕ × ℕ) :=
  ((List.range keccakOutputWords).filterMap fun i ↦ if i / 32 = q then some (i, i) else none) ++
    ((List.range keccakPrevWords.length).filterMap fun p ↦
      if (shiftPrevBase + p) / 32 = q then some (shiftPrevBase + p, keccakOutputWords + p) else none) ++
    ((List.range keccakInputWords).filterMap fun v ↦
      if (shiftInputBase + v) / 32 = q then
        some (shiftInputBase + v, keccakOutputWords + keccakPrevWords.length + v) else none)

/-- The claims' words in the order the guest reads them. -/
def vsWordIdx : List ℕ := (List.range 4).flatMap fun q ↦ (vsQ q).map Prod.snd

/-- Quarter `q`'s part of the claim, its words from place `o` of `xs`. -/
def vsPart (rs xs : List E) (q o : ℕ) : E :=
  vsSumL ((vsQ q).zipIdx.map fun ((e, _), j) ↦ vsLow rs (e % 32) * xs.getD (o + j) 0)

/-- The batched claim on the words `xs` read in the guest's order. -/
def vsClaimE (rs xs : List E) : E :=
  vsSumL ((List.range 4).map fun q ↦
    vsQuarter rs q * vsPart rs xs q (((List.range q).map fun q' ↦ (vsQ q').length).sum))

/-- The previous words that are output word `w`. -/
def vsPrevOf (w : ℕ) : List ℕ := (List.range keccakPrevWords.length).filter (keccakPrevWords.getD · 0 == w)

/-- The output words' weights `c_w = eq·e_w + next·Σ_(p : prev p = w) e_(96+p)`, as the guest computes them. -/
def vsCs (rs : List E) (eq nx : E) : List E :=
  (List.range keccakOutputWords).map fun w ↦ (vsPrevOf w).foldl
    (fun c p ↦ c + nx * vsQuarter rs ((shiftPrevBase + p) / 32) * vsLow rs ((shiftPrevBase + p) % 32))
    (eq * vsQuarter rs (w / 32) * vsLow rs (w % 32))

/-- The input words' weights `e_(48+v)`. -/
def vsIns (rs : List E) : List E :=
  (List.range keccakInputWords).map fun v ↦
    vsQuarter rs ((shiftInputBase + v) / 32) * vsLow rs ((shiftInputBase + v) % 32)

/-! ## The condition -/

/-- The squeezes from `i`, `n` left, from the token `t`: each a permutation over zeros, its
challenge stored at `rw[i]`; then `k` of the last token. -/
def VsSq (rd : Reader) (rw : E) (k : E → Prop) : ℕ → ℕ → E → Prop
  | _, 0, t => k t
  | i, n + 1, t => 3 ≤ 3 ∧ ∃ c d t1, PermV rd (obsMsgs [] 0) t c d t1 ∧ LoadHolds rd.read rw i c ∧
      VsSq rd rw k (i + 1) n t1

/-- Loads through `p` at the offsets `is`, their words after `acc`; then `k` of them all. -/
def VsLd (rd : Reader) (p : E) (k : List E → Prop) : List ℕ → List E → Prop
  | [], acc => k acc
  | i :: is, acc => ∃ x, LoadHolds rd.read p i x ∧ VsLd rd p k is (acc ++ [x])

/-- The words `vs` stored through `p` from offset `i`; then `k`. -/
def VsSt (rd : Reader) (p : E) (k : Prop) : ℕ → List E → Prop
  | _, [] => k
  | i, v :: vs => LoadHolds rd.read p i v ∧ VsSt rd p k (i + 1) vs

/-- The first round record at `rc` (the token `t`, the cursor, the claim, the products `1, 1, 0`),
the loop behind its guard, the last record's cursor, `I` there, the products, the weights, the last
record's token and claim and the return. -/
def VsRestAt (C : CallRel) (rd : Reader) (cur tg chi rho ow tabs : E) (rets : List E) (rs : List E)
    (t claim rc : E) : Prop :=
  LoadHolds rd.read rc 0 t ∧ LoadHolds rd.read rc 1 cur ∧ LoadHolds rd.read rc 2 claim ∧
    LoadHolds rd.read rc 3 1 ∧ LoadHolds rd.read rc 4 1 ∧ LoadHolds rd.read rc 5 0 ∧
    IsInK (1 + tg) ∧ (1 + tg ≠ 0 → C fn_idx% «verify_shift_loop0» [1, tg, rc, chi, rho, tabs] []) ∧
    ∃ cu, LoadHolds rd.read (rc * (tg * tg * tg * (tg * tg * tg))) 1 cu ∧
    ∃ i, LoadHolds rd.read cu 0 i ∧
    ∃ e, LoadHolds rd.read (rc * (tg * tg * tg * (tg * tg * tg))) 3 e ∧
    ∃ nx, LoadHolds rd.read (rc * (tg * tg * tg * (tg * tg * tg))) 5 nx ∧
      VsSt rd ow (∃ t0, LoadHolds rd.read (rc * (tg * tg * tg * (tg * tg * tg))) 0 t0 ∧
        ∃ cl, LoadHolds rd.read (rc * (tg * tg * tg * (tg * tg * tg))) 2 cl ∧
          [t0, cu * word 2 0, i, cl + e * i] = rets) 0 (vsCs rs e nx ++ vsIns rs)

/-- The challenges read back from `rw`, the claims' words from `words`, then the rest at `rc`. -/
def VsMid (rd : Reader) (words rw : E) (k : E → List E → E → Prop) (t : E) : Prop :=
  VsLd rd rw (fun rs ↦ VsLd rd words (fun xs ↦ k t rs (vsClaimE rs xs)) vsWordIdx [])
    (List.range shiftWordBits) []

/-- **`verify_shift`'s condition**. -/
def VsCond (C : CallRel) (rd : Reader) (fs0 cur tg chi words rho ow tabs : E) (rets : List E) :
    Prop :=
  3 ≤ 3 ∧ ∃ c d t1, PermV rd (obsMsgs [] 0) fs0 c d t1 ∧ ∃ rw, LoadHolds rd.read rw 0 c ∧
    VsSq rd rw (VsMid rd words rw fun t rs claim ↦
      ∃ rc, VsRestAt C rd cur tg chi rho ow tabs rets rs t claim rc) 1 (shiftWordBits - 1) t1

/-- **`verify_shift`'s relation is its condition.** -/
theorem verify_shift_cond (C : CallRel) (rd : Reader) (fs0 cur tg chi words rho ow tabs : E)
    (rets : List E) :
    Fn.«verify_shift».core.Sem C rd [fs0, cur, tg, chi, words, rho, ow, tabs] rets ↔
      VsCond C rd fs0 cur tg chi words rho ow tabs rets := by
  vc [word_zero, word_one]
  kernel_rfl

/-! ## The buffers' pointers given -/

/-- `verify_shift` with its two `HeapBuf`s' pointers (`r_w`, `rounds`) as parameters after its own:
its relation fixes the pointers a valuation gives them. -/
noncomputable def vshSeed : Fn :=
  { Fn.«verify_shift».core with
    params := Fn.«verify_shift».core.params ++
      [.n (val% «verify_shift» "r_w"), .n (val% «verify_shift» "rounds")] }

/-- **`VsCond` at the buffers `rw`, `rc`.** -/
def VsCondAt (C : CallRel) (rd : Reader) (fs0 cur tg chi words rho ow tabs : E) (rets : List E)
    (rw rc : E) : Prop :=
  3 ≤ 3 ∧ ∃ c d t1, PermV rd (obsMsgs [] 0) fs0 c d t1 ∧ LoadHolds rd.read rw 0 c ∧
    VsSq rd rw (VsMid rd words rw fun t rs claim ↦
      VsRestAt C rd cur tg chi rho ow tabs rets rs t claim rc) 1 (shiftWordBits - 1) t1

/-- **`vshSeed`'s relation is `VsCondAt`.** -/
theorem vsh_seed_cond (C : CallRel) (rd : Reader) (fs0 cur tg chi words rho ow tabs rw rc : E)
    (rets : List E) :
    vshSeed.Sem C rd [fs0, cur, tg, chi, words, rho, ow, tabs, rw, rc] rets ↔
      VsCondAt C rd fs0 cur tg chi words rho ow tabs rets rw rc := by
  vc [word_zero, word_one]
  kernel_rfl

/-- **A valuation satisfying `vshSeed` satisfies `verify_shift`**, its pointers the last two
arguments. -/
theorem vsh_seed_sem {C : CallRel} {rd : Reader} {args : List E} {prw prc : E} {rets : List E}
    (hl : args.length = 8) (h : vshSeed.Sem C rd (args ++ [prw, prc]) rets) :
    ∃ σ : Val, Fn.«verify_shift».core.params.map σ = args ∧ σ (.n (val% «verify_shift» "r_w")) = prw ∧
      σ (.n (val% «verify_shift» "rounds")) = prc ∧
      Stmt.HoldsList C rd σ Fn.«verify_shift».core.body False (fun rs => rs = rets) := by
  obtain ⟨σ, hp, hh⟩ := h
  have hpl : Fn.«verify_shift».core.params.length = 8 := by decide +kernel
  simp only [vshSeed, List.map_append, List.map_cons, List.map_nil] at hp
  obtain ⟨h1, h2⟩ := List.append_inj hp (by rw [List.length_map, hpl, hl])
  simp only [List.cons.injEq, and_true] at h2
  exact ⟨σ, h1, h2.1, h2.2, hh⟩

end
end LeanVM.Guest.B1
