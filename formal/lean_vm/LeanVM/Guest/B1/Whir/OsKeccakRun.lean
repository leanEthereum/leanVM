/-
  LeanVM.Guest.B1.Whir.OsKeccakRun

  The stacked opening's run's sponges at `open_stacked`'s permutations, and the tree predicate its completeness
  carries.
-/

module

public import LeanVM.Guest.B1.Whir.OsKeccak
public import LeanVM.Guest.B1.Whir.CHonInv
import LeanVM.Guest.B1.Whir.DataAll
import LeanVM.Guest.B1.Whir.RateFree

/-!
# The run's sponges

`lvSp logN Ls l`: level `l`'s data the template's permutations read on the honest run `Ls` (`osSites`): its rounds'
words, the state after the OOD point's squeezes with the OOD value and the query nonce, the state after the
positions' squeezes. At a non-final level these are the guest's (`MidEqs`); the final level reads its words alone.

`open_stacked_keccakExact`, `open_stacked_keccakTok`: `os_keccakExact` at the deployed sizes, the template at a
rate's levels.

`OsKeccakT`: on an accepting run, every node of `open_stacked__L{μ - 20}` in a tree is exact on every reader whose
table holds its tokens (`OsTok`, at the run's sponges): what `open_stacked`'s completeness carries
(`Whir/CRecHosOs`), from its sites' words (`open_stacked_keccakTok`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Guest.EndExec

@[expose] public section

variable {σ : Val}

/-- **`open_stacked__L{m}`'s node is exact**, its sites those of the template at the rate `ri`'s levels. -/
theorem open_stacked_keccakExact {m ri : ℕ} (hm : m < ligNSizes) {fn : Fn}
    (hf : coreProgram.find? (openStackedName m) = some fn) {rd : Reader} {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) {A0 : KeccakState} {D : ℕ → OsLvSp}
    (hd : ∀ x ∈ osSites (osCfgR m ri) A0 D, PermD σ x)
    (hown : ∀ x ∈ osSites (osCfgR m ri) A0 D, rd.TokenOf (σ (.n (x.out + 2))) x.s.perm)
    (hext : ∀ x ∈ osSites (osCfgR m ri) A0 D, x.ext = true → rd.TokenOf (σ (.n x.tok)) x.s.state) :
    KeccakExactAt coreProgram rd (openStackedName m) σ := by
  obtain ⟨fn', hf', -, hbody⟩ := osData_all m hm
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  exact os_keccakExact hf (hbody.trans (osBody_rate m ri)) hw hd hown hext

/-- **`open_stacked__L{m}`'s node is exact on every reader whose table holds its tokens**, its sites' words its
sponges'. -/
theorem open_stacked_keccakTok {m ri : ℕ} (hm : m < ligNSizes) {fn : Fn}
    (hf : coreProgram.find? (openStackedName m) = some fn) {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) {A0 : KeccakState} {D : ℕ → OsLvSp}
    (hd : ∀ x ∈ osSites (osCfgR m ri) A0 D, PermD σ x) (rd : Reader) (ht : OsTok (osCfgR m ri) A0 D rd σ) :
    KeccakExactAt coreProgram rd (openStackedName m) σ :=
  open_stacked_keccakExact hm hf hw hd ht.1 ht.2

/-- **Level `l`'s data the permutations read** on the run `Ls`. -/
noncomputable def lvSp (logN : ℕ) (Ls : List LvAt) (l : ℕ) : OsLvSp :=
  let L := Ls.getD l default
  ⟨L.rw, spfState L.S1 (L.nw.x0 :: L.nw.x1 :: L.nw.high) L.nw.n1 (L.mu logN), L.nw.y0, L.nw.nn, (L.F3 logN).state⟩

/-- **`open_stacked`'s nodes exact given their tokens**, on an accepting run of the stacked opening from `S`: every
node of `open_stacked__L{μ - 20}` in `t` is exact on every reader whose table holds its tokens at the run's
sponges. -/
def OsKeccakT (μ r lanes : ℕ) (target : E) (S : KeccakState) (root : Digest256) (xs : List E)
    (os : List (List Compile.Opening)) (w : WhirEnd) (t : Memory.Tree) : Prop :=
  ∃ cfg Ls, HonRun μ r lanes target S root xs os w cfg Ls ∧
    t.Every fun f σ ↦ f = openName μ → ∀ rd, OsTok (osCfgR (μ - minOpenLog) (r - 1)) S (lvSp μ Ls) rd σ →
      KeccakExactAt coreProgram rd f σ

end
end LeanVM.Guest.B1.Whir
