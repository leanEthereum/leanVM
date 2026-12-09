/-
  LeanVM.Guest.B1.Main.XmssKNode

  `main_loop2`'s node at every re-choice of its token values and temporaries (`KNode`), its free `KECCAK`s with
  the signature's hinted values.
-/

module

public import LeanVM.Guest.B1.Main.RawAtK
public import LeanVM.Guest.B1.Sig.XmssTok
public import LeanVM.Guest.CoreMode.Fam.RefKindsDefs
import LeanVM.Guest.FreeValue
import LeanVM.Guest.B1.Sig.XmssLinks5

/-!
# `main_loop2`, `KNode`

At a node of `main_loop2` whose names' words carry `XmssKD` of a signature, `main_loop2_knode` gives `KNode`
decorated by `xSp` (each value by its term's token state), with the entries `xhFe` of the signature's randomizer,
chain values and siblings (`valueCells`): on a reader naming the path's token values so, the token fields `XmssKT`
hold (`xmssKT_of_run`). The data names' owners are neither token values (`xKOwners_tk`) nor temporaries, so
`XmssKD` and the entries survive a re-choice.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Memory LeanVM.Guest.Ref LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.B1.Sig (XName xMap xKNames XmssKD XmssKT XmssK xhR xhVals xhSib x_distinct v18 xFe xDigit
  main_loop2_keccakExactF find_main_loop2_k xS xmssKT_of_run main_loop2_run)
open LeanVM.Guest.Fast (owns_rho)
open LeanVM.Prover.Exec (hintedValue)

@[expose] public section

/-! ## The entries -/

/-- **A value's cells give its eighteen bytes** (`v18`). -/
theorem hintedValue_v18 (d : HashSig.Digest) :
    hintedValue ((Prover.valueCells d).getD 0 0) ((Prover.valueCells d).getD 1 0) 18 = some (v18 d) := by
  rw [ProverGuest.hintedValue_valueCells]
  congr 1

/-- Chain `i`'s value and node `z`'s sibling, zero past them. -/
def xhValD (sig : LeanXmss.SignatureFields) (i : ℕ) : HashSig.Digest :=
  if h : i < 72 then sig.chainValues ⟨i, h⟩ else 0

def xhSibD (sig : LeanXmss.SignatureFields) (z : ℕ) : HashSig.Digest :=
  if h : z < 32 then sig.authenticationPath ⟨z, h⟩ else 0

theorem xhVals_eq (sig : LeanXmss.SignatureFields) (i : ℕ) : xhVals sig i = v18 (xhValD sig i) := by
  unfold xhVals xhValD; split <;> rfl

theorem xhSib_eq (sig : LeanXmss.SignatureFields) (z : ℕ) : xhSib sig z = v18 (xhSibD sig z) := by
  unfold xhSib xhSibD; split <;> rfl

/-- **The entries of a signature's free `KECCAK`s** at the names' words `ρ`: its randomizer's, each chain's value's
whose digit is below `3`, its siblings', each value's cells (`xmssHints`'s `lx_rand`, `wots_chain`, `lx_sib`). -/
noncomputable def xhFe (ρ : XName → E) (sig : LeanXmss.SignatureFields) : List (List E) :=
  xFe ρ (Prover.valueCells sig.randomizer) (fun i => Prover.valueCells (xhValD sig i))
    (fun z => Prover.valueCells (xhSibD sig z))

/-- The entries read the groups' words only. -/
theorem xhFe_congr {ρ ρ' : XName → E} (sig : LeanXmss.SignatureFields) (h : ∀ g < 18, ρ' (.grp g) = ρ (.grp g)) :
    xhFe ρ' sig = xhFe ρ sig := by
  unfold xhFe xFe
  congr 2
  refine Sig.flatMap_congr' fun i hi => ?_
  have hi := List.mem_range.mp hi
  rw [show xDigit ρ' i = xDigit ρ i by unfold xDigit Sig.xArm; rw [h (i / 4) (by omega)]]

/-! ## The node -/

/-- `XmssKD`'s names' owners are no token values of `main_loop2`. -/
theorem xKOwners_tkB : (xKOwners.all fun p => !guestTk fn_idx% «main_loop2» (.n p.2)) = true := by
  decide +kernel

theorem xKOwners_tk {x : XName} {k : ℕ} (h : (x, k) ∈ xKOwners) : guestTk fn_idx% «main_loop2» (.n k) = false := by
  have := List.all_eq_true.mp xKOwners_tkB _ h
  simpa using this

/-- **`main_loop2`'s decoration at a node whose names' words are `ρ`**: each value by its term's token state
(`xS`), from the key and the signature's chain values and siblings. -/
noncomputable def xSp (pk : LeanXmss.PublicKey) (ρ : XName → E) (sig : LeanXmss.SignatureFields) :
    V → KeccakState :=
  fun p => xS pk.fields.parameter ρ (xhVals sig) (xhSib sig) (xMap.h p)

/-- **`main_loop2` is `KNode`** at a node whose names' words carry `XmssKD` of a signature `sig`, decorated by
`xSp`, with the entries of `sig`'s values (`xhFe`). -/
theorem main_loop2_knode {σ : Val} {pk : LeanXmss.PublicKey} {m : HashSig.Message}
    {sig : LeanXmss.SignatureFields} (hD : XmssKD (xMap.rho σ) pk m (xhR sig) (xhVals sig) (xhSib sig)) :
    KNode coreProgram guestTk fn_idx% «main_loop2» σ (xSp pk (xMap.rho σ) sig) (xhFe (xMap.rho σ) sig) := by
  intro σ' hσ rdm rd fn es vs hf hw hes ht
  have hfn : fn = fn% «main_loop2» := Option.some.inj (hf.symm.trans find_main_loop2_k)
  subst hfn
  have hk : ∀ x ∈ xKNames, xMap.rho σ' x = xMap.rho σ x := by
    intro x hx
    obtain ⟨k, hk⟩ := xKNames_owner hx
    obtain ⟨ho, -, -, htmp⟩ := xKOwners_of hk
    rw [owns_rho x_distinct σ' ho, owns_rho x_distinct σ ho, hσ _ (xKOwners_tk hk) htmp]
  have hT : XmssKT rd (xMap.rho σ') pk (xhVals sig) (xhSib sig) :=
    xmssKT_of_run (main_loop2_run (S := xS pk.fields.parameter (xMap.rho σ) (xhVals sig) (xhSib sig)) hw hes
      fun p htk hu => ht p htk (Or.inr hu)) hk
  rw [← xhFe_congr sig fun g hg => hk _ (by simp [xKNames]; omega)]
  exact main_loop2_keccakExactF hw hes (.of_parts (hD.congr hk) hT)
    (hintedValue_v18 _) (fun i _ => by rw [xhVals_eq]; exact hintedValue_v18 _)
    (fun z _ => by rw [xhSib_eq]; exact hintedValue_v18 _)

end
end LeanVM.Guest.B1.Main
