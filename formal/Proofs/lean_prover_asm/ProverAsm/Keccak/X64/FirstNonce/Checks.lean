module

public import ProverAsm.Heavy
public import ProverAsm.Keccak.X64.FirstNonce.WalksA
public import ProverAsm.Keccak.X64.FirstNonce.WalksB
public meta import ProverAsm.Keccak.X64.FirstNonce.WalksA
public meta import ProverAsm.Keccak.X64.FirstNonce.WalksB

/-!
# `first_nonce`'s edges, checked

Each walk's leaf is at its target cut under its substitution (`edgeOk2`), returns (`exitOk`), and
its lanes' normal forms are the model's (`ProverAsm.Keccak.X64.Norm`): a batch's state the
template with lane `at` XORed with the nonce (`inNF`), a round the model's round over `nfOps` with
the round constant a literal, the tested lanes the last two rounds' lane 3 (`testNF`). One
`heavy_decide` per family.
-/

namespace ProverAsm.Keccak.X64.FirstNonce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Keccak
open ProverX64V3Clmul.Keccak.LanesFirstNonce

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The writes of the walks after the prologue: the frame. -/
def limF : List (Nat × Nat × Nat) := [(7, 0, 2624)]

/-- Round constant `j`, a literal normal form. -/
def rcNF (j : Nat) : NF := .atom (.lit (LeanVM.Parameters.keccakRC.getD j 0).toNat)

/-- The nonce of state `l`: the first nonce plus `l`. -/
def nonceS (l : Nat) : Sym := if l = 0 then .var firstG else .bin .add .W64 (.lit l) (.var firstG)

/-- A batch's state `l` in the normal form: the template, lane `p` XORed with the nonce. -/
def inNF (p l : Nat) : Vector NF 25 := Vector.ofFn fun i =>
  if i.val = p then mkXor (.atom (nonceS l)) (.atom (.var (tG i.val))) else .atom (.var (tG i.val))

/-- A round cut's state `l` in the normal form. -/
def lanesNF (l : Nat) : Vector NF 25 := Vector.ofFn fun i => .atom (.var (laneG i.val l))

/-- A head's parities of state `l` in the normal form. -/
def parNF (l : Nat) : Vector NF 5 := Vector.ofFn fun x => .atom (.var (parG x.val l))

/-- Round `j` from a head, state `l`. -/
def roundH (j l : Nat) : Vector NF 25 := (round (nfOps (rcNF j)) 5 (lanesNF l) (lanesNF l) (parNF l) 0).1

/-- Round `j` from a mid, state `l`: the parities its lanes'. -/
def roundM (j l : Nat) : Vector NF 25 :=
  (round (nfOps (rcNF j)) 5 (lanesNF l) (lanesNF l) (parities (nfOps .zero) (lanesNF l)) 0).1

/-- The tested lane of state `l`: lane 3 of rounds 22 and 23 from the rounds' end. -/
def testNF (l : Nat) : NF := (round (nfOps (rcNF 23)) 5 (roundH 22 l) (roundH 22 l)
  (parities (nfOps .zero) (roundH 22 l)) 0).1[3]

/-- The found nonce: the first plus the lane. -/
def foundS (j : Nat) : Sym := if j = 0 then .var firstG else .bin .add .W64 (.var firstG) (.lit j)

/-- The substitution's lanes are `L`'s, and its parities theirs when `par`. -/
def NfOk (σ : List (Nat × Sym)) (L : Nat → Vector NF 25) (par : Bool) : Prop :=
  ∀ l < 4, (∀ i (h : i < 25), NF.beq (toNF (sv σ (laneG i l))) (L l)[i] = true) ∧
    (par = true → ∀ x (h : x < 5), NF.beq (toNF (sv σ (parG x l))) (parities (nfOps .zero) (L l))[x] = true)

instance (σ : List (Nat × Sym)) (L : Nat → Vector NF 25) (par : Bool) : Decidable (NfOk σ L par) :=
  inferInstanceAs (Decidable (∀ l < 4, _))

end

/-! ## The prologue -/

public theorem chkE : edgeOk2 σf entry frameC 7 wE.S0 [(0, 0, 24)] = true := by heavy_decide

public theorem chkFret : exitOk 24 frameC.toCut wF.S0 (.var 16) [] = true ∧ wF.S0.reg .rax = some (.lit 0) := by
  heavy_decide

public theorem chkFB : ∀ p < 25, edgeOk2 (σB wF.S2) frameC (batch p) 8 wF.S2 limF = true := by heavy_decide

public theorem chkFr9 : wF.S2.reg .r9 =
    some (.bin .add .W64 (.lit 896) (.bin .add .W64 (.ptr 7 0) (.bin .shl .W64 (.var 4) (.lit 5)))) := by
  heavy_decide

/-! ## The batches and the rounds -/

public theorem chkB : ∀ p < 25, edgeOk2 (sigmaOf (outB p) headLoc headPar) (batch p) (head 0) 8 (outB p) limF = true ∧
    NfOk (sigmaOf (outB p) headLoc headPar) (inNF p) true := by heavy_decide

public theorem chkH : ∀ k < 11, edgeOk2 (sigmaOf (outH k) midLoc []) (head k) (mid k) 8 (outH k) limF = true ∧
    NfOk (sigmaOf (outH k) midLoc []) (roundH (2 * k)) false := by heavy_decide

public theorem chkM : ∀ k < 10, edgeOk2 (sigmaOf (outM k) headLoc headPar) (mid k) (head (k + 1)) 8 (outM k) limF = true ∧
    NfOk (sigmaOf (outM k) headLoc headPar) (roundM (2 * k + 1)) true := by heavy_decide

public theorem chkM10 : edgeOk2 (sigmaOf (outM 10) headLoc headPar) (mid 10) post 8 (outM 10) limF = true ∧
    NfOk (sigmaOf (outM 10) headLoc headPar) (roundM 21) true := by heavy_decide

/-! ## The test -/

public theorem chkP : edgeOk2 (σT wP.S0) post (test 0) 8 wP.S0 limF = true ∧
    (∀ l < 4, NF.beq (toNF (sv (σT wP.S0) (testG l))) (testNF l) = true) := by heavy_decide

public theorem chkPrdi : wP.S0.reg .rdi = some (.bin .shl .W32
    (.ite (SBool.cmp .ult .W64 (.bin .sub .W64 (.var 2) (.var firstG)) (.lit 4)).not (.lit 4)
      (.bin .sub .W64 (.var 2) (.var firstG))) (.lit 3)) := by heavy_decide

public theorem chkT : ∀ j < 4,
    (exitOk 24 (test j).toCut (sT j 0) (.var 16) limF = true ∧ (sT j 0).reg .rax = some (.lit 1) ∧
      (sT j 0).reg .rdx = some (foundS j)) ∧
    (j < 3 → edgeOk2 (σN (sT j 1)) (test j) (test (j + 1)) 8 (sT j 1) limF = true ∧
      (sT j 1).reg .rdi = some (.bin .add .W64 (.lit 18446744073709551608) (.var rdiG))) ∧
    (∀ p < 25, edgeOk2 (σX (sT j 2)) (test j) (batch p) 8 (sT j 2) limF = true) ∧
    (sT j 2).reg .rdx = some nxtS ∧
    (exitOk 24 (test j).toCut (sT j 3) (.var 16) limF = true ∧ (sT j 3).reg .rax = some (.lit 0)) := by
  heavy_decide

end ProverAsm.Keccak.X64.FirstNonce
