module

public import ProverAsm.Heavy
public import ProverAsm.Keccak.X64.FirstNonce.EdgeFast
public meta import ProverAsm.Keccak.X64.FirstNonce.EdgeFast
public import ProverAsm.Keccak.X64.FirstNonce.WalksA
public import ProverAsm.Keccak.X64.FirstNonce.WalksB
public meta import ProverAsm.Keccak.X64.FirstNonce.WalksA
public meta import ProverAsm.Keccak.X64.FirstNonce.WalksB
-- The walks' states, which `decide +kernel` unfolds (`heavy_decide` in kernel mode).
import all ProverAsm.Keccak.X64.FirstNonce.WalksA
import all ProverAsm.Keccak.X64.FirstNonce.WalksB

/-!
# `first_nonce`'s edges, checked

Each walk's leaf is at its target cut under its substitution (`edgeOk2`), returns (`exitOk`), and
its lanes' normal forms are the model's (`ProverAsm.Keccak.X64.Norm`): a batch's state the
template with lane `at` XORed with the nonce (`inNF`), a round the model's round over `nfOps` with
the round constant a literal, the tested lanes the last two rounds' lane 3 (`testNF`).

The kernel decides the edges in their fast form (`edgeOkF`, `FirstNonce/EdgeFast.lean`), each
substitution's ghosts from its least (`k0`); an edge into a batch's head once, for lane `at` 0
(`edgeOkF_aliases`). One `heavy_decide` per edge of the batches and the rounds, whose checks hold
some GB of the kernel's caches each, and per family otherwise.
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
  ∀ l < 4, (∀ i (h : i < 25), NF.beq (toNF (svK σ (laneG i l))) (L l)[i] = true) ∧
    (par = true → ∀ x (h : x < 5), NF.beq (toNF (svK σ (parG x l))) (parities (nfOps .zero) (L l))[x] = true)

instance (σ : List (Nat × Sym)) (L : Nat → Vector NF 25) (par : Bool) : Decidable (NfOk σ L par) :=
  inferInstanceAs (Decidable (∀ l < 4, _))

end

/-! ## The prologue -/

/-- The batch's head at lane `at` `p` is lane 0's but for R9's alias. -/
theorem batch_eq (p : Nat) : batch p = { batch 0 with aliases := [(.var r9G, 7, 896 + 32 * p)] } := rfl

/-- An edge into the batch's head, checked for lane 0. -/
theorem edge_batch {k0 : Nat} {σ : List (Nat × Sym)} {A : Cut2} {S : SState}
    (h : edgeOkF k0 σ A (batch 0) 8 S limF = true) (p : Nat) : edgeOk2 σ A (batch p) 8 S limF = true :=
  edgeOk2_of_edgeOkF (by rw [batch_eq, edgeOkF_aliases]; exact h)

theorem chkEF : edgeOkF 23 σf entry frameC 7 wE.S0 [(0, 0, 24)] = true := by heavy_decide

public theorem chkE : edgeOk2 σf entry frameC 7 wE.S0 [(0, 0, 24)] = true := edgeOk2_of_edgeOkF chkEF

public theorem chkFret : exitOk 24 frameC.toCut wF.S0 (.var 16) [] = true ∧ wF.S0.reg .rax = some (.lit 0) := by
  heavy_decide

theorem chkFBF : edgeOkF 30 (σB wF.S2) frameC (batch 0) 8 wF.S2 limF = true := by heavy_decide

public theorem chkFB : ∀ p < 25, edgeOk2 (σB wF.S2) frameC (batch p) 8 wF.S2 limF = true :=
  fun p _ => edge_batch chkFBF p

public theorem chkFr9 : wF.S2.reg .r9 =
    some (.bin .add .W64 (.lit 896) (.bin .add .W64 (.ptr 7 0) (.bin .shl .W64 (.var 4) (.lit 5)))) := by
  heavy_decide

/-! ## The batches and the rounds -/

-- One theorem per edge: the kernel's cache of a `decide +kernel` holds a few GB per round edge, which it
-- frees between declarations.

@[expose] public section

/-- Batch `p`'s edge into the rounds, its states the template with the nonces. -/
abbrev EdgeB (p : Nat) : Prop :=
  edgeOkF 100 (sigmaOf (outB p) headLoc headPar) (batch p) (head 0) 8 (outB p) limF = true ∧
    NfOk (sigmaOf (outB p) headLoc headPar) (inNF p) true

/-- Turn `k`'s first round. -/
abbrev EdgeH (k : Nat) : Prop :=
  edgeOkF 100 (sigmaOf (outH k) midLoc []) (head k) (mid k) 8 (outH k) limF = true ∧
    NfOk (sigmaOf (outH k) midLoc []) (roundH (2 * k)) false

/-- Turn `k`'s second round. -/
abbrev EdgeM (k : Nat) : Prop :=
  edgeOkF 100 (sigmaOf (outM k) headLoc headPar) (mid k) (if k < 10 then head (k + 1) else post) 8
      (outM k) limF = true ∧
    NfOk (sigmaOf (outM k) headLoc headPar) (roundM (2 * k + 1)) true

end

theorem chkB0 : EdgeB 0 := by heavy_decide
theorem chkB1 : EdgeB 1 := by heavy_decide
theorem chkB2 : EdgeB 2 := by heavy_decide
theorem chkB3 : EdgeB 3 := by heavy_decide
theorem chkB4 : EdgeB 4 := by heavy_decide
theorem chkB5 : EdgeB 5 := by heavy_decide
theorem chkB6 : EdgeB 6 := by heavy_decide
theorem chkB7 : EdgeB 7 := by heavy_decide
theorem chkB8 : EdgeB 8 := by heavy_decide
theorem chkB9 : EdgeB 9 := by heavy_decide
theorem chkB10 : EdgeB 10 := by heavy_decide
theorem chkB11 : EdgeB 11 := by heavy_decide
theorem chkB12 : EdgeB 12 := by heavy_decide
theorem chkB13 : EdgeB 13 := by heavy_decide
theorem chkB14 : EdgeB 14 := by heavy_decide
theorem chkB15 : EdgeB 15 := by heavy_decide
theorem chkB16 : EdgeB 16 := by heavy_decide
theorem chkB17 : EdgeB 17 := by heavy_decide
theorem chkB18 : EdgeB 18 := by heavy_decide
theorem chkB19 : EdgeB 19 := by heavy_decide
theorem chkB20 : EdgeB 20 := by heavy_decide
theorem chkB21 : EdgeB 21 := by heavy_decide
theorem chkB22 : EdgeB 22 := by heavy_decide
theorem chkB23 : EdgeB 23 := by heavy_decide
theorem chkB24 : EdgeB 24 := by heavy_decide

theorem chkH0 : EdgeH 0 := by heavy_decide
theorem chkH1 : EdgeH 1 := by heavy_decide
theorem chkH2 : EdgeH 2 := by heavy_decide
theorem chkH3 : EdgeH 3 := by heavy_decide
theorem chkH4 : EdgeH 4 := by heavy_decide
theorem chkH5 : EdgeH 5 := by heavy_decide
theorem chkH6 : EdgeH 6 := by heavy_decide
theorem chkH7 : EdgeH 7 := by heavy_decide
theorem chkH8 : EdgeH 8 := by heavy_decide
theorem chkH9 : EdgeH 9 := by heavy_decide
theorem chkH10 : EdgeH 10 := by heavy_decide

theorem chkM0 : EdgeM 0 := by heavy_decide
theorem chkM1 : EdgeM 1 := by heavy_decide
theorem chkM2 : EdgeM 2 := by heavy_decide
theorem chkM3 : EdgeM 3 := by heavy_decide
theorem chkM4 : EdgeM 4 := by heavy_decide
theorem chkM5 : EdgeM 5 := by heavy_decide
theorem chkM6 : EdgeM 6 := by heavy_decide
theorem chkM7 : EdgeM 7 := by heavy_decide
theorem chkM8 : EdgeM 8 := by heavy_decide
theorem chkM9 : EdgeM 9 := by heavy_decide
theorem chkM10F : EdgeM 10 := by heavy_decide

theorem chkBF : ∀ p < 25, EdgeB p
  | 0, _ => chkB0
  | 1, _ => chkB1
  | 2, _ => chkB2
  | 3, _ => chkB3
  | 4, _ => chkB4
  | 5, _ => chkB5
  | 6, _ => chkB6
  | 7, _ => chkB7
  | 8, _ => chkB8
  | 9, _ => chkB9
  | 10, _ => chkB10
  | 11, _ => chkB11
  | 12, _ => chkB12
  | 13, _ => chkB13
  | 14, _ => chkB14
  | 15, _ => chkB15
  | 16, _ => chkB16
  | 17, _ => chkB17
  | 18, _ => chkB18
  | 19, _ => chkB19
  | 20, _ => chkB20
  | 21, _ => chkB21
  | 22, _ => chkB22
  | 23, _ => chkB23
  | 24, _ => chkB24
  | _ + 25, h => absurd h (by omega)

theorem chkHF : ∀ k < 11, EdgeH k
  | 0, _ => chkH0
  | 1, _ => chkH1
  | 2, _ => chkH2
  | 3, _ => chkH3
  | 4, _ => chkH4
  | 5, _ => chkH5
  | 6, _ => chkH6
  | 7, _ => chkH7
  | 8, _ => chkH8
  | 9, _ => chkH9
  | 10, _ => chkH10
  | _ + 11, h => absurd h (by omega)

theorem chkMF : ∀ k < 11, EdgeM k
  | 0, _ => chkM0
  | 1, _ => chkM1
  | 2, _ => chkM2
  | 3, _ => chkM3
  | 4, _ => chkM4
  | 5, _ => chkM5
  | 6, _ => chkM6
  | 7, _ => chkM7
  | 8, _ => chkM8
  | 9, _ => chkM9
  | 10, _ => chkM10F
  | _ + 11, h => absurd h (by omega)

public theorem chkB : ∀ p < 25, edgeOk2 (sigmaOf (outB p) headLoc headPar) (batch p) (head 0) 8 (outB p) limF = true ∧
    NfOk (sigmaOf (outB p) headLoc headPar) (inNF p) true :=
  fun p hp => ⟨edgeOk2_of_edgeOkF (chkBF p hp).1, (chkBF p hp).2⟩

public theorem chkH : ∀ k < 11, edgeOk2 (sigmaOf (outH k) midLoc []) (head k) (mid k) 8 (outH k) limF = true ∧
    NfOk (sigmaOf (outH k) midLoc []) (roundH (2 * k)) false :=
  fun k hk => ⟨edgeOk2_of_edgeOkF (chkHF k hk).1, (chkHF k hk).2⟩

public theorem chkM : ∀ k < 10, edgeOk2 (sigmaOf (outM k) headLoc headPar) (mid k) (head (k + 1)) 8 (outM k) limF = true ∧
    NfOk (sigmaOf (outM k) headLoc headPar) (roundM (2 * k + 1)) true := fun k hk => by
  have h := chkMF k (by omega)
  simp only [EdgeM, hk, ↓reduceIte] at h
  exact ⟨edgeOk2_of_edgeOkF h.1, h.2⟩

public theorem chkM10 : edgeOk2 (sigmaOf (outM 10) headLoc headPar) (mid 10) post 8 (outM 10) limF = true ∧
    NfOk (sigmaOf (outM 10) headLoc headPar) (roundM 21) true :=
  ⟨edgeOk2_of_edgeOkF chkM10F.1, chkM10F.2⟩

/-! ## The test -/

theorem chkPF : edgeOkF 62 (σT wP.S0) post (test 0) 8 wP.S0 limF = true ∧
    (∀ l < 4, NF.beq (toNF (svK (σT wP.S0) (testG l))) (testNF l) = true) := by heavy_decide

public theorem chkP : edgeOk2 (σT wP.S0) post (test 0) 8 wP.S0 limF = true ∧
    (∀ l < 4, NF.beq (toNF (sv (σT wP.S0) (testG l))) (testNF l) = true) :=
  ⟨edgeOk2_of_edgeOkF chkPF.1, fun l hl => svK_eq (σT wP.S0) (testG l) ▸ chkPF.2 l hl⟩

public theorem chkPrdi : wP.S0.reg .rdi = some (.bin .shl .W32
    (.ite (SBool.cmp .ult .W64 (.bin .sub .W64 (.var 2) (.var firstG)) (.lit 4)).not (.lit 4)
      (.bin .sub .W64 (.var 2) (.var firstG))) (.lit 3)) := by heavy_decide

theorem chkTF : ∀ j < 4,
    (exitOk 24 (test j).toCut (sT j 0) (.var 16) limF = true ∧ (sT j 0).reg .rax = some (.lit 1) ∧
      (sT j 0).reg .rdx = some (foundS j)) ∧
    (j < 3 → edgeOkF 62 (σN (sT j 1)) (test j) (test (j + 1)) 8 (sT j 1) limF = true ∧
      (sT j 1).reg .rdi = some (.bin .add .W64 (.lit 18446744073709551608) (.var rdiG))) ∧
    edgeOkF 60 (σX (sT j 2)) (test j) (batch 0) 8 (sT j 2) limF = true ∧
    (sT j 2).reg .rdx = some nxtS ∧
    (exitOk 24 (test j).toCut (sT j 3) (.var 16) limF = true ∧ (sT j 3).reg .rax = some (.lit 0)) := by
  heavy_decide

public theorem chkT : ∀ j < 4,
    (exitOk 24 (test j).toCut (sT j 0) (.var 16) limF = true ∧ (sT j 0).reg .rax = some (.lit 1) ∧
      (sT j 0).reg .rdx = some (foundS j)) ∧
    (j < 3 → edgeOk2 (σN (sT j 1)) (test j) (test (j + 1)) 8 (sT j 1) limF = true ∧
      (sT j 1).reg .rdi = some (.bin .add .W64 (.lit 18446744073709551608) (.var rdiG))) ∧
    (∀ p < 25, edgeOk2 (σX (sT j 2)) (test j) (batch p) 8 (sT j 2) limF = true) ∧
    (sT j 2).reg .rdx = some nxtS ∧
    (exitOk 24 (test j).toCut (sT j 3) (.var 16) limF = true ∧ (sT j 3).reg .rax = some (.lit 0)) :=
  fun j hj => by
    obtain ⟨h0, hN, hX, h2, h3⟩ := chkTF j hj
    exact ⟨h0, fun h => ⟨edgeOk2_of_edgeOkF (hN h).1, (hN h).2⟩, fun p _ => edge_batch hX p, h2, h3⟩

end ProverAsm.Keccak.X64.FirstNonce
