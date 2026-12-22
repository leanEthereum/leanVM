module

public import ProverAsm.Bus.X64.Balance.Decompose.Boundary
public import ProverAsm.Bus.X64.Balance.Decompose.Model

/-!
# `prove_balance`'s decomposition: the sides loop's facts

`PDec s`, the facts at the sides loop's head at side `s` (`cD s`): the direction flag clear, the inputs kept, the
owners' and the spans' addresses (ghosts 28, 29), the runtime at some `σ`, the entry's data memory kept; the
model's `(w, β, ζ)` from the prefix (`DecModel`), the data the loop reads (`DecStatic`) and the blocks the drops
free (`DecLive`); the sides loop's first `s` passes run on the
transcript (`sidesRun`) to the forms `fs` and the claims `cs`, the `ProverState` holding the proof so far
(`DecTranscript`); the claims at ghosts 34 to 36 (`ClaimsAt`); side `l < s`'s forms at ghost `78 + l`
(`SideFormsAt`), side `l ≥ s`'s still `BusForm::new`'s (Part C1's `SideOk`) in blocks `L` handed out since the
entry.

`pdec_init`: Part C1's `PD` (the claims empty) gives `PDec 0` when the facts `X` of the part before give `DecNeed`.
`PDec.same`: the facts hold in any state with the same memory and direction flag.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Balance ProverAsm.Bus.X64
open ProverAsm.Bus.X64.Balance.Forms LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier

@[expose] public section

/-- **The claims** `cs` in the `Vec` at ghosts 34 (capacity), 35 (buffer), 36 (length). -/
def ClaimsAt (d : DataMem) (g : Nat → BitVec 64) (cs : List ColumnClaim) : Prop :=
  (g 36).toNat = cs.length ∧ cs.length ≤ (g 34).toNat ∧
    ∀ i (h : i < cs.length), ColumnClaimAt d (off (g 35) (56 * i)) cs[i]

/-- **A side's six forms** `fs` from `b`, 72 bytes each. -/
def SideFormsAt (d : DataMem) (b : BitVec 64) (fs : Array BusForm) : Prop :=
  fs.size = 6 ∧ ∀ t (h : t < fs.size), BusFormAt d (off b (72 * t)) fs[t]

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs)

/-- **At the sides loop's head at side `s`** (`cD s`). -/
def PDec (s : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ InputsKept a m0 d.dmem ∧ g 28 = BitVec.ofNat 64 (stackArg m0 6) ∧
    g 29 = BitVec.ofNat 64 (stackArg m0 7) ∧ ∃ σ, RtAt rt σ0 m0 σ d ∧
    Kept m0.dmem d.dmem ∧
    ∃ w beta zeta sp bytes, DecModel a w beta zeta sp bytes ∧ DecStatic a σ0 m0 w beta zeta σ g d ∧
      DecLive σ0 m0 σ g d ∧ ∃ fs cs sp' bytes',
        transcriptRun (sidesRun a (w, beta, zeta) s) sp = some ((fs, cs), sp', bytes') ∧
        DecTranscript a S σ0 m0 sp' (bytes ++ bytes') σ g d ∧ ClaimsAt d.dmem g cs ∧
        (∀ l < s, SideFormsAt d.dmem (g (78 + l)) (fs.getD l #[])) ∧
        ∃ L, Blocks σ0 m0 σ d L ∧ ∀ l, s ≤ l → l < 3 → SideOk d.dmem L (g (78 + l))

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData} {a : BalanceArgs}

/-- **The stack below the pushes** was data memory at the entry and none of the runtime's. -/
theorem below_entry (hrt : RtPre rt S σ0 m0) {p : BitVec 64} (hp : Below S m0 p) : ¬σ0.own p ∧ ¬Unm m0 p := by
  obtain ⟨⟨hS0, -, hmap⟩, -, -, hscr, -, -⟩ := hrt
  unfold Below InRange at hp
  refine ⟨hscr p (by unfold scratchRet InRange; omega), fun hu => ?_⟩
  have hm := hmap ((p - (rspOf m0 - BitVec.ofNat 64 S)).toNat) (by omega)
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at hm
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at hm
  cases hm

/-- **The sides loop's start**: Part C1's `PD`, the claims empty, gives `PDec 0`, when the facts `X` of the part
before give `DecNeed`. -/
theorem pdec_init {X : XFacts} (hX : ∀ g σ (md : MachineData), X g σ md.dmem → DecNeed a S σ0 m0 σ g md)
    (hrt0 : RtPre rt S σ0 m0) {g : Nat → BitVec 64} {d : MachineData} (h : PD rt S σ0 m0 a X g d)
    (h28 : g 28 = BitVec.ofNat 64 (stackArg m0 6)) :
    PDec rt S σ0 m0 a 0 g d := by
  obtain ⟨hdf, h29, σ, Lc, Lo, ⟨hrt, hk0, hsn, hbl, hin⟩, hsd, hLc, -, -, h36⟩ := h
  rw [hLc, List.nil_append] at hsn hbl
  obtain ⟨w, beta, zeta, sp, bytes, hM, hS, hT, hL⟩ :=
    decNeed_of_snap hX (fun _ hp => below_entry hrt0 hp) hsn
  refine ⟨hdf, hin, h28, h29, σ, hrt, hk0, w, beta, zeta, sp, bytes, hM, hS, hL, [], [], sp, [], rfl,
    by rwa [List.append_nil], ⟨by rw [h36]; rfl, Nat.zero_le _, fun i h => absurd h (Nat.not_lt_zero _)⟩,
    fun l hl => absurd hl (Nat.not_lt_zero _), Lo, hbl, fun l _ hl => hsd l hl⟩

/-- **The facts in a state with the same memory and direction flag**: `PDec` reads nothing else. -/
theorem PDec.same {s : Nat} {g : Nat → BitVec 64} {d d' : MachineData} (h : PDec rt S σ0 m0 a s g d)
    (hm : d'.dmem = d.dmem) (hdf : d'.df = d.df) : PDec rt S σ0 m0 a s g d' := by
  obtain ⟨r, z, st, df, dm⟩ := d'
  simp only at hm hdf
  subst hm hdf
  exact h

end

end

end ProverAsm.Bus.X64.Balance.Decompose
