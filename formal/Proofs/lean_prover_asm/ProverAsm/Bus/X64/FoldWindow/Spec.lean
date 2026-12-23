module

public import ProverAsm.Bus.X64.FoldWindow.Tail
public import ProverAsm.Heavy

/-!
# `fold_scalar`'s window meets its contract

`foldWindowSpec`: the ingested code placed on the host meets `FoldWindowSpec`, given `memcpy`'s
contract with `Sm` bytes of stack and `Sm + 448`. The cuts as a table (`node`, `fact`), each cut's
step (`cut_step`), and `Cfg.spec2` with the measure `μ`: the search's cuts above every loop cut (its
size left at `s3`); in the loops, lexicographically the scalars left after the slot (ghost 33), then
within the slot its row cuts (by the slot's scalars left, ghost 45, then the position in the row's
chain), above its copy's cuts (the loop's by its bytes left).
-/

namespace ProverAsm.Bus.X64.FoldWindow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverX64V3Clmul.Bus.FoldScalarClosure2 (code)

set_option Elab.async false

@[expose] public section

/-- The cuts after the entry. -/
def node : Nat → Cut2
  | 0 => c0 | 1 => s3 | 2 => s4 | 3 => j5 | 4 => h7 | 5 => h8 | 6 => n22 | 7 => pk | 8 => r18 | 9 => rw
  | 10 => q1 | 11 => q2 | 12 => p2 | 13 => st | 14 => st2 | 15 => c304 | 16 => c328 | 17 => c348
  | 18 => c360 | 19 => c55 | _ => c65

/-- The cuts' facts. -/
def fact [Kraken.Labels] (S n : Nat) (id : List (Nat × Nat)) (values : Array E) (r : E) (base : Nat)
    (m0 : MachineData) (j : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => Bs S n m0 g d ∧ match j with
    | 0 => True | 1 => Q3 id base m0 g d | 2 => Q4 id base m0 g d | 3 => Q5 id base m0 g d
    | 4 => Q7 n id values r base m0 g d | 5 => Q8 n id values r base m0 g d | 6 => QN n id values r base m0 g d
    | 7 => QP n id values r base m0 g d | 8 => QR n id values r base m0 g d | 9 => QW [] n id values r base m0 g d
    | 10 => QW Fq1 n id values r base m0 g d | 11 => QW Fq2 n id values r base m0 g d
    | 12 => QW Fp2 n id values r base m0 g d | 13 => QS n id values r base m0 g d
    | 14 => QS n id values r base m0 g d | 15 => Q304 n id values r base m0 g d
    | 16 => Q328 n id values r base m0 g d | 17 => Q348 n id values r base m0 g d
    | 18 => Q360 n id values r base m0 g d | 19 => Q55 n id values r base m0 g d
    | _ => Q65 n id values r base m0 g d

/-- A slot's room in the measure: above all its cuts. -/
def K : Nat := 1024

/-- Above every loop cut's measure. -/
def big : Nat := 2 ^ 80

/-- A row cut of the slot: its scalars left (ghost 45), then the position `p` in the row's chain. -/
def rowμ (g : Nat → BitVec 64) (p : Nat) : Nat := K * (g 33).toNat + 400 + 16 * min (g 45).toNat 8 + p

/-- The measure. -/
def μ (j : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat :=
  match j with
  | 0 => big + 2 ^ 64 + 10 | 1 => big + 3 + (g 30).toNat | 2 => big + 2 | 3 => big + 1
  | 4 => K * (g 33).toNat | 5 => rowμ g 12 | 6 => rowμ g 11 | 7 => rowμ g 10 | 8 => rowμ g 9 | 9 => rowμ g 8
  | 10 => rowμ g 7 | 11 => rowμ g 6 | 12 => rowμ g 5 | 13 => rowμ g 4 | 14 => rowμ g 3 | 15 => rowμ g 13
  | 16 => K * (g 33).toNat + 301 | 17 => K * (g 33).toNat + 300
  | 18 => K * (g 33).toNat + 3 + (min (g 108).toNat 192 - (g 107).toNat)
  | 19 => K * (g 33).toNat + 2 | _ => K * (g 33).toNat + 1

end

public section

/-- A row cut's measure through a step that keeps the slot's scalars left. -/
theorem rowμ_k3 {g g' : Nat → BitVec 64} (h : K3 g g') (p : Nat) : rowμ g' p = rowμ g p := by
  unfold rowμ; rw [h.1, h.2]

theorem loopμ_lt (g : Nat → BitVec 64) (t : Nat) (ht : t ≤ 2 ^ 70) : K * (g 33).toNat + t < big := by
  have := (g 33).isLt; unfold K big; omega

section
variable [Host] {k S Sm n : Nat} {identity : List (Nat × Nat)} {values : Array E} {r : E} {base : Nat}
  {m0 : MachineData}

/-- **Each cut's step.** -/
theorem cut_step (hp : Placed code k) (hI : Inp S identity values r base n m0) (hcpy : MemcpySpec Sm)
    (hSm : Sm + 448 ≤ S) (j : Nat) (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 440 (Out S n m0) ((fun _ => NoH) j) (node j) (fact S n identity values r base m0 j) g st) :
    Eventually (step1 Host.exe) (fun st' => Ret S n identity values r base m0 st' ∨ ∃ j' g',
      At2 k m0 440 (Out S n m0) ((fun _ => NoH) j') (node j') (fact S n identity values r base m0 j') g' st' ∧
        μ j' g' st'.data < μ j g st.data) st := by
  have hS : 448 ≤ S := by omega
  have b33 : ∀ g : Nat → BitVec 64, K * (g 33).toNat + 1024 ≤ 2 ^ 75 := fun g => by
    have := (g 33).isLt; unfold K; omega
  match j, hA with
  | 0, hA =>
    refine (c0_step hp hI hS hA).mono fun st' ⟨g', h⟩ => .inr ?_
    rcases h with h | h | h
    · exact ⟨3, g', h, by simp only [μ]; omega⟩
    · exact ⟨2, g', h, by simp only [μ]; omega⟩
    · exact ⟨1, g', h, by have := (g' 30).isLt; simp only [μ]; omega⟩
  | 1, hA =>
    refine (s3_step hp hI hS hA).mono fun st' ⟨g', h⟩ => .inr ?_
    rcases h with ⟨h, hlt⟩ | h
    · exact ⟨1, g', h, by simp only [μ]; omega⟩
    · exact ⟨2, g', h, by simp only [μ]; omega⟩
  | 2, hA => exact (s4_step hp hI hS hA).mono fun st' ⟨g', h⟩ => .inr ⟨3, g', h, by simp only [μ]; omega⟩
  | 3, hA =>
    refine (j5_step hp hI hS hA).mono fun st' h => h.imp id fun ⟨g', h⟩ => ⟨4, g', h, ?_⟩
    have := loopμ_lt g' 0 (by decide)
    simp only [μ]; omega
  | 4, hA =>
    refine (h7_step hp hI hS hA).mono fun st' ⟨g', h, h33⟩ => .inr ⟨5, g', h, ?_⟩
    simp only [μ, rowμ]; unfold K; omega
  | 5, hA =>
    refine (h8_step hp hI hS hA).mono fun st' ⟨g', h, hk⟩ => .inr ?_
    rcases h with h | h
    · exact ⟨6, g', h, by simp only [μ]; rw [rowμ_k3 hk]; unfold rowμ; omega⟩
    · exact ⟨8, g', h, by simp only [μ]; rw [rowμ_k3 hk]; unfold rowμ; omega⟩
  | 6, hA =>
    refine (n22_step hp hI hS hA).mono fun st' ⟨g', h, hk⟩ => .inr ?_
    rcases h with h | h
    · exact ⟨8, g', h, by simp only [μ]; rw [rowμ_k3 hk]; unfold rowμ; omega⟩
    · exact ⟨7, g', h, by simp only [μ]; rw [rowμ_k3 hk]; unfold rowμ; omega⟩
  | 7, hA =>
    exact (pk_step hp hI hS hA).mono fun st' ⟨g', h, hk⟩ =>
      .inr ⟨8, g', h, by simp only [μ]; rw [rowμ_k3 hk]; unfold rowμ; omega⟩
  | 8, hA =>
    refine (r18_step hp hI hS hA).mono fun st' ⟨g', h, hk⟩ => .inr ?_
    rcases h with h | h
    · exact ⟨13, g', h, by simp only [μ]; rw [rowμ_k3 hk]; unfold rowμ; omega⟩
    · exact ⟨9, g', h, by simp only [μ]; rw [rowμ_k3 hk]; unfold rowμ; omega⟩
  | 9, hA =>
    exact (rw_step hp hI hS hA).mono fun st' ⟨g', h, hk⟩ =>
      .inr ⟨10, g', h, by simp only [μ]; rw [rowμ_k3 hk]; unfold rowμ; omega⟩
  | 10, hA =>
    exact (q1_step hp hI hS hA).mono fun st' ⟨g', h, hk⟩ =>
      .inr ⟨11, g', h, by simp only [μ]; rw [rowμ_k3 hk]; unfold rowμ; omega⟩
  | 11, hA =>
    exact (q2_step hp hI hS hA).mono fun st' ⟨g', h, hk⟩ =>
      .inr ⟨12, g', h, by simp only [μ]; rw [rowμ_k3 hk]; unfold rowμ; omega⟩
  | 12, hA =>
    exact (p2_step hp hI hS hA).mono fun st' ⟨g', h, hk⟩ =>
      .inr ⟨13, g', h, by simp only [μ]; rw [rowμ_k3 hk]; unfold rowμ; omega⟩
  | 13, hA =>
    exact (st_step hp hI hS hA).mono fun st' ⟨g', h, hk⟩ =>
      .inr ⟨14, g', h, by simp only [μ]; rw [rowμ_k3 hk]; unfold rowμ; omega⟩
  | 14, hA =>
    obtain ⟨-, k0, j, hq, -⟩ := hA.p
    have h8 : (g 45).toNat ≤ 8 := by have := hq.left; have := hq.sl.sz; omega
    exact (st2_step hp hI hS hcpy hSm hA).mono fun st' ⟨g', h, h33, h45⟩ =>
      .inr ⟨15, g', h, by simp only [μ, rowμ]; rw [h33]; omega⟩
  | 15, hA =>
    refine (c304_step hp hI hS hA).mono fun st' ⟨g', h, hk⟩ => .inr ?_
    rcases h with h | h
    · exact ⟨5, g', h, by simp only [μ]; rw [rowμ_k3 hk]; unfold rowμ; omega⟩
    · exact ⟨16, g', h, by simp only [μ, rowμ]; rw [hk.1]; omega⟩
  | 16, hA =>
    exact (c328_step hp hI hS hcpy hSm hA).mono fun st' ⟨g', h, h33⟩ =>
      .inr ⟨17, g', h, by simp only [μ]; rw [h33]; omega⟩
  | 17, hA =>
    refine (c348_step hp hI hS hA).mono fun st' ⟨g', h, h33⟩ => .inr ?_
    rcases h with h | h
    · exact ⟨19, g', h, by simp only [μ]; rw [h33]; omega⟩
    · exact ⟨18, g', h, by simp only [μ]; rw [h33]; omega⟩
  | 18, hA =>
    obtain ⟨-, k0, hq, h108, -, h107, -⟩ := hA.p
    have h104 := hq.h104
    have hs4 := hq.qc.sl.four
    unfold Q108 at h108
    have h192 : (g 108).toNat ≤ 192 := by omega
    refine (c360_step hp hI hS hA).mono fun st' ⟨g', h, h33⟩ => .inr ?_
    rcases h with ⟨h, e108, e107⟩ | h
    · exact ⟨18, g', h, by simp only [μ]; rw [h33, e108, e107]; omega⟩
    · exact ⟨19, g', h, by simp only [μ]; rw [h33]; omega⟩
  | 19, hA =>
    exact (c55_step hp hI hS hcpy hSm hA).mono fun st' ⟨g', h, h33⟩ =>
      .inr ⟨20, g', h, by simp only [μ]; rw [h33]; omega⟩
  | j + 20, hA =>
    have hμ : μ (j + 20) g st.data = K * (g 33).toNat + 1 := by unfold μ; split <;> omega
    exact (c65_step hp hI hS hA).mono fun st' h => h.imp id fun ⟨g', h, h33⟩ =>
      ⟨4, g', h, by rw [hμ]; simp only [μ]; rw [h33]; omega⟩

/-- **`fold_scalar`'s window meets `FoldWindowSpec`**, with `memcpy`'s contract for `Sm` bytes of
stack and `Sm + 448` bytes for the window. -/
theorem foldWindowSpec (hp : Placed code k) (hcpy : MemcpySpec Sm) (hSm : Sm + 448 ≤ S) : FoldWindowSpec S := by
  intro identity values r base n inputs m0 hpre
  have hI := pre_inp hpre
  have hS : 448 ≤ S := by omega
  have hl : Kraken.label! foldWindowLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp hI hS) fun st ⟨g, hA⟩ => ?_
  refine (Cfg.spec2 node (fun _ => NoH) (fact S n identity values r base m0) μ
    (fun j g st hA => cut_step hp hI hcpy hSm j g st hA) (j := 0) hA).mono fun _ h => .inl h

end

end

#guard_axioms foldWindowSpec

end ProverAsm.Bus.X64.FoldWindow
