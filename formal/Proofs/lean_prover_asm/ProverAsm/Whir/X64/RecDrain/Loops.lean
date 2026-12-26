module

public import ProverAsm.Whir.X64.RecDrain.Prod15

/-!
# The trampoline: the loops end

The loops' cuts as a table (`node`, `fact`), each cut's step (`cut_step`), and `Cfg.spec2` with the
measure `μ`: `10000` per chunk left, `4` per row left in the chunk, the cut's phase within a row
(`h8` and `h15` 3, `l18` and `l115` 2, `l28` and `l215` 1), the chunks' loop head above every row
(`9000`). The chunk is ghost 30, minus the rows left ghost 48. From the chunks' loop head the machine
stops or writes the slot back (`loops_end`).
-/

namespace ProverAsm.Whir.X64.RecDrain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverX64V3Clmul.Whir.RecursiveProverWithPreparedBasisClosure2Closure1

set_option Elab.async false

@[expose] public section

/-- The loops' cuts. -/
def node : Nat → Cut2
  | 0 => oh | 1 => h8 | 2 => l18 | 3 => l28 | 4 => h15 | 5 => l115 | _ => l215

/-- Their facts. -/
def fact [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (P : Prm) (c : Claim) :
    Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => POh rt σ0 m0 P c | 1 => P8 rt σ0 m0 P c | 2 => P18 rt σ0 m0 P c | 3 => P28 rt σ0 m0 P c
  | 4 => P15 rt σ0 m0 P c | 5 => P115 rt σ0 m0 P c | _ => P215 rt σ0 m0 P c

/-- The measure. -/
def μ (c : Claim) : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, g, _ => 10000 * (c.stop - (g 30).toNat) + 9000
  | 1, g, _ => 10000 * (c.stop - (g 30).toNat) + 4 * (-(g 48)).toNat + 3
  | 2, g, _ => 10000 * (c.stop - (g 30).toNat) + 4 * (-(g 48)).toNat + 2
  | 3, g, _ => 10000 * (c.stop - (g 30).toNat) + 4 * (-(g 48)).toNat + 1
  | 4, g, _ => 10000 * (c.stop - (g 30).toNat) + 4 * (-(g 48)).toNat + 3
  | 5, g, _ => 10000 * (c.stop - (g 30).toNat) + 4 * (-(g 48)).toNat + 2
  | _, g, _ => 10000 * (c.stop - (g 30).toNat) + 4 * (-(g 48)).toNat + 1

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {P : Prm} {c : Claim} {σ0 : RtState}
  {m0 : MachineData}

omit [Host] in
/-- At an inner loop's head the rows left are at most a chunk's. -/
theorem rows_le [Kraken.Labels] {Sl : (Nat → BitVec 64) → Nat → Prop} {F : E → (Nat → BitVec 64) → Prop}
    {g : Nat → BitVec 64} {d : MachineData} (h : PIn rt σ0 m0 P c Sl F g d) :
    (-(g 48)).toNat ≤ 2048 := by
  obtain ⟨-, t, j, -, ⟨hj, -, -, -, h48⟩, -⟩ := h
  have hr : rowsOf P.p.length t ≤ 2048 := by unfold rowsOf chunkHi chunkLo roundChunk; omega
  rw [h48, negToNat (by omega)]
  omega

/-- The chunk is below `stop` and below `2^64`. -/
theorem chunk_of (hpre : Pre rt S P c σ0 m0) {g : Nat → BitVec 64} {t : Nat} (h : Lp P c g t) :
    (g 30).toNat = t ∧ t < c.stop := by
  obtain ⟨-, htl, h30, -⟩ := h
  have := chunk_lt hpre htl
  have := n_lt hpre
  exact ⟨by rw [h30, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], htl⟩

/-- **Each loop cut's step.** -/
theorem cut_step (hp : Placed code k) (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S) (j : Nat)
    (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 112 (Out σ0 S m0) noH (node j) (fact rt σ0 m0 P c j) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (AtStop st' ∨ ∃ g', At2 k m0 112 (Out σ0 S m0) noH ex (PX rt σ0 m0 P c) g' st' (rtRel σ0.own)) ∨ ∃ j' g',
        At2 k m0 112 (Out σ0 S m0) noH (node j') (fact rt σ0 m0 P c j') g' st' (rtRel σ0.own) ∧
          μ c j' g' st'.data < μ c j g st.data) st := by
  match j, hA with
  | 0, hA =>
    obtain ⟨-, t, hLp, -⟩ := hA.p
    obtain ⟨e30, htl⟩ := chunk_of hpre hLp
    exact Eventually.mono (oh_step hp hpre hS hA) fun st' h => by
      rcases h with h | ⟨g', h, h30⟩ | ⟨g', h, h30⟩
      · exact .inl (.inl h)
      · refine .inr ⟨1, g', h, ?_⟩
        have := rows_le h.p
        simp only [μ, h30]
        omega
      · refine .inr ⟨4, g', h, ?_⟩
        have := rows_le h.p
        simp only [μ, h30]
        omega
  | 1, hA =>
    exact Eventually.mono (h8_step hp hpre hS hA) fun st' ⟨g', h, e30, e48⟩ =>
      .inr ⟨2, g', h, by simp only [μ, e30, e48]; omega⟩
  | 2, hA =>
    exact Eventually.mono (l18_step hp hpre hS hA) fun st' ⟨g', h, e30, e48⟩ =>
      .inr ⟨3, g', h, by simp only [μ, e30, e48]; omega⟩
  | 3, hA =>
    obtain ⟨-, t, -, hLp, -⟩ := hA.p
    obtain ⟨e30, htl⟩ := chunk_of hpre hLp
    exact Eventually.mono (l28_step hp hpre hS hA) fun st' h => by
      rcases h with ⟨g', h, h30, h48⟩ | ⟨g', h, h30⟩ | ⟨g', h⟩
      · refine .inr ⟨1, g', h, ?_⟩
        simp only [μ, h30]
        omega
      · refine .inr ⟨0, g', h, ?_⟩
        simp only [μ, h30]
        omega
      · exact .inl (.inr ⟨g', h⟩)
  | 4, hA =>
    exact Eventually.mono (h15_step hp hpre hS hA) fun st' ⟨g', h, e30, e48⟩ =>
      .inr ⟨5, g', h, by simp only [μ, e30, e48]; omega⟩
  | 5, hA =>
    exact Eventually.mono (l115_step hp hpre hS hA) fun st' ⟨g', h, e30, e48⟩ =>
      .inr ⟨6, g', h, by simp only [μ, e30, e48]; omega⟩
  | j + 6, hA =>
    obtain ⟨-, t, -, hLp, -⟩ := hA.p
    obtain ⟨e30, htl⟩ := chunk_of hpre hLp
    have hμ : μ c (j + 6) g st.data =
        10000 * (c.stop - (g 30).toNat) + 4 * (-(g 48)).toNat + 1 := by
      unfold μ; split <;> omega
    exact Eventually.mono (l215_step hp hpre hS hA) fun st' h => by
      rcases h with ⟨g', h, h30, h48⟩ | ⟨g', h, h30⟩ | ⟨g', h⟩
      · refine .inr ⟨4, g', h, ?_⟩
        rw [hμ]
        simp only [μ, h30]
        omega
      · refine .inr ⟨0, g', h, ?_⟩
        rw [hμ]
        simp only [μ, h30]
        omega
      · exact .inl (.inr ⟨g', h⟩)

/-- **The loops end**: from the chunks' loop head, a stop or the slot written back. -/
theorem loops_end (hp : Placed code k) (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 112 (Out σ0 S m0) noH oh (POh rt σ0 m0 P c) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      AtStop st' ∨ ∃ g', At2 k m0 112 (Out σ0 S m0) noH ex (PX rt σ0 m0 P c) g' st' (rtRel σ0.own)) st :=
  Cfg.spec2 node (fun _ => noH) (fact rt σ0 m0 P c) (μ c)
    (fun j g st hA => cut_step hp hpre hS j g st hA) (j := 0) hA

end

end

end ProverAsm.Whir.X64.RecDrain
