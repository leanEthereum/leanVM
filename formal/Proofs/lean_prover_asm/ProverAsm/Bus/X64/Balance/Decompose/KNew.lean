module

public import ProverAsm.Bus.X64.Balance.Decompose.KPoint
import ProverAsm.Bus.X64.Balance.Forms.Step

/-!
# `prove_balance`'s coordinates loop: a new job

At the jobs' scan's end (no job the coordinate's) with room in the jobs' buffer (length below capacity), the walk
goes to `cN s` (`PN s b i`): region 8 the slot past the last job, 16 bytes of the jobs' block (`cN_edge`).
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverX64V3Clmul.Bus.LeafProveBalance

@[expose] public section

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs)

/-- **A new job** (`cN s`): no claim and no job the coordinate's, room for one more job. -/
def PN (s b i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSide rt S σ0 m0 a s jobsW fun r cs L g d =>
    CFacts m0 a s b i r cs L g d ∧ NoClaim cs (kCol a s b i) (kPt a r s b) cs.length ∧
      (kCol a s b i, (blkOf a s b).kappa) ∉ kJobs a r s cs b i ∧ (g 83).toNat < (g 84).toNat

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData} {a : BalanceArgs}

/-- **The jobs' block**, at a nonzero capacity: a block the runtime handed out, below `2⁶³` bytes. -/
theorem PSide.jobs_new {s : Nat}
    {Q : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {d : MachineData} (hP : PSide rt S σ0 m0 a s jobsW Q g d) (h0 : g 84 ≠ 0) :
    16 * (g 84).toNat < 2 ^ 63 ∧ ∃ σ1, NewBlk σ0 m0 σ1 d (g 82) (16 * (g 84).toNat) := by
  obtain ⟨-, -, -, σ, hrt, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, L, hB, -⟩ := hP
  have hx : (g 82, 16 * (g 84).toNat) ∈ jobsW g ++ L :=
    List.mem_append_left _ (by simp only [jobsW, h0, ↓reduceIte, List.mem_singleton])
  exact ⟨(hrt.2.1.1.2.2 _ (hB.2 _ hx).2.2).2.2.2.1, σ, (hB.2 _ hx).2.1⟩

omit [Kraken.Labels] in
/-- At the jobs' scan's end (no bytes left): the scan's index the jobs' count. -/
theorem jobs_end {n j : Nat} (hj : j ≤ n) (hn : 16 * n < 2 ^ 64) {x : BitVec 64}
    (hx : x = BitVec.ofNat 64 (16 * (n - j))) (h0 : x = 0) : j = n := by
  have := congrArg BitVec.toNat (hx.symm.trans h0)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  simp at this
  omega

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **A new job's slot**: from the jobs' scan's head at its end (ghost 122 zero), the jobs' length (83) not their
capacity (84), to `cN s`; `PJh s b i j` to `PN s b i`. Region 8, the slot past the last job, is a part of the jobs'
block: writable and born. -/
theorem cN_edge (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i j : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJh s) (PJh rt S σ0 m0 a s b i j) g st)
    {Sy : SState} (hm : Match ((cJh s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cN s).i))
    (hok : quietChk [] (cJh s) (cN s) 8 Sy = true) (h122 : g 122 = 0) (h84 : g 83 ≠ g 84) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cN s) (PN rt S σ0 m0 a s b i) g st' := by
  have hg : gOf [] ((cJh s).envAt k g st.data) = g := gOf_nil
  have hlt84 : ∀ {n : Nat}, (g 83).toNat = n → n ≤ (g 84).toNat → n < (g 84).toNat := fun h83 hle =>
    Nat.lt_of_le_of_ne hle fun he => h84 (BitVec.eq_of_toNat_eq (h83.trans he))
  obtain ⟨-, σ, r0, cs0, L0, -, -, -, hq0⟩ := PSide.parts hA.p
  obtain ⟨hc, -, hj, h122', h123, -⟩ := hq0
  have hJ : JobsAt _ g (kJobs a r0 s cs0 b i) := hc.1.1.2.2.2.2.2.2.2.2.1
  have hcap := hlt84 hJ.1 hJ.2.1
  have h0 : g 84 ≠ 0 := fun he => by rw [he] at hcap; exact absurd hcap (by simp)
  obtain ⟨h63, σ1, hnb⟩ := PSide.jobs_new hA.p h0
  have hjn := jobs_end hj (by have := hJ.2.1; omega) h122' h122
  rw [← hg]
  refine kq_nextW h hS hA (ext := [(140, 16)]) rfl rfl hm hpc hok (fun r _ => by rw [hg]) (by rw [hg]; exact bCut_nib hA)
    (fun q hq => ?_) (σ1 := σ1) ?_ (by decide) fun hdm => ?_
  · simp only [List.mem_singleton] at hq
    subst hq
    rw [hg]
    show g 82 + BinOp.apply .shl .W64 (g 83) (BitVec.ofNat 64 4) = _
    rw [cut_base (n := 16) rfl, shl4 hJ.1, h123, hjn, BitVec.ofInt_ofNat, BitVec.add_zero]
  · rw [hg, h123]
    exact hnb.sub (o := 16 * j) (n' := 16) (by omega) (by decide)
  · rw [hg]
    exact PSide.quiet h hs (fun _ _ _ _ _ _ hd hq => ⟨⟨KFacts.dmem hd hq.1.1, hq.1.2⟩, hq.2⟩) hA.p hdm hm.df
      (fun _ _ => rfl) fun _ r cs L _ _ _ hq => by
        obtain ⟨hc, hn, hj, h122', -, hnot⟩ := hq
        have hJ : JobsAt _ g (kJobs a r s cs b i) := hc.1.1.2.2.2.2.2.2.2.2.1
        have hjn := jobs_end hj (by have := hJ.2.1; omega) h122' h122
        refine ⟨hc, hn, ?_, by rw [hJ.1]; exact hlt84 hJ.1 hJ.2.1⟩
        rwa [hjn, List.take_length] at hnot

end

end

end ProverAsm.Bus.X64.Balance.Decompose
