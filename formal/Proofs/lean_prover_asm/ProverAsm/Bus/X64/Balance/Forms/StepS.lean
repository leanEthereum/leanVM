module

public import ProverAsm.Bus.X64.Balance.Forms.Step
public import ProverAsm.Bus.X64.Balance.Forms.Walk0
public import Bridge.ProverAsm.Statement.Runtime.Alloc

/-!
# `prove_balance`'s forms: from the start to side 0's `malloc`

From the start (`cS`, 3467, `PS`) the walk `wS` writes the claims' `Vec` and calls `malloc(432)` for side 0's forms'
block: the run is at `cM 0` with `PM 0` (`step_cS`).
-/

namespace ProverAsm.Bus.X64.Balance.Forms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance
open ProverX64V3Clmul.Bus.LeafProveBalance

@[expose] public section

/-- A call's result register's ghost is the register after it. -/
theorem gC_res [Kraken.Labels] (σ : List (Nat × Sym)) (j : Nat) (env : Env) (d : MachineData) :
    gC σ [(.rax, j)] [] env d j = reg d .rax := by
  unfold gC
  simp only [List.find?, beq_self_eq_true]

/-- An argument a call check names is the leaf's register. -/
theorem callChk_arg {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {A B : Cut2} {p : Nat} {S : SState}
    {lim : List (Nat × Nat × Nat)} {args : List (Reg64 × Sym)}
    (h : callChk σ res A B p S lim args = true) {r : Reg64} {v : Sym} (hr : (r, v) ∈ args) : S.reg r = some v := by
  simp only [callChk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact h.2 _ hr

/-- A cut of fewer than 8 regions has none within a block. -/
theorem no_blk {A : Cut2} (hlen : A.rs.length ≤ 8) {g : Nat → BitVec 64} {L : List (BitVec 64 × Nat)} :
    ∀ r b n, 8 ≤ r → (A.regions g)[r]? = some (b, n) →
      ∃ x ∈ L, x.1.toNat ≤ b.toNat ∧ b.toNat + n ≤ x.1.toNat + x.2 := fun r b n h8 hb => by
  rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hb
  cases hb

/-- A nonnull result of `malloc(432)` is aligned to 16; a null one too. -/
theorem malloc_align16 {p : BitVec 64} (h : p ≠ 0 → MallocAligned 432 p) : p.toNat % 16 = 0 := by
  by_cases hp : p = 0
  · rw [hp]; rfl
  · exact h hp 4 (by decide) (by decide)

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {X : XFacts}

/-- **The start to side 0's `malloc`**: from `cS` with `PS`, with `malloc`'s contract on `Sr` bytes of stack below
the frame, the run is at `cM 0` with `PM 0`. -/
theorem step_cS (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) cS (PS rt σ0 m0 a X) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cM 0)
      (PM rt S σ0 m0 a X 0) g st) st := by
  obtain ⟨hdf, hin, h29, σ, hrt, hX⟩ := hA.p
  have hs : StateOk rt S σ0 m0 a X σ [] g st.data := ⟨hrt, hA.kept, Snap.init hX, Blocks.nil, hin⟩
  have hreg : RegOk σ0 S m0 cS entryRs g [] :=
    regOk_of h hA (ext := []) rfl rfl (fun _ hx => by cases hx) (no_blk (by decide))
  refine At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wS ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hrdi : (reg st1.data .rdi).toNat = 432 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ (callChk_arg wS_ok (v := .lit 432) List.mem_cons_self)]
    rfl
  refine (alloc_step h hSr hA rfl hdf hreg hs hm hpc (hmal σ)
    (fun h1 h2 => ⟨h1, by rw [hrdi]; decide, h2⟩) (n := 432) (by decide) (al := MallocAligned 432)
    (fun d2 hq => by rw [hrdi] at hq; exact hq) rfl wS_ok
    (fun _ hq => by cases hq) (by decide) (fun _ => fresh2_none (by decide))
    (fun _ q hq => by rw [show (cM 0).aliases = [] from rfl] at hq; cases hq) rfl ?_).mono
    fun _ h => ⟨_, h⟩
  intro st2 σ1 hs2 hX2 _ hal hdf2
  refine ⟨hdf2, ArgsG.keepX h29 hX2, σ1, got (reg st2.data .rax) 432, [], hs2,
    fun _ h => absurd h (Nat.not_lt_zero _), by rw [gC_res], by rw [gC_res]; exact malloc_align16 hal⟩

end

end

end ProverAsm.Bus.X64.Balance.Forms
