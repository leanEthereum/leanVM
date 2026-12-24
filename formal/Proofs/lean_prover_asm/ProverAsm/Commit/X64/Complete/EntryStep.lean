module

public import ProverAsm.Commit.X64.Complete.Acc
public import ProverAsm.Commit.X64.Complete.WEntry

/-!
# `MerkleBuilder::complete`: from the entry

`entry_step`: the entry's walk to the outer loop's head (`c8`, `n` not the whole level, the group's ghosts
`20`, `21`, `22` the call's `n`, `level` and `first`) or to the whole level's climb (`c2`), with `complete`'s
full fuel `64`.
-/

namespace ProverAsm.Commit.X64.Complete

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Commit.MerkleBuilderComplete
open ProverAsm.Bus.X64.Coarsen (load_usize df_leaf)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {c : Call}

namespace Pre

variable (hp : Pre c)
include hp

/-- The level is at most the tree's height: the group is inside it. -/
theorem level_le : c.level ≤ Nat.log2 c.N ∧ c.first + c.n ≤ c.N >>> c.level ∧ 0 < c.n := by
  obtain ⟨h, hN, hh, -, -⟩ := hp.shape
  obtain ⟨kk, hk⟩ := hp.pow
  have hin := hp.inside
  have hn : 0 < c.n := by rw [hk]; exact Nat.two_pow_pos _
  have hw : c.st.width c.level = c.N >>> c.level := rfl
  rw [hw] at hin
  refine ⟨?_, hin, hn⟩
  rw [hN, Nat.log2_two_pow]
  by_contra hlt
  rw [hN, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))] at hin
  omega

/-- The builder's leaf count at the entry. -/
theorem loadN {g : Nat → BitVec 64} (hg : g 5 = c.p) {d : MachineData} (hd : d = c.m0) :
    (entry.envAt k g d).load 1 256 8 = BitVec.ofNat 64 c.N := by
  subst hd
  have hb : (entry.envAt k g c.m0).regions[1]? = some (c.p, 328) := by
    show (entry.regions g)[1]? = _
    rw [Cut.regions_get]; simp [entry, Cut2.entry, Cut.entry, hg]
  exact load_usize hb hp.b.2.2.2.2.2.2.1

end Pre

/-- **From the entry**, to the outer loop's head, the group's ghosts the call's, or the whole level's climb,
under any step relation that takes the steps within `complete`'s accesses. -/
theorem entry_stepR {tr : MachineState → (MachineState → Prop) → Prop} (hlift : Lift c tr) (hk : Placed code k)
    (hp : Pre c) :
    Eventually tr (fun s => (∃ g, At2 k c.m0 fsz c.Out c.Hx c8 c.P8 g s ∧
        (g 20).toNat = c.n ∧ (g 21).toNat = c.level ∧ (g 22).toNat = c.first) ∨
      ∃ g, At2 k c.m0 fsz c.Out c.Hx c2 c.P2 g s) ⟨c.m0, Host.addrOf k⟩ := by
  have hA := hp.entry_at (k := k)
  obtain ⟨hL, hin, hn0⟩ := hp.level_le
  obtain ⟨h, hN, hh, -, -⟩ := hp.shape
  have hlog : Nat.log2 c.N = h := by rw [hN, Nat.log2_two_pow]
  have hNlt : c.N < 2 ^ 64 := by rw [hN]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨hM0, hF0⟩ := hp.mem0
  have hv : ∀ r : Reg64, (entry.envAt k (g0 c.m0) c.m0).vars r.idx = reg c.m0 r := fun r => g0_reg r
  have hload := hp.loadN (k := k) (g := g0 c.m0) (g0_reg .rdi) rfl
  have hsh : BinOp.apply .shr .W64 (BitVec.ofNat 64 c.N) (reg c.m0 .rsi) = BitVec.ofNat 64 (c.N >>> c.level) := by
    apply BitVec.eq_of_toNat_eq
    rw [shr_toNat _ (by rw [hp.rsi]; omega), hp.rsi, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hNlt, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hNlt)]
  have hcond : (SBool.cmp .eq .W64 (.var 2) (.bin .shr .W64 (.load 1 256 8) (.var 4))).eval
      (entry.envAt k (g0 c.m0) c.m0) = decide (c.n = c.N >>> c.level) := by
    simp only [SBool.eval, Sym.eval]
    rw [show (4 : Nat) = Reg64.rsi.idx from rfl, show (2 : Nat) = Reg64.rcx.idx from rfl, hv, hv, hload, hsh,
      eq_toNat, hp.rcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hNlt)]
  have hg : ∀ (σ : List (Nat × Sym)) (j : Nat), sv σ j = .var 2 →
      (gOf σ (entry.envAt k (g0 c.m0) c.m0) j).toNat = c.n := fun σ j h => by
    rw [gOf, h]; exact (congrArg BitVec.toNat (hv .rcx)).trans hp.rcx
  have hgL : ∀ (σ : List (Nat × Sym)) (j : Nat), sv σ j = .var 4 →
      (gOf σ (entry.envAt k (g0 c.m0) c.m0) j).toNat = c.level := fun σ j h => by
    rw [gOf, h]; exact (congrArg BitVec.toNat (hv .rsi)).trans hp.rsi
  have hgF : ∀ (σ : List (Nat × Sym)) (j : Nat), sv σ j = .var 3 →
      (gOf σ (entry.envAt k (g0 c.m0) c.m0) j).toNat = c.first := fun σ j h => by
    rw [gOf, h]; exact (congrArg BitVec.toNat (hv .rdx)).trans hp.rdx
  have hgN : ∀ (σ : List (Nat × Sym)), sv σ 42 = .load 1 256 8 →
      gOf σ (entry.envAt k (g0 c.m0) c.m0) 42 = BitVec.ofNat 64 c.N := fun σ h => by
    rw [gOf, h]; exact hload
  refine At2.walkR hlift hk hA (hp.toPreC.cut_in2 hA rfl (by decide)) (cuts := cuts) (jt := jumpTable code)
    wEntry ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- not the whole level: the outer loop's head, the full fuel
    have hc1 : (!(SBool.cmp .eq .W64 (.var 2) (.bin .shr .W64 (.load 1 256 8) (.var 4))).eval
        (entry.envAt k (g0 c.m0) c.m0)) = _ := hc.1
    rw [hcond] at hc1
    have hne : c.n ≠ c.N >>> c.level := by simpa using hc1
    have hs := hp.frame_leaf hA rfl hm eE8_ww
    refine .done _ (.inl ⟨_, hA.nextF (B := c8) hm hpc (k0 := 18) (σ := σE8) (p := 2) (lim := limF)
      eE8_ok (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) eE8_cov h)) .inr) ?_,
      hg σE8 20 rfl, hgL σE8 21 rfl, hgF σE8 22 rfl⟩)
    refine ⟨(df_leaf hm).trans hp.df, hgN σE8 rfl, 64, c.st, hp.mem_tr hN hM0 hs, PreC.fr_tr hF0 hs, ?_⟩
    rw [hg σE8 20 rfl, hgL σE8 21 rfl, hgF σE8 22 rfl]
    refine ⟨rfl, hp.fits, ?_, hp.cutLe, hp.pow, hp.aligned, hin, hne, hp.pin0⟩
    unfold Fuel
    split <;> omega
  · -- the whole level: its climb
    have hc1 : (!(SBool.cmp .eq .W64 (.var 2) (.bin .shr .W64 (.load 1 256 8) (.var 4))).eval
        (entry.envAt k (g0 c.m0) c.m0)) = _ := hc.1
    rw [hcond] at hc1
    have heq : c.n = c.N >>> c.level := by simpa using hc1
    have hs := hp.frame_leaf hA rfl hm eE2_ww
    refine .done _ (.inr ⟨_, hA.nextF (B := c2) hm hpc (k0 := 18) (σ := σE2) (p := 2) (lim := limF)
      eE2_ok (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) eE2_cov h)) .inr) ?_⟩)
    refine ⟨(df_leaf hm).trans hp.df, hgN σE2 rfl, c.st, hp.mem_tr hN hM0 hs, PreC.fr_tr hF0 hs, ?_⟩
    rw [hg σE2 20 rfl, hgL σE2 21 rfl]
    have hw : c.n = c.st.width c.level := heq
    have hf0 : c.first = 0 := by omega
    have hok := hp.fits
    rw [CompleteOk, ite_eq_left hw] at hok
    refine ⟨?_, heq, hp.cutLe, hL, fun i hi => hok.1 i (by omega) (by omega), hp.pin0⟩
    show _ = complete keccakF1600 (63 + 1) c.st c.level c.first c.n
    rw [complete, ite_eq_left hw]

/-- **From the entry** (`entry_stepR`). -/
theorem entry_step (hk : Placed code k) (hp : Pre c) :
    Eventually (step1 Host.exe) (fun s => (∃ g, At2 k c.m0 fsz c.Out c.Hx c8 c.P8 g s ∧
        (g 20).toNat = c.n ∧ (g 21).toNat = c.level ∧ (g 22).toNat = c.first) ∨
      ∃ g, At2 k c.m0 fsz c.Out c.Hx c2 c.P2 g s) ⟨c.m0, Host.addrOf k⟩ :=
  entry_stepR lift_step1 hk hp

end

end

end ProverAsm.Commit.X64.Complete
