module

public import ProverAsm.Commit.X64.Complete.Step10

/-!
# `MerkleBuilder::complete`: after a level of the climb

`c10r_step`: one level fewer left; another level (`c10`) or the climb's end (`c12`), `N` reloaded.
-/

namespace ProverAsm.Commit.X64.Complete

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Commit.MerkleBuilderComplete
open ProverAsm.Bus.X64.Coarsen (df_leaf)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {c : Call}

/-- **After a level of the climb**: the next level, one fewer left, or the climb's end, under any step relation
that takes the steps within `complete`'s accesses. -/
theorem c10r_stepR {tr : MachineState → (MachineState → Prop) → Prop} (hlift : Lift c tr) (hk : Placed code k)
    (hp : PreC c) {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out c.Hx c10r c.P10r g st) :
    Eventually tr (fun s =>
      (∃ g', At2 k c.m0 fsz c.Out c.Hx c10 c.P10 g' s ∧ Keep g g' ∧ (g' 29).toNat < (g 29).toNat) ∨
      ∃ g', At2 k c.m0 fsz c.Out c.Hx c12 c.P12 g' s ∧ Keep g g') st := by
  obtain ⟨t, ⟨hdf, h42, fuel, stc, hG, h23, h24, htH, hM, hF⟩, hL, h27, h29, h29p⟩ := hA.p
  obtain ⟨h, hN, -, -, -⟩ := hp.shape
  have hcond : (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.var 29) (.lit 1)) (.lit 0))).eval
      (c10r.envAt k g st.data) = !decide ((g 29).toNat = 1) := by
    show (!(CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (g 29) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0))) = _
    rw [eq_toNat, sub_toNat (by simp; omega)]
    simp only [BitVec.toNat_ofNat]
    congr 1
    simp only [Nat.zero_mod, decide_eq_decide]
    omega
  have h29' : (BinOp.apply .sub .W64 (g 29) (BitVec.ofNat 64 1)).toNat = (g 29).toNat - 1 :=
    sub_toNat (by simp; omega)
  refine At2.walkR hlift hk hA (hp.cut_in2 hA rfl (by decide)) (cuts := cuts) (jt := jumpTable code) w10r
    ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- another level
    have hc1 : (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.var 29) (.lit 1)) (.lit 0))).eval
        (c10r.envAt k g st.data) = true := hc.1
    rw [hcond] at hc1
    have hne : (g 29).toNat ≠ 1 := by simpa using hc1
    have hs := hp.frame_leaf hA rfl hm e10r_ww
    refine .done _ (.inl ⟨_, hA.nextF (B := c10) hm hpc (k0 := 18) (σ := σ10r) (p := 2) (lim := limF)
      e10r_ok (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) e10r_cov h)) .inr) ?_,
      ⟨rfl, rfl, rfl, rfl⟩, by show (BinOp.apply .sub .W64 (g 29) (BitVec.ofNat 64 1)).toNat < _; omega⟩)
    refine ⟨t + 1, ⟨(df_leaf hm).trans hdf, h42, fuel, stc, hG, h23, h24, htH, hp.mem_tr hN hM hs,
      PreC.fr_tr hF hs⟩, hL, h27, ?_, ?_⟩
    · show t + 1 + (BinOp.apply .sub .W64 (g 29) (BitVec.ofNat 64 1)).toNat = (g 23).toNat
      omega
    · show 0 < (BinOp.apply .sub .W64 (g 29) (BitVec.ofNat 64 1)).toNat
      omega
  · -- the climb's end
    have hc1 : (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.var 29) (.lit 1)) (.lit 0))).eval
        (c10r.envAt k g st.data) = false := hc.1
    rw [hcond] at hc1
    have he : (g 29).toNat = 1 := by simpa using hc1
    have hs := hp.frame_leaf hA rfl hm e10r12_ww
    have hst := hM.1
    have hN42 : (c10r.envAt k g st.data).load 1 256 8 = BitVec.ofNat 64 c.N :=
      hp.load_b rfl (hA.fixed.regs .rdi) hN hst hF (by decide) hp.b.2.2.2.2.2.2.1
    refine .done _ (.inr ⟨_, hA.nextF (B := c12) hm hpc (k0 := 18) (σ := σ10r12) (p := 2) (lim := limF)
      e10r12_ok (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) e10r12_cov h)) .inr) ?_,
      ⟨rfl, rfl, hN42.trans h42.symm, rfl⟩⟩)
    have ht : t + 1 = (g 23).toNat := by omega
    refine ⟨(df_leaf hm).trans hdf, hN42, fuel, stc, hG, h23, h24, Nat.le_refl _, ?_, ?_⟩
    · show c.Mem (stc.climb keccakF1600 (g 21).toNat (g 22).toNat (g 20).toNat (g 23).toNat) s.data
      rw [← ht]
      exact hp.mem_tr hN hM hs
    · show c.Fr (stc.climb keccakF1600 (g 21).toNat (g 22).toNat (g 20).toNat (g 23).toNat) s.data
      rw [← ht]
      exact PreC.fr_tr hF hs

/-- **After a level of the climb** (`c10r_stepR`). -/
theorem c10r_step (hk : Placed code k) (hp : PreC c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out c.Hx c10r c.P10r g st) :
    Eventually (step1 Host.exe) (fun s =>
      (∃ g', At2 k c.m0 fsz c.Out c.Hx c10 c.P10 g' s ∧ Keep g g' ∧ (g' 29).toNat < (g 29).toNat) ∨
      ∃ g', At2 k c.m0 fsz c.Out c.Hx c12 c.P12 g' s ∧ Keep g g') st :=
  c10r_stepR lift_step1 hk hp hA

end

end

end ProverAsm.Commit.X64.Complete
