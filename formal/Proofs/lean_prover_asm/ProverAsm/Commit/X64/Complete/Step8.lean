module

public import ProverAsm.Commit.X64.Complete.EntryStep
public import ProverAsm.Commit.X64.Complete.W8
public import ProverAsm.Commit.X64.Complete.Vals

/-!
# `MerkleBuilder::complete`: from the outer loop's head

`c8_step`: from `c8`, the climb's height `H = climbHeight 4 n` and `level + H`; with `H > 0` to the
climb's loop (`c10`, no level climbed yet), else after it (`c12`). The builder's words a walk loads are
the entry's (`load_b`, `load_b1`): `complete` never writes the builder.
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

namespace PreC

variable (hp : PreC c)
include hp

/-- A group's bounds: its level below the root, its height within the level's. -/
theorem group_bounds {fuel : Nat} {stc : Builder} {L F n : Nat} (hG : c.Group fuel stc L F n) :
    L ≤ Nat.log2 c.N ∧ Nat.log2 c.N ≤ 62 ∧ 0 < n ∧ n ≤ c.N >>> L ∧ climbHeight 4 n ≤ Nat.log2 c.N - L := by
  obtain ⟨h, hN, hh, -, -⟩ := hp.shape
  obtain ⟨-, -, -, -, ⟨kk, hk⟩, -, hin, -⟩ := hG
  have hlog : Nat.log2 c.N = h := by rw [hN, Nat.log2_two_pow]
  have hn : 0 < n := by rw [hk]; exact Nat.two_pow_pos _
  have hL : L ≤ h := by
    by_contra hlt
    rw [hN, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))] at hin
    omega
  rw [shiftRight_two_pow hN hL] at hin
  have hkk : kk ≤ h - L := (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp (by rw [← hk]; omega)
  have hH : climbHeight 4 n ≤ kk := by
    rcases climbHeight_le n with h' | h'
    · rw [hk, Nat.log2_two_pow] at h'
      rw [hk]
      exact h'
    · omega
  refine ⟨by omega, by omega, hn, by rw [shiftRight_two_pow hN hL]; omega, by omega⟩

omit hp in
/-- The builder's region at a cut whose region 1 is the builder (ghost 5). -/
theorem regions_b {cc : Cut2} (h1 : cc.rs[1]? = some (5, 328)) {g : Nat → BitVec 64} (hg5 : g 5 = c.p)
    (d : MachineData) : (cc.envAt k g d).regions[1]? = some (c.p, 328) := by
  show (cc.regions g)[1]? = _
  rw [Cut.regions_get, h1]
  simp [hg5]

/-- **A `usize` of the builder**, loaded at a cut: the entry's. -/
theorem load_b {cc : Cut2} (h1 : cc.rs[1]? = some (5, 328)) {g : Nat → BitVec 64} (hg5 : g 5 = c.p)
    {h : Nat} (hN : c.N = 2 ^ h) {stc : Builder} (hst : ∃ nodes units, stc = { c.st with nodes, units })
    {d : MachineData} (hF : c.Fr stc d) {o v : Nat} (ho : o + 8 ≤ 328) (hu : UsizeAt c.m0.dmem (off c.p o) v) :
    (cc.envAt k g d).load 1 o 8 = BitVec.ofNat 64 v :=
  load_usize (regions_b h1 hg5 d) (ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi =>
    hp.ro_kept hN hst hF (c.ro_p (by simp only [builderBytes]; omega)))

/-- A `usize`'s low byte of the builder, loaded at a cut. -/
theorem load_b1 {cc : Cut2} (h1 : cc.rs[1]? = some (5, 328)) {g : Nat → BitVec 64} (hg5 : g 5 = c.p)
    {h : Nat} (hN : c.N = 2 ^ h) {stc : Builder} (hst : ∃ nodes units, stc = { c.st with nodes, units })
    {d : MachineData} (hF : c.Fr stc d) {o v : Nat} (ho : o + 8 ≤ 328) (hu : UsizeAt c.m0.dmem (off c.p o) v) :
    (cc.envAt k g d).load 1 o 1 = BitVec.ofNat 64 (v % 256) :=
  load_byte (regions_b h1 hg5 d) (ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi =>
    hp.ro_kept hN hst hF (c.ro_p (by simp only [builderBytes]; omega)))

end PreC

/-- **From the outer loop's head**, to the climb's loop or after it, under any step relation that takes the
steps within `complete`'s accesses. -/
theorem c8_stepR {tr : MachineState → (MachineState → Prop) → Prop} (hlift : Lift c tr) (hk : Placed code k)
    (hp : PreC c) {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out c.Hx c8 c.P8 g st) :
    Eventually tr (fun s => (∃ g', At2 k c.m0 fsz c.Out c.Hx c10 c.P10 g' s ∧ Keep g g') ∨
      ∃ g', At2 k c.m0 fsz c.Out c.Hx c12 c.P12 g' s ∧ Keep g g') st := by
  obtain ⟨hdf, h42, fuel, stc, hM, hF, hG⟩ := hA.p
  obtain ⟨h, hN, hh, hcut, -⟩ := hp.shape
  have hcut' : c.st.cut < 64 := Nat.lt_of_le_of_lt hcut (by omega)
  have hlog : Nat.log2 c.N = h := by rw [hN, Nat.log2_two_pow]
  have hNlt : 2 * c.N < 2 ^ 64 := by
    rw [hN]
    calc 2 * 2 ^ h ≤ 2 * 2 ^ 62 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hh)
      _ < 2 ^ 64 := by decide
  obtain ⟨hL, -, -, -, hH⟩ := hp.group_bounds hG
  have hg5 : g 5 = c.p := hA.fixed.regs .rdi
  have hst := hM.1
  obtain ⟨-, -, -, -, -, h248, -, h264, -⟩ := hp.b
  have hnp : (c8.envAt k g st.data).load 1 248 8 = c.np := by
    rw [hp.load_b rfl hg5 hN hst hF (by decide) h248]
    exact BitVec.eq_of_toNat_eq (by simp)
  have hc264 : (c8.envAt k g st.data).load 1 264 1 = BitVec.ofNat 64 c.cut := by
    rw [hp.load_b1 rfl hg5 hN hst hF (by decide) h264, Nat.mod_eq_of_lt (by omega)]
  have hHv : (hSym.eval (c8.envAt k g st.data)).toNat = climbHeight 4 (g 20).toNat := hSym_eval
  have hLH : (lhSym.eval (c8.envAt k g st.data)).toNat = (g 21).toNat + climbHeight 4 (g 20).toNat :=
    lhSym_eval (by show (g 21).toNat + climbHeight 4 (g 20).toNat < _; omega)
  have hcond : CmpOp.apply .ult .W64 (g 21) (lhSym.eval (c8.envAt k g st.data)) =
      decide (0 < climbHeight 4 (g 20).toNat) := by
    rw [ult_toNat, hLH]
    simp
  refine At2.walkR hlift hk hA (hp.cut_in2 hA rfl (by decide)) (cuts := cuts) (jt := jumpTable code) w8
    ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no level to climb: after the climb
    have hc1 : (!(CmpOp.apply .ult .W64 (g 21) (lhSym.eval (c8.envAt k g st.data)))) = true := hc.1
    rw [hcond] at hc1
    have hH0 : climbHeight 4 (g 20).toNat = 0 := by simpa using hc1
    have hs := hp.frame_leaf hA rfl hm e8_12_ww
    refine .done _ (.inr ⟨_, hA.nextF (B := c12) hm hpc (k0 := 18) (σ := σ8_12) (p := 2) (lim := limF)
      e8_12_ok (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) e8_12_cov h)) .inr) ?_,
      rfl, rfl, rfl, rfl⟩)
    refine ⟨(df_leaf hm).trans hdf, h42, fuel, stc, hG, hHv, ?_, Nat.le_refl _, ?_, ?_⟩
    · show (lhSym.eval _).toNat = (g 21).toNat + (hSym.eval _).toNat
      rw [hLH, hHv]
    · show c.Mem (stc.climb keccakF1600 (g 21).toNat (g 22).toNat (g 20).toNat (hSym.eval _).toNat) s.data
      rw [hHv, hH0]
      exact hp.mem_tr hN hM hs
    · show c.Fr (stc.climb keccakF1600 (g 21).toNat (g 22).toNat (g 20).toNat (hSym.eval _).toNat) s.data
      rw [hHv, hH0]
      exact PreC.fr_tr hF hs
  · -- the climb's loop, no level climbed yet
    have hc1 : (!(CmpOp.apply .ult .W64 (g 21) (lhSym.eval (c8.envAt k g st.data)))) = false := hc.1
    rw [hcond] at hc1
    have hH0 : 0 < climbHeight 4 (g 20).toNat := by simpa using hc1
    have hs := hp.frame_leaf hA rfl hm e8_10_ww
    refine .done _ (.inl ⟨_, hA.nextF (B := c10) hm hpc (k0 := 18) (σ := σ8_10) (p := 2) (lim := limF)
      e8_10_ok (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) e8_10_cov h)) .inr) ?_,
      rfl, rfl, rfl, rfl⟩)
    refine ⟨0, ⟨(df_leaf hm).trans hdf, h42, fuel, stc, hG, hHv, ?_, Nat.zero_le _, hp.mem_tr hN hM hs,
      PreC.fr_tr hF hs⟩, ⟨hnp, ?_, twoNSym_eval h42 hNlt, (Nat.add_zero _).symm, Nat.shiftRight_zero.symm⟩,
      Nat.shiftRight_zero.symm, Nat.zero_add _, ?_⟩
    · show (lhSym.eval _).toNat = (g 21).toNat + (hSym.eval _).toNat
      rw [hLH, hHv]
    · exact aSym_eval h42 hNlt hc264 (by omega)
    · show 0 < (hSym.eval _).toNat
      rw [hHv]
      exact hH0

/-- **From the outer loop's head** (`c8_stepR`). -/
theorem c8_step (hk : Placed code k) (hp : PreC c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out c.Hx c8 c.P8 g st) :
    Eventually (step1 Host.exe) (fun s => (∃ g', At2 k c.m0 fsz c.Out c.Hx c10 c.P10 g' s ∧ Keep g g') ∨
      ∃ g', At2 k c.m0 fsz c.Out c.Hx c12 c.P12 g' s ∧ Keep g g') st :=
  c8_stepR lift_step1 hk hp hA

end

end

end ProverAsm.Commit.X64.Complete
