module

public import ProverAsm.Commit.X64.Finish.FinH
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Finish.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderFinish

/-!
# `MerkleBuilder::finish`: a flag

At `l` (`fl_step`): the flag set, back to `h` with the next; else a panic.
-/

namespace ProverAsm.Commit.X64.Finish

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open ProverX64V3Clmul.Commit.MerkleBuilderFinish
open ProverAsm.Bus.X64.Coarsen (rsp_sub df_leaf add64)

set_option Elab.async false

@[expose] public section

sym_walk wfL := run code (jumpTable code) cuts fL.i fL.S

/-- The edge from `l` to `h`: the next flag. -/
def σfN : List (Nat × Sym) := [(21, .bin .add .W64 (.var 21) (.lit 1))]

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {m0 : MachineData}

/-- **At `l`**: the flag set, back to `h`; else a panic. -/
theorem fl_step (hp : Placed code k) (h : FinishPre rt S lanes σ0 st np up ups fp m0) (hS : 64 ≤ S)
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtF k m0 64 σ0 S (Xf st np) fL (PFl rt σ0 st np fp m0) g s) :
    Eventually (step1 Host.exe) (fun s' => AtStop s' ∨
      ∃ g', AtF k m0 64 σ0 S (Xf st np) fH (PFh rt σ0 st np fp m0) g' s' ∧ g' 20 = g 20 ∧
        (g' 21).toNat = (g 21).toNat + 1) s := by
  have hrt := fpre_rt h
  have hX : ∀ a, Xf st np a → ¬scratchRet m0 S a := fun a => xf_off h
  obtain ⟨⟨hdf, hσ, hsame, hfp, hle, hset⟩, hlt, h22⟩ := hA.p
  have hreg : ∀ (r : Nat) (b : BitVec 64) (sz : Nat),
      (fL.envAt k g s.data).regions[r]? = some (b, sz) → RegOk σ0 S m0 (Xf st np) 64 b sz := by
    intro r b sz hb
    by_cases hr : r < 4
    · exact fregion_h h hA rfl rfl hr hb
    · have hr4 : r = 4 := by
        have := regions_lt (B := fL.toCut) hb
        have : fL.rs.length = 5 := rfl
        omega
      subst hr4
      have hb' : (some (g 22, 1) : Option (BitVec 64 × Nat)) = some (b, sz) := hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      refine .inr fun j hj => ?_
      have e : g 21 = BitVec.ofNat 64 (g 21).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [show j = 0 by omega, h22, e]
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact f_mine h hfp (bAt_some (hfp ▸ fpre_b h)).2.2.2 hlt
  -- the flag's byte
  have hmine := f_mine h hfp (bAt_some (hfp ▸ fpre_b h)).2.2.2 hlt
  obtain ⟨byte, hbyte⟩ := Option.isSome_iff_exists.mp hmine.1
  have hb4 : (fL.envAt k g s.data).regions[4]? = some (g 19 + BitVec.ofNat 64 (g 21).toNat, 1) := by
    show some (g 22, 1) = _
    rw [h22, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hload : (fL.envAt k g s.data).load 4 0 1 = BitVec.ofNat 64 byte.toNat := by
    refine load_of_wordAt ?_
    rw [Env.base_eq hb4, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hk := mineF_kept hrt hS hA (by decide) hmine
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [show j = 0 by omega, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      show ((fL.envAt k g s.data).mem0.get? _).isSome
      show (s.data.dmem.get? _).isSome
      rw [hk, hbyte]; rfl
    · unfold wordOf
      simp only [List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        BitVec.add_zero, pow_zero, Nat.mul_one, Nat.add_zero]
      show ((s.data.dmem.get? _).getD 0).toNat = _
      rw [hk, hbyte]; rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wfL ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun s' ⟨hm, hc, hpc⟩ => ?_, fun s' ⟨hm, hc, hpc⟩ => .done _ (.inl (panic_stop hpc)), trivial⟩
  have hc1 := hc.1
  simp only [SBool.eval, Sym.eval, hload, byte_cond, Bool.not_eq_true'] at hc1
  have hb0 : byte ≠ 0 := byte_ne.mp hc1
  have hnf := (bAt_some (hfp ▸ fpre_b h)).2.2.1.1
  have e21 : (gOf σfN (fL.envAt k g s.data) 21).toNat = (g 21).toNat + 1 := by
    show (BinOp.apply .add .W64 (g 21) (BitVec.ofNat 64 1)).toNat = _
    rw [add64, BitVec.toNat_add, BitVec.toNat_ofNat]
    have : (g 20).toNat < 2 ^ 64 := (g 20).isLt
    omega
  have e19 : gOf σfN (fL.envAt k g s.data) 19 = g 19 := gOf_low rfl
  have e20 : gOf σfN (fL.envAt k g s.data) 20 = g 20 := gOf_low rfl
  have hσ' := rtIn_leaf hrt hS hX hA hreg hm (lim := []) (by decide +kernel) (by decide) (fun _ _ _ _ h => by obtain ⟨_, hq, _⟩ := h; cases hq) hσ
  refine .done _ (.inr ⟨_, hA.next (B := fH) hm hpc (σ := σfN) (p := 4) (lim := []) (by decide +kernel)
    (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ⟨(df_leaf hm).trans hdf, hσ', fun i hi => (np_leaf h hS hA rfl rfl hm (lim := []) (by decide +kernel)
      (by decide) hi).trans (hsame i hi), by rw [e19, e20]; exact hfp, by rw [e21, e20]; omega,
      fun i hi => ?_⟩, e20, e21⟩)
  rw [e21] at hi
  rw [e19]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · exact hset i hi
  · rw [hbyte]; exact fun he => hb0 (Option.some.inj he)

end

end

end ProverAsm.Commit.X64.Finish
