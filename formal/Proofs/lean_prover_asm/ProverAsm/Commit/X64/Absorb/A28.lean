module

public import ProverAsm.Commit.X64.Absorb.AU

/-!
# `MerkleBuilder::absorb`: after the swap

From `cS` (`cS_step`): an uncut tree hashes the rows into its leaves (`cU_leaf`, to `cU`); a cut tree divides
the rows' bytes by the chunk's, 32-bit or 64-bit, to `c28` (`P28`: the cut, the chunk's bytes, the remainder);
a zero chunk would panic, but the chunk is positive.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb
open ProverAsm.Bus.X64.Coarsen (df_leaf)
open ProverAsm.Statement.Keccak (LeafHashSpec leafHashStack)
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- At `c28`: `cS`'s facts, a cut tree, the cut (ghost 32) and its low six bits (30), the chunk's bytes (31),
the remainder of the rows' bytes by them (41). -/
def P28 [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (X Y : BitVec 64 → Prop) (st : Builder)
    (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat) (xs : List K) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  PS rt S σ0 m0 X Y st fp done first xs g d ∧ st.cut ≠ 0 ∧ (g 32).toNat = st.cut ∧ (g 30).toNat = st.cut ∧
    (g 31).toNat = st.leaves.rowBytes * (g 23).toNat ∧ (g 41).toNat = 8 * xs.length % (g 31).toNat

/-- The cut's low six bits, for a cut of at most `8`. -/
theorem and63_apply {c : Nat} (hc : c ≤ 8) :
    (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 c)) (BitVec.ofNat 64 63)).toNat = c := by
  interval_cases c <;> rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

/-- **From `cS`**: to `cU` (an uncut tree's leaves) or to `c28` (a cut tree's division), under any step relation
that takes the steps within `absorb`'s accesses. The zero chunk's panic (`wSP313`) is unreachable: the chunk's
bytes are the row's times `min(n, 256)`, both positive. -/
theorem cS_stepR {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : Lift σ0 S m0 st np first xs tr) (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {Sl : Nat} (hSl : leafHashStack Sl + fsz ≤ S) (hspec : LeafR σ0 S m0 st np first xs tr Sl)
    {g : Nat → BitVec 64} {s0 : MachineState}
    (hA0 : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cS
      (PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0) :
    Eventually tr (fun s => ∃ g',
      AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cU
        (PU rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s ∨
      AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) c28
        (P28 rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g' s) s0 := by
  have hrt := apre_rt h
  obtain ⟨-, -, -, ⟨h22, h21, h20, h23, hmul, -⟩, ⟨hpow, -, -, -, -⟩, -, -⟩ := hA0.p
  have hL := apre_lenB h
  have hrb : 0 < st.leaves.rowBytes := (apre_leaf h).1
  have hn0 : 0 < (g 20).toNat := by rw [hpow]; exact Nat.two_pow_pos _
  -- the chunk's bytes `C` and the rows' `R`
  have hcn : (g 23).toNat ≤ (g 20).toNat := by rw [h23]; exact Nat.min_le_left _ _
  have hc0 : 0 < (g 23).toNat := by rw [h23]; omega
  have hCR : st.leaves.rowBytes * (g 23).toNat ≤ 8 * xs.length := by
    rw [← hmul, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hcn
  have hC0 : 0 < st.leaves.rowBytes * (g 23).toNat := Nat.mul_pos hrb hc0
  generalize hR : 8 * xs.length = R at hL hCR h21 hmul
  generalize hC : st.leaves.rowBytes * (g 23).toNat = C at hCR hC0
  -- the quotient and the remainder as ghosts 40 and 41
  have hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cS
      (PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs)
      (setG (setG g 40 (BitVec.ofNat 64 (R / C))) 41 (BitVec.ofNat 64 (R % C))) s0 :=
    At2.update (At2.update hA0 (by decide) (by decide) cS_free40 (fun _ => Iff.rfl)
      (hA0.p.of_eq fun j hj => setG_ne (by omega))) (by decide) (by decide) cS_free41 (fun _ => Iff.rfl)
      (hA0.p.of_eq fun j hj => by rw [setG_ne (by omega), setG_ne (by omega)])
  generalize hg1 : setG (setG g 40 (BitVec.ofNat 64 (R / C))) 41 (BitVec.ofNat 64 (R % C)) = g1 at hA
  have elow : ∀ j, j < 40 → g1 j = g j := fun j hj => by rw [← hg1, setG_ne (by omega), setG_ne (by omega)]
  have e40 : g1 40 = BitVec.ofNat 64 (R / C) := by rw [← hg1, setG_ne (by decide), setG_eq]
  have e41 : g1 41 = BitVec.ofNat 64 (R % C) := by rw [← hg1, setG_eq]
  obtain ⟨hd, h24f, hdf, hsh, hbl, hon, hkx⟩ := hA.p
  -- the builder's words the walk reads
  have hreg := rs3_regions (k := k) hA rfl rfl (d := s0.data)
  have hb1 : (cS.envAt k g1 s0.data).regions[1]? = some (reg m0 .rdi, 328) := by rw [hreg]; rfl
  have hDB : DirtyB fsz 328 288 312 cS = true := by decide
  have hnwP : (reg m0 .rdi).toNat + 328 ≤ 2 ^ 64 :=
    (aRs_off h (r := (reg m0 .rdi, builderBytes)) (by simp [aRs, builderRegions])).1.1
  obtain ⟨-, -, -, ⟨u8, -⟩, -, -, -, -, -, u320, -⟩ := apre_b h
  have l8 := load_mineB hrt hS hA hDB hb1 hnwP (o := 8) (by omega) (.inl (by omega)) u8 (p_mine8 h (by omega))
  have l320 := load_mineB hrt hS hA hDB hb1 hnwP (o := 320) (by omega) (.inr (by omega)) u320
    (p_mine8 h (by omega))
  have hcut8 : st.cut ≤ 8 := (apre_flags h).1
  have v21 : g1 21 = BitVec.ofNat 64 R := by rw [elow 21 (by omega)]; exact eq_ofNat_toNat h21
  have vM : BinOp.apply .mul .W64 ((cS.envAt k g1 s0.data).load 1 8 8) (g1 23) = BitVec.ofNat 64 C := by
    apply eq_ofNat_toNat
    rw [l8, mul_apply_toNat (by rw [elow 23 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt u8.1, hC]; omega),
      elow 23 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt u8.1, hC]
  -- the cut's test
  have hcutT : ∀ b, (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 320 8) (.load 1 320 8)) (.lit 0)).eval
      (cS.envAt k g1 s0.data) = b → b = false → st.cut ≠ 0 := by
    rintro b hc rfl
    simp only [SBool.eval, Sym.eval] at hc
    rw [l320, and_self_apply, eq_apply, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc
    omega
  -- the edge to `c28`
  have hσ28 : ∀ j, j < 30 ∨ j = 41 → gOf σ28 (cS.envAt k g1 s0.data) j = g1 j := fun j hj => by
    have h1 : (j == 30) = false := by simp; omega
    have h2 : (j == 31) = false := by simp; omega
    have h3 : (j == 32) = false := by simp; omega
    unfold gOf sv
    rw [show σ28.lookup j = none by simp only [σ28, List.lookup, h1, h2, h3]]
    rfl
  have hnext : ∀ {Sy : SState} {s : MachineState}, Match (cS.envAt k g1 s0.data) Sy s.data →
      s.pc = Host.addrOf (k + c28.i) → edgeOkF 18 σ28 cS c28 3 Sy limF = true →
      writesWithin Sy limF = true → st.cut ≠ 0 →
      Eventually tr (fun s => ∃ g',
        AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cU
          (PU rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s ∨
        AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) c28
          (P28 rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g' s) s := by
    intro Sy s hm hpc hok hw hc0'
    have hso := same_leaf hrt hS hA rfl hm hw
    have hPS : PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs g1 s.data :=
      ⟨hd, h24f, (df_leaf hm).trans hdf, hsh, hbl, hon.of_same hrt hso (hm.kept_ro hA.wf) (once_off h) rfl,
        fun a ha hm0 => (hso a (xa_off h (xn_xa ha))).trans (hkx a ha hm0)⟩
    refine .done _ ⟨_, .inr (hA.nextF (B := c28) hm hpc (k0 := 18) (σ := σ28) (p := 3) (lim := limF) hok
      (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) e28_cov h)) .inr) ?_)⟩
    have g31 : (gOf σ28 (cS.envAt k g1 s0.data) 31).toNat = C := by
      show (BinOp.apply .mul .W64 ((cS.envAt k g1 s0.data).load 1 8 8) (g1 23)).toNat = C
      rw [vM, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨hPS.of_eq fun j hj => hσ28 j (.inl (by omega)), hc0', ?_, ?_, ?_, ?_⟩
    · show ((cS.envAt k g1 s0.data).load 1 320 8).toNat = _
      rw [l320, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · show (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 ((cS.envAt k g1 s0.data).load 1 320 8))
        (BitVec.ofNat 64 63)).toNat = _
      rw [l320]; exact and63_apply hcut8
    · rw [g31, hσ28 23 (.inl (by omega)), elow 23 (by omega), ← hC]
    · rw [g31, hσ28 41 (.inr rfl), e41, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := Nat.mod_le R C; omega),
        ← hR]
  have hin := cut_in h hS hA rfl rfl rfl
  refine At2.walkR hlift hp hA hin (cuts := cuts) (jt := jumpTable code) wS ⟨rfl, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun s ⟨hm, hc, hpc⟩ => (cU_leafR h hS hSl hspec hA hm hc.1 hpc).monoR fun s ⟨g', h'⟩ => ⟨g', .inl h'⟩,
    fun s ⟨_, hc, _⟩ => absurd hc.1 fun h0 => by
      -- the zero chunk's panic: the chunk's bytes `C` are positive
      simp only [SBool.eval, Sym.eval] at h0
      change CmpOp.apply .eq .W64 (BinOp.apply .and .W64
        (BinOp.apply .mul .W64 ((cS.envAt k g1 s0.data).load 1 8 8) (g1 23))
        (BinOp.apply .mul .W64 ((cS.envAt k g1 s0.data).load 1 8 8) (g1 23))) (BitVec.ofNat 64 0) = true at h0
      rw [vM, and_self_apply, eq_apply, decide_eq_true_iff, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h0
      omega,
    fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the 32-bit `div`
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 155) at hpc
    subst hpc
    have hc32 := hc.1
    simp only [SBool.eval, Sym.eval] at hc32
    change CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (g1 21)
      (BinOp.apply .mul .W64 ((cS.envAt k g1 s0.data).load 1 8 8) (g1 23))) (BitVec.ofNat 64 32))
      (BitVec.ofNat 64 0) = true at hc32
    rw [v21, vM, shr_or_eq_zero (by omega) (by omega), decide_eq_true_iff] at hc32
    obtain ⟨hR32, hC32⟩ := hc32
    obtain ⟨hq32, hr32⟩ := div32_apply R C hR32 hC32
    have hrax := hm.regs .rax _ wS_div_regs.1
    have hrdx := hm.regs .rdx _ wS_div_regs.2.1
    have hr13 := hm.regs .r13 _ wS_div_regs.2.2.2.2.1
    simp only [Sym.eval] at hrax hrdx hr13
    change _ = UnOp.apply .trunc .W32 (g1 21) at hrax
    rw [v21] at hrax
    change _ = BinOp.apply .mul .W64 ((cS.envAt k g1 s0.data).load 1 8 8) (g1 23) at hr13
    rw [vM] at hr13
    refine Eventually.thenR hlift (step_divAcc (Or.inl rfl) (r := .r13) (i := 40) (j := 41) (placed_infix hp code155) hm
      (by rw [hrdx]; rfl) (by rw [hr13]; exact low32_ne hC32 hC0)
      (by rw [hrax, hr13, hq32]; exact e40) (by rw [hrax, hr13, hr32]; exact e41)) fun s' ⟨hps, hms⟩ => ?_
    exact hnext hms (hps.trans rfl) e155_ok e155_ww (hcutT _ hc.2.2.1 rfl)
  · -- the 64-bit `div`
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 116) at hpc
    subst hpc
    have hq := div64_apply R C (by omega) (by omega)
    have hrax := hm.regs .rax _ wS_div_regs.2.2.1
    have hrdx := hm.regs .rdx _ wS_div_regs.2.2.2.1
    have hr13 := hm.regs .r13 _ wS_div_regs.2.2.2.2.2
    simp only [Sym.eval] at hrax hrdx hr13
    change _ = g1 21 at hrax
    rw [v21] at hrax
    change _ = BinOp.apply .mul .W64 ((cS.envAt k g1 s0.data).load 1 8 8) (g1 23) at hr13
    rw [vM] at hr13
    refine Eventually.thenR hlift (step_divAcc (Or.inr rfl) (r := .r13) (i := 40) (j := 41) (placed_infix hp code116) hm
      (by rw [hrdx]; rfl) (by rw [hr13]; exact ofNat_ne (by omega) hC0)
      (by rw [hrax, hr13, hq.1]; exact e40) (by rw [hrax, hr13, hq.2]; exact e41)) fun s' ⟨hps, hms⟩ => ?_
    refine walk_thenR hlift hp wD116 hA.wf ⟨trivial, trivial⟩ (hin.rd _ _) (hin.wr _ _) (by rw [hps]) hms
      ⟨fun s'' ⟨hm', _, hpc'⟩ => hnext hm' hpc' e116_ok e116_ww (hcutT _ hc.2.2.1 rfl), trivial⟩

/-- **From `cS`** (`cS_stepR`). -/
theorem cS_step (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {Sl : Nat} (hSl : leafHashStack Sl + fsz ≤ S) (hspec : LeafHashSpec Sl)
    {g : Nat → BitVec 64} {s0 : MachineState}
    (hA0 : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cS
      (PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0) :
    Eventually (step1 Host.exe) (fun s => ∃ g',
      AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cU
        (PU rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s ∨
      AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) c28
        (P28 rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g' s) s0 :=
  cS_stepR lift_step1 hp h hS hSl hspec.toR hA0

end

end

end ProverAsm.Commit.X64.Absorb
