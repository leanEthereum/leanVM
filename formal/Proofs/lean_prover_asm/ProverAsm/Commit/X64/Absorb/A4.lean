module

public import ProverAsm.Commit.X64.Absorb.AEntry
public import ProverAsm.Commit.X64.Absorb.C4
public import ProverAsm.Runtime.Hole

/-!
# `MerkleBuilder::absorb`: from `c4` to `c8`

The whole-rows assertion (`n · row = 8 · len`), the chunk `min(n, 256)`, and for a cut tree the shape
checks: at least `2^cut` leaves (`n >> cut ≠ 0`) and whole chunks (`n mod chunk = 0`, by a 64-bit or, `n`
below `2^32`, a 32-bit `div`, ghosts `40` and `41` set before the walk as at the entry). A failed check
panics; for a block that fits (`MerkleFits`, `absorb`'s contract) none fails.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb
open ProverAsm.Bus.X64.Coarsen (df_leaf)
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- At `c8`: and the chunk `min(n, 256)` (ghost 23), the rows whole, and for a cut tree a block of at least
`2^cut` leaves, of whole chunks. -/
def P8 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (X : BitVec 64 → Prop) (st : Builder)
    (xs : List K) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P4 rt σ0 m0 X st xs g d ∧ (g 23).toNat = min (g 20).toNat 256 ∧
    (g 20).toNat * st.leaves.rowBytes = 8 * xs.length ∧
    (st.cut ≠ 0 → 0 < (g 20).toNat >>> st.cut ∧ (g 20).toNat % (g 23).toNat = 0)

/-- `P4` does not read a ghost above `22`. -/
theorem P4_setG [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {m0 : MachineData} {X : BitVec 64 → Prop} {st : Builder}
    {xs : List K} {g : Nat → BitVec 64} {d : MachineData} {j : Nat} {x : BitVec 64} (hj : 22 < j)
    (h : P4 rt σ0 m0 X st xs g d) : P4 rt σ0 m0 X st xs (setG g j x) d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, by rw [setG_ne (by omega)]; exact h3, by rw [setG_ne (by omega)]; exact h4,
    by rw [setG_ne (by omega)]; exact h5, h6, h7⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

/-- **From `c4` to `c8`**, for a block that fits (`MerkleFits`), under any step relation that takes the steps
within `absorb`'s accesses. The shape checks' panics are unreachable: `n = 2^kb` whole rows (`w4P279`, and
`w4P147`, a row longer than the rows), `n >> cut = 2^(kb - cut) > 0` (`w4P308`), `n` whole chunks of
`min(n, 256)` (`wD144P`, `wD58P`). -/
theorem c4_stepR {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : Lift σ0 S m0 st np first xs tr) (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {g : Nat → BitVec 64} {s0 : MachineState}
    (hA0 : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) c4 (P4 rt σ0 m0 (Xa m0 st np up ups fp) st xs) g s0)
    {kb : Nat} (hfit : MerkleFits (reg m0 .rdi) kb first xs.length m0.dmem) :
    Eventually tr (fun s =>
      ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) c8 (P8 rt σ0 m0 (Xa m0 st np up ups fp) st xs) g' s)
      s0 := by
  have hrt := apre_rt h
  have hX : ∀ a, Xa m0 st np up ups fp a → ¬scratchRet m0 S a := fun a => xa_off h
  obtain ⟨hdf, hσ, h22, h21, h20, hxk, hhk⟩ := hA0.p
  have hL := apre_lenB h
  have hb0 : 0 < st.leaves.rowBytes := (apre_leaf h).1
  have hcut8 : st.cut ≤ 8 := (apre_flags h).1
  have hB := apre_b h
  obtain ⟨-, -, -, -, -, -, -, -, -, hcutU, -⟩ := hB
  -- `n`, the chunk, and the ghosts 40 and 41 the quotient and the remainder of `n` by it
  have hnb : (g 20).toNat * st.leaves.rowBytes ≤ 8 * xs.length := by
    rw [h20]; exact Nat.div_mul_le_self _ _
  have hn64 : (g 20).toNat < 2 ^ 64 := (g 20).isLt
  -- the block fits: `n = 2^kb` whole rows, `cut ≤ kb`
  have hn : (g 20).toNat = 2 ^ kb := h20.trans (fits_rows h hfit)
  have hpos : st.cut ≠ 0 → 0 < (g 20).toNat >>> st.cut := fun hc0 => by
    rw [hn, Nat.shiftRight_eq_div_pow, Nat.pow_div ((fits_facts h hfit).2.2.2.2 hc0) (by decide)]
    exact Nat.two_pow_pos _
  have hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) c4 (P4 rt σ0 m0 (Xa m0 st np up ups fp) st xs)
      (setG (setG g 40 (BitVec.ofNat 64 ((g 20).toNat / min (g 20).toNat 256))) 41
        (BitVec.ofNat 64 ((g 20).toNat % min (g 20).toNat 256))) s0 :=
    At2.update (At2.update hA0 (by decide) (by decide) c4_free40 (fun _ => Iff.rfl)
      (P4_setG (by decide) hA0.p)) (by decide) (by decide) c4_free41 (fun _ => Iff.rfl)
      (P4_setG (by decide) (P4_setG (by decide) hA0.p))
  generalize hg1 : setG (setG g 40 (BitVec.ofNat 64 ((g 20).toNat / min (g 20).toNat 256))) 41
    (BitVec.ofNat 64 ((g 20).toNat % min (g 20).toNat 256)) = g1 at hA
  have e20 : g1 20 = g 20 := by rw [← hg1, setG_ne (by decide), setG_ne (by decide)]
  have e21 : g1 21 = g 21 := by rw [← hg1, setG_ne (by decide), setG_ne (by decide)]
  have e22 : g1 22 = g 22 := by rw [← hg1, setG_ne (by decide), setG_ne (by decide)]
  have e40 : g1 40 = BitVec.ofNat 64 ((g 20).toNat / min (g 20).toNat 256) := by
    rw [← hg1, setG_ne (by decide), setG_eq]
  have e41 : g1 41 = BitVec.ofNat 64 ((g 20).toNat % min (g 20).toNat 256) := by rw [← hg1, setG_eq]
  have hreg := rs3_regions (k := k) hA rfl rfl (d := s0.data)
  have hregOk : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c4.envAt k g1 s0.data).regions[r]? = some (b, n) →
      RegOk σ0 S m0 (Xa m0 st np up ups fp) fsz b n := fun r b n hr => by
    rw [hreg] at hr
    exact aregs_ok h (List.mem_of_getElem? hr)
  have hb1 : (c4.envAt k g1 s0.data).regions[1]? = some (reg m0 .rdi, 328) := by rw [hreg]; rfl
  have l320 : (c4.envAt k g1 s0.data).load 1 320 8 = BitVec.ofNat 64 st.cut :=
    load_mine hrt hS hA (by decide) hb1 hcutU (p_mine8 h (by decide))
  -- the conditions
  have hassert : ∀ b, (SBool.not (.cmp .eq .W64 (.var 21) (.bin .mul .W64 (.var 20) (.var 22)))).eval
      (c4.envAt k g1 s0.data) = b → b = false → (g 20).toNat * st.leaves.rowBytes = 8 * xs.length := by
    rintro b hc rfl
    simp only [SBool.eval, Sym.eval, Bool.not_eq_false'] at hc
    change CmpOp.apply .eq .W64 (g1 21) (BinOp.apply .mul .W64 (g1 20) (g1 22)) = true at hc
    rw [e20, e21, e22, eq_apply, decide_eq_true_iff, mul_apply_toNat (by rw [h22]; omega), h21, h22] at hc
    exact hc.symm
  have hassertF : ∀ b, (SBool.not (.cmp .eq .W64 (.var 21) (.bin .mul .W64 (.var 20) (.var 22)))).eval
      (c4.envAt k g1 s0.data) = b → b = false := by
    rintro b rfl
    simp only [SBool.eval, Sym.eval, Bool.not_eq_false']
    change CmpOp.apply .eq .W64 (g1 21) (BinOp.apply .mul .W64 (g1 20) (g1 22)) = true
    rw [e20, e21, e22, eq_apply, decide_eq_true_iff, mul_apply_toNat (by rw [h22]; omega), h21, h22, hn,
      (fits_facts h hfit).1]
  have hcut : ∀ b, (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 320 8) (.load 1 320 8)) (.lit 0)).eval
      (c4.envAt k g1 s0.data) = b → (b = true ↔ st.cut = 0) := by
    rintro b hc
    simp only [SBool.eval, Sym.eval] at hc
    rw [l320, and_self_apply, eq_apply] at hc
    subst hc
    simp only [decide_eq_true_iff, BitVec.toNat_ofNat]
    omega
  have hshr : ∀ b, (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shr .W64 (.var 20) (.load 1 320 8))
      (.bin .shr .W64 (.var 20) (.load 1 320 8))) (.lit 0)).eval (c4.envAt k g1 s0.data) = b →
      (b = false ↔ 0 < (g 20).toNat >>> st.cut) := by
    rintro b hc
    simp only [SBool.eval, Sym.eval] at hc
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .shr .W64 (g1 20) _)
      (BinOp.apply .shr .W64 (g1 20) _)) _ = b at hc
    rw [l320, and_self_apply, eq_apply, shr_apply_toNat _ (by omega), e20] at hc
    subst hc
    simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.zero_mod]
    exact Nat.pos_iff_ne_zero.symm
  have hch : (if CmpOp.apply .ult .W64 (g1 20) (BitVec.ofNat 64 256) = true then g1 20
      else BitVec.ofNat 64 256) = BitVec.ofNat 64 (min (g 20).toNat 256) :=
    eq_ofNat_toNat (by rw [min256_toNat, e20])
  -- the edge's facts at `c8`
  have hP8 : ∀ {Sy : SState} {s : MachineState},
      Match (c4.envAt k g1 s0.data) Sy s.data → writesWithin Sy limF = true →
      (g 20).toNat * st.leaves.rowBytes = 8 * xs.length →
      (st.cut ≠ 0 → 0 < (g 20).toNat >>> st.cut ∧ (g 20).toNat % min (g 20).toNat 256 = 0) →
      P8 rt σ0 m0 (Xa m0 st np up ups fp) st xs (gOf σ8 (c4.envAt k g1 s0.data)) s.data := by
    intro Sy s hm hw hmul hc
    have g23 : (gOf σ8 (c4.envAt k g1 s0.data) 23).toNat = min (g 20).toNat 256 := by
      show (if CmpOp.apply .ult .W64 (g1 20) (BitVec.ofNat 64 256) = true then g1 20
        else BitVec.ofNat 64 256).toNat = _
      rw [min256_toNat, e20]
    have g20 : gOf σ8 (c4.envAt k g1 s0.data) 20 = g 20 := e20
    refine ⟨⟨(df_leaf (st := s0) hm).trans hdf, rtIn_leaf hrt hS hX hA hregOk hm hw (by decide) (got_not_frame hrt hS hA rfl (by decide)) hσ,
      ?_, ?_, ?_, xa_leaf h hS hA rfl hm hw hxk, hhk.trans (holeKept_of_match hm hA.wf rfl)⟩, ?_, ?_, ?_⟩
    · show (g1 22).toNat = _; rw [e22]; exact h22
    · show (g1 21).toNat = _; rw [e21]; exact h21
    · rw [g20]; exact h20
    · rw [g23, g20]
    · rw [g20]; exact hmul
    · rw [g23, g20]; exact hc
  have hnext : ∀ {Sy : SState} {s : MachineState}, Match (c4.envAt k g1 s0.data) Sy s.data →
      s.pc = Host.addrOf (k + c8.i) → edgeOkF 18 σ8 c4 c8 3 Sy limF = true →
      writesWithin Sy limF = true → (g 20).toNat * st.leaves.rowBytes = 8 * xs.length →
      (st.cut ≠ 0 → 0 < (g 20).toNat >>> st.cut ∧ (g 20).toNat % min (g 20).toNat 256 = 0) →
      Eventually tr (fun s => ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) c8
        (P8 rt σ0 m0 (Xa m0 st np up ups fp) st xs) g' s) s :=
    fun hm hpc hok hw hmul hc => .done _ ⟨_, hA.nextF (B := c8) hm hpc (k0 := 18) (σ := σ8) (p := 3)
      (lim := limF) hok (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) e8_cov h)) .inr)
      (hP8 hm hw hmul hc)⟩
  have hin := cut_inRo h hS hA rfl rfl
  refine At2.walkRo hlift hp hA (by decide) hin (cuts := cuts) (jt := jumpTable code) (w4Ro.trans w4)
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun s ⟨_, hcP, _⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨_, hcP, _⟩ => ?_,
    fun s ⟨_, hcP, _⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the whole rows' panic
    exact absurd (hassertF _ hcP.1) (by decide)
  · -- no cut
    have hc0 := (hcut _ hc.1).mp rfl
    exact hnext hm hpc e4_ok e4_ww (hassert _ hc.2.1 rfl) fun h0 => absurd hc0 h0
  · -- the leaves' panic: `n >> cut = 2^(kb - cut) > 0`
    exact absurd ((hshr _ hcP.1).mpr (hpos fun h0 => absurd ((hcut _ hcP.2.1).mpr h0) (by decide)))
      (by decide)
  · -- the row longer than the rows' panic
    have hw := hassert _ hcP.2.2.2.1 rfl
    have hle : st.leaves.rowBytes ≤ 8 * xs.length := by
      rw [← hw, hn]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have h0 := hcP.1
    simp only [SBool.eval, Sym.eval, Bool.and_eq_true, Bool.not_eq_true'] at h0
    obtain ⟨hu, he⟩ := h0
    change CmpOp.apply .ult .W64 (g1 22) (g1 21) = false at hu
    change CmpOp.apply .eq .W64 (g1 22) (g1 21) = false at he
    rw [eq_apply, e22, e21, decide_eq_false_iff_not] at he
    simp only [CmpOp.apply, low_W64] at hu
    rw [e22, e21] at hu
    have hnl : ¬ (g 22).toNat < (g 21).toNat := fun h => by
      rw [BitVec.ult_iff_lt.mpr (BitVec.lt_def.mpr h)] at hu
      cases hu
    rw [h22, h21] at hnl he
    omega
  · -- the 32-bit `div`: `n` below `2^32`
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 144) at hpc
    subst hpc
    have hmul := hassert _ hc.2.2.2.2.1 rfl
    have hc0 : st.cut ≠ 0 := fun h0 => absurd ((hcut _ hc.2.2.2.1).mpr h0) (by simp)
    have hsh := (hshr _ hc.2.2.1).mp rfl
    have hn0 : 0 < (g 20).toNat := by
      rcases Nat.eq_zero_or_pos (g 20).toNat with h0 | h0
      · rw [h0, Nat.zero_shiftRight] at hsh; omega
      · exact h0
    have hc32 := hc.1
    simp only [SBool.eval, Sym.eval] at hc32
    change CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (g1 20) (BitVec.ofNat 64 32)) _ = true at hc32
    rw [eq_apply, shr_apply_toNat _ (by decide), e20, decide_eq_true_iff, Nat.shiftRight_eq_div_pow] at hc32
    have h32 : (g 20).toNat < 2 ^ 32 := by
      simp only [BitVec.toNat_ofNat] at hc32
      omega
    obtain ⟨hq32, hr32⟩ := div32_apply _ (min (g 20).toNat 256) h32 (by omega)
    have hrax := hm.regs .rax _ w4_144_regs.1
    have hrdx := hm.regs .rdx _ w4_144_regs.2.1
    have hr10 := hm.regs .r10 _ w4_144_regs.2.2
    simp only [Sym.eval, SBool.eval] at hrax hrdx hr10
    change _ = UnOp.apply .trunc .W32 (g1 20) at hrax
    change _ = (if CmpOp.apply .ult .W64 (g1 20) (BitVec.ofNat 64 256) = true then g1 20
      else BitVec.ofNat 64 256) at hr10
    rw [hch] at hr10
    rw [e20, eq_ofNat_toNat (x := g 20) rfl] at hrax
    refine Eventually.thenR hlift (step_divAcc (Or.inl rfl) (r := .r10) (i := 40) (j := 41) (placed_infix hp code144) hm
      (by rw [hrdx]; rfl) (by rw [hr10]; exact low32_ne (by omega) (by omega))
      (by rw [hrax, hr10, hq32]; exact e40) (by rw [hrax, hr10, hr32]; exact e41)) fun s' ⟨hps, hms⟩ => ?_
    refine walk_thenRo hlift hp (wD144Ro.trans wD144) hA.wf (Cut.roSub (by decide) _ _ _) ⟨trivial, trivial, trivial⟩ (hin.rdRo _ _) (hin.wrRo _ _) (by rw [hps]) hms
      ⟨fun s'' ⟨hm', hc', hpc'⟩ => ?_,
        fun s'' ⟨_, hcP, _⟩ => absurd hcP.1 (by
          intro h0
          simp only [SBool.eval, Sym.eval] at h0
          change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g1 41) (g1 41)) _ = false at h0
          rw [and_self_apply, eq_apply, e41, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hn64), hn, pow_mod_chunk] at h0
          exact h0 rfl),
        trivial⟩
    have hrm := hc'.1
    simp only [SBool.eval, Sym.eval] at hrm
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g1 41) (g1 41)) _ = true at hrm
    rw [and_self_apply, eq_apply, e41, decide_eq_true_iff, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hn64)] at hrm
    exact hnext hm' hpc' e144_ok e144_ww hmul fun _ => ⟨hsh, by simpa using hrm⟩
  · -- the 64-bit `div`
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 58) at hpc
    subst hpc
    have hmul := hassert _ hc.2.2.2.2.1 rfl
    have hc0 : st.cut ≠ 0 := fun h0 => absurd ((hcut _ hc.2.2.2.1).mpr h0) (by simp)
    have hsh := (hshr _ hc.2.2.1).mp rfl
    have hn0 : 0 < (g 20).toNat := by
      rcases Nat.eq_zero_or_pos (g 20).toNat with h0 | h0
      · rw [h0, Nat.zero_shiftRight] at hsh; omega
      · exact h0
    have hq := div64_apply (g 20).toNat (min (g 20).toNat 256) hn64 (by omega)
    have hrax := hm.regs .rax _ w4_58_regs.1
    have hrdx := hm.regs .rdx _ w4_58_regs.2.1
    have hr10 := hm.regs .r10 _ w4_58_regs.2.2
    simp only [Sym.eval, SBool.eval] at hrax hrdx hr10
    change _ = g1 20 at hrax
    change _ = (if CmpOp.apply .ult .W64 (g1 20) (BitVec.ofNat 64 256) = true then g1 20
      else BitVec.ofNat 64 256) at hr10
    rw [hch] at hr10
    rw [e20, eq_ofNat_toNat (x := g 20) rfl] at hrax
    refine Eventually.thenR hlift (step_divAcc (Or.inr rfl) (r := .r10) (i := 40) (j := 41) (placed_infix hp code58) hm
      (by rw [hrdx]; rfl) (by rw [hr10]; exact ofNat_ne (by omega) (by omega))
      (by rw [hrax, hr10, hq.1]; exact e40) (by rw [hrax, hr10, hq.2]; exact e41)) fun s' ⟨hps, hms⟩ => ?_
    refine walk_thenRo hlift hp (wD58Ro.trans wD58) hA.wf (Cut.roSub (by decide) _ _ _) ⟨trivial, trivial, trivial⟩ (hin.rdRo _ _) (hin.wrRo _ _) (by rw [hps]) hms
      ⟨fun s'' ⟨_, hcP, _⟩ => absurd hcP.1 (by
          intro h0
          simp only [SBool.eval, Sym.eval, Bool.not_eq_true'] at h0
          change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g1 41) (g1 41)) _ = false at h0
          rw [and_self_apply, eq_apply, e41, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hn64), hn, pow_mod_chunk] at h0
          exact h0 rfl),
        fun s'' ⟨hm', hc', hpc'⟩ => ?_, trivial⟩
    have hrm := hc'.1
    simp only [SBool.eval, Sym.eval, Bool.not_eq_false'] at hrm
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g1 41) (g1 41)) _ = true at hrm
    rw [and_self_apply, eq_apply, e41, decide_eq_true_iff, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hn64)] at hrm
    exact hnext hm' hpc' e58_ok e58_ww hmul fun _ => ⟨hsh, by simpa using hrm⟩

/-- **From `c4` to `c8`** (`c4_stepR`). -/
theorem c4_step (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {g : Nat → BitVec 64} {s0 : MachineState}
    (hA0 : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) c4 (P4 rt σ0 m0 (Xa m0 st np up ups fp) st xs) g s0)
    {kb : Nat} (hfit : MerkleFits (reg m0 .rdi) kb first xs.length m0.dmem) :
    Eventually (step1 Host.exe) (fun s =>
      ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) c8 (P8 rt σ0 m0 (Xa m0 st np up ups fp) st xs) g' s)
      s0 :=
  c4_stepR lift_step1 hp h hS hA0 hfit

end

end

end ProverAsm.Commit.X64.Absorb
