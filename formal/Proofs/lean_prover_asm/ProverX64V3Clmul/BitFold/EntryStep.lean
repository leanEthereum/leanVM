module

public import ProverX64V3Clmul.BitFold.Glue
import all ProverX64V3Clmul.BitFold.Entry
public meta import ProverX64V3Clmul.BitFold.Entry
import Mathlib.Tactic.IntervalCases
public import ProverAsm.Heavy

/-!
# `BitFold::new`, x86v3clmul: the entry's step

`entry_step`: from the entry, a stop (a row of another length, or a length whose tables overflow),
or the first `malloc`'s return at `alloc1` with `Pa1`.
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Field.BitFoldNew (code)

set_option Elab.async false

/-- The frame below the return address: the entry walk's writes. -/
@[expose] public def lim0 : List (Nat × Nat × Nat) := [(0, 0, 6560)]

/-- `6216 n_chunks`, `malloc`'s argument. -/
@[expose] public def tabsSym : Sym := .bin .mul .W64 (.bin .shr .W64 (.var 3) (.lit 3)) (.lit 6216)

public theorem ok_entry :
    wEntry.S0.reg .rsp = some (.ptr 0 8) ∧ wEntry.S1.reg .rsp = some (.ptr 0 8) ∧
    wEntry.S2.reg .rsp = some (.ptr 0 8) ∧ wEntry.S4.reg .rsp = some (.ptr 0 8) ∧
    callOk2 σE [(.rax, 21)] [] entry alloc1 5 wEntry.S3 lim0 [] [] = true ∧
    (entry.dirty ++ lim0 ++ []).all (covered σE (exOf [(.rax, 21)] []) entry alloc1) = true ∧
    writesWithin wEntry.S3 lim0 = true ∧
    wEntry.S3.reg .rsp = some (.ptr 0 0) ∧ wEntry.S3.reg .rdi = some tabsSym := by
  heavy_decide

/-! ## The row's checks -/

/-- `n_chunks`, `len >> 3`. -/
@[expose] public def s3 : Sym := .bin .shr .W64 (.var 3) (.lit 3)

/-- `n_chunks - 8 < 121`, as `setb` and `testb` test it. -/
@[expose] public def rangeC : SBool :=
  let r : Sym := .bin .add .W64 s3 (.lit 18446744073709551608)
  let m : Sym := .bin .merge .W8 r (.ite (.cmp .ult .W64 r (.lit 121)) (.lit 1) (.lit 0))
  .cmp .eq .W8 (.bin .and .W8 m m) (.lit 0)

/-- `popcnt(n_chunks) = 1`, as `sete` and `testb` test it. -/
@[expose] public def popC : SBool :=
  let p : Sym := .un .popcnt .W64 s3
  let m : Sym := .bin .merge .W8 p (.ite (.cmp .eq .W32 p (.lit 1)) (.lit 1) (.lit 0))
  .cmp .eq .W8 (.bin .and .W8 m m) (.lit 0)

/-- `len & 7 ≠ 0`. -/
@[expose] public def alignC : SBool :=
  (SBool.cmp .eq .W8 (.bin .and .W8 (.var 3) (.lit 7)) (.lit 0)).not

public theorem low8_replaceLow (y : BitVec 64) (v : BitVec 8) : low .W8 (y.replaceLow v) = v := by
  have := lo_merge8 y (v.setWidth 64)
  simp only [BinOp.apply, lo, low, Width.bits] at this
  rw [show (v.setWidth 64).setWidth 8 = v by simp] at this
  simpa [low, Width.bits] using this

/-- `n_chunks - 8 < 121`, as the code tests it with the literal `-8`: `n_chunks` is `8` to `128`.
The literal is rewritten to `-8#64` and the cases `n_chunks < 8` are decided, so that no `omega`
meets `2 ^ 64`. -/
public theorem nc_range (x : BitVec 64) (hy : (x.ushiftRight 3).toNat = x.toNat / 8)
    (hr : BitVec.ult (x.ushiftRight 3 + 18446744073709551608#64) 121#64 = true) :
    8 ≤ x.toNat / 8 ∧ x.toNat / 8 < 129 := by
  have hneg : (18446744073709551608#64 : BitVec 64) = -8#64 := by decide
  rw [hneg, ← BitVec.sub_eq_add_neg] at hr
  generalize x.ushiftRight 3 = y at hr hy
  by_cases h8 : 8 ≤ y.toNat
  · have hle : 8#64 ≤ y := by rw [BitVec.le_def]; exact h8
    have hs : (y - 8#64).toNat = y.toNat - 8 := BitVec.toNat_sub_of_le hle
    simp only [BitVec.ult, decide_eq_true_eq, hs] at hr
    have h121 : (121#64).toNat = 121 := rfl
    rw [h121] at hr
    omega
  · exfalso
    have hy' : y = BitVec.ofNat 64 y.toNat := (BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _)
      |>.symm
    generalize hn : y.toNat = n at hy' h8
    subst hy'
    revert hr
    interval_cases n <;> decide

/-- **The row's checks**: a length a multiple of eight, `n_chunks` one of `chunkCounts`. -/
public theorem rows_of_conds [Kraken.Labels] {env : Env} (h2 : rangeC.eval env = false)
    (h3 : popC.eval env = false) (h4 : alignC.eval env = false) :
    (env.vars 3).toNat % 8 = 0 ∧ (env.vars 3).toNat / 8 ∈ chunkCounts := by
  simp only [rangeC, popC, alignC, s3, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, UnOp.apply,
    low_W64, ext_W64, low8_replaceLow, low_ext, BitVec.and_self] at h2 h3 h4
  generalize env.vars 3 = x at h2 h3 h4 ⊢
  rw [show shiftCount Width.W64 3#64 = 3 from rfl] at h2 h3
  have hr : BitVec.ult (x.ushiftRight 3 + 18446744073709551608#64) 121#64 = true := by
    revert h2; cases BitVec.ult (x.ushiftRight 3 + 18446744073709551608#64) 121#64 <;> decide
  have hp : (low Width.W32 (x.ushiftRight 3).cpop == low Width.W32 1#64) = true := by
    revert h3; cases (low Width.W32 (x.ushiftRight 3).cpop == low Width.W32 1#64) <;> decide
  have h8 : x.toNat % 8 = 0 := by
    have h4' : x.setWidth 8 &&& 7#8 = 0#8 := by
      simpa [low, Width.bits] using h4
    have := congrArg BitVec.toNat h4'
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, show (7#8).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at this
    simp only [BitVec.toNat_ofNat] at this
    omega
  have hy : (x.ushiftRight 3).toNat = x.toNat / 8 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  refine ⟨h8, ?_⟩
  have hlt := x.isLt
  have hrange := nc_range x hy hr
  refine rows_of_nc (n := x.toNat / 8) ?_ hrange
  have hx : (x.toNat / 8).toUInt64.toBitVec = x.ushiftRight 3 := by
    apply BitVec.eq_of_toNat_eq
    rw [hy]; simp; omega
  rw [hx]
  simp only [low, Width.bits, beq_iff_eq] at hp
  exact hp

public theorem eval_s3 [Kraken.Labels] (env : Env) : (s3.eval env).toNat = (env.vars 3).toNat / 8 := by
  simp only [s3, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount Width.W64 (BitVec.ofNat 64 3) = 3 from rfl]
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem eval_tabsSym [Kraken.Labels] (env : Env) (h : (env.vars 3).toNat / 8 < 129) :
    (tabsSym.eval env).toNat = tableBytes * ((env.vars 3).toNat / 8) := by
  show (BinOp.apply .mul .W64 (s3.eval env) (BitVec.ofNat 64 6216)).toNat = 6216 * _
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, eval_s3, BitVec.toNat_ofNat]
  omega

public section

variable [Host] {k : Nat} {c : Call}

theorem entry_region0 {g : Nat → BitVec 64} {d : MachineData} :
    (entry.envAt k g d).regions[0]? = some (g 17, frameSize + 8) := rfl

/-- **The entry's step.** -/
theorem entry_step (hp : Placed code k) (he : Entry c) (hmal : MallocSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) NoH entry (Pe c) g st (rtRel c.σ.own)) : Goal k c 0 g st := by
  refine At2.walk hp hA wEntry ⟨trivial, trivial, trivial, rfl, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_,
      fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · exact (stop_leaf hp hA entry_region0 (by decide) hm ok_entry.1 (by decide) hpc).mono
      fun _ h => .inl (.inr h)
  · exact (stop_leaf hp hA entry_region0 (by decide) hm ok_entry.2.1 (by decide) hpc).mono
      fun _ h => .inl (.inr h)
  · exact (stop_leaf hp hA entry_region0 (by decide) hm ok_entry.2.2.1 (by decide) hpc).mono
      fun _ h => .inl (.inr h)
  · obtain ⟨hrt0, hdf⟩ := hA.p
    obtain ⟨-, -, -, -, hok, hcv, hW, hrsp, hrdi⟩ := ok_entry
    have hk1 : KeptOff c.σ.own c.m0.dmem st'.data.dmem := (hA.kept.trans (hm.kept_ro hA.wf)).off
    have hb : rspOf st'.data = c.base := by
      rw [rsp_of hA rfl hm hrsp]; exact BitVec.add_zero _
    have hrt1 : RtNow c c.σ [] st'.data := RtNow.leaf hA hrt0 hm hW fun q hq b n hbn => by
      simp only [lim0, List.mem_singleton] at hq
      subst hq
      obtain ⟨rfl, h⟩ := frame_safe he hA rfl hrt0.own hbn
      exact ⟨by decide, h⟩
    have hPc : RtPre c.rt c.S c.σ st'.data ∧ st'.data.df = false :=
      ⟨he.rtPre_call hrt1 hb hk1, hm.df.trans hdf⟩
    have hg3 : g 3 = reg c.m0 .rdx := hA.fixed.regs .rdx
    have h3 : (g 3).toNat = c.len := by rw [hg3]; exact he.rdx
    have hrows : Rows c := by
      obtain ⟨-, h2, h3', h4, -⟩ := hc
      obtain ⟨h8, hn⟩ := rows_of_conds h2 h3' h4
      change (g 3).toNat % 8 = 0 at h8
      change (g 3).toNat / 8 ∈ chunkCounts at hn
      rw [h3] at h8 hn
      exact ⟨by simp only [Call.nc]; omega, hn⟩
    have hnc : c.nc < 129 := by
      have := hrows.2
      simp only [chunkCounts, List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with h | h | h | h | h <;> omega
    have hrdi' : (reg st'.data .rdi).toNat = tabsLen c := by
      show (st'.data.regs.get64 .rdi).toNat = _
      rw [hm.regs .rdi _ hrdi, eval_tabsSym _ (by change (g 3).toNat / 8 < 129; rw [h3]; exact hnc)]
      change tableBytes * ((g 3).toNat / 8) = _
      rw [h3]
    have hnc0 : 0 < c.nc := by
      have := hrows.2
      simp only [chunkCounts, List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with h | h | h | h | h <;> omega
    refine (At2.call hA hm hpc (hmal c.σ)
      ⟨hPc.1, by rw [hrdi']; exact Nat.mul_pos (by decide) hnc0, hPc.2⟩ rfl (σ := σE) (res := [(.rax, 21)]) (resM := [])
      (p := 5) (lim := lim0) (clim := []) (cp := []) (Rc := rtFoot c c.σ st'.data) hok
      fun st2 ⟨⟨σ', hal⟩, hdf2⟩ => ?_).mono fun st2 h => .inr ⟨1, _, h, by simp [μ]⟩
    rw [hrdi'] at hal
    have hg21 : gC σE [(.rax, 21)] [] (entry.envAt k g st.data) st2.data 21 = reg st2.data .rax := by
      simp [gC]
    have hg22 : gC σE [(.rax, 21)] [] (entry.envAt k g st.data) st2.data 22 =
        BitVec.ofNat 64 c.nc := by
      show s3.eval (entry.envAt k g st.data) = _
      apply BitVec.eq_of_toNat_eq
      rw [eval_s3]
      change (g 3).toNat / 8 = _
      rw [h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨callEff_base he entry_rs entry_labels hA hm hrt1 hb hk1 hal.1, (fun c hc => by cases hc),
      fresh2_none (Nat.le_of_eq rfl), (fun q hq => by cases hq), (fun q hq => by cases hq),
      fun a h => .inl (covered_all (gC_gok _ _ _ _ _) hcv (h.elim id False.elim)), ?_⟩
    refine ⟨hrows, hg22, ⟨σ', ?_⟩, hdf2⟩
    rw [hg21]
    rcases hal.2 with ⟨h0, hlive⟩ | ⟨h0, hH, -, hlive⟩
    · exact .inl ⟨h0, RtNow.same hrt1 hk1 hal.1 hlive⟩
    · exact .inr ⟨h0, RtNow.alloc he hrt1 hk1 hal.1 hH hlive⟩
  · exact (stop_leaf hp hA entry_region0 (by decide) hm ok_entry.2.2.2.1 (by decide) hpc).mono
      fun _ h => .inl (.inr h)

end

end ProverX64V3Clmul.BitFold
