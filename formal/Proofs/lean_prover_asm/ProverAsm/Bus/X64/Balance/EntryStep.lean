module

public import ProverAsm.Bus.X64.Balance.Entry
public import ProverAsm.Bus.X64.Balance.Call
public import ProverAsm.Bus.X64.Balance.Stops
public import ProverAsm.Commit.X64.Absorb.Div
public import Bridge.ProverAsm.Statement.Runtime.Alloc

/-!
# `leaf::prove_balance`: from the start to `c46`

From `BalancePre` (`start_at`) the walk `w0` divides the bytecode's length `16 · 2^logBytecode` (ghost 27) by its
sixteenth, 64-bit or, both below `2^32`, 32-bit: before it the start's ghosts 31 and 32 are set to the quotient `16`
and the remainder `0` (`At2.update`), which `step_div` gives RAX and RDX. The walks after it (`wD23`, `wD33`) call
`malloc` for the 16 tuples' 256 bytes, so the run is at `c46` (`entry_step`), or a panic's stop.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Commit.X64.Absorb
open ProverX64V3Clmul.Bus ProverX64V3Clmul.Bus.LeafProveBalance
open ProverAsm.Commit.X64 (unm_of_kept)

set_option Elab.async false

@[expose] public section

/-- At the start: the direction flag clear. -/
def P0 : (Nat → BitVec 64) → MachineData → Prop := fun _ d => d.df = false

/-- **At `c46`**: the stack arguments' ghosts the start's (`ArgsG`); the remainder (ghost 35) zero, the block's
bytes (36) `256`; RAX (ghost 33) null with the live
blocks as at the entry, or a new live block of 256 bytes, 16-aligned. -/
def P46 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ ArgsG g m0 ∧ g 35 = 0 ∧ (g 36).toNat = 256 ∧ ∃ σ1, RtAt rt σ0 m0 σ1 d ∧
    ((g 33 = 0 ∧ σ1.live = σ0.live) ∨
      (g 33 ≠ 0 ∧ σ1.live = (g 33, 256) :: σ0.live ∧ NewBlk σ0 m0 σ1 d (g 33) 256 ∧ (g 33).toNat % 16 = 0))

/-- A logical shift right by 4. -/
theorem shr4_apply (x : BitVec 64) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 4) = BitVec.ofNat 64 (x.toNat / 16) := by
  have : BinOp.apply .shr .W64 x (BitVec.ofNat 64 4) = x >>> 4 := by
    simp [BinOp.apply, low, ext, shiftCount, shiftMask]
  rw [this]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **The bytecode's length as the walks see it**: ghost 27, `2^logBytecode · 16`. -/
theorem len_ghost (h : BalancePre rt S σ0 T pool wp cell sc a m0) :
    (startG m0 27).toNat = 2 ^ a.L.logBytecode * 16 := by
  obtain ⟨-, -, -, -, -, -, hmapA, hin, -, -, hlen, -⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, h5, -⟩ := hin
  rw [arg_toNat hmapA (k := 4) (by decide), h5, hlen]
  rfl

/-- The ghosts of the walks after the division: the start's, the quotient `16` at 31, the remainder `0` at 32. -/
abbrev g1 (m0 : MachineData) : Nat → BitVec 64 :=
  setG (setG (startG m0) 31 (BitVec.ofNat 64 16)) 32 (BitVec.ofNat 64 0)

theorem c0_regions_g1 {d : MachineData} : (c0.envAt k (g1 m0) d).regions = startRegions m0 := by
  show c0.regions (g1 m0) = _
  rw [regions_setG (by decide), regions_setG (by decide)]
  rfl

/-- **The start to `c46`**: from `BalancePre`, with `malloc`'s contract on `Sr` bytes of stack below the frame,
the run is at a stop or at `c46`. -/
theorem entry_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨
      ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c46 (P46 rt σ0 m0) g st) ⟨m0, Host.addrOf (k + c0.i)⟩ := by
  have hS : fsz ≤ S := by omega
  have hdf : m0.df = false := (pre_frame h).1
  have hn := len_ghost h
  have hpos : 0 < 2 ^ a.L.logBytecode := Nat.two_pow_pos _
  have hN : 2 ^ a.L.logBytecode * 16 < 2 ^ 64 := hn ▸ (startG m0 27).isLt
  have hL : startG m0 27 = BitVec.ofNat 64 (2 ^ a.L.logBytecode * 16) := by
    rw [← hn]; exact ((BitVec.ofNat_toNat 64 _).trans (BitVec.setWidth_eq _)).symm
  have hB : BinOp.apply .shr .W64 (BitVec.ofNat 64 (2 ^ a.L.logBytecode * 16)) (BitVec.ofNat 64 4) =
      BitVec.ofNat 64 (2 ^ a.L.logBytecode) := by
    rw [shr4_apply, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN, Nat.mul_div_cancel _ (by decide)]
  have hq : 2 ^ a.L.logBytecode * 16 / 2 ^ a.L.logBytecode = 16 := Nat.mul_div_cancel_left _ hpos
  have hr : 2 ^ a.L.logBytecode * 16 % 2 ^ a.L.logBytecode = 0 := Nat.mul_mod_right _ _
  have hA0 := start_at (k := k) h hS (P := P0) hdf
  have hA1 : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c0 P0 (g1 m0) ⟨m0, Host.addrOf (k + c0.i)⟩ :=
    (hA0.update (j := 31) (x := BitVec.ofNat 64 16) (by decide) (by decide) c0_free31 (fun _ => Iff.rfl)
      hdf).update (j := 32) (x := BitVec.ofNat 64 0) (by decide) (by decide) c0_free32 (fun _ => Iff.rfl) hdf
  have e27 : (c0.envAt k (g1 m0) m0).vars 27 = BitVec.ofNat 64 (2 ^ a.L.logBytecode * 16) := by
    show setG (setG (startG m0) 31 (BitVec.ofNat 64 16)) 32 (BitVec.ofNat 64 0) 27 = _
    rw [setG_ne (by decide), setG_ne (by decide), hL]
  have e31 : (c0.envAt k (g1 m0) m0).vars 31 = BitVec.ofNat 64 16 := by
    show setG (setG (startG m0) 31 (BitVec.ofNat 64 16)) 32 (BitVec.ofNat 64 0) 31 = _
    rw [setG_ne (by decide), setG_eq]
  have e32 : (c0.envAt k (g1 m0) m0).vars 32 = BitVec.ofNat 64 0 := by
    show setG (setG (startG m0) 31 (BitVec.ofNat 64 16)) 32 (BitVec.ofNat 64 0) 32 = _
    rw [setG_eq]
  -- `malloc`'s call, after either division
  have hcall : ∀ {σ : List (Nat × Sym)} {Sy : SState} {st1 : MachineState},
      callOk2 σ [(.rax, 33)] [] c0 c46 7 Sy limE [] [] = true →
      (c0.dirty ++ limE).all (covered σ (exOf [(.rax, 33)] []) c0 c46) = true →
      writesWithin Sy limE = true → (∀ j < 8, sv σ (23 + j) = .var (23 + j)) → Sy.reg .rdi = some (.bin .shl .W64 (.var 31) (.lit 4)) →
      Sy.reg .rsp = some (.ptr 0 0) → (sv σ 35).eval (c0.envAt k (g1 m0) m0) = 0 →
      ((sv σ 36).eval (c0.envAt k (g1 m0) m0)).toNat = 256 →
      Match (c0.envAt k (g1 m0) m0) Sy st1.data →
      Stop.Ok (c0.envAt k (g1 m0) m0) k st1 (.call "malloc" 46) →
      Eventually (step1 Host.exe) (fun st => AtStop st ∨
        ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c46 (P46 rt σ0 m0) g st) st1 := by
    intro σ Sy st1 hok hcov hw hσa hrdiS hrspS h35 h36 hm hpc
    have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA1.wf
    have hrsp := call_rsp hA1 rfl hm hrspS
    have hrt1 := rtAt_leaf h hS hA1 rfl hm hw (rtAt_entry h)
    have hPc := callee_rtPre h hSr hrsp hk1 hrt1
    have hrdi : (reg st1.data .rdi).toNat = 256 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdiS]
      show (BinOp.apply .shl .W64 ((c0.envAt k (g1 m0) m0).vars 31) (BitVec.ofNat 64 4)).toNat = 256
      rw [e31]
      decide
    refine Eventually.mono (At2.call (B := c46) (H' := Hp σ0 m0) (P' := P46 rt σ0 m0) hA1 hm hpc (hmal σ0)
      ⟨hPc, by rw [hrdi]; decide, hm.df.trans hdf⟩ rfl (σ := σ) (res := [(.rax, 33)]) (resM := []) (p := 7) (lim := limE) (clim := []) (cp := [])
      (Rc := fun q => σ0.own q ∨ scratch st1.data Sr q ∨ False ∨ (st1.data.dmem.get? q).isNone)
      hok ?_) fun st2 h2 => .inr ⟨_, h2⟩
    intro st2 ⟨⟨σ1, hal⟩, hdf2⟩
    have hpost := hal.1
    refine ⟨?_, (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
      (fun q hq => by cases hq),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 33)] []) (gC_gok _ _ _ _ _)
        (by rw [List.append_nil]; exact hcov) h)) (fun h => .inr (.inl h)), ?_⟩
    · exact rt_call_eff h hSr hA1 rfl hrsp hk1 hrt1 hpost (fun _ h => h.elim) (fun _ _ _ _ _ _ h => h)
        (fun r b n hr => start_regions_ok h hS r b n (c0_regions_g1 ▸ hr))
    refine ⟨hdf2, fun j hj => ?_, h35, h36, σ1, ⟨hpost.2.1, ⟨hpost.2.2.1, hpost.2.2.2.2.2⟩, fun a h => ?_⟩, ?_⟩
    · -- the arguments' ghosts: neither the result's nor rebound
      show gC σ [(.rax, 33)] [] (c0.envAt k (g1 m0) m0) st2.data (23 + j) = _
      have hf : ([(Reg64.rax, 33)] : List (Reg64 × Nat)).find? (fun q => q.2 == 23 + j) = none := by
        simp only [List.find?_cons, List.find?_nil]
        rw [show (33 == 23 + j) = false from beq_false_of_ne (by omega)]
      unfold gC
      rw [hf, List.find?_nil]
      show (sv σ (23 + j)).eval _ = _
      rw [hσa j hj]
      show setG (setG (startG m0) 31 (BitVec.ofNat 64 16)) 32 (BitVec.ofNat 64 0) (23 + j) = _
      rw [setG_ne (by omega), setG_ne (by omega)]
    · rcases hpost.2.2.2.2.1 a h with h | h | h
      · exact .inl h
      · exact .inr (unm_of_kept hk1 h)
      · exact h.elim
    · show (reg st2.data .rax = 0 ∧ _) ∨ (reg st2.data .rax ≠ 0 ∧ _)
      rw [hrdi] at hal
      rcases hal.2 with ⟨h0, hl⟩ | ⟨h0, hH, hal16, hl⟩
      · exact .inl ⟨h0, hl⟩
      · refine .inr ⟨h0, hl, ⟨hH.1, hH.2.1, fun i hi => ⟨?_, (hH.2.2 i hi).2.1⟩⟩, hal16 4 (by decide) (by decide)⟩
        rcases (hH.2.2 i hi).1 with h | h | h
        · exact .inl h
        · exact .inr (unm_of_kept hk1 h)
        · exact h.elim
  refine At2.walk hp hA1 (cuts := cuts) (jt := jumpTargets) w0 ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA1 rfl hm w_panic_rsp.1 (by decide) hpc).mono fun _ h => .inl h,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- the 32-bit `div`: both operands below `2^32`
    obtain ⟨d, pc⟩ := st'
    change pc = Host.addrOf (k + 33) at hpc
    subst hpc
    have hc1 := hc.1
    simp only [SBool.eval, Sym.eval] at hc1
    rw [e27, hB, shr_or_eq_zero hN (by omega)] at hc1
    have h32 : 2 ^ a.L.logBytecode * 16 < 2 ^ 32 ∧ 2 ^ a.L.logBytecode < 2 ^ 32 := of_decide_eq_true hc1
    obtain ⟨hq32, hr32⟩ := div32_apply _ _ h32.1 h32.2
    have hrax := hm.regs .rax _ w0_div32.1
    have hrdx := hm.regs .rdx _ w0_div32.2.1
    have hrbx := hm.regs .rbx _ w0_div32.2.2
    simp only [Sym.eval] at hrax hrdx hrbx
    rw [e27] at hrax hrbx
    rw [hB] at hrbx
    refine Eventually.bind (step_div (Or.inl rfl) (r := .rbx) (i := 31) (j := 32) (placed_infix hp code33) hm
      (by rw [hrdx]; rfl) (by rw [hrbx]; exact low32_ne h32.2 hpos)
      (by rw [hrax, hrbx, hq32, hq]; exact e31) (by rw [hrax, hrbx, hr32, hr]; exact e32)) fun s' ⟨hps, hms⟩ => ?_
    refine walk_then hp wD33 hA1.wf ⟨trivial, rfl, trivial⟩ (by rw [hps]) hms
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => (stop_leaf hp hA1 rfl hm1 w_panic_rsp.2.2 (by decide) hpc1).mono fun _ h => .inl h,
        fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
    exact hcall e33_ok.1 e33_ok.2.1 e33_ok.2.2 (by decide) wD_malloc_rdi.2.1 wD_malloc_rdi.2.2.2
      (by show UnOp.apply .trunc .W32 ((c0.envAt k (g1 m0) m0).vars 32) = 0; rw [e32]; rfl)
      (by show (BinOp.apply .shl .W64 ((c0.envAt k (g1 m0) m0).vars 31) (BitVec.ofNat 64 4)).toNat = 256
          rw [e31]; decide) hm1 hpc1
  · -- the 64-bit `div`
    obtain ⟨d, pc⟩ := st'
    change pc = Host.addrOf (k + 23) at hpc
    subst hpc
    obtain ⟨hq64, hr64⟩ := div64_apply (2 ^ a.L.logBytecode * 16) (2 ^ a.L.logBytecode) hN (by omega)
    have hrax := hm.regs .rax _ w0_div64.1
    have hrdx := hm.regs .rdx _ w0_div64.2.1
    have hrbx := hm.regs .rbx _ w0_div64.2.2
    simp only [Sym.eval] at hrax hrdx hrbx
    rw [e27] at hrax hrbx
    rw [hB] at hrbx
    refine Eventually.bind (step_div (Or.inr rfl) (r := .rbx) (i := 31) (j := 32) (placed_infix hp code23) hm
      (by rw [hrdx]; rfl) (by rw [hrbx]; exact ofNat_ne (by omega) hpos)
      (by rw [hrax, hrbx, hq64, hq]; exact e31) (by rw [hrax, hrbx, hr64, hr]; exact e32)) fun s' ⟨hps, hms⟩ => ?_
    refine walk_then hp wD23 hA1.wf ⟨rfl, trivial, trivial⟩ (by rw [hps]) hms
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_,
        fun st1 ⟨hm1, _, hpc1⟩ => (stop_leaf hp hA1 rfl hm1 w_panic_rsp.2.1 (by decide) hpc1).mono fun _ h => .inl h,
        trivial⟩
    exact hcall e23_ok.1 e23_ok.2.1 e23_ok.2.2 (by decide) wD_malloc_rdi.1 wD_malloc_rdi.2.2.1 e32
      (by show (BinOp.apply .shl .W64 ((c0.envAt k (g1 m0) m0).vars 31) (BitVec.ofNat 64 4)).toNat = 256
          rw [e31]; decide) hm1 hpc1

end

end

end ProverAsm.Bus.X64.Balance
