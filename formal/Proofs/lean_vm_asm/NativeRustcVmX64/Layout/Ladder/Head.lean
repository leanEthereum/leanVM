module

public import NativeRustcVmX64.Layout.Ladder.Exec
public import NativeRustcVmX64.Layout.Ladder.Table
public import Bridge.NativeRustcVmX64.Code.Vm.Ladder.Names

/-!
# `ladder`'s window and level count (`b0` to `b6`, x86-64)

Outside the window `b0` branches to `b9`, `b20` store the `None` tag and return (`outside`).
Inside, one environment (`envA`: region 0 the frame, region 1 `QUERY_LEVELS`' entry word): `b1`,
`b4`, `b10`, `b14` compare `μ` with `20`, `24`, `28`, `32`, `b2`, `b3`, `b5`, `b11`, `b15`, `b21`
set the count and the registers of the levels past the third, `b6` checks the count against
`QUERY_LEVELS`, up to `b7` (`head`, the state there `R7`).
-/

namespace NativeRustcVmX64.Layout.Ladder

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Ladder NativeRustcVmX64.Transcript
open NativeRustcVm.Transcript LeanVM.Parameters NativeRustcVm.Layout
open NativeRustcVmX64.Layout.Stack (WritesW wordAt_writesW wordAt_nat)

@[expose] public section

/-- `QUERY_LEVELS`' entry `(r - 1, μ - 16)`. -/
def lvBase [Labels] (m : MachineData) : BitVec 64 :=
  rodataAddr .queryLevels +
    BitVec.ofNat 64 (136 * ((reg m .rdx).toNat - 1) + 8 * ((reg m .rsi).toNat - 16))

/-- The environment from the entry, inside the window. -/
abbrev envA [Labels] (m : MachineData) : Env :=
  frameEnv m m 96 [(lvBase m, 8)] (fun _ ↦ 0) 0

/-- **At `b7`**, for the entry `m` (`μ` in RSI, `r` in RDX): the frame, memory changed only in it,
the result's address, `r`, the count, `μ - 16`, `r - 1`, and the registers of the levels past the
third (level `6`'s rate in the frame's word `0`). -/
structure R7 (m d : MachineData) : Prop where
  frame : Frame m 96 slots 0 d
  dmem : NativeRustcVm.SameOutside m.dmem d.dmem (NativeRustcVm.InRange (stackBelow m 96) 96)
  rdi : reg d .rdi = reg m .rdi
  rdx : reg d .rdx = reg m .rdx
  r8 : (reg d .r8).toNat = nOf (reg m .rsi).toNat
  r12 : (reg d .r12).toNat = (reg m .rsi).toNat - 16
  r13 : (reg d .r13).toNat = (reg m .rdx).toNat - 1
  l3 : 3 < nOf (reg m .rsi).toNat →
    (reg d .r15).toNat = 4 ∧ (reg d .r10).toNat = (reg m .rdx).toNat + 9
  l4 : 4 < nOf (reg m .rsi).toNat →
    (reg d .r11).toNat = 4 ∧ (reg d .r9).toNat = (reg m .rdx).toNat + 12
  l5 : 5 < nOf (reg m .rsi).toNat →
    (reg d .r14).toNat = 4 ∧ (reg d .rbx).toNat = (reg m .rdx).toNat + 15
  l6 : 6 < nOf (reg m .rsi).toNat →
    (reg d .rbp).toNat = 4 ∧
      NativeRustcVm.WordAt d.dmem (stackBelow m 96) ((reg m .rdx).toNat + 18).toUInt64

end

public section

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 96 := by decide

/-- `x + L` with `L = 2^64 - c`: `x - c` below `k` iff `x` in `[c, c + k)`. -/
theorem add_neg_ult (x : BitVec 64) (L c k : Nat) (hL : L + c = 2 ^ 64) (hc : 0 < c)
    (hc' : c < 2 ^ 32) (hk : k < 2 ^ 32) :
    (BinOp.apply .add .W64 x (BitVec.ofNat 64 L)).ult (BitVec.ofNat 64 k) =
      decide (c ≤ x.toNat ∧ x.toNat < c + k) := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ult]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, BitVec.toNat_add,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have := x.isLt
  omega

/-- `x + L` with `L = 2^64 - c`, for `c ≤ x`: `x - c`. -/
theorem add_neg_toNat (x : BitVec 64) (L c : Nat) (hL : L + c = 2 ^ 64) (h : c ≤ x.toNat) :
    (BinOp.apply .add .W64 x (BitVec.ofNat 64 L)).toNat = x.toNat - c := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := x.isLt
  omega

/-- `x + c`, small. -/
theorem add_lit_toNat (x : BitVec 64) (c : Nat) (h : x.toNat + c < 2 ^ 64) :
    (BinOp.apply .add .W64 x (BitVec.ofNat 64 c)).toNat = x.toNat + c := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem toNat_lit {c : Nat} (h : c < 2 ^ 64) : (BitVec.ofNat 64 c).toNat = c := by
  rw [BitVec.toNat_ofNat]; omega

theorem merge_test (x : BitVec 64) (b : Bool) :
    low .W8 (BinOp.apply .merge .W8 x (if b = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) =
      if b = true then 1#8 else 0#8 := by
  simp only [BinOp.apply, low8_replaceLow]
  cases b <;> rfl

/-- The window's test, as `b0` computes it. -/
theorem window_eval [Labels] {env : Env} {μ r : Nat} (h1 : (env.regs .rsi).toNat = μ)
    (h2 : (env.regs .rdx).toNat = r) : winSym.eval env = !decide (Whir.Admissible μ r) := by
  have k1 := add_neg_ult (env.regs .rsi) 18446744073709551600 16 17 (by decide) (by decide)
    (by decide) (by decide)
  have k2 := add_neg_ult (env.regs .rdx) 18446744073709551615 1 4 (by decide) (by decide)
    (by decide) (by decide)
  rw [h1] at k1
  rw [h2] at k2
  simp only [winSym, SBool.eval, Sym.eval, CmpOp.apply, low_W64, k1, k2]
  rw [show BinOp.apply .and .W8 _ _ = ext .W8 (low .W8 _ &&& low .W8 _) from rfl, low_ext,
    merge_test, merge_test]
  rw [show decide (Whir.Admissible μ r) =
      (decide (16 ≤ μ ∧ μ < 16 + 17) && decide (1 ≤ r ∧ r < 1 + 4)) by
    rw [← Bool.decide_and]
    exact decide_eq_decide.mpr (by rw [admissible_iff]; omega)]
  cases decide (16 ≤ μ ∧ μ < 16 + 17) <;> cases decide (1 ≤ r ∧ r < 1 + 4) <;> decide

theorem ge_table : ∀ μ < 33, ∀ c ∈ [20, 24, 28, 32],
    ((low .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 μ) (BitVec.ofNat 64 c))).msb ==
      CmpOp.apply .subV .W64 (BitVec.ofNat 64 μ) (BitVec.ofNat 64 c)) = decide (c ≤ μ) := by
  decide +kernel

/-- `μ ≥ c`, signed, as `b1`, `b4`, `b10`, `b14` compute it. -/
theorem ge_eval [Labels] {env : Env} {μ : Nat} (hμ : μ < 33) (h1 : (env.regs .rsi).toNat = μ)
    {c : Nat} (hc : c ∈ [20, 24, 28, 32]) : (geSym c).eval env = decide (c ≤ μ) := by
  have e : env.regs .rsi = BitVec.ofNat 64 μ := by
    apply BitVec.eq_of_toNat_eq; rw [h1, toNat_lit (by omega)]
  simp only [geSym, SBool.eval, Sym.eval, e]
  exact ge_table μ hμ c hc

end

public section

/-- `A + x + B - 128`, with `L = 2^64 - 128` (the literal kept abstract: the kernel recursed on
the concrete one). -/
theorem addr_eq (x A B : BitVec 64) (L : Nat) (hL : L + 128 = 2 ^ 64)
    (_hx : x.toNat + 544 ≤ 2 ^ 64) (a b : Nat) (_ha : a ≤ 3) (hb : 16 ≤ b) (hb' : b ≤ 32)
    (hA : A.toNat = 136 * a) (hB : B.toNat = 8 * b) :
    BinOp.apply .add .W64 (BinOp.apply .add .W64 (BinOp.apply .add .W64 A x) B)
      (BitVec.ofNat 64 L) = x + BitVec.ofNat 64 (136 * a + 8 * (b - 16)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat, hA, hB]
  omega

theorem add64h (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp [BinOp.apply, low_W64, ext_W64]

theorem shl7_toNat (x : BitVec 64) :
    (BinOp.apply .shl .W64 x (BitVec.ofNat 64 7)).toNat = x.toNat * 128 % 2 ^ 64 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 7) = 7 from rfl, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]

theorem mul_lit_toNat (x : BitVec 64) (c : Nat) :
    (BinOp.apply .mul .W64 x (BitVec.ofNat 64 c)).toNat = x.toNat * (c % 2 ^ 64) % 2 ^ 64 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat]

end

public section

variable [Labels]

/-- The row of `QUERY_LEVELS`' entry the executor's alias names. -/
theorem lvSym_eval {m : MachineData} (hadm : Whir.Admissible (reg m .rsi).toNat (reg m .rdx).toNat)
    (hR : RodataAt m 96) : lvSym.eval (envA m) = (envA m).base 1 + BitVec.ofInt 64 0 := by
  have hb := admissible_iff.mp hadm
  have hn := hR.noWrap .queryLevels
  rw [length_levels_bytes] at hn
  have hn' : (rodataAddr .queryLevels).toNat + 544 ≤ 2 ^ 64 := hn
  rw [ofInt_zero64, BitVec.add_zero]
  show BinOp.apply .add .W64 (BinOp.apply .add .W64 (BinOp.apply .add .W64
    (BinOp.apply .add .W64
      (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (reg m .rdx) (BitVec.ofNat 64 18446744073709551615))
        (BitVec.ofNat 64 7))
      (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (reg m .rdx) (BitVec.ofNat 64 18446744073709551615))
        (BitVec.ofNat 64 8))) (rodataAddr .queryLevels))
    (BinOp.apply .mul .W64 (reg m .rsi) (BitVec.ofNat 64 8)))
    (BitVec.ofNat 64 18446744073709551488) = lvBase m
  have hR4 : (reg m .rdx).toNat ≤ 4 := hb.2.2.2
  have t1 : (BinOp.apply .add .W64 (reg m .rdx) (BitVec.ofNat 64 18446744073709551615)).toNat =
      (reg m .rdx).toNat - 1 := add_neg_toNat _ _ 1 (by decide) hb.2.2.1
  have t2 : (BinOp.apply .add .W64
      (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (reg m .rdx) (BitVec.ofNat 64 18446744073709551615))
        (BitVec.ofNat 64 7))
      (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (reg m .rdx) (BitVec.ofNat 64 18446744073709551615))
        (BitVec.ofNat 64 8))).toNat = 136 * ((reg m .rdx).toNat - 1) := by
    generalize hX : BinOp.apply .add .W64 (reg m .rdx) (BitVec.ofNat 64 18446744073709551615) = X at t1
    rw [add64h, BitVec.toNat_add, shl7_toNat, mul_lit_toNat, t1]
    omega
  have t3 : (BinOp.apply .mul .W64 (reg m .rsi) (BitVec.ofNat 64 8)).toNat =
      8 * (reg m .rsi).toNat := by
    rw [mul_lit_toNat]; omega
  exact addr_eq _ _ _ _ (by decide) hn' _ _ (by omega) hb.1 hb.2.1 t2 t3

/-- `b6`'s check passes: `QUERY_LEVELS`' entry is the count. -/
theorem count_eval {m : MachineData} (hR : RodataAt m 96)
    (hadm : Whir.Admissible (reg m .rsi).toNat (reg m .rdx).toNat) :
    (cntSym (nOf (reg m .rsi).toNat)).eval (envA m) = false := by
  have hb := admissible_iff.mp hadm
  have hw := levels_word (hR.bytesAt .queryLevels) hadm
  rw [NativeRustcVm.addr_add_add] at hw
  have hl : (envA m).load 1 0 8 = (nOf (reg m .rsi).toNat).toUInt64.toBitVec :=
    load_ofMachine (o := 0) rfl (by rw [off_zero]; exact hw)
  have hn := nOf_le (reg m .rsi).toNat
  simp only [cntSym, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hl]
  rw [show (nOf (reg m .rsi).toNat).toUInt64.toBitVec = BitVec.ofNat 64 (nOf (reg m .rsi).toNat)
    from rfl]
  simp

/-- **At `b7`**: the registers, from a head path ending in `S` (count `n`). -/
theorem r7_of {m st : MachineData} (hwf : (envA m).WF)
    (hadm : Whir.Admissible (reg m .rsi).toNat (reg m .rdx).toNat) {S : SState} {n : Nat}
    (hm : Match (envA m) S st) (hS : HeadOk S n) (hn : n = nOf (reg m .rsi).toNat) : R7 m st := by
  obtain ⟨hpro, hws, h7, h2, h8, h12, h13, h3, h4, h5, h6⟩ := hS
  have hb := admissible_iff.mp hadm
  have hr2 : (reg m .rdx).toNat ≤ 4 := hb.2.2.2
  have hreg : ∀ {r : Reg64} {v : Sym}, S.reg r = some v → reg st r = v.eval (envA m) :=
    fun h ↦ hm.regs _ _ h
  have haddE : ∀ {c : Nat}, c ≤ 18 →
      ((addS .rdx c).eval (envA m)).toNat = (reg m .rdx).toNat + c := by
    intro c hc
    show (BinOp.apply .add .W64 (reg m .rdx) (BitVec.ofNat 64 c)).toNat = _
    exact add_lit_toNat _ c (by omega)
  have hadd : ∀ {r : Reg64} {c : Nat}, S.reg r = some (addS .rdx c) → c ≤ 18 →
      (reg st r).toNat = (reg m .rdx).toNat + c := fun h hc ↦ by rw [hreg h]; exact haddE hc
  have hlit : ∀ {r : Reg64} {c : Nat}, S.reg r = some (.lit c) → c < 2 ^ 64 →
      (reg st r).toNat = c := fun h hc ↦ by rw [hreg h]; exact toNat_lit hc
  have hnn := nOf_le (reg m .rsi).toNat
  refine ⟨Frame.of_prologue Frame.entry hwf hm hpro slots_le (by decide),
    sameOutside_low hwf hm (r := 0) rfl (by decide) hws, hreg h7, hreg h2, ?_, ?_, ?_,
    fun h ↦ ⟨hlit (h3 (hn ▸ h)).1 (by decide), hadd (h3 (hn ▸ h)).2 (by decide)⟩,
    fun h ↦ ⟨hlit (h4 (hn ▸ h)).1 (by decide), hadd (h4 (hn ▸ h)).2 (by decide)⟩,
    fun h ↦ ⟨hlit (h5 (hn ▸ h)).1 (by decide), hadd (h5 (hn ▸ h)).2 (by decide)⟩,
    fun h ↦ ⟨hlit (h6 (hn ▸ h)).1 (by decide), ?_⟩⟩
  · rw [hlit h8 (by omega), hn]
  · rw [hreg h12]; exact add_neg_toNat _ _ 16 (by decide) hb.1
  · rw [hreg h13]; exact add_neg_toNat _ _ 1 (by decide) hb.2.2.1
  · have w := wordAt_writesW hm (r := 0) rfl (h6 (hn ▸ h)).2 (o := 0) (v := addS .rdx 18)
      (by simp) (by decide)
    rw [off_zero] at w
    exact wordAt_nat w (haddE (by decide))

end

public section

variable [Host] {k : Nat}

/-- **Outside the window**: `b0`, `b9`, `b20`, the `None` tag. -/
theorem outside (hp : Placed code k) {m : MachineData} (hpre : LadderPre m)
    (hadm : ¬Whir.Admissible (reg m .rsi).toNat (reg m .rdx).toNat) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      LadderPost m st.data) ⟨m, Host.addrOf (k + NativeRustcVmX64.Vm.Ladder.b0Offset)⟩ := by
  obtain ⟨hst, -, ⟨hOm, hOn⟩, hOS, -⟩ := hpre
  set o := reg m .rdi with hodef
  have hfnw : NativeRustcVm.NoWrap (stackBelow m 96) (96 + 8) := frame_noWrap hst (by decide)
  let env := frameEnv m m 96 [(o, 184)] (fun _ ↦ 0) 0
  have hwf : env.WF := frame_wf ⟨frame_mapped hst (by decide), hfnw⟩
    (fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact ⟨hOm, hOn⟩)
    (List.pairwise_pair.mpr (Apart.symm' hOS))
  have hm : Match env outS m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨match_rsp, known_ptr rfl rfl, trivial⟩ trivial trivial
      trivial
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_o0 hwf nofun hm
    fun st1 hm1 hpc1 ↦ ?_
  have hc : winSym.eval env = true := by
    rw [window_eval (μ := (reg m .rsi).toNat) (r := (reg m .rdx).toNat) rfl rfl,
      decide_eq_false hadm]; rfl
  simp only [PcOk] at hpc1
  rw [hc] at hpc1
  simp (config := { decide := true }) only [↓reduceIte] at hpc1
  rw [hp.label NativeRustcVmX64.Vm.Ladder.label_9_at] at hpc1
  refine exec_at (infix_of b9_in_code (by simp [b9]) hp) exit_o9 hwf nofun hpc1 hm1
    fun st2 hm2 hpc2 ↦ ?_
  simp only [PcOk] at hpc2
  rw [hp.label NativeRustcVmX64.Vm.Ladder.label_20_at] at hpc2
  refine exec_at (infix_of b20_in_code (by simp [b20]) hp) exit_o20 hwf nofun hpc2 hm2
    fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hk, hrsp, hws, hW⟩ := end_o20
  simp only [PcOk] at hpc3
  refine .done _ ⟨by rw [hpc3]; exact Frame.entry.load_ret hst (by decide), ?_, ?_, ?_,
    Match.saved hm hm3 hwf rfl hk⟩
  · show reg st3.data .rsp = _
    rw [show reg st3.data .rsp = _ from hm3.regs .rsp _ hrsp,
      show (Sym.ptr 0 104).eval env = off (stackBelow m 96) 104 from eval_ptr0 (o := 104),
      frame_add 96 8]
  · rw [ladder_none hadm]
    have w := wordAt_writesW hm3 (r := 1) rfl hW (o := 0) (v := .lit 0) (by simp) (by decide)
    rw [off_zero] at w
    exact w
  · have h := sameOutside_W2 hwf hm3 (r := 0) (r' := 1) rfl rfl
      (W := fun j ↦ j < 96) (W' := fun j ↦ j < 8) fun w hw ↦ by
        rcases hws w hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨h1, by omega, fun j _ hj ↦ by omega⟩
        · exact .inr ⟨h1, by omega, fun j _ hj ↦ by omega⟩
    intro q hq
    refine h q fun hq' ↦ hq ?_
    rcases hq' with ⟨j, -, hj, rfl⟩ | ⟨j, -, hj, rfl⟩
    · exact .inr (inRange_off_self (N := 96) hj (by omega))
    · exact .inl (inRange_off_self (N := 184) (by omega) (by omega))

/-- **`b0` to `b6`**: inside the window, from the entry to `b7`. -/
theorem head (hp : Placed code k) {m : MachineData} (hpre : LadderPre m)
    (hadm : Whir.Admissible (reg m .rsi).toNat (reg m .rdx).toNat) {R : MachineState → Prop}
    (cont : ∀ st, st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.Ladder.b7Offset) → R7 m st.data →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + NativeRustcVmX64.Vm.Ladder.b0Offset)⟩ := by
  obtain ⟨hst, hR, -, -, -⟩ := hpre
  have hb := admissible_iff.mp hadm
  set μ := (reg m .rsi).toNat with hμ
  have hL := hR.bytesAt .queryLevels
  have hLn := hR.noWrap .queryLevels
  rw [length_levels_bytes] at hLn
  have hLm := hL.mapped
  rw [length_levels_bytes] at hLm
  have hsub : 136 * ((reg m .rdx).toNat - 1) + 8 * (μ - 16) + 8 ≤ 544 := by omega
  have hlv : (lvBase m).toNat =
      (rodataAddr .queryLevels).toNat + (136 * ((reg m .rdx).toNat - 1) + 8 * (μ - 16)) :=
    NativeRustcVm.toNat_add_ofNat (by unfold NativeRustcVm.NoWrap at hLn; omega)
  have hfnw : NativeRustcVm.NoWrap (stackBelow m 96) (96 + 8) := frame_noWrap hst (by decide)
  have hap : NativeRustcVm.Apart (stackBelow m 96) (96 + 8) (lvBase m) 8 := by
    have h := hR.apart .queryLevels
    rw [length_levels_bytes] at h
    exact NativeRustcVm.Apart.mono (Apart.symm' h) le_rfl le_rfl (by omega) (by omega)
  have hwf : (envA m).WF := frame_wf ⟨frame_mapped hst (by decide), hfnw⟩
    (fun x hx ↦ by
      obtain rfl := List.mem_singleton.mp hx
      exact ⟨NativeRustcVm.Mapped.sub hLm hsub, NativeRustcVm.NoWrap.sub hLn hsub⟩)
    (List.pairwise_pair.mpr hap)
  have hm : Match (envA m) entryA m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨match_rsp, trivial⟩ trivial trivial
      ⟨lvSym_eval hadm hR, trivial⟩
  have hc6 := count_eval hR hadm
  have hnext : ∀ {j j' : Nat}, j = j' → Host.addrOf (k + j) = Host.addrOf (k + j') :=
    fun h ↦ congrArg (fun j ↦ Host.addrOf (k + j)) h
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_a0 hwf nofun hm
    fun s0 hm0 hpc0 ↦ ?_
  have c0 : winSym.eval (envA m) = false := by
    rw [window_eval (μ := μ) (r := (reg m .rdx).toNat) rfl rfl, decide_eq_true hadm]; rfl
  simp only [PcOk] at hpc0
  rw [c0] at hpc0
  simp (config := { decide := true }) only [↓reduceIte] at hpc0
  rw [NativeRustcVmX64.Vm.Ladder.b0_length] at hpc0
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) exit_a1 hwf nofun hpc0 hm0
    fun s1 hm1 hpc1 ↦ ?_
  have g20 := ge_eval (env := envA m) (μ := μ) (by omega) rfl (c := 20) (by simp)
  simp only [PcOk] at hpc1
  rw [g20] at hpc1
  -- The five paths end alike at `b6`.
  have at6 : ∀ {S₀ S : SState} {n : Nat} {st : MachineState},
      exec b6 S₀ = some (S, .cond (cntSym n) NativeRustcVmX64.Vm.Ladder.label_9) → HeadOk S n →
      n = nOf μ → st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.Ladder.b6Offset) →
      Match (envA m) S₀ st.data → Eventually (step1 Host.exe) R st := by
    intro S₀ S n st hx hS hn hpc hmS
    refine exec_at (infix_of b6_in_code (by simp [b6]) hp) hx hwf nofun hpc hmS
      fun s6 hm6 hpc6 ↦ ?_
    simp only [PcOk] at hpc6
    rw [hn, hc6] at hpc6
    simp (config := { decide := true }) only [↓reduceIte] at hpc6
    exact cont s6 (hpc6.trans (by rw [Nat.add_assoc]; exact hnext NativeRustcVmX64.Vm.Ladder.b6_next))
      (r7_of hwf hadm hm6 hS hn)
  -- `b3`, then `b6`, for the counts `3` and `5`.
  have at3 : ∀ {S₀ S : SState} {n : Nat} {st : MachineState},
      exec b3 S₀ = some (S, .jump NativeRustcVmX64.Vm.Ladder.label_6) →
      exec b6 S = some (after b6 S, .cond (cntSym n) NativeRustcVmX64.Vm.Ladder.label_9) →
      HeadOk (after b6 S) n → n = nOf μ →
      st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.Ladder.b3Offset) →
      Match (envA m) S₀ st.data → Eventually (step1 Host.exe) R st := by
    intro S₀ S n st hx3 hx6 hS hn hpc hmS
    refine exec_at (infix_of b3_in_code (by simp [b3]) hp) hx3 hwf nofun hpc hmS
      fun s3 hm3 hpc3 ↦ ?_
    simp only [PcOk] at hpc3
    exact at6 hx6 hS hn (hpc3.trans (hp.label NativeRustcVmX64.Vm.Ladder.label_6_at)) hm3
  by_cases h20 : 20 ≤ μ
  · rw [decide_eq_true h20] at hpc1
    simp (config := { decide := true }) only [↓reduceIte] at hpc1
    rw [hp.label NativeRustcVmX64.Vm.Ladder.label_4_at] at hpc1
    refine exec_at (infix_of b4_in_code (by simp [b4]) hp) exit_a4 hwf nofun hpc1 hm1
      fun s4 hm4 hpc4 ↦ ?_
    have g24 := ge_eval (env := envA m) (μ := μ) (by omega) rfl (c := 24) (by simp)
    simp only [PcOk] at hpc4
    rw [g24] at hpc4
    by_cases h24 : 24 ≤ μ
    · rw [decide_eq_true h24] at hpc4
      simp (config := { decide := true }) only [↓reduceIte] at hpc4
      rw [hp.label NativeRustcVmX64.Vm.Ladder.label_10_at] at hpc4
      refine exec_at (infix_of b10_in_code (by simp [b10]) hp) exit_a10 hwf nofun hpc4 hm4
        fun s10 hm10 hpc10 ↦ ?_
      have g28 := ge_eval (env := envA m) (μ := μ) (by omega) rfl (c := 28) (by simp)
      simp only [PcOk] at hpc10
      rw [g28] at hpc10
      by_cases h28 : 28 ≤ μ
      · rw [decide_eq_true h28] at hpc10
        simp (config := { decide := true }) only [↓reduceIte] at hpc10
        rw [hp.label NativeRustcVmX64.Vm.Ladder.label_14_at] at hpc10
        refine exec_at (infix_of b14_in_code (by simp [b14]) hp) exit_a14 hwf nofun hpc10 hm10
          fun s14 hm14 hpc14 ↦ ?_
        have g32 := ge_eval (env := envA m) (μ := μ) (by omega) rfl (c := 32) (by simp)
        simp only [PcOk] at hpc14
        rw [g32] at hpc14
        by_cases h32 : 32 ≤ μ
        · rw [decide_eq_true h32] at hpc14
          simp (config := { decide := true }) only [↓reduceIte] at hpc14
          rw [hp.label NativeRustcVmX64.Vm.Ladder.label_21_at] at hpc14
          refine exec_at (infix_of b21_in_code (by simp [b21]) hp) exit_a21 hwf nofun hpc14 hm14
            fun s21 hm21 hpc21 ↦ ?_
          simp only [PcOk] at hpc21
          exact at6 exit_h7 ok_h7 (by unfold nOf; split_ifs <;> omega)
            (hpc21.trans (hp.label NativeRustcVmX64.Vm.Ladder.label_6_at)) hm21
        · rw [decide_eq_false h32] at hpc14
          simp (config := { decide := true }) only [↓reduceIte] at hpc14
          refine exec_at (infix_of b15_in_code (by simp [b15]) hp) exit_a15 hwf nofun
            (hpc14.trans (by rw [Nat.add_assoc]; exact hnext NativeRustcVmX64.Vm.Ladder.b14_next)) hm14
            fun s15 hm15 hpc15 ↦ ?_
          simp only [PcOk] at hpc15
          exact at6 exit_h6 ok_h6 (by unfold nOf; split_ifs <;> omega)
            (hpc15.trans (hp.label NativeRustcVmX64.Vm.Ladder.label_6_at)) hm15
      · rw [decide_eq_false h28] at hpc10
        simp (config := { decide := true }) only [↓reduceIte] at hpc10
        refine exec_at (infix_of b11_in_code (by simp [b11]) hp) exit_a11 hwf nofun
          (hpc10.trans (by rw [Nat.add_assoc]; exact hnext NativeRustcVmX64.Vm.Ladder.b10_next)) hm10
          fun s11 hm11 hpc11 ↦ ?_
        simp only [PcOk] at hpc11
        exact at3 exit_a3b exit_h5 ok_h5 (by unfold nOf; split_ifs <;> omega)
          (hpc11.trans (hp.label NativeRustcVmX64.Vm.Ladder.label_3_at)) hm11
    · rw [decide_eq_false h24] at hpc4
      simp (config := { decide := true }) only [↓reduceIte] at hpc4
      refine exec_at (infix_of b5_in_code (by simp [b5]) hp) exit_a5 hwf nofun
        (hpc4.trans (by rw [Nat.add_assoc]; exact hnext NativeRustcVmX64.Vm.Ladder.b4_next)) hm4
        fun s5 hm5 hpc5 ↦ ?_
      simp only [PcOk] at hpc5
      exact at6 exit_h4 ok_h4 (by unfold nOf; split_ifs <;> omega)
        (hpc5.trans (by rw [Nat.add_assoc]; exact hnext NativeRustcVmX64.Vm.Ladder.b5_next)) hm5
  · rw [decide_eq_false h20] at hpc1
    simp (config := { decide := true }) only [↓reduceIte] at hpc1
    refine exec_at (infix_of b2_in_code (by simp [b2]) hp) exit_a2 hwf nofun
      (hpc1.trans (by rw [Nat.add_assoc]; exact hnext NativeRustcVmX64.Vm.Ladder.b1_next)) hm1
      fun s2 hm2 hpc2 ↦ ?_
    simp only [PcOk] at hpc2
    exact at3 exit_a3a exit_h3 ok_h3 (by unfold nOf; split_ifs <;> omega)
      (hpc2.trans (by rw [Nat.add_assoc]; exact hnext NativeRustcVmX64.Vm.Ladder.b2_next)) hm2

end

end NativeRustcVmX64.Layout.Ladder
