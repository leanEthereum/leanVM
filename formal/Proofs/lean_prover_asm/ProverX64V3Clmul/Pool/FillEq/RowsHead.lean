module

public import ProverX64V3Clmul.Pool.FillEq.Head

/-!
# The rows of a task (x86-64)

`rows_head_spec`: from `L10` at task `t`, with the chunk's length `len` in R8 and the closure's
address `f` in RDI, the trampoline reads `low`'s length `L`, `high`'s pointer `hp` and length `H`
and `rows` through the captures, and reaches `L16` with the chunk's first row's address
`hp + 24 rows t` in RDI, `low`'s address `lowV` in RBX, `L` in R11 and the row count
`min (len / L) (H - rows t)` in RAX, or `L21` when that count is `0` (`RowsOut`).

The captures' words run in the environment of `rowS`; the count's `div` (`b14` or `b17`, as `len`
and `L` are below `2 ^ 32` or not) in that of no region, the quotient and the remainder of `len` by
`L` its variables.

`setup_spec`: from `L16`, the blocks of four per row `L / 4` in RDX, `low`'s pointer plus `64` in
R8, the output's plus `64` in R10, a row's bytes `24 L` in R11 and the row `0` in RBX, at `L18`.
-/

namespace ProverX64V3Clmul.Pool.FillEq

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure02
open ProverX64V3Clmul.Pool.GPowers (ult_ofNat keepsAll reg_of_keepsAll noneS mapped24 run_noneAcc)
open ProverAsm.Runtime (WordAt)

open ProverAsm.Runtime (EnvIn exec_atIn roIn rwIn)

@[expose] public section

/-- The captures of the closure at `f`: `low`'s and `high`'s vectors and `rows`' word, `low`'s pointer
`lp` and length `L`, `high`'s pointer `hp` and length `H`, and `rows`. -/
structure CapsAt (d : DataMem) (f caps lowV highV rowsp lp hp : BitVec 64) (L H rows : Nat) :
    Prop where
  hf : WordAt d f 8 caps.toNat
  hlow : WordAt d caps 8 lowV.toNat
  hhigh : WordAt d (caps + 8#64) 8 highV.toNat
  hrowsp : WordAt d (caps + 16#64) 8 rowsp.toNat
  hrows : WordAt d rowsp 8 rows
  hlp : WordAt d (lowV + 8#64) 8 lp.toNat
  hL : WordAt d (lowV + 16#64) 8 L
  hhp : WordAt d (highV + 8#64) 8 hp.toNat
  hH : WordAt d (highV + 16#64) 8 H
  f_lt : f.toNat + 8 ≤ 2 ^ 64
  caps_lt : caps.toNat + 24 ≤ 2 ^ 64
  low_lt : (lowV + 8#64).toNat + 16 ≤ 2 ^ 64
  high_lt : (highV + 8#64).toNat + 16 ≤ 2 ^ 64
  rowsp_lt : rowsp.toNat + 8 ≤ 2 ^ 64

/-- What the rows' head leaves: memory unchanged, the registers of `rowKept` kept, the first row's
address, `low`'s address, `L` and the row count. -/
def RowsOut (lowV hp : BitVec 64) (L rows t nr : Nat) (m m' : MachineData) : Prop :=
  m'.dmem = m.dmem ∧ (∀ r ∈ rowKept, reg m' r = reg m r) ∧
    reg m' .rdi = hp + BitVec.ofNat 64 (24 * (rows * t)) ∧ reg m' .rbx = lowV ∧
    reg m' .r11 = BitVec.ofNat 64 L ∧ reg m' .rax = BitVec.ofNat 64 nr

end

public section

/-- `min q left` as the code computes it. -/
theorem nrows_apply {q left : Nat} (hq : q < 2 ^ 64) (hl : left < 2 ^ 64) :
    (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 left) (BitVec.ofNat 64 q) then BitVec.ofNat 64 left
      else BitVec.ofNat 64 q) = BitVec.ofNat 64 (min q left) := by
  rw [ult_ofNat hl hq]
  by_cases h : left < q
  · simp only [h, decide_true, ↓reduceIte, Nat.min_eq_right (Nat.le_of_lt h)]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte,
      Nat.min_eq_left (show q ≤ left by omega)]

theorem eq_zero_apply {x : Nat} (hx : x < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 x))
      (BitVec.ofNat 64 0) = decide (x = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
    simpa using this
  · intro h
    rw [h]

variable [Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

/-- What the count's `div` leaves, from either form. -/
def CountOut (k : Nat) (len L left : Nat) (m : MachineData) (st' : MachineState) : Prop :=
  st'.pc = (if min (len / L) left = 0 then Host.addrOf (k + b3Offset)
    else Host.addrOf (k + b18Offset)) ∧
  st'.data.dmem = m.dmem ∧ (∀ r ∈ divKept, reg st'.data r = reg m r) ∧
  reg st'.data .rax = BitVec.ofNat 64 (min (len / L) left)

/-- The environment of the count's `div`: no region, the quotient and the remainder of `len` by
`L`. -/
abbrev countEnv (m : MachineData) (len L : Nat) : Env :=
  Env.ofMachine m [] fun i ↦ if i = 0 then BitVec.ofNat 64 (len / L) else BitVec.ofNat 64 (len % L)

theorem count_eval {m : MachineData} {len L left : Nat} (hr14 : reg m .r14 = BitVec.ofNat 64 left)
    (hlen : len < 2 ^ 64) (hleft : left < 2 ^ 64) :
    nrowsS.eval (countEnv m len L) = BitVec.ofNat 64 (min (len / L) left) := by
  have h14 : (countEnv m len L).regs .r14 = BitVec.ofNat 64 left := hr14
  have h0 : (countEnv m len L).vars 0 = BitVec.ofNat 64 (len / L) := rfl
  simp only [nrowsS, Sym.eval, SBool.eval, h14, h0]
  exact nrows_apply (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlen) hleft

theorem countZ_eval {m : MachineData} {len L left : Nat} (hr14 : reg m .r14 = BitVec.ofNat 64 left)
    (hlen : len < 2 ^ 64) (hleft : left < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.bin .and .W64 nrowsS nrowsS) (.lit 0)).eval (countEnv m len L) =
      decide (min (len / L) left = 0) := by
  simp only [SBool.eval, Sym.eval, count_eval hr14 hlen hleft]
  exact eq_zero_apply (by omega)

/-- **The count by the 64-bit `div`** (`b14`), then `L16` or `L21` (`b15`). -/
theorem count64_spec (hS : ScalarAt k) {m : MachineData} {len L left : Nat}
    (hr8 : reg m .r8 = BitVec.ofNat 64 len) (hr11 : reg m .r11 = BitVec.ofNat 64 L)
    (hr14 : reg m .r14 = BitVec.ofNat 64 left) (hlen : len < 2 ^ 64) (hL : L < 2 ^ 64)
    (hL0 : 0 < L) (hleft : left < 2 ^ 64) :
    Eventually (step1Acc Rd Wr Host.exe) (CountOut k len L left m) ⟨m, Host.addrOf (k + b14Offset)⟩ := by
  have hwf : (countEnv m len L).WF := Env.wf_nil m _
  have hm : Match (countEnv m len L) noneS m := match_ofMachine trivial trivial trivial trivial trivial
  have hL0' : BitVec.ofNat 64 L ≠ 0#64 := fun h ↦ by
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL] at this
    omega
  refine exec_atIn (hS.b14.slice' 0 2 (by decide)) r14a.run hwf.toWFRo (EnvIn.of trivial)
    (fun _ h ↦ by rw [r14a_regs.1] at h; cases h) (by rw [Nat.add_zero]) hm fun s1 hm1 hp1 ↦ ?_
  rw [r14a_regs.1] at hp1
  simp only [PcOk, show (slice b14 0 2).length = 2 by decide, Nat.add_zero] at hp1
  obtain ⟨d1, pc1⟩ := s1
  simp only at hp1 hm1
  subst hp1
  obtain ⟨-, hrax, hrdx, hkeep1, hmem1⟩ := r14a_regs
  have hrax' := hm1.regs .rax _ hrax
  have hr11' : d1.regs.get64 .r11 = BitVec.ofNat 64 L :=
    (reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hkeep1 (by simp [divKept])).trans hr11
  simp only [Sym.eval, Env.ofMachine_regs] at hrax'
  rw [show m.regs.get64 .r8 = BitVec.ofNat 64 len from hr8] at hrax'
  obtain ⟨hq, hrm⟩ := div64_apply len L hlen hL
  refine Eventually.bindR (step_divAcc (Or.inr rfl) (r := .r11) (i := 0) (j := 1)
    (by have h := hS.b14.slice' 2 1 (by decide)
        rwa [show slice b14 2 1 = [divDir .W64 .r11] by decide +kernel] at h)
    hm1 (by rw [hm1.regs .rdx _ hrdx]; rfl) (by rw [hr11']; exact hL0')
    (by rw [hrax', hr11', hq]; rfl) (by rw [hrax', hr11', hrm]; rfl)) fun s hs ↦ ?_
  obtain ⟨hps, hms⟩ := hs
  refine exec_atIn (hS.b14.slice' 3 4 (by decide)) r14b.run hwf.toWFRo (EnvIn.of trivial)
    (fun _ h ↦ by rw [r14b_out.1] at h; cases h) (by rw [hps]) hms fun s' hm' hp' ↦ ?_
  obtain ⟨hx, hrax2, hkeep2, hmem2⟩ := r14b_out
  rw [hx] at hp'
  have hz := countZ_eval (L := L) hr14 hlen hleft
  have hdm : s'.data.dmem = m.dmem := hm'.dmem_eq hwf hmem2
  have hkp : ∀ r ∈ divKept, reg s'.data r = reg m r := fun r hr ↦
    reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep2 hr
  have hrx : reg s'.data .rax = BitVec.ofNat 64 (min (len / L) left) :=
    (hm'.regs .rax _ hrax2).trans (count_eval hr14 hlen hleft)
  by_cases h0 : min (len / L) left = 0
  · have hp0 := pc_cond_false hp' (by simp only [SBool.eval] at hz ⊢; rw [hz]; simp [h0])
    rw [show (slice b14 3 4).length = 4 by decide, Nat.add_assoc, Nat.add_assoc,
      show 3 + 4 = b14.length by decide, b14_next] at hp0
    refine run_noneAcc hS.b15 r15.run (fun _ h ↦ by rw [r15_out.1] at h; cases h)
      (by rw [r15_out.2]; rfl) hp0 fun st' hr hd hp ↦ .done _ ⟨?_, hd.trans hdm, ?_, ?_⟩
    · rw [r15_out.1] at hp
      rw [ite_eq_left h0]
      exact hp.trans hS.l21
    · intro r hr'
      exact (hr r (.reg r) (by rw [r15_out.2]; exact GPowers.noneS_reg r)).trans (hkp r hr')
    · exact (hr .rax (.reg .rax) (by rw [r15_out.2]; exact GPowers.noneS_reg _)).trans hrx
  · have hp1 := pc_cond_true hp' (by simp only [SBool.eval] at hz ⊢; rw [hz]; simp [h0])
    exact .done _ ⟨by rw [hp1, ite_eq_right h0, hS.l16], hdm, hkp, hrx⟩

/-- **The count by the 32-bit `div`** (`L13`, `b17`), then `L16` or `L21`. -/
theorem count32_spec (hS : ScalarAt k) {m : MachineData} {len L left : Nat}
    (hr8 : reg m .r8 = BitVec.ofNat 64 len) (hr11 : reg m .r11 = BitVec.ofNat 64 L)
    (hr14 : reg m .r14 = BitVec.ofNat 64 left) (hlen : len < 2 ^ 32) (hL : L < 2 ^ 32)
    (hL0 : 0 < L) (hleft : left < 2 ^ 64) :
    Eventually (step1Acc Rd Wr Host.exe) (CountOut k len L left m) ⟨m, Host.addrOf (k + b17Offset)⟩ := by
  have hwf : (countEnv m len L).WF := Env.wf_nil m _
  have hm : Match (countEnv m len L) noneS m := match_ofMachine trivial trivial trivial trivial trivial
  refine exec_atIn (hS.b17.slice' 0 3 (by decide)) r17a.run hwf.toWFRo (EnvIn.of trivial)
    (fun _ h ↦ by rw [r17a_regs.1] at h; cases h) (by rw [Nat.add_zero]) hm fun s1 hm1 hp1 ↦ ?_
  rw [r17a_regs.1] at hp1
  simp only [PcOk, show (slice b17 0 3).length = 3 by decide, Nat.add_zero] at hp1
  obtain ⟨d1, pc1⟩ := s1
  simp only at hp1 hm1
  subst hp1
  obtain ⟨-, hrax, hrdx, hkeep1, hmem1⟩ := r17a_regs
  have hrax' := hm1.regs .rax _ hrax
  have hr11' : d1.regs.get64 .r11 = BitVec.ofNat 64 L :=
    (reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hkeep1 (by simp [divKept])).trans hr11
  simp only [Sym.eval, Env.ofMachine_regs] at hrax'
  rw [show m.regs.get64 .r8 = BitVec.ofNat 64 len from hr8] at hrax'
  obtain ⟨hq, hrm⟩ := div32_apply len L hlen hL
  refine Eventually.bindR (step_divAcc (Or.inl rfl) (r := .r11) (i := 0) (j := 1)
    (by have h := hS.b17.slice' 3 1 (by decide)
        rwa [show slice b17 3 1 = [divDir .W32 .r11] by decide +kernel] at h)
    hm1 (by rw [hm1.regs .rdx _ hrdx]; rfl) (by
      rw [hr11']
      intro h
      have := congrArg BitVec.toNat h
      simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits] at this
      change L % 2 ^ 64 % 2 ^ 32 = 0 at this
      omega)
    (by rw [hrax', hr11', hq]; rfl) (by rw [hrax', hr11', hrm]; rfl)) fun s hs ↦ ?_
  obtain ⟨hps, hms⟩ := hs
  refine exec_atIn (hS.b17.slice' 4 4 (by decide)) r17b.run hwf.toWFRo (EnvIn.of trivial)
    (fun _ h ↦ by rw [r17b_out.1] at h; cases h) (by rw [hps]) hms fun s' hm' hp' ↦ ?_
  obtain ⟨hx, hrax2, hkeep2, hmem2⟩ := r17b_out
  rw [hx] at hp'
  have hz := countZ_eval (len := len) (L := L) hr14 (by omega) hleft
  refine .done _ ⟨?_, hm'.dmem_eq hwf hmem2, fun r hr ↦
    reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep2 hr,
    (hm'.regs .rax _ hrax2).trans (count_eval hr14 (by omega) hleft)⟩
  by_cases h0 : min (len / L) left = 0
  · rw [pc_cond_true hp' (by simp only [SBool.eval] at hz ⊢; rw [hz]; simp [h0]), ite_eq_left h0,
      hS.l21]
  · rw [pc_cond_false hp' (by simp only [SBool.eval] at hz ⊢; rw [hz]; simp [h0]), ite_eq_right h0,
      show (slice b17 4 4).length = 4 by decide, Nat.add_assoc, Nat.add_assoc,
      show 4 + 4 = b17.length by decide, b17_next]

/-- **The rows' head.** -/
theorem rows_head_spec (hS : ScalarAt k) {m : MachineData}
    {f caps lowV highV rowsp lp hp : BitVec 64} {len L H rows t : Nat}
    (hc : CapsAt m.dmem f caps lowV highV rowsp lp hp L H rows)
    (hrdi : reg m .rdi = f) (hrsi : reg m .rsi = BitVec.ofNat 64 t)
    (hr8 : reg m .r8 = BitVec.ofNat 64 len) (hlen : len < 2 ^ 64) (hL64 : L < 2 ^ 64)
    (hH64 : H < 2 ^ 64) (hrows64 : rows < 2 ^ 64) (hL0 : 0 < L) (hrt : rows * t ≤ H)
    (hRf : ∀ i < 8, Rd (f + BitVec.ofNat 64 i)) (hRc : ∀ i < 24, Rd (caps + BitVec.ofNat 64 i))
    (hRl : ∀ i < 16, Rd (lowV + 8#64 + BitVec.ofNat 64 i)) (hRh : ∀ i < 16, Rd (highV + 8#64 + BitVec.ofNat 64 i))
    (hRr : ∀ i < 8, Rd (rowsp + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦
      st'.pc = (if min (len / L) (H - rows * t) = 0 then Host.addrOf (k + b3Offset)
        else Host.addrOf (k + b18Offset)) ∧
      RowsOut lowV hp L rows t (min (len / L) (H - rows * t)) m st'.data)
      ⟨m, Host.addrOf (k + b11Offset)⟩ := by
  let env : Env := { Env.ofMachine m [(f, 8), (caps, 24), (lowV + 8#64, 16), (highV + 8#64, 16),
    (rowsp, 8)] with roRegions := [0, 1, 2, 3, 4] }
  have hb0 : env.base 0 = f := rfl
  have hb1 : env.base 1 = caps := rfl
  have hb2 : env.base 2 = lowV + 8#64 := rfl
  have hb3 : env.base 3 = highV + 8#64 := rfl
  have hb4 : env.base 4 = rowsp := rfl
  have h16 : ∀ {a : BitVec 64}, Mapped m.dmem a 8 → Mapped m.dmem (a + 8#64) 8 → Mapped m.dmem a 16 :=
    fun h1 h2 i hi ↦ by
      rcases Nat.lt_or_ge i 8 with h | h
      · exact h1 i h
      · have := h2 (i - 8) (by omega)
        rwa [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 (i - 8) = BitVec.ofNat 64 i by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega] at this
  have hL8 : lowV + 8#64 + 8#64 = lowV + 16#64 := by rw [BitVec.add_assoc]; rfl
  have hH8 : highV + 8#64 + 8#64 = highV + 16#64 := by rw [BitVec.add_assoc]; rfl
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hc.hf.1, hc.f_lt⟩,
      ⟨mapped24 hc.hlow.1 hc.hhigh.1 hc.hrowsp.1, hc.caps_lt⟩,
      ⟨h16 hc.hlp.1 (by rw [hL8]; exact hc.hL.1), hc.low_lt⟩,
      ⟨h16 hc.hhp.1 (by rw [hH8]; exact hc.hH.1), hc.high_lt⟩, ⟨hc.hrows.1, hc.rowsp_lt⟩, trivial⟩ ?_
    intro r r' b b' n n' hr _ h1 _
    have : r < 5 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (show r ∈ [0, 1, 2, 3, 4] by
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl | rfl <;>
        simp) hr
  have hin : EnvIn Rd Wr env := EnvIn.of ⟨roIn (ro := [0, 1, 2, 3, 4]) (by decide) hRf, roIn (ro := [0, 1, 2, 3, 4]) (by decide) hRc,
    roIn (ro := [0, 1, 2, 3, 4]) (by decide) hRl, roIn (ro := [0, 1, 2, 3, 4]) (by decide) hRh,
    roIn (ro := [0, 1, 2, 3, 4]) (by decide) hRr, trivial⟩
  have hword : ∀ (r off : Nat) (x : Nat) (hx : x < 2 ^ 64),
      WordAt m.dmem (env.base r + BitVec.ofNat 64 off) 8 x →
        (Sym.load r off 8).eval env = BitVec.ofNat 64 x := fun r off x _ h ↦ by
    simp only [Sym.eval]
    rw [load_eq_wordOf]
    exact congrArg (BitVec.ofNat 64) h.2
  have h0 : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  have hbv : ∀ {a : BitVec 64} {r off : Nat}, WordAt m.dmem (env.base r + BitVec.ofNat 64 off) 8 a.toNat →
      (Sym.load r off 8).eval env = a := fun h ↦ by
    rw [hword _ _ _ (BitVec.isLt _) h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hcaps : (Sym.load 0 0 8).eval env = caps := hbv (by rw [hb0, h0]; exact hc.hf)
  have hlowV : (Sym.load 1 0 8).eval env = lowV := hbv (by rw [hb1, h0]; exact hc.hlow)
  have hhighV : (Sym.load 1 8 8).eval env = highV := hbv (by rw [hb1]; exact hc.hhigh)
  have hrowsp : (Sym.load 1 16 8).eval env = rowsp := hbv (by rw [hb1]; exact hc.hrowsp)
  have hLv : LS.eval env = BitVec.ofNat 64 L := hword 2 8 L hL64 (by rw [hb2, hL8]; exact hc.hL)
  have hhpv : hpS.eval env = hp := hbv (by rw [hb3, h0]; exact hc.hhp)
  have hHv : HS.eval env = BitVec.ofNat 64 H := hword 3 8 H hH64 (by rw [hb3, hH8]; exact hc.hH)
  have hrowsv : rowsS.eval env = BitVec.ofNat 64 rows :=
    hword 4 0 rows hrows64 (by rw [hb4, h0]; exact hc.hrows)
  have hrsi' : env.regs .rsi = BitVec.ofNat 64 t := hrsi
  have hrt' : rtS.eval env = BitVec.ofNat 64 (rows * t) := by
    simp only [rtS, Sym.eval, hrowsv, hrsi']
    exact mul_apply rows t
  have hneg8 : ∀ a : BitVec 64, a = a + 8#64 + BitVec.ofInt 64 (-8) := fun a ↦ by
    rw [BitVec.add_assoc, show (8#64 + BitVec.ofInt 64 (-8) : BitVec 64) = 0#64 by decide,
      BitVec.add_zero]
  have hoi0 : BitVec.ofInt 64 0 = 0#64 := by decide
  have hm : Match env rowS m := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial
      ⟨?_, ?_, ?_, ?_, trivial⟩
    · show reg m .rdi = env.base 0 + BitVec.ofInt 64 0
      rw [hrdi, hb0, hoi0, BitVec.add_zero]
    · show (Sym.load 0 0 8).eval env = env.base 1 + BitVec.ofInt 64 0
      rw [hcaps, hb1, hoi0, BitVec.add_zero]
    · show (Sym.load 1 0 8).eval env = env.base 2 + BitVec.ofInt 64 (-8)
      rw [hlowV, hb2, ← hneg8]
    · show (Sym.load 1 8 8).eval env = env.base 3 + BitVec.ofInt 64 (-8)
      rw [hhighV, hb3, ← hneg8]
    · show (Sym.load 1 16 8).eval env = env.base 4 + BitVec.ofInt 64 0
      rw [hrowsp, hb4, hoi0, BitVec.add_zero]
  -- `b11`: `L` is not zero.
  refine exec_atIn hS.b11 r11.run hwf hin (fun _ h ↦ by rw [r11_exit] at h; cases h) rfl hm
    fun s11 hm11 hp11 ↦ ?_
  rw [r11_exit] at hp11
  have hp11' := pc_cond_false hp11 (by
    simp only [SBool.eval, Sym.eval, hLv]
    rw [eq_zero_apply hL64]
    simp only [decide_eq_false_iff_not]
    omega)
  rw [Nat.add_assoc, b11_next] at hp11'
  -- `b12`: `rows t ≤ H`.
  refine exec_atIn hS.b12 r12.run hwf hin (fun _ h ↦ by rw [r12_exit] at h; cases h) hp11' hm11
    fun s12 hm12 hp12 ↦ ?_
  rw [r12_exit] at hp12
  have hp12' := pc_cond_false hp12 (by
    simp only [SBool.eval, hHv, hrt']
    rw [ult_ofNat hH64 (by omega)]
    simp only [decide_eq_false_iff_not]
    omega)
  rw [Nat.add_assoc, b12_next] at hp12'
  -- `b13`: the first row, then `len` and `L` below `2 ^ 32` or not.
  refine exec_atIn hS.b13 r13.run hwf hin (fun _ h ↦ by rw [r13_out.1] at h; cases h) hp12' hm12
    fun s13 hm13 hp13 ↦ ?_
  obtain ⟨hx, hrbx, hrdi', hr11, hr14, hkeep, hmem⟩ := r13_out
  rw [hx] at hp13
  have hr8' : env.regs .r8 = BitVec.ofNat 64 len := hr8
  have hc13 : (SBool.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.reg .r8) LS) (.lit 32))
      (.lit 0)).eval env = decide (len < 2 ^ 32 ∧ L < 2 ^ 32) := by
    simp only [SBool.eval, Sym.eval, hLv, hr8']
    exact shr_or_eq_zero hlen hL64
  have hdm13 : s13.data.dmem = m.dmem := hm13.dmem_eq_ro hwf hmem
  have hkp13 : ∀ r ∈ rowKept, reg s13.data r = reg m r := fun r hr ↦
    reg_of_keepsAll (fun r v h ↦ hm13.regs r v h) hkeep hr
  have hrdi13 : reg s13.data .rdi = hp + BitVec.ofNat 64 (24 * (rows * t)) := by
    rw [show reg s13.data .rdi = _ from hm13.regs .rdi _ hrdi']
    simp only [hrowS, Sym.eval, hhpv, hrt']
    exact ptr24_apply hp (rows * t)
  have hrbx13 : reg s13.data .rbx = lowV := (hm13.regs .rbx _ hrbx).trans hlowV
  have hr1113 : reg s13.data .r11 = BitVec.ofNat 64 L := (hm13.regs .r11 _ hr11).trans hLv
  have hr1413 : reg s13.data .r14 = BitVec.ofNat 64 (H - rows * t) := by
    rw [show reg s13.data .r14 = _ from hm13.regs .r14 _ hr14]
    simp only [leftS, Sym.eval, hHv, hrt', BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
    omega
  have hr813 : reg s13.data .r8 = BitVec.ofNat 64 len :=
    (hkp13 .r8 (by simp [rowKept])).trans hr8
  have post : ∀ st' : MachineState, CountOut k len L (H - rows * t) s13.data st' →
      st'.pc = (if min (len / L) (H - rows * t) = 0 then Host.addrOf (k + b3Offset)
        else Host.addrOf (k + b18Offset)) ∧
      RowsOut lowV hp L rows t (min (len / L) (H - rows * t)) m st'.data :=
    fun st' ⟨hpc', hd', hk', hrax'⟩ ↦ ⟨hpc', hd'.trans hdm13,
      fun r hr ↦ (hk' r (by revert hr; cases r <;> simp [rowKept, divKept])).trans (hkp13 r hr),
      (hk' .rdi (by simp [divKept])).trans hrdi13, (hk' .rbx (by simp [divKept])).trans hrbx13,
      (hk' .r11 (by simp [divKept])).trans hr1113, hrax'⟩
  obtain ⟨d13, pc13⟩ := s13
  by_cases h32 : len < 2 ^ 32 ∧ L < 2 ^ 32
  · have hp := pc_cond_true hp13 (by rw [hc13]; exact decide_eq_true h32)
    simp only at hp
    rw [hp, hS.l13]
    exact (count32_spec hS hr813 hr1113 hr1413 h32.1 h32.2 hL0 (by omega)).monoR post
  · have hp := pc_cond_false hp13 (by rw [hc13]; exact decide_eq_false h32)
    simp only at hp
    rw [hp, Nat.add_assoc, b13_next]
    exact (count64_spec hS hr813 hr1113 hr1413 hlen hL64 hL0 (by omega)).monoR post

/-- The registers the setup keeps. -/
@[expose] def setupKept : List Reg64 :=
  [.rax, .rcx, .rsi, .rdi, .rsp, .rbp, .r9, .r12, .r13, .r14, .r15]

/-- **The setup of the rows** (`L16`, `b18`, `b19`). -/
theorem setup_spec (hS : ScalarAt k) {st : MachineState} {lowV lp out : BitVec 64} {L : Nat}
    (hpc : st.pc = Host.addrOf (k + b18Offset)) (hr11 : reg st.data .r11 = BitVec.ofNat 64 L)
    (hrbx : reg st.data .rbx = lowV) (hr10 : reg st.data .r10 = out)
    (hlp : WordAt st.data.dmem (lowV + 8#64) 8 lp.toNat) (hlow : (lowV + 8#64).toNat + 8 ≤ 2 ^ 64)
    (hL : L < 2 ^ 64) (hL4 : 4 ≤ L)
    (hRl : ∀ i < 8, Rd (lowV + 8#64 + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b20Offset) ∧
      st'.data.dmem = st.data.dmem ∧ (∀ r ∈ setupKept, reg st'.data r = reg st.data r) ∧
      reg st'.data .rdx = BitVec.ofNat 64 (L / 4) ∧ reg st'.data .r8 = lp + 64#64 ∧
      reg st'.data .r10 = out + 64#64 ∧ reg st'.data .r11 = BitVec.ofNat 64 (24 * L) ∧
      reg st'.data .rbx = 0#64) st := by
  have hshr : BinOp.apply .shr .W64 (BitVec.ofNat 64 L) (BitVec.ofNat 64 2) =
      BitVec.ofNat 64 (L / 4) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 2) = 2 from rfl]
    show BitVec.ofNat 64 L >>> (2 : Nat) = _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  refine run_noneAcc hS.b18 r18.run (fun _ h ↦ by rw [r18_out.1] at h; cases h) r18_out.2.2.2 hpc
    fun s1 hr1 hd1 hp1 ↦ ?_
  obtain ⟨hx, hrdx, hkeep, -⟩ := r18_out
  rw [hx] at hp1
  have hr11' : (Env.ofMachine st.data []).regs .r11 = BitVec.ofNat 64 L := hr11
  have hrdx1 : reg s1.data .rdx = BitVec.ofNat 64 (L / 4) := by
    rw [hr1 _ _ hrdx]
    simp only [Sym.eval, hr11']
    exact hshr
  have hp1' := pc_cond_false hp1 (by
    simp only [SBool.eval, Sym.eval, hr11', hshr, CmpOp.apply, low_W64, beq_eq_false_iff_ne]
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega)
  rw [Nat.add_assoc, b18_next] at hp1'
  have hk1 : ∀ r ∈ Reg64.rax :: divKept, reg s1.data r = reg st.data r := fun r hr ↦
    reg_of_keepsAll hr1 hkeep hr
  -- `b19`, in the environment of `lp`'s word.
  let env : Env := { Env.ofMachine s1.data [(lowV + 8#64, 8)] with roRegions := [0] }
  have hwf : env.WFRo := Env.wf_of_ro (env := env)
    ⟨⟨by rw [show env.mem0 = s1.data.dmem from rfl, hd1]; exact hlp.1, hlow⟩, trivial⟩
    fun r r' b b' n n' hr _ h1 _ ↦ by
      have : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
      exact absurd (show r ∈ [0] by simp; omega) hr
  have hrbx1 : reg s1.data .rbx = lowV := (hk1 .rbx (by simp [divKept])).trans hrbx
  have hm : Match env lowS s1.data :=
    match_ofMachine_ro ⟨rfl, trivial⟩ ⟨by
      show reg s1.data .rbx = (lowV + 8#64) + BitVec.ofInt 64 (-8)
      rw [hrbx1, BitVec.add_assoc, show (8#64 + BitVec.ofInt 64 (-8) : BitVec 64) = 0#64 by decide,
        BitVec.add_zero], trivial⟩ trivial trivial trivial
  obtain ⟨d1, pc1⟩ := s1
  simp only at hp1'
  subst hp1'
  refine exec_atIn hS.b19 r19.run hwf (EnvIn.of ⟨roIn (ro := [0]) (by decide) hRl, trivial⟩) (fun _ h ↦ by rw [r19_out.1] at h; cases h) rfl hm
    fun s2 hm2 hp2 ↦ .done _ ?_
  obtain ⟨hx2, hrbx2, hr82, hr102, hr112, hkeep2, hmem2⟩ := r19_out
  rw [hx2] at hp2
  have hlpv : env.load 0 0 8 = lp := by
    rw [load_eq_wordOf]
    rw [show env.base 0 + BitVec.ofNat 64 0 = lowV + 8#64 from BitVec.add_zero _]
    rw [show env.mem0 = d1.dmem from rfl, hd1, hlp.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hk2 : ∀ r, r ∈ [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r9, .r12, .r13, .r14, .r15] →
      reg s2.data r = reg d1 r := fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm2.regs r v h) hkeep2 hr
  refine ⟨by rw [hp2, Nat.add_assoc, b19_next], (hm2.dmem_eq_ro hwf hmem2).trans hd1, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro r hr
    exact (hk2 r (by revert hr; cases r <;> simp [setupKept])).trans
      (hk1 r (by revert hr; cases r <;> simp [setupKept, divKept]))
  · exact (hk2 .rdx (by simp)).trans hrdx1
  · rw [show reg s2.data .r8 = _ from hm2.regs .r8 _ hr82]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [hlpv]
    exact BitVec.add_comm _ _
  · rw [show reg s2.data .r10 = _ from hm2.regs .r10 _ hr102]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show env.regs .r10 = reg d1 .r10 from rfl, (hk1 .r10 (by simp [divKept])).trans hr10]
    exact BitVec.add_comm _ _
  · rw [show reg s2.data .r11 = _ from hm2.regs .r11 _ hr112]
    have : env.regs .r11 = BitVec.ofNat 64 L := (hk1 .r11 (by simp [divKept])).trans hr11
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, this]
    rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Width.bits]
    omega
  · exact (hm2.regs .rbx _ hrbx2).trans rfl

end

end ProverX64V3Clmul.Pool.FillEq
