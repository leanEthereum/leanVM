module

public import ProverX64V3Clmul.Pool.GPowers.Exec
public import Elf.X64.Sym.Div
public import ProverAsm.Runtime.RegsIn

/-!
# A task's head (x86-64)

`head_spec`: from the task loop's head (`L2`) at task `t`, below the task count `⌈n / 4096⌉`, the
trampoline reaches the seed's loop (`L12`) for `t ≠ 0` or `L11` for `t = 0`, with the chunk's
pointer `base + 8 · 4096 t` in RDX, its length `min (n - 4096 t) 4096` in RDI and the exponent
`4096 t` in R10, memory and the registers it keeps unchanged.

The width and the length are read from the view (region 1 of `headS`'s environment), the count by a
64- or a 32-bit `div` (`step_divAcc`), as `n < 2 ^ 32` or not: the environment's variables are the
quotient and the remainder of `n` by `4096`. The run reads only the view's address and the view, and writes nothing.
-/

namespace ProverX64V3Clmul.Pool.GPowers

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure0
open ProverAsm.Runtime (EnvIn exec_atIn roIn)

@[expose] public section

/-- Where the head's code is: its blocks, its slices around the `div`s, and the labels it branches
to, in any `Host` (the trampoline's, or the one its vector instructions are stripped from). -/
structure HeadAt [Host] (k : Nat) : Prop where
  b4 : b4.IsInfixAt Host.prog (k + b4Offset)
  b5 : b5.IsInfixAt Host.prog (k + b5Offset)
  b6 : b6.IsInfixAt Host.prog (k + b6Offset)
  b7 : b7.IsInfixAt Host.prog (k + b7Offset)
  b14 : b14.IsInfixAt Host.prog (k + b14Offset)
  l4 : Kraken.label! label_4 = Host.addrOf (k + b14Offset)
  l9 : Kraken.label! label_9 = Host.addrOf (k + b7Offset)
  l11 : Kraken.label! label_11 = Host.addrOf (k + b16Offset)

/-- The registers a segment keeps: `keptRegs` and R8. -/
def Keeps (m m' : MachineData) : Prop := ∀ r ∈ .r8 :: keptRegs, reg m' r = reg m r

/-- What the head leaves: memory unchanged, the chunk's pointer, length and exponent, the kept
registers. -/
def HeadOut (base : BitVec 64) (n t : Nat) (m m' : MachineData) : Prop :=
  m'.dmem = m.dmem ∧ Keeps m m' ∧
    reg m' .rdx = base + BitVec.ofNat 64 (8 * (4096 * t)) ∧
    reg m' .rdi = BitVec.ofNat 64 (min (n - 4096 * t) 4096) ∧
    reg m' .r10 = BitVec.ofNat 64 (4096 * t)

end

public section

/-- The task count from the quotient and the remainder by `4096`. -/
theorem cnt_apply {n : Nat} (hn : n < 2 ^ 64) :
    BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 (n / 4096))
        (BitVec.ofNat 64 18446744073709551615))
      (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 (n % 4096)) (BitVec.ofNat 64 1) then
        BitVec.ofNat 64 1 else BitVec.ofNat 64 0) =
      BitVec.ofNat 64 ((n + 4096 - 1) / 4096) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : n % 4096 < 4096 := Nat.mod_lt _ (by decide)
  by_cases h0 : n % 4096 = 0
  · have hc : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (n % 4096)) (BitVec.ofNat 64 1) = true := by
      simp [CmpOp.apply, h0]
    rw [hc]
    simp only [BinOp.apply, low_W64, ext_W64, ite_true, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · have hc : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (n % 4096)) (BitVec.ofNat 64 1) = false := by
      simp [CmpOp.apply, BitVec.ult, Nat.mod_eq_of_lt (by omega : n % 4096 < 2 ^ 64)]
      omega
    rw [hc]
    simp only [BinOp.apply, low_W64, ext_W64, Bool.false_eq_true, ite_false, BitVec.toNat_sub,
      BitVec.toNat_ofNat]
    omega

/-- Three words from `v` are its 24 bytes. -/
theorem mapped24 {d : DataMem} {v : BitVec 64} (h0 : Mapped d v 8) (h1 : Mapped d (v + 8#64) 8)
    (h2 : Mapped d (v + 16#64) 8) : Mapped d v 24 := by
  intro i hi
  have e8 : ∀ j, v + 8#64 + BitVec.ofNat 64 j = v + BitVec.ofNat 64 (8 + j) := fun j ↦ by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  have e16 : ∀ j, v + 16#64 + BitVec.ofNat 64 j = v + BitVec.ofNat 64 (16 + j) := fun j ↦ by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  rcases Nat.lt_or_ge i 8 with h | h
  · exact h0 i h
  rcases Nat.lt_or_ge i 16 with h' | h'
  · have := h1 (i - 8) (by omega)
    rwa [e8, show 8 + (i - 8) = i by omega] at this
  · have := h2 (i - 16) (by omega)
    rwa [e16, show 16 + (i - 16) = i by omega] at this

theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp [CmpOp.apply, BitVec.ult, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem shr_or_eq_zero {n : Nat} (hn : n < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (BitVec.ofNat 64 n) 4096#64)
      (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = decide (n < 2 ^ 32) := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, shiftCount]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  rw [show (BitVec.toNat (low .W8 (BitVec.ofNat 64 32)) &&& shiftMask .W64) = 32 from rfl]
  show ((BitVec.ofNat 64 n ||| 4096#64) >>> (32 : Nat)).toNat = (0 : BitVec 64).toNat ↔ n < 2 ^ 32
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  rw [Nat.shiftRight_eq_div_pow, show BitVec.toNat (0 : BitVec 64) = 0 from rfl,
    show 4096 % 2 ^ 64 = 4096 from rfl, Nat.div_eq_zero_iff]
  constructor
  · intro h
    rcases h with h | h
    · simp at h
    · exact Nat.lt_of_le_of_lt Nat.left_le_or h
  · intro h
    exact Or.inr (Nat.or_lt_two_pow h (by decide))

theorem exp_apply (t : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 12) = BitVec.ofNat 64 (4096 * t) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 12) = 12 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
  omega

theorem ptr_apply (base : BitVec 64) (t : Nat) :
    BinOp.apply .add .W64 base (BinOp.apply .shl .W64 (BinOp.apply .mul .W64 4096#64
      (BitVec.ofNat 64 t)) (BitVec.ofNat 64 3)) = base + BitVec.ofNat 64 (8 * (4096 * t)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Width.bits]
  omega

theorem len_apply {n t : Nat} (hn : n < 2 ^ 64) (ht : 4096 * t < n) :
    (if !(CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 n)
        (BinOp.apply .mul .W64 4096#64 (BitVec.ofNat 64 t))) 4096#64) then 4096#64
      else BinOp.apply .sub .W64 (BitVec.ofNat 64 n) (BinOp.apply .mul .W64 4096#64 (BitVec.ofNat 64 t))) =
      BitVec.ofNat 64 (min (n - 4096 * t) 4096) := by
  have hsub : BinOp.apply .sub .W64 (BitVec.ofNat 64 n) (BinOp.apply .mul .W64 4096#64
      (BitVec.ofNat 64 t)) = BitVec.ofNat 64 (n - 4096 * t) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_mul,
      BitVec.toNat_ofNat]
    omega
  rw [hsub, show (4096#64 : BitVec 64) = BitVec.ofNat 64 4096 from rfl,
    ult_ofNat (by omega) (by decide)]
  by_cases h : n - 4096 * t < 4096
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Nat.min_eq_left (Nat.le_of_lt h)]
  · simp only [h, decide_false, Bool.not_false, ↓reduceIte,
      Nat.min_eq_right (show 4096 ≤ n - 4096 * t by omega)]

theorem div64_apply (n : Nat) (hn : n < 2 ^ 64) :
    udivW .W64 (BitVec.ofNat 64 n) 4096#64 = BitVec.ofNat 64 (n / 4096) ∧
      umodW .W64 (BitVec.ofNat 64 n) 4096#64 = BitVec.ofNat 64 (n % 4096) := by
  simp [udivW, umodW, Nat.mod_eq_of_lt hn]

theorem div32_apply (n : Nat) (hn : n < 2 ^ 32) :
    udivW .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n)) 4096#64 = BitVec.ofNat 64 (n / 4096) ∧
      umodW .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n)) 4096#64 =
        BitVec.ofNat 64 (n % 4096) := by
  simp [udivW, umodW, UnOp.apply, toNat_low, Width.bits, Nat.mod_eq_of_lt hn]

variable [Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

/-- From `b7` on (`L9`), whichever `div` the count came from. -/
private theorem tail {env : Env} (hH : HeadAt k) (hwf : env.WFRo) (hin : EnvIn Rd Wr env) {S S' : SState} {x : Exit}
    (hx : exec b7 S = some (S', x))
    (h7 : x = .cond (.cmp .eq .W64 expS (.lit 0)) label_11 ∧ S'.reg .rdx = some ptrS ∧
      S'.reg .rdi = some lenS ∧ S'.reg .r10 = some expS ∧ S'.reg .r8 = some (.ptr 0 (-8)) ∧
      keepsAll S' keptRegs = true ∧ S'.mem = [])
    {m : MachineData} {st : MachineState} (hpc : st.pc = Host.addrOf (k + b7Offset))
    (hm : Match env S st.data) (hmem0 : env.mem0 = m.dmem)
    (hregs : ∀ r, env.regs r = reg m r) (hr8 : (Sym.ptr 0 (-8)).eval env = reg m .r8)
    {base : BitVec 64} {n t : Nat} (hrsi : env.regs .rsi = BitVec.ofNat 64 t)
    (hw : wS.eval env = 4096#64) (hn : nS.eval env = BitVec.ofNat 64 n) (hb : baseS.eval env = base)
    (hn64 : base.toNat + 8 * n < 2 ^ 64) (ht : 4096 * t < n) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦
      (if t = 0 then st'.pc = Host.addrOf (k + b16Offset) else st'.pc = Host.addrOf (k + b8Offset)) ∧
        HeadOut base n t m st'.data) st := by
  obtain ⟨hx7, hrdx, hrdi, hr10, hr8', hkeep, hmem⟩ := h7
  refine exec_atIn hH.b7 hx hwf hin (fun _ h ↦ by rw [hx7] at h; cases h) hpc hm fun s hm' hp ↦ ?_
  rw [hx7] at hp
  have hexp : expS.eval env = BitVec.ofNat 64 (4096 * t) := by
    simp only [expS, Sym.eval, hrsi]
    exact exp_apply t
  refine .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h0 : t = 0
    · simp only [h0, ↓reduceIte]
      rw [pc_cond_true hp (by simp [SBool.eval, Sym.eval, hexp, h0, CmpOp.apply]), hH.l11]
    · simp only [h0, ↓reduceIte]
      rw [pc_cond_false hp (by
        simp only [SBool.eval, Sym.eval, hexp, CmpOp.apply, low_W64, beq_eq_false_iff_ne, ne_eq]
        intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        omega), Nat.add_assoc, b7_next]
  · exact (hm'.dmem_eq_ro hwf hmem).trans hmem0
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (hm'.regs .r8 _ hr8').trans hr8
    · have := List.all_eq_true.mp hkeep r hr
      simp only [beq_iff_eq] at this
      exact (hm'.regs r _ this).trans (hregs r)
  · rw [show reg s.data .rdx = _ from hm'.regs .rdx _ hrdx]
    simp only [ptrS, offS, Sym.eval, hb, hw, hrsi]
    exact ptr_apply base t
  · rw [show reg s.data .rdi = _ from hm'.regs .rdi _ hrdi]
    simp only [lenS, offS, Sym.eval, SBool.eval, hn, hw, hrsi]
    exact len_apply (by omega) ht
  · rw [show reg s.data .r10 = _ from hm'.regs .r10 _ hr10, hexp]

theorem head_spec (hH : HeadAt k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b4Offset))
    {e v base : BitVec 64} {n t : Nat} (hr8 : reg st.data .r8 = e)
    (hrsi : reg st.data .rsi = BitVec.ofNat 64 t)
    (hv : ProverAsm.Runtime.WordAt st.data.dmem (e + 8#64) 8 v.toNat)
    (hb : ProverAsm.Runtime.WordAt st.data.dmem v 8 base.toNat)
    (hw : ProverAsm.Runtime.WordAt st.data.dmem (v + 8#64) 8 4096)
    (hn : ProverAsm.Runtime.WordAt st.data.dmem (v + 16#64) 8 n)
    (hev : (e + 8#64).toNat + 8 ≤ 2 ^ 64) (hvw : v.toNat + 24 ≤ 2 ^ 64)
    (hn64 : base.toNat + 8 * n < 2 ^ 64) (ht : t < (n + 4096 - 1) / 4096)
    (hRe : ∀ i < 8, Rd (e + 8#64 + BitVec.ofNat 64 i)) (hRv : ∀ i < 24, Rd (v + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦
      (if t = 0 then st'.pc = Host.addrOf (k + b16Offset) else st'.pc = Host.addrOf (k + b8Offset)) ∧
        HeadOut base n t st.data st'.data) st := by
  obtain ⟨m, pc⟩ := st
  simp only at hpc hr8 hrsi hv hb hw hn ⊢
  subst hpc
  have hn61 : n < 2 ^ 61 := by omega
  -- The environment: the view's address and the view, the quotient and the remainder by `4096`.
  let vars : Nat → BitVec 64 := fun i ↦
    if i = 0 then BitVec.ofNat 64 (n / 4096) else BitVec.ofNat 64 (n % 4096)
  let env : Env :=
    { Env.ofMachine m [(e + 8#64, 8), (v, 24)] vars with roRegions := [0, 1] }
  have hb0 : env.base 0 = e + 8#64 := rfl
  have hb1 : env.base 1 = v := rfl
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hv.1, hev⟩, ⟨mapped24 hb.1 hw.1 hn.1, hvw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr _ h1 _
    have : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (show r ∈ [0, 1] by rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> simp) hr
  have hin : EnvIn Rd Wr env :=
    EnvIn.of ⟨roIn (ro := [0, 1]) (by decide) hRe, roIn (ro := [0, 1]) (by decide) hRv, trivial⟩
  have hword : ∀ (r off : Nat) (x : Nat) (hx : x < 2 ^ 64),
      ProverAsm.Runtime.WordAt m.dmem (env.base r + BitVec.ofNat 64 off) 8 x →
        (Sym.load r off 8).eval env = BitVec.ofNat 64 x := fun r off x _ h ↦ by
    simp only [Sym.eval]
    rw [load_eq_wordOf]
    exact congrArg (BitVec.ofNat 64) h.2
  have hview : viewS.eval env = v := by
    rw [viewS, hword 0 0 v.toNat v.isLt (by rw [hb0, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hv),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hwidth : wS.eval env = 4096#64 := hword 1 8 4096 (by decide) (by rw [hb1]; exact hw)
  have hlen : nS.eval env = BitVec.ofNat 64 n := hword 1 16 n (by omega) (by rw [hb1]; exact hn)
  have hbase : baseS.eval env = base := by
    rw [baseS, hword 1 0 base.toNat base.isLt (by rw [hb1, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hb),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hm : Match env headS m := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg m .r8 = env.base 0 + BitVec.ofInt 64 (-8)
      rw [hr8, hb0, BitVec.add_assoc, show 8#64 + BitVec.ofInt 64 (-8) = 0#64 by decide,
        BitVec.add_zero]
    · show viewS.eval env = env.base 1 + BitVec.ofInt 64 0
      rw [hview, hb1, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  -- `b4`: the width is not zero.
  refine exec_atIn hH.b4 h4.run hwf hin (fun _ h ↦ by rw [h4_exit] at h; cases h) rfl hm
    fun s4 hm4 hp4 ↦ ?_
  rw [h4_exit] at hp4
  have hp4' := pc_cond_false hp4 (by simp only [SBool.eval, Sym.eval, hwidth]; decide)
  rw [Nat.add_assoc, b4_next] at hp4'
  -- `b5`: `n` below `2 ^ 32` or not.
  refine exec_atIn hH.b5 h5.run hwf hin (fun _ h ↦ by rw [h5_exit] at h; cases h) hp4' hm4
    fun s5 hm5 hp5 ↦ ?_
  rw [h5_exit] at hp5
  have hc5 : (SBool.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 nS wS) (.lit 32)) (.lit 0)).eval env =
      decide (n < 2 ^ 32) := by
    simp only [SBool.eval, Sym.eval, hlen, hwidth]
    exact shr_or_eq_zero (by omega)
  have ht' : 4096 * t < n := by omega
  have hregs : ∀ r, env.regs r = reg m r := fun _ ↦ rfl
  have hrsi' : env.regs .rsi = BitVec.ofNat 64 t := hrsi
  have hr8e : (Sym.ptr 0 (-8)).eval env = reg m .r8 := by
    simp only [Sym.eval, hb0]
    rw [hr8, BitVec.add_assoc, show 8#64 + BitVec.ofInt 64 (-8) = 0#64 by decide, BitVec.add_zero]
  have hv0 : env.vars 0 = BitVec.ofNat 64 (n / 4096) := rfl
  have hv1 : env.vars 1 = BitVec.ofNat 64 (n % 4096) := rfl
  have hlt : (SBool.cmp .ult .W64 (.reg .rsi) cntS).eval env = true := by
    simp only [SBool.eval, Sym.eval, cntS, hrsi', hv0, hv1]
    rw [cnt_apply (by omega), ult_ofNat (by omega) (by omega)]
    exact decide_eq_true ht
  have hw4 : reg m .r11 = reg m .r11 := rfl
  by_cases h32 : n < 2 ^ 32
  · -- The 32-bit `div` (`L4`, `b14`).
    have hp5' := pc_cond_true hp5 (by rw [hc5]; exact decide_eq_true h32)
    rw [hH.l4] at hp5'
    refine exec_atIn (hH.b14.slice' 0 3 (by decide)) h14a.run hwf hin
      (fun _ h ↦ by rw [h14a_regs.1] at h; cases h) (by rw [hp5', Nat.add_zero]) hm5
      fun s14 hm14 hp14 ↦ ?_
    rw [h14a_regs.1] at hp14
    simp only [PcOk, show (slice b14 0 3).length = 3 by decide, Nat.add_zero] at hp14
    obtain ⟨d14, pc14⟩ := s14
    simp only at hp14 hm14
    subst hp14
    obtain ⟨-, hrax, hrdx, hr11⟩ := h14a_regs
    have hrax' := hm14.regs .rax _ hrax
    have hr11' := hm14.regs .r11 _ hr11
    simp only [Sym.eval, hlen, hwidth] at hrax' hr11'
    obtain ⟨hq, hrm⟩ := div32_apply n h32
    refine Eventually.bindR (step_divAcc (Or.inl rfl) (r := .r11) (i := 0) (j := 1)
      (by have h := hH.b14.slice' 3 1 (by decide)
          rwa [show slice b14 3 1 = [divDir .W32 .r11] by decide +kernel] at h)
      hm14 (by rw [hm14.regs .rdx _ hrdx]; rfl) (by rw [hr11']; decide)
      (by rw [hv0, hrax', hr11', hq]) (by rw [hv1, hrax', hr11', hrm])) fun s hs ↦ ?_
    obtain ⟨hps, hms⟩ := hs
    refine exec_atIn (hH.b14.slice' 4 4 (by decide)) h14b.run hwf hin
      (fun _ h ↦ by rw [h14b_exit] at h; cases h) (by rw [hps]) hms fun s' hm' hp' ↦ ?_
    rw [h14b_exit] at hp'
    have hp9 := pc_cond_true hp' hlt
    rw [hH.l9] at hp9
    exact tail hH hwf hin h7b.run h7b_out hp9 hm' rfl hregs hr8e hrsi' hwidth hlen hbase hn64 ht'
  · -- The 64-bit `div` (`b6`).
    have hp5' := pc_cond_false hp5 (by rw [hc5]; exact decide_eq_false h32)
    rw [Nat.add_assoc, b5_next] at hp5'
    refine exec_atIn (hH.b6.slice' 0 2 (by decide)) h6a.run hwf hin
      (fun _ h ↦ by rw [h6a_regs.1] at h; cases h) (by rw [hp5', Nat.add_zero]) hm5
      fun s6 hm6 hp6 ↦ ?_
    rw [h6a_regs.1] at hp6
    simp only [PcOk, show (slice b6 0 2).length = 2 by decide, Nat.add_zero] at hp6
    obtain ⟨d6, pc6⟩ := s6
    simp only at hp6 hm6
    subst hp6
    obtain ⟨-, hrax, hrdx, hr11⟩ := h6a_regs
    have hrax' := hm6.regs .rax _ hrax
    have hr11' := hm6.regs .r11 _ hr11
    simp only [hlen, hwidth] at hrax' hr11'
    obtain ⟨hq, hrm⟩ := div64_apply n (by omega)
    refine Eventually.bindR (step_divAcc (Or.inr rfl) (r := .r11) (i := 0) (j := 1)
      (by have h := hH.b6.slice' 2 1 (by decide)
          rwa [show slice b6 2 1 = [divDir .W64 .r11] by decide +kernel] at h)
      hm6 (by rw [hm6.regs .rdx _ hrdx]; rfl) (by rw [hr11']; decide)
      (by rw [hv0, hrax', hr11', hq]) (by rw [hv1, hrax', hr11', hrm])) fun s hs ↦ ?_
    obtain ⟨hps, hms⟩ := hs
    refine exec_atIn (hH.b6.slice' 3 4 (by decide)) h6b.run hwf hin
      (fun _ h ↦ by rw [h6b_exit] at h; cases h) (by rw [hps]) hms fun s' hm' hp' ↦ ?_
    rw [h6b_exit] at hp'
    have hp7 := pc_cond_false hp' (by simp only [SBool.eval] at hlt ⊢; rw [hlt]; rfl)
    rw [show (slice b6 3 4).length = 4 by decide, Nat.add_assoc, Nat.add_assoc,
      show 3 + 4 = b6.length by decide, b6_next] at hp7
    exact tail hH hwf hin h7a.run h7a_out hp7 hm' rfl hregs hr8e hrsi' hwidth hlen hbase hn64 ht'

end

end ProverX64V3Clmul.Pool.GPowers
