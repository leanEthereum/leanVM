module

public import ProverX64V3Clmul.Pool.FillEq.Place
public import ProverX64V3Clmul.Pool.GPowers.Head

/-!
# A task's head (x86-64)

`head_spec`: from the task loop's head (`L2`) at task `t`, below the task count `⌈n / w⌉`, the
trampoline reaches `L10` with the chunk's pointer `base + 24 w t` in R10, its length
`min (n - w t) w` in R8 and the closure's address `f` in RDI, memory and the registers it keeps
unchanged (`HeadOut`).

The closure's address, the view's address, its base, width and length are read from the two words
at `e` (region 0) and the view (region 1); the count by a 64- or a 32-bit `div` (`step_div`), as
`n` and `w` are below `2 ^ 32` or not: the environment's variables are the quotient and the
remainder of `n` by `w`.
-/

namespace ProverX64V3Clmul.Pool.FillEq

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure02
open ProverX64V3Clmul.Pool.GPowers (mapped24 ult_ofNat keepsAll)
open ProverAsm.Runtime (WordAt)

open ProverAsm.Runtime (EnvIn exec_atIn roIn rwIn)

@[expose] public section

/-- What the head leaves: memory unchanged, the registers of `headKept` and R9 kept, the chunk's
pointer, length and the closure's address. -/
def HeadOut (f base : BitVec 64) (w n t : Nat) (m m' : MachineData) : Prop :=
  m'.dmem = m.dmem ∧ (∀ r ∈ .r9 :: headKept, reg m' r = reg m r) ∧
    reg m' .r10 = base + BitVec.ofNat 64 (24 * (w * t)) ∧
    reg m' .r8 = BitVec.ofNat 64 (min (n - w * t) w) ∧ reg m' .rdi = f

end

public section

/-- `⌈n / w⌉` is the quotient, plus one for a remainder. -/
theorem ceil_eq {n w : Nat} (hw : 0 < w) :
    (n + w - 1) / w = n / w + (if n % w = 0 then 0 else 1) := by
  have hd := Nat.div_add_mod n w
  have hr := Nat.mod_lt n hw
  have e : n + w - 1 = (n % w + w - 1) + w * (n / w) := by omega
  rw [e, Nat.add_mul_div_left _ _ hw]
  split
  · rename_i h
    rw [h, Nat.div_eq_of_lt (by omega)]
    omega
  · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
    omega

/-- The task count from the quotient and the remainder by `w`. -/
theorem cnt_apply {n w : Nat} (hn : n < 2 ^ 64) (hw : 0 < w) :
    BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 (n / w))
        (BitVec.ofNat 64 18446744073709551615))
      (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 (n % w)) (BitVec.ofNat 64 1) then
        BitVec.ofNat 64 1 else BitVec.ofNat 64 0) =
      BitVec.ofNat 64 ((n + w - 1) / w) := by
  have hq : n / w ≤ n := Nat.div_le_self _ _
  have hr : n % w ≤ n := Nat.mod_le _ _
  have hd := Nat.div_add_mod n w
  rw [ceil_eq hw]
  apply BitVec.eq_of_toNat_eq
  by_cases h0 : n % w = 0
  · have hc : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (n % w)) (BitVec.ofNat 64 1) = true := by
      simp [CmpOp.apply, h0]
    rw [hc, ite_eq_left h0]
    simp only [BinOp.apply, low_W64, ext_W64, ite_true, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · have hc : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (n % w)) (BitVec.ofNat 64 1) = false := by
      simp [CmpOp.apply, BitVec.ult]
      omega
    rw [hc, ite_eq_right h0]
    simp only [BinOp.apply, low_W64, ext_W64, Bool.false_eq_true, ite_false, BitVec.toNat_sub,
      BitVec.toNat_ofNat]
    have : 1 ≤ w := hw
    have : n / w < n ∨ w = 1 := by
      rcases Nat.lt_or_ge 1 w with h | h
      · exact .inl (Nat.div_lt_self (by omega) h)
      · exact .inr (by omega)
    rcases this with h | h
    · omega
    · subst h; exact absurd (Nat.mod_one n) h0

theorem shr_or_eq_zero {n w : Nat} (hn : n < 2 ^ 64) (hw : w < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (BitVec.ofNat 64 n)
      (BitVec.ofNat 64 w)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) =
      decide (n < 2 ^ 32 ∧ w < 2 ^ 32) := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, shiftCount]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  rw [show (BitVec.toNat (low .W8 (BitVec.ofNat 64 32)) &&& shiftMask .W64) = 32 from rfl]
  show ((BitVec.ofNat 64 n ||| BitVec.ofNat 64 w) >>> (32 : Nat)).toNat =
    (0 : BitVec 64).toNat ↔ _
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt hw]
  rw [Nat.shiftRight_eq_div_pow, show BitVec.toNat (0 : BitVec 64) = 0 from rfl,
    Nat.div_eq_zero_iff]
  constructor
  · intro h
    rcases h with h | h
    · simp at h
    · exact ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩
  · intro h
    exact Or.inr (Nat.or_lt_two_pow h.1 h.2)

theorem mul_apply (a b : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  exact (BitVec.ofNat_mul ..).symm

theorem ptr24_apply (base : BitVec 64) (x : Nat) :
    BinOp.apply .add .W64 base (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 x)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 3)) =
      base + BitVec.ofNat 64 (24 * x) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Width.bits]
  omega

theorem len_apply {n w x : Nat} (hn : n < 2 ^ 64) (hw : w < 2 ^ 64) (ht : x < n) :
    (if !(CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 x))
        (BitVec.ofNat 64 w)) then BitVec.ofNat 64 w
      else BinOp.apply .sub .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 x)) =
      BitVec.ofNat 64 (min (n - x) w) := by
  have hsub : BinOp.apply .sub .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 x) =
      BitVec.ofNat 64 (n - x) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [hsub, ult_ofNat (by omega) hw]
  by_cases h : n - x < w
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Nat.min_eq_left (Nat.le_of_lt h)]
  · simp only [h, decide_false, Bool.not_false, ↓reduceIte,
      Nat.min_eq_right (show w ≤ n - x by omega)]

theorem div64_apply (n w : Nat) (hn : n < 2 ^ 64) (hw : w < 2 ^ 64) :
    udivW .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 w) = BitVec.ofNat 64 (n / w) ∧
      umodW .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 w) = BitVec.ofNat 64 (n % w) := by
  simp [udivW, umodW, low, Width.bits, Nat.mod_eq_of_lt (show n < 18446744073709551616 by omega),
    Nat.mod_eq_of_lt (show w < 18446744073709551616 by omega)]

theorem div32_apply (n w : Nat) (hn : n < 2 ^ 32) (hw : w < 2 ^ 32) :
    udivW .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n)) (BitVec.ofNat 64 w) =
      BitVec.ofNat 64 (n / w) ∧
      umodW .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n)) (BitVec.ofNat 64 w) =
        BitVec.ofNat 64 (n % w) := by
  simp [udivW, umodW, UnOp.apply, low, ext, Width.bits,
    Nat.mod_eq_of_lt (show n < 4294967296 by omega), Nat.mod_eq_of_lt (show w < 4294967296 by omega)]

variable [Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

/-- From `b7` on (`L9`), whichever `div` the count came from. -/
private theorem tail {env : Env} (hS : ScalarAt k) (hwf : env.WFRo) (hin : EnvIn Rd Wr env) {S S' : SState} {x : Exit}
    (hx : exec b7 S = some (S', x))
    (h7 : x = .jump label_10 ∧ S'.reg .rdi = some fS ∧ S'.reg .r8 = some lenS ∧
      S'.reg .r10 = some ptrS ∧ S'.reg .r9 = some (.ptr 0 0) ∧ keepsAll S' headKept = true ∧
      S'.mem = [])
    {m : MachineData} {st : MachineState} (hpc : st.pc = Host.addrOf (k + b7Offset))
    (hm : Match env S st.data) (hmem0 : env.mem0 = m.dmem)
    (hregs : ∀ r, env.regs r = reg m r) (hr9 : (Sym.ptr 0 0).eval env = reg m .r9)
    {f base : BitVec 64} {w n t : Nat} (hrsi : env.regs .rsi = BitVec.ofNat 64 t)
    (hw : wS.eval env = BitVec.ofNat 64 w) (hn : nS.eval env = BitVec.ofNat 64 n)
    (hb : baseS.eval env = base) (hf : fS.eval env = f) (hn64 : n < 2 ^ 64) (hw64 : w < 2 ^ 64)
    (ht : w * t < n) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b11Offset) ∧
      HeadOut f base w n t m st'.data) st := by
  obtain ⟨hx7, hrdi, hr8, hr10, hr9', hkeep, hmem⟩ := h7
  refine exec_atIn hS.b7 hx hwf hin (fun _ h ↦ by rw [hx7] at h; cases h) hpc hm fun s hm' hp ↦ ?_
  rw [hx7] at hp
  have hoff : offS.eval env = BitVec.ofNat 64 (w * t) := by
    simp only [offS, Sym.eval, hw, hrsi]
    exact mul_apply w t
  refine .done _ ⟨by rw [hp, hS.l10], ?_, ?_, ?_, ?_, ?_⟩
  · exact (hm'.dmem_eq_ro hwf hmem).trans hmem0
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (hm'.regs .r9 _ hr9').trans hr9
    · have := List.all_eq_true.mp hkeep r hr
      simp only [beq_iff_eq] at this
      exact (hm'.regs r _ this).trans (hregs r)
  · rw [show reg s.data .r10 = _ from hm'.regs .r10 _ hr10]
    simp only [ptrS, Sym.eval, hb, hoff]
    exact ptr24_apply base (w * t)
  · rw [show reg s.data .r8 = _ from hm'.regs .r8 _ hr8]
    simp only [lenS, Sym.eval, SBool.eval, hn, hw, hoff]
    exact len_apply hn64 hw64 ht
  · rw [show reg s.data .rdi = _ from hm'.regs .rdi _ hrdi, hf]

/-- **A task's head.** -/
theorem head_spec (hS : ScalarAt k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b4Offset))
    {e f v base : BitVec 64} {w n t : Nat} (hr9 : reg st.data .r9 = e)
    (hrsi : reg st.data .rsi = BitVec.ofNat 64 t)
    (hf : WordAt st.data.dmem e 8 f.toNat) (hv : WordAt st.data.dmem (e + 8#64) 8 v.toNat)
    (hb : WordAt st.data.dmem v 8 base.toNat) (hw : WordAt st.data.dmem (v + 8#64) 8 w)
    (hn : WordAt st.data.dmem (v + 16#64) 8 n)
    (hew : e.toNat + 16 ≤ 2 ^ 64) (hvw : v.toNat + 24 ≤ 2 ^ 64) (hn64 : n < 2 ^ 64)
    (hw64 : w < 2 ^ 64) (hw0 : 0 < w) (ht : t < (n + w - 1) / w)
    (hRe : ∀ i < 16, Rd (e + BitVec.ofNat 64 i)) (hRv : ∀ i < 24, Rd (v + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b11Offset) ∧
      HeadOut f base w n t st.data st'.data) st := by
  obtain ⟨m, pc⟩ := st
  simp only at hpc hr9 hrsi hf hv hb hw hn ⊢
  subst hpc
  have hwt : w * t < n := by
    have h1 := (Nat.lt_div_iff_mul_lt (by omega)).mp ht
    rw [Nat.mul_comm] at h1
    have := Nat.lt_of_lt_of_le h1 (Nat.le_refl _)
    by_contra hc
    have h2 : (n + w - 1) / w ≤ t := by
      rw [Nat.div_le_iff_le_mul_add_pred hw0]
      rw [Nat.mul_comm]; omega
    omega
  -- The environment: the two words at `e` and the view, the quotient and the remainder by `w`.
  let vars : Nat → BitVec 64 := fun i ↦
    if i = 0 then BitVec.ofNat 64 (n / w) else BitVec.ofNat 64 (n % w)
  let env : Env :=
    { Env.ofMachine m [(e, 16), (v, 24)] vars with roRegions := [0, 1] }
  have hb0 : env.base 0 = e := rfl
  have hb1 : env.base 1 = v := rfl
  have he16 : Mapped m.dmem e 16 := fun i hi ↦ by
    rcases Nat.lt_or_ge i 8 with h | h
    · exact hf.1 i h
    · have := hv.1 (i - 8) (by omega)
      rwa [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 (i - 8) = BitVec.ofNat 64 i by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega] at this
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨he16, hew⟩, ⟨mapped24 hb.1 hw.1 hn.1, hvw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr _ h1 _
    have : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (show r ∈ [0, 1] by rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> simp) hr
  have hin : EnvIn Rd Wr env := EnvIn.of ⟨roIn (ro := [0, 1]) (by decide) hRe, roIn (ro := [0, 1]) (by decide) hRv, trivial⟩
  have hword : ∀ (r off : Nat) (x : Nat) (hx : x < 2 ^ 64),
      WordAt m.dmem (env.base r + BitVec.ofNat 64 off) 8 x →
        (Sym.load r off 8).eval env = BitVec.ofNat 64 x := fun r off x _ h ↦ by
    simp only [Sym.eval]
    rw [load_eq_wordOf]
    exact congrArg (BitVec.ofNat 64) h.2
  have h0 : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  have hview : viewS.eval env = v := by
    rw [viewS, hword 0 8 v.toNat v.isLt (by rw [hb0]; exact hv), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hclo : fS.eval env = f := by
    rw [fS, hword 0 0 f.toNat f.isLt (by rw [hb0, h0]; exact hf), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hwidth : wS.eval env = BitVec.ofNat 64 w := hword 1 8 w hw64 (by rw [hb1]; exact hw)
  have hlen : nS.eval env = BitVec.ofNat 64 n := hword 1 16 n hn64 (by rw [hb1]; exact hn)
  have hbase : baseS.eval env = base := by
    rw [baseS, hword 1 0 base.toNat base.isLt (by rw [hb1, h0]; exact hb), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hm : Match env headS m := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg m .r9 = env.base 0 + BitVec.ofInt 64 0
      rw [hr9, hb0, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    · show viewS.eval env = env.base 1 + BitVec.ofInt 64 0
      rw [hview, hb1, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  have hw0' : BitVec.ofNat 64 w ≠ 0#64 := fun h ↦ by
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw64] at this
    omega
  -- `b4`: the width is not zero.
  refine exec_atIn hS.b4 h4.run hwf hin (fun _ h ↦ by rw [h4_exit] at h; cases h) rfl hm
    fun s4 hm4 hp4 ↦ ?_
  rw [h4_exit] at hp4
  have hp4' := pc_cond_false hp4 (by
    simp only [SBool.eval, Sym.eval, hwidth, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      BitVec.and_self, beq_eq_false_iff_ne]
    exact hw0')
  rw [Nat.add_assoc, b4_next] at hp4'
  -- `b5`: `n` and `w` below `2 ^ 32` or not.
  refine exec_atIn hS.b5 h5.run hwf hin (fun _ h ↦ by rw [h5_exit] at h; cases h) hp4' hm4
    fun s5 hm5 hp5 ↦ ?_
  rw [h5_exit] at hp5
  have hc5 : (SBool.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 nS wS) (.lit 32)) (.lit 0)).eval env =
      decide (n < 2 ^ 32 ∧ w < 2 ^ 32) := by
    simp only [SBool.eval, Sym.eval, hlen, hwidth]
    exact shr_or_eq_zero hn64 hw64
  have hregs : ∀ r, env.regs r = reg m r := fun _ ↦ rfl
  have hrsi' : env.regs .rsi = BitVec.ofNat 64 t := hrsi
  have hr9e : (Sym.ptr 0 0).eval env = reg m .r9 := by
    simp only [Sym.eval, hb0]
    rw [hr9, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  have hv0 : env.vars 0 = BitVec.ofNat 64 (n / w) := rfl
  have hv1 : env.vars 1 = BitVec.ofNat 64 (n % w) := rfl
  have hcnt : (n + w - 1) / w < 2 ^ 64 := by
    rw [ceil_eq hw0]
    rcases Nat.lt_or_ge 1 w with h | h
    · rcases Nat.eq_zero_or_pos n with hn0 | hn0
      · subst hn0
        simp
      · have := Nat.div_lt_self hn0 h
        split <;> omega
    · have : w = 1 := by omega
      subst this
      simp only [Nat.mod_one, Nat.div_one, ↓reduceIte, Nat.add_zero]
      exact hn64
  have hlt : (SBool.cmp .ult .W64 (.reg .rsi) cntS).eval env = true := by
    simp only [SBool.eval, Sym.eval, cntS, hrsi', hv0, hv1]
    rw [cnt_apply hn64 hw0, ult_ofNat (by omega) hcnt]
    exact decide_eq_true ht
  by_cases h32 : n < 2 ^ 32 ∧ w < 2 ^ 32
  · -- The 32-bit `div` (`L4`, `b9`).
    have hp5' := pc_cond_true hp5 (by rw [hc5]; exact decide_eq_true h32)
    rw [hS.l4] at hp5'
    refine exec_atIn (hS.b9.slice' 0 3 (by decide)) h9a.run hwf hin
      (fun _ h ↦ by rw [h9a_regs.1] at h; cases h) (by rw [hp5', Nat.add_zero]) hm5
      fun s9 hm9 hp9 ↦ ?_
    rw [h9a_regs.1] at hp9
    simp only [PcOk, show (slice b9 0 3).length = 3 by decide, Nat.add_zero] at hp9
    obtain ⟨d9, pc9⟩ := s9
    simp only at hp9 hm9
    subst hp9
    obtain ⟨-, hrax, hrdx, hr10⟩ := h9a_regs
    have hrax' := hm9.regs .rax _ hrax
    have hr10' := hm9.regs .r10 _ hr10
    simp only [Sym.eval, hlen, hwidth] at hrax' hr10'
    obtain ⟨hq, hrm⟩ := div32_apply n w h32.1 h32.2
    refine Eventually.bindR (step_divAcc (Or.inl rfl) (r := .r10) (i := 0) (j := 1)
      (by have h := hS.b9.slice' 3 1 (by decide)
          rwa [show slice b9 3 1 = [divDir .W32 .r10] by decide +kernel] at h)
      hm9 (by rw [hm9.regs .rdx _ hrdx]; rfl) (by
        rw [hr10']
        intro h
        have := congrArg BitVec.toNat h
        simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits] at this
        change w % 2 ^ 64 % 2 ^ 32 = 0 at this
        have := h32.2
        omega)
      (by rw [hv0, hrax', hr10', hq]) (by rw [hv1, hrax', hr10', hrm])) fun s hs ↦ ?_
    obtain ⟨hps, hms⟩ := hs
    refine exec_atIn (hS.b9.slice' 4 4 (by decide)) h9b.run hwf hin
      (fun _ h ↦ by rw [h9b_exit] at h; cases h) (by rw [hps]) hms fun s' hm' hp' ↦ ?_
    rw [h9b_exit] at hp'
    have hp9 := pc_cond_true hp' hlt
    rw [hS.l9] at hp9
    exact tail hS hwf hin h7b.run h7b_out hp9 hm' rfl hregs hr9e hrsi' hwidth hlen hbase hclo hn64
      hw64 hwt
  · -- The 64-bit `div` (`b6`).
    have hp5' := pc_cond_false hp5 (by rw [hc5]; exact decide_eq_false h32)
    rw [Nat.add_assoc, b5_next] at hp5'
    refine exec_atIn (hS.b6.slice' 0 2 (by decide)) h6a.run hwf hin
      (fun _ h ↦ by rw [h6a_regs.1] at h; cases h) (by rw [hp5', Nat.add_zero]) hm5
      fun s6 hm6 hp6 ↦ ?_
    rw [h6a_regs.1] at hp6
    simp only [PcOk, show (slice b6 0 2).length = 2 by decide, Nat.add_zero] at hp6
    obtain ⟨d6, pc6⟩ := s6
    simp only at hp6 hm6
    subst hp6
    obtain ⟨-, hrax, hrdx, hr10⟩ := h6a_regs
    have hrax' := hm6.regs .rax _ hrax
    have hr10' := hm6.regs .r10 _ hr10
    simp only [hlen, hwidth] at hrax' hr10'
    obtain ⟨hq, hrm⟩ := div64_apply n w hn64 hw64
    refine Eventually.bindR (step_divAcc (Or.inr rfl) (r := .r10) (i := 0) (j := 1)
      (by have h := hS.b6.slice' 2 1 (by decide)
          rwa [show slice b6 2 1 = [divDir .W64 .r10] by decide +kernel] at h)
      hm6 (by rw [hm6.regs .rdx _ hrdx]; rfl) (by rw [hr10']; exact hw0')
      (by rw [hv0, hrax', hr10', hq]) (by rw [hv1, hrax', hr10', hrm])) fun s hs ↦ ?_
    obtain ⟨hps, hms⟩ := hs
    refine exec_atIn (hS.b6.slice' 3 4 (by decide)) h6b.run hwf hin
      (fun _ h ↦ by rw [h6b_exit] at h; cases h) (by rw [hps]) hms fun s' hm' hp' ↦ ?_
    rw [h6b_exit] at hp'
    have hp7 := pc_cond_false hp' (by simp only [SBool.eval] at hlt ⊢; rw [hlt]; rfl)
    rw [show (slice b6 3 4).length = 4 by decide, Nat.add_assoc, Nat.add_assoc,
      show 3 + 4 = b6.length by decide, b6_next] at hp7
    exact tail hS hwf hin h7a.run h7a_out hp7 hm' rfl hregs hr9e hrsi' hwidth hlen hbase hclo hn64
      hw64 hwt

end

end ProverX64V3Clmul.Pool.FillEq
