module

public import ProverX64V3Clmul.Pool.Leaves.BlockProd
public import ProverX64V3Clmul.Pool.Leaves.PadLoop

/-!
# `build_leaves`' trampoline: a block's paddings

The products' slots from `live / 4` (`live / 16`) to `len / 4` (`len / 16`) set to `F192::ONE`
(`fillOnes`): `prod2_step` (the fours') and `ones4_step` (the sixteens'), each the cut after the
products, the padding's loop (`padLoop_spec`) when it has slots, and the cut after it.

The code's numbers in 32 bits (`shr32_ofNat`, `trunc32_ofNat`, `and32_m8`, `shl_ofNat`), each by
`toNat`, never by evaluating a literal.
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Sym.Lin ProverAsm.Runtime
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Callees
open ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0
open ProverAsm.Model.Bus.Leaves (Levels Stages LeafBlock fillOnes)
open LeanVM.Parameters (E)

public section

/-! ## 32-bit arithmetic -/

theorem shiftCount32_lit {k : Nat} (hk : k < 32) : shiftCount .W32 (BitVec.ofNat 64 k) = k := by
  unfold shiftCount shiftMask
  rw [toNat_low]
  show (BitVec.ofNat 64 k).toNat % 2 ^ 8 &&& 0x1f = k
  rw [BitVec.toNat_ofNat, show (0x1f : Nat) = 2 ^ 5 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem shr32_ofNat {a k : Nat} (ha : a < 2 ^ 32) (hk : k < 32) :
    BinOp.apply .shr .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 k) = BitVec.ofNat 64 (a / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have hd : a / 2 ^ k ≤ a := Nat.div_le_self _ _
  have hl : (low .W32 (BitVec.ofNat 64 a)).toNat = a := by
    rw [toNat_low, BitVec.toNat_ofNat, show Width.W32.bits = 32 from rfl, Nat.mod_eq_of_lt (a := a) (by omega),
      Nat.mod_eq_of_lt ha]
  simp only [BinOp.apply, toNat_ext, shiftCount32_lit hk, BitVec.toNat_ofNat]
  rw [show ((low .W32 (BitVec.ofNat 64 a)).ushiftRight k).toNat = (low .W32 (BitVec.ofNat 64 a)).toNat >>> k
    from BitVec.toNat_ushiftRight _ _, hl, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (a := a / 2 ^ k) (by omega)]

theorem trunc32_ofNat {a : Nat} (ha : a < 2 ^ 32) :
    UnOp.apply .trunc .W32 (BitVec.ofNat 64 a) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, toNat_ext, toNat_low, BitVec.toNat_ofNat]
  rw [show Width.W32.bits = 32 from rfl, Nat.mod_eq_of_lt (a := a) (by omega), Nat.mod_eq_of_lt ha]

theorem and32_m8 {a : Nat} (ha : a < 2 ^ 32) :
    BinOp.apply .and .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 18446744073709551608) =
      BitVec.ofNat 64 (a / 8 * 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, toNat_ext, BitVec.toNat_and, toNat_low, BitVec.toNat_ofNat]
  rw [show Width.W32.bits = 32 from rfl, Nat.mod_eq_of_lt (a := a) (by omega), Nat.mod_eq_of_lt ha,
    show 18446744073709551608 % 2 ^ 64 % 2 ^ 32 = 2 ^ 3 * (2 ^ 29 - 1) from rfl,
    nat_and_low (a := 3) (k := 29) ha]
  omega

theorem shl_ofNat {a k : Nat} (h : a * 2 ^ k < 2 ^ 64) (hk : k < 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 k) = BitVec.ofNat 64 (a * 2 ^ k) := by
  rw [shl_apply _ hk]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (a := a) (by
      have : a ≤ a * 2 ^ k := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)
      omega)]

/-- `x + 2 x`. -/
theorem m3_eval (a : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 2)) =
      BitVec.ofNat 64 (3 * a) := by
  rw [mul_ofNat, add_ofNat]; congr 1; omega

/-- **`24 · (len / 4)`**, the fours' end: `m24 len4S`. -/
theorem m24len4_eval [Kraken.Labels] {env : Env} {L : Nat} (h33 : env.vars 33 = BitVec.ofNat 64 L) (hL : L ≤ 2048) :
    (m24 len4S).eval env = BitVec.ofNat 64 (24 * (L / 4)) := by
  show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 (env.vars 33))
    (BitVec.ofNat 64 2)) (BitVec.ofNat 64 8)) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (BinOp.apply .shr .W32
    (UnOp.apply .trunc .W32 (env.vars 33)) (BitVec.ofNat 64 2)) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = _
  rw [h33, trunc32_ofNat (by omega), shr32_ofNat (by omega) (by decide), mul_ofNat, m3_eval]
  congr 1; omega

/-- **`24 · (len / 16)`**, the sixteens' end: `m24w len16S`. -/
theorem m24wlen16_eval [Kraken.Labels] {env : Env} {L : Nat} (h33 : env.vars 33 = BitVec.ofNat 64 L)
    (hL : L ≤ 2048) : (m24w len16S).eval env = BitVec.ofNat 64 (24 * (L / 16)) := by
  show BinOp.apply .add .W64 (UnOp.apply .trunc .W32 (BinOp.apply .mul .W64 (BinOp.apply .shr .W32
    (UnOp.apply .trunc .W32 (env.vars 33)) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 8)))
    (BinOp.apply .mul .W64 (UnOp.apply .trunc .W32 (BinOp.apply .mul .W64 (BinOp.apply .shr .W32
    (UnOp.apply .trunc .W32 (env.vars 33)) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 2)) = _
  rw [h33, trunc32_ofNat (by omega), shr32_ofNat (by omega) (by decide), mul_ofNat,
    trunc32_ofNat (by omega), m3_eval]
  congr 1; omega

/-- `len / 4 = live / 4` as the code tests it. -/
theorem eq4_eval [Kraken.Labels] {env : Env} {L V : Nat} (h33 : env.vars 33 = BitVec.ofNat 64 L)
    (h44 : env.vars 44 = BitVec.ofNat 64 V) (hL : L ≤ 2048) (hV : V ≤ L) :
    (SBool.cmp .eq .W64 (.bin .shr .W32 (.un .trunc .W32 (.var 33)) (.lit 2)) (.bin .shr .W64 (.var 44) (.lit 2))).eval env =
      decide (L / 4 = V / 4) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 (env.vars 33)) (BitVec.ofNat 64 2))
    (BinOp.apply .shr .W64 (env.vars 44) (BitVec.ofNat 64 2)) = _
  rw [h33, h44, trunc32_ofNat (by omega), shr32_ofNat (by omega) (by decide), shr_ofNat (by omega) (by decide),
    eq_ofNat' (by omega) (by omega)]
  rfl

/-- `len / 16 = live / 16` as the code tests it. -/
theorem eq16_eval [Kraken.Labels] {env : Env} {L V : Nat} (h33 : env.vars 33 = BitVec.ofNat 64 L)
    (h44 : env.vars 44 = BitVec.ofNat 64 V) (hL : L ≤ 2048) (hV : V ≤ L) :
    (SBool.cmp .eq .W64 (.bin .shr .W32 (.un .trunc .W32 (.var 33)) (.lit 4)) (.bin .shr .W64 (.var 44) (.lit 4))).eval env =
      decide (L / 16 = V / 16) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 (env.vars 33)) (BitVec.ofNat 64 4))
    (BinOp.apply .shr .W64 (env.vars 44) (BitVec.ofNat 64 4)) = _
  rw [h33, h44, trunc32_ofNat (by omega), shr32_ofNat (by omega) (by decide), shr_ofNat (by omega) (by decide),
    eq_ofNat' (by omega) (by omega)]
  rfl

/-- **`live` as the paddings recompute it.** -/
theorem live2_eval [Kraken.Labels] {env : Env} {rows z R : Nat} (h46 : env.vars 46 = BitVec.ofNat 64 rows)
    (h29 : env.vars 29 = BitVec.ofNat 64 z) (h34 : env.vars 34 = BitVec.ofNat 64 R) (hr : rows + 15 < 2 ^ 64)
    (hz : z < 2 ^ 64) (hR : R < 2 ^ 64) :
    live2S.eval env = BitVec.ofNat 64 (min (ProverAsm.Model.Bus.Leaves.roundUp16 (rows - z)) (min 2048 R)) := by
  have hA : (Sym.bin .and .W64 (.bin .add .W64 (.lit 15) (.ite (.not (.cmp .ult .W64 (.var 46) (.var 29)))
      (.bin .sub .W64 (.var 46) (.var 29)) (.lit 0))) (.lit 18446744073709551600)).eval env =
      BitVec.ofNat 64 (ProverAsm.Model.Bus.Leaves.roundUp16 (rows - z)) := by
    show BinOp.apply .and .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 15)
      (if !(CmpOp.apply .ult .W64 (env.vars 46) (env.vars 29)) then
        BinOp.apply .sub .W64 (env.vars 46) (env.vars 29) else BitVec.ofNat 64 0))
      (BitVec.ofNat 64 18446744073709551600) = _
    rw [h46, h29, ult_ofNat' (by omega) hz]
    have hd : (if !(decide (rows < z)) then BinOp.apply .sub .W64 (BitVec.ofNat 64 rows) (BitVec.ofNat 64 z)
        else BitVec.ofNat 64 0) = BitVec.ofNat 64 (rows - z) := by
      by_cases h : rows < z
      · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; congr 1; omega
      · simp only [h, decide_false, Bool.not_false, ↓reduceIte]; exact sub_ofNat (by omega) (by omega)
    rw [hd, add_ofNat, and_mask16 (by omega), ProverAsm.Model.Bus.Leaves.roundUp16, Nat.add_comm 15]
  generalize hU : ProverAsm.Model.Bus.Leaves.roundUp16 (rows - z) = U at hA
  have hU' : U < 2 ^ 64 := by rw [← hU]; unfold ProverAsm.Model.Bus.Leaves.roundUp16; omega
  have hX : (Sym.ite (.not (.cmp .ult .W64 (Sym.bin .and .W64 (.bin .add .W64 (.lit 15) (.ite (.not (.cmp .ult .W64
      (.var 46) (.var 29))) (.bin .sub .W64 (.var 46) (.var 29)) (.lit 0))) (.lit 18446744073709551600)) (.var 34)))
      (.var 34) (Sym.bin .and .W64 (.bin .add .W64 (.lit 15) (.ite (.not (.cmp .ult .W64 (.var 46) (.var 29)))
      (.bin .sub .W64 (.var 46) (.var 29)) (.lit 0))) (.lit 18446744073709551600))).eval env =
      BitVec.ofNat 64 (min U R) := by
    show (if !(CmpOp.apply .ult .W64 (Sym.eval env _) (env.vars 34)) then env.vars 34 else Sym.eval env _) = _
    rw [hA, h34, ult_ofNat' hU' hR]
    by_cases h : U < R
    · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; congr 1; omega
    · simp only [h, decide_false, Bool.not_false, ↓reduceIte]; congr 1; omega
  show (if !(CmpOp.apply .ult .W64 (Sym.eval env _) (BitVec.ofNat 64 2048)) then BitVec.ofNat 64 2048
    else Sym.eval env _) = _
  rw [hX, ult_ofNat' (by omega) (by decide)]
  by_cases h : min U R < 2048
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; congr 1; omega
  · simp only [h, decide_false, Bool.not_false, ↓reduceIte]; congr 1; omega

theorem pad4S_eval [Kraken.Labels] {env : Env} {V : Nat} (h : live2S.eval env = BitVec.ofNat 64 V) (hV : V ≤ 2048) :
    pad4S.eval env = BitVec.ofNat 64 (24 * (V / 4)) := by
  show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BinOp.apply .shr .W32 (live2S.eval env) (BitVec.ofNat 64 2))
    (BitVec.ofNat 64 3)) (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BinOp.apply .shr .W32 (live2S.eval env)
    (BitVec.ofNat 64 2)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2)) = _
  rw [h, shr32_ofNat (by omega) (by decide), shl_ofNat (by omega) (by decide), m3_eval]
  congr 1; omega

theorem pad16S_eval [Kraken.Labels] {env : Env} {V : Nat} (h : live2S.eval env = BitVec.ofNat 64 V) (hV : V ≤ 2048) :
    pad16S.eval env = BitVec.ofNat 64 (24 * (V / 16)) := by
  show BinOp.apply .add .W64 (BinOp.apply .and .W32 (BinOp.apply .shr .W32 (live2S.eval env) (BitVec.ofNat 64 1))
    (BitVec.ofNat 64 18446744073709551608)) (BinOp.apply .mul .W64 (BinOp.apply .and .W32 (BinOp.apply .shr .W32
    (live2S.eval env) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 18446744073709551608)) (BitVec.ofNat 64 2)) = _
  rw [h, shr32_ofNat (by omega) (by decide), and32_m8 (by omega), m3_eval]
  congr 1; omega

end

/-! ## A padding's run -/

public section

section
variable [Host] {k : Nat} {x : Ctx}

omit [Host] in
theorem padSlot_eq (P : PadLoop) {so o : Nat} (h : P.o0 + 8 = so) :
    padSlot P (x.fb + 8#64) o = off x.fb (so + o) := by
  unfold padSlot
  rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, off]
  congr 2; omega

/-- **A padding's run** from its cut `A` (RSP the frame's word `8`, RAX the first slot's offset `o`,
the bound's register `E`, slots `so + o ..< so + E` of the frame) to the cut `B` after it: every
slot `F192::ONE`, memory changed only there, the registers but RAX kept. -/
theorem Ok.padRun (hp : Placed code k) (hx : Ok x) {P : PadLoop} (hP : P.Ok) (hw : P.Walk)
    {A B : Cut2} {PA PB : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH A PA g st (rtRel x.σ0.own)) (hAi : A.i = P.head) (hBi : B.i = P.out)
    {so o E : Nat} (hso : P.o0 + 8 = so) (hrsp : st.data.regs.get64 .rsp = x.fb + 8#64)
    (hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 o) (hbnd : st.data.regs.get64 P.bnd = BitVec.ofNat 64 E)
    (hoE : o + 24 ≤ E) (hmod : (E - o) % 24 = 0) (hfit : so + E ≤ fsz)
    (hr : x.y.ReadsAt st.data.dmem) (hk0 : KeptRel (rtRel x.σ0.own) x.m0.dmem st.data.dmem)
    (hcont : ∀ st' : MachineState, st'.pc = Host.addrOf (k + B.i) →
      (∀ i < E - o, st'.data.dmem.get? (off x.fb (so + o) + BitVec.ofNat 64 i) = some (oneByte (i % 24))) →
      SameOutside st.data.dmem st'.data.dmem (InRange (off x.fb (so + o)) (E - o)) →
      Kept st.data.dmem st'.data.dmem → (∀ r, r ≠ .rax → st'.data.regs.get64 r = st.data.regs.get64 r) →
      st'.data.df = st.data.df → At2 k x.m0 fsz x.Out NoH B PB g st' (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (At2 k x.m0 fsz x.Out NoH B PB g · (rtRel x.σ0.own)) st := by
  have hf : fsz = 64752 := rfl
  have hnw := hx.frameNoWrap
  unfold NoWrap at hnw
  have hlt : E < 2 ^ 64 := by omega
  have hslot := padSlot_eq (x := x) P hso (o := o)
  have hhead : PadHead P (x.fb + 8#64) E o st.data := by
    refine ⟨hrsp, hrax, hbnd, hoE, hmod, hlt, ?_, ?_, fun i hi ↦ ?_, ?_, ?_⟩
    · rw [hslot]; exact fun i hi ↦ hx.stackKept hk0 ((hx.framePart (o := so + o) (n := E - o) (by omega)).2.2 i hi)
    · rw [hslot]; exact (hx.framePart (o := so + o) (n := E - o) (by omega)).1
    · have := R.one hr i (by rw [one_toBytes]; simp; exact hi)
      rw [show oneA = addrOf ProverAsm.Contract.Bus.BalanceCallees.oneLabel from rfl, this]
      simp [one_toBytes]
    · exact hx.inv.2.2.2.2.2.1
    · rw [hslot]
      have := (hx.framePart (o := so + o) (n := E - o) (by omega)).1
      unfold NoWrap at this
      refine ProverAsm.Runtime.LibcWitness.apart_of_disjoint this hx.inv.2.2.2.2.2.1 (by decide)
        fun i hi j hj e ↦ ?_
      have hin := hx.oneIn hj
      have hs := (hx.framePart (o := so + o) (n := E - o) (by omega)).2.2 i (by omega)
      rw [e] at hs
      exact (hx.inputOff hin).2.1 hs
  obtain ⟨d, pc⟩ := st
  simp only at hrsp
  have hpc := hA.pc
  simp only at hpc
  rw [hAi] at hpc
  subst hpc
  exact (padLoop_spec hp hP hw ((E - o) / 24 - 1) (by omega) hhead).mono
    fun st' ⟨hpc', hb, hs, hk, hK⟩ ↦ hcont st' (by rw [hBi]; exact hpc')
      (fun i hi ↦ by rw [← hslot]; exact hb i hi) (by rw [← hslot]; exact hs) hk hK.1 hK.2

end

end

end ProverX64V3Clmul.Pool.Leaves
