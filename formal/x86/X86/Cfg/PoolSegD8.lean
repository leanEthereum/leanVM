module

public import X86.Cfg.PoolSegD5

/-!
# The dispatcher's segments: the claim's batch (the divisions)

After `counter`'s load the dispatcher computes the batch `batch (n - ctr) (4T)`: `r = n - ctr`, `r / 4T` by `divl` when
`r` and `4T` fit 32 bits (154), else `divq` (133), capped at 4096, 1 when `4T > r`. `div133`/`div154`: the division
(`step_divI`) then the walk to the claim (`wD134`/`wD155`).
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool X86.Code.F.Stable_parallel_dispatch_b14088d6

@[expose] public section

/-- `cmpq %rcx, %r15; cmovaq %r12, %rax`'s condition. -/
def gtC : SBool := .and (.not (.cmp .ult .W64 (.reg .r15) (.reg .rcx))) (.not (.cmp .eq .W64 (.reg .r15) (.reg .rcx)))

theorem wD134_ok : (writesWithin wD134.S0 (limD []) && wD134.S0.reg .rsp == some (.ptr 0 8) &&
    keepsR wD134.S0 [.rbx, .r13, .r14, .r15] && wD134.S0.reg .r12 == some (.lit 1) &&
    wD134.S0.reg .rax == some (.ite gtC (.lit 1) (.reg .rax)) &&
    wD134.S0.reg .rsi == some (.ite gtC (.lit 1) (.reg .rax)) &&
    writesWithin wD134.S1 (limD []) && wD134.S1.reg .rsp == some (.ptr 0 8) &&
    keepsR wD134.S1 [.rbx, .r13, .r14, .r15] && wD134.S1.reg .r12 == some (.lit 1) &&
    wD134.S1.reg .rax == some (.ite gtC (.lit 1) (.lit 4096)) &&
    wD134.S1.reg .rsi == some (.ite gtC (.lit 1) (.lit 4096))) = true := by decide +kernel

theorem wD155_ok : (writesWithin wD155.S0 (limD []) && wD155.S0.reg .rsp == some (.ptr 0 8) &&
    keepsR wD155.S0 [.rbx, .r13, .r14, .r15] && wD155.S0.reg .r12 == some (.lit 1) &&
    wD155.S0.reg .rax == some (.ite gtC (.lit 1) (.lit 4096)) &&
    wD155.S0.reg .rsi == some (.ite gtC (.lit 1) (.lit 4096)) &&
    writesWithin wD155.S1 (limD []) && wD155.S1.reg .rsp == some (.ptr 0 8) &&
    keepsR wD155.S1 [.rbx, .r13, .r14, .r15] && wD155.S1.reg .r12 == some (.lit 1) &&
    wD155.S1.reg .rax == some (.ite gtC (.lit 1) (.reg .rax)) &&
    wD155.S1.reg .rsi == some (.ite gtC (.lit 1) (.reg .rax))) = true := by decide +kernel

theorem div64_ok : (match divState .W64 .r15 (init []) with
    | some S => S.reg .rax == some (.bin .udiv .W64 (.reg .rax) (.reg .r15)) &&
        keepsR S [.rsp, .rbx, .rcx, .r12, .r13, .r14, .r15] && S.mem == []
    | none => false) = true := by decide +kernel

theorem div32_ok : (match divState .W32 .r15 (init []) with
    | some S => S.reg .rax == some (.bin .udiv .W32 (.reg .rax) (.reg .r15)) &&
        keepsR S [.rsp, .rbx, .rcx, .r12, .r13, .r14, .r15] && S.mem == []
    | none => false) = true := by decide +kernel

theorem dcode133 : code.drop 133 = divD .W64 .r15 :: code.drop 134 := by rfl

theorem dcode154 : code.drop 154 = divD .W32 .r15 :: code.drop 155 := by rfl

theorem udiv64v {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BinOp.apply .udiv .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a / b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  have h1 : a % 2 ^ 64 = a := Nat.mod_eq_of_lt ha
  have h2 : b % 2 ^ 64 = b := Nat.mod_eq_of_lt hb
  have h3 : a / b % 2 ^ 64 = a / b := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)
  simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Width.bits, h1, h2, h3]

theorem udiv32v {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BinOp.apply .udiv .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a / b) := by
  simp only [BinOp.apply, low, ext, Width.bits]
  apply BitVec.eq_of_toNat_eq
  have h1 : a % 2 ^ 64 = a := Nat.mod_eq_of_lt (by omega)
  have h2 : b % 2 ^ 64 = b := Nat.mod_eq_of_lt (by omega)
  have h3 : a % 2 ^ 32 = a := Nat.mod_eq_of_lt ha
  have h4 : b % 2 ^ 32 = b := Nat.mod_eq_of_lt hb
  have h6 : a / b % 2 ^ 64 = a / b := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
  simp only [BitVec.toNat_setWidth, BitVec.toNat_udiv, BitVec.toNat_ofNat, h1, h2, h3, h4, h6]

/-- The cap's condition and value: 1 when `4T > r`, else the walk's. -/
theorem gt_eval [Labels] {env : Sym.Env} {r f : Nat} (hr : r < 2 ^ 64) (hf : f < 2 ^ 64)
    (h15 : env.regs .r15 = BitVec.ofNat 64 f) (hcx : env.regs .rcx = BitVec.ofNat 64 r) (X : Sym) :
    (Sym.ite gtC (.lit 1) X).eval env = if r < f then BitVec.ofNat 64 1 else X.eval env := by
  simp only [gtC, Sym.eval, SBool.eval, h15, hcx, X86.Auto.cmp_ult, X86.Auto.cmp_eq]
  rw [X86.Auto.ugt_of]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hf, decide_eq_true_eq]

theorem ultlit_eval [Labels] {env : Sym.Env} {q : Nat} (hq : q < 2 ^ 64) (h : env.regs .rax = BitVec.ofNat 64 q) :
    (SBool.cmp .ult .W64 (.reg .rax) (.lit 4096)).eval env = decide (q < 4096) := by
  simp only [SBool.eval, Sym.eval, h, X86.Auto.cmp_ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]

theorem batch_of {r f q : Nat} (hq : q = r / f) {X : BitVec 64} (hX : X = BitVec.ofNat 64 (min q 4096)) :
    (if r < f then BitVec.ofNat 64 1 else X) = BitVec.ofNat 64 (batch r f) := by
  unfold batch
  by_cases h : r < f
  · simp only [h, ite_true]
  · simp only [h, ite_false, hX, hq]

variable [Host]

section
variable {c : Ctx} (hc : CtxOk c) (hp : Placed code c.kd)
include hc hp

omit hc hp in
/-- `DBase` of a state with the same RSP, memory, `%fs` and DF. -/
theorem DBase.congr {o : Nat} {v : UInt8} {s s' : MachineState} (hB : DBase c o v s) (hr : rq s' .rsp = rq s .rsp)
    (hd : s'.data.dmem = s.data.dmem) (hfs : s'.data.regs.fsBase = s.data.regs.fsBase)
    (hdf : s'.data.df = s.data.df) : DBase c o v s' := by
  refine ⟨hr.trans hB.rsp, fun k hk ↦ ?_, ?_, hfs.trans hB.fs, hdf.trans hB.df, ?_⟩
  · unfold mq; rw [hd]; exact hB.saved k hk
  · unfold mq; rw [hd]; exact hB.ret
  · unfold inTaskIs; rw [hd, hfs]; exact hB.inTask

omit hp in
/-- **The claim's site** at a leaf of `wD134`/`wD155`. -/
theorem leaf142 {s st' : MachineState} {S' : SState} {b : Nat} (hB : DBase c 0 1 s) (hj : dJob c true s)
    (hmap : Mapped s.data.dmem (dFrame c - 8#64) 152)
    (hm : letI : XHost := xhOf ‹_›; Match (dEnv c s 0) S' st'.data)
    (hpc' : st'.pc = Host.addrOf (c.kd + 142)) (hfs : st'.data.regs.fsBase = s.data.regs.fsBase)
    (hw : writesWithin S' (limD []) = true) (hrsp : S'.reg .rsp = some (.ptr 0 8))
    (hk : keepsR S' [.rbx, .r13, .r14, .r15] = true) (h12 : S'.reg .r12 = some (.lit 1))
    (hax : rq st' .rax = BitVec.ofNat 64 b) (hsi : rq st' .rsi = BitVec.ofNat 64 b) :
    dGoal c (.claim b) 142 st' := by
  letI : XHost := xhOf ‹_›
  have h := dFr_of hc
  have hf := dframe h hm (dEnv_wf h hmap 0) (by decide) hw
  exact ⟨hpc', DBase.leaf h hc.winIT hB hm hf (by decide) hfs (.inl rfl) hrsp, dJob.leaf hj hm hk, rq_lit hm h12,
    hsi, hax⟩

end

end

end X86.Conc.Rel
