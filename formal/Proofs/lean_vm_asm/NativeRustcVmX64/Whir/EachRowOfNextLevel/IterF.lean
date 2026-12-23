module

public import NativeRustcVmX64.Whir.EachRowOfNextLevel.IterC
public import NativeRustcVmX64.Whir.EachRowOfNextLevel.Entry

/-! Accumulate the folded row and advance the weight in the pinned continuing-row loop. -/
namespace NativeRustcVmX64.Whir.EachRowOfNextLevel

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVmX64.Vm.EachRowOfNextLevel
open NativeRustcVmX64.Bus.Gkr (at_pc)
open NativeRustcVm (EWAt)
open NativeRustcVmX64.Arrays (ewAt_of_writes eval_xor eval_add ewArg_xor not_inRange_of_apart)

set_option linter.concreteInstances false

public section

variable [Host] {a : NativeRustcVm.Region} {q : BitVec 64} {rows : RowsW} {m0 : MachineData} {k : Nat}

private theorem keep_fixed_call {d d' : MachineData} (c : Ctx a q rows m0)
    (hs : SameOutside d.dmem d'.dmem (EachRow.Hit m0 F N 16 40)) (h : Fixed m0 d) : Fixed m0 d' :=
  keepFixed (fun ho hn hb ↦ EachRow.keep_frame c.geo (by native_decide) (by native_decide) hs
    (by omega) (.inr ⟨ho, by change _ ≤ 2240; omega⟩) hb) h

omit [Host] in
private theorem ew_arg {d : MachineData} {p : BitVec 64} {s : Nat}
    (h : WhirIn d p 24 s) : EWArgOk d p s := ⟨h.1.1, h.1.2, h.2⟩

/-- Both multiplies use the same local destination and preserve the fixed locals and accumulators. -/
private theorem mul_local (c : Ctx a q rows m0)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} {ret : Int64} (hpc : st.pc = Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel)
    (hr : retOf st.data = ret) (fr : FR m0 0 st.data) (fx : Fixed m0 st.data)
    {acc : EW × EW} (vals : Acc m0 st.data acc)
    (hd : reg st.data .rdi = loc m0 16) (hx : reg st.data .rsi = pow m0)
    {p : BitVec 64} {x : EW} (hy : reg st.data .rdx = p) (hyIn : WhirIn st.data p 24 ewMulStack)
    (hyAt : EWAt st.data.dmem p x) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = ret → FR m0 8 st'.data → Fixed m0 st'.data → Acc m0 st'.data acc →
      EWAt st'.data.dmem (loc m0 16) (acc.2 * x) → Saved st.data st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hf : F + ewMulStack ≤ N := by native_decide
  have pre : EWMulPre st.data := by
    refine ⟨fr.stackOk c.geo hf, ?_, ?_, ?_⟩
    · rw [hd]; exact ew_arg (fr.whirIn_frame c.geo (o := 16) (c := 24) (by native_decide) (by native_decide) hf)
    · rw [hx]; exact ew_arg (fr.whirIn_input c.geo c.vin hf)
    · rw [hy]; exact ew_arg hyIn
  have hcall : PcOk (Env.ofMachine st.data [] (fun _ ↦ 0) ret.toBitVec)
      (.call NativeRustcVmX64.Vm.EWMul.entryLabel) ret st := ⟨hpc, hr⟩
  refine call_then hcall hmul pre fun st' pc sp post ↦ ?_
  obtain ⟨hval, hm, hsv⟩ := post
  rw [hd, hx, hy, NativeRustcVm.ewOf_of_ewAt vals.power, NativeRustcVm.ewOf_of_ewAt hyAt] at hval
  rw [hd] at hm
  obtain ⟨fr', hs⟩ := stepCall c (lo := 16) (hi := 40) (by native_decide) (by native_decide) fr hf sp hsv hm
  exact cont st' pc fr' (keep_fixed_call c hs fx) (keep_acc c (by native_decide) (by native_decide) hs vals) hval hsv

/-- The stores that update either accumulator, and an optional outgoing return address. -/
private theorem output_changes {d d' : MachineData} {x : BitVec 64} {ret : BitVec 64} {S : SState} {s : Nat}
    (wf : (envAt m0 d [(x, 24)] ret).WF) (hm : Match (envAt m0 d [(x, 24)] ret) S d')
    (hs : s ≤ 8) (h : writes S [(0, 0, s), (1, 0, 24)]) :
    SameOutside d.dmem d'.dmem (fun p ↦ InRange (fb m0) s p ∨ InRange x 24 p) := by
  intro p hp
  apply hm.get?_mem0 wf
  rintro ⟨w, hw, b, n, hb, h1, h2⟩
  obtain ⟨iv, hiv, hr, _, hlen⟩ := h w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv
  rcases hiv with rfl | rfl
  · change w.r = 0 at hr
    rw [hr] at hb
    have hb' : (fb m0, frameBytes) = (b, n) := Option.some.inj hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb'
    apply hp (.inl ?_)
    have hn : (fb m0).toNat + frameBytes ≤ 2 ^ 64 := wf.noWrap 0 _ _ rfl
    rw [Sym.inRange_iff (by change _ + 2240 ≤ _ at hn; omega)]
    change w.off + w.n ≤ s at hlen
    omega
  · change w.r = 1 at hr
    rw [hr] at hb
    have hb' : (x, 24) = (b, n) := Option.some.inj hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb'
    apply hp (.inr ?_)
    rw [Sym.inRange_iff (wf.noWrap 1 x 24 rfl)]
    change w.off + w.n ≤ 24 at hlen
    omega

private theorem call_slot_stack (c : Ctx a q rows m0) {s : Nat} (hs : s ≤ 8) {p : BitVec 64}
    (h : InRange (fb m0) s p) : InRange (stackBelow m0 N) N p := by
  have hf := c.geo.le
  have h8 := c.geo.f8
  have hsp := c.geo.sp
  have htop := c.geo.top
  rw [Sym.inRange_iff (by rw [c.geo.base]; omega), c.geo.base] at h
  rw [c.geo.stack_iff]
  omega

private theorem step_output (c : Ctx a q rows m0) {d d' : MachineData} {o s : Nat} {x : BitVec 64}
    {ret : BitVec 64} {S : SState} (fr : FR m0 8 d) (fx : Fixed m0 d)
    (wf : (envAt m0 d [(x, 24)] ret).WF) (hm : Match (envAt m0 d [(x, 24)] ret) S d')
    (mid : MidOk F o slots S = true) (hle : s ≤ 8) (h : writes S [(0, 0, s), (1, 0, 24)])
    (hx : ∀ p, InRange x 24 p → outs m0 p) :
    FR m0 o d' ∧ Fixed m0 d' ∧
      SameOutside d.dmem d'.dmem (fun p ↦ InRange (fb m0) s p ∨ InRange x 24 p) := by
  have hs := output_changes wf hm hle h
  have hframe {i : Nat} (hi : 8 ≤ i) (ht : i < frameBytes) :
      ¬(InRange (fb m0) s (loc m0 i) ∨ InRange x 24 (loc m0 i)) := by
    intro hp
    rcases hp with hp | hp
    · have htop := c.geo.top
      have hF := c.geo.le
      rw [Sym.inRange_iff (by rw [c.geo.base]; omega), c.geo.base, c.geo.addr (o := i) ht] at hp
      omega
    · exact frameNotOut c ht (hx _ hp)
  refine ⟨fr.stepR (mid_rsp hm mid) (hm.kept wf) hs (fun p hp ↦ hp.elim
    (fun h ↦ .inl (call_slot_stack c hle h)) (fun h ↦ .inr (hx p h))) ?_,
    keepFixed (fun ho hn hb ↦ EachRow.keep_frameR hs (fun i hi ↦ hframe (by omega) (by change _ < 2240; omega)) hb) fx, hs⟩
  intro p hp i hi
  obtain ⟨hl, hh⟩ := slot_bounds p hp
  exact hframe (by omega) (by change p.1 + 8 ≤ 2224 at hh; change _ < 2240; omega)

private theorem keep_other (c : Ctx a q rows m0) {d d' : MachineData} {dst src : BitVec 64} {x : EW}
    {s : Nat} (hle : s ≤ 8)
    (hs : SameOutside d.dmem d'.dmem (fun p ↦ InRange (fb m0) s p ∨ InRange dst 24 p))
    (hsrc : WhirIn m0 src 24 N) (hdst : NativeRustcVm.NoWrap dst 24) (hap : Apart src 24 dst 24)
    (h : EWAt d.dmem src x) : EWAt d'.dmem src x := by
  refine NativeRustcVm.BytesAt.of_sameOutside h hs fun i hi hh ↦ ?_
  rw [NativeRustcVm.length_ewBytes] at hi
  rcases hh with hh | hh
  · have hs' := call_slot_stack c hle hh
    have ha := hsrc.2
    unfold OffStack Apart at ha
    rw [c.geo.baseN] at ha
    have hn : src.toNat + 24 ≤ 2 ^ 64 := hsrc.1.2
    rw [c.geo.stack_iff, toNat_off (by omega)] at hs'
    omega
  · exact not_inRange_of_apart hap hsrc.1.2 hdst hi hh

private theorem lambda_at (c : Ctx a q rows m0) {o : Nat} {d : MachineData} (fr : FR m0 o d) :
    EWAt d.dmem (lam m0) (lambdaOf m0) := by
  have h := NativeRustcVm.ewAt_of_mapped c.lin.1.1
  have hs := inputSame c fr c.lin (by simp)
  exact NativeRustcVm.Transcript.bytesAt_congr h (fun i hi ↦ hs i (by rwa [NativeRustcVm.length_ewBytes] at hi))

private theorem b9_latch (hp : Placed code k) (c : Ctx a q rows m0) {j : Nat} {d : MachineData} {acc : EW × EW}
    (fr : FR m0 8 d) (fx : Fixed m0 d) (regs : Stable m0 j d) (ri : reg d .r12 = loc m0 1664)
    (re : reg d .r15 = BitVec.ofNat 64 (8 * count m0)) (hb : EWAt d.dmem (bat m0) acc.1)
    (hw : EWAt d.dmem (loc m0 16) acc.2) (pos : j < (qsOf m0).size)
    (run : remaining rows m0 0 (0, 1) = remaining rows m0 (j + 1) acc)
    (cont : ∀ d', Inv rows m0 (j + 1) d' acc →
      Eventually (step1 Host.exe) (Done rows m0) ⟨d', Host.addrOf (k + b3Offset)⟩) :
    Eventually (step1 Host.exe) (Done rows m0) ⟨d, Host.addrOf (k + b9Offset)⟩ := by
  have wf := outputWF c fr 0 (pow m0) (.inr rfl)
  have hm : Match (envAt m0 d [(pow m0, 24)]) powerS d :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨fr.match_rsp, by change reg d .r14 = pow m0 + 0#64; rw [BitVec.add_zero]; exact regs.r14, trivial⟩
      trivial trivial trivial
  refine exec_then (infix_of b9_in_code (by simp [b9]) hp) exit_b9 wf (fun _ h ↦ by cases h) hm
    fun st h pc ↦ ?_
  obtain ⟨mid, wr, kr, r14', r13', w0, w1, w2⟩ := ok_b9
  obtain ⟨fr', fx', hs⟩ := step_output c fr fx wf h mid (s := 0) (by native_decide) (fun w hmem ↦ by
    obtain ⟨i, hi, hh⟩ := wr w hmem
    exact ⟨i, by simp_all, hh⟩) (fun _ h ↦ .inr h)
  obtain ⟨hx0, hx1, hx2⟩ := NativeRustcVm.ewAt_iff.mp hw
  have hx1' : NativeRustcVm.WordAt d.dmem (loc m0 24) acc.2.c1 := by
    simpa only [off_add] using hx1
  have hx2' : NativeRustcVm.WordAt d.dmem (loc m0 32) acc.2.c2 := by
    simpa only [off_add] using hx2
  have hpw := ewAt_of_writes h (r := 1) (o := 0) rfl (by native_decide) w0 w1 w2
  rw [fixedWord hx0, fixedWord hx1', fixedWord hx2', BitVec.add_zero] at hpw
  have vals : Acc m0 st.data acc :=
    ⟨keep_other c (by native_decide) hs c.bin c.vin.1.2 c.apart hb, by simpa [ewArg] using hpw⟩
  have hNext : 8#64 + reg d .r13 = BitVec.ofNat 64 (8 * (j + 1)) := by
    rw [regs.r13, ← BitVec.ofNat_add, show 8 + 8 * j = 8 * (j + 1) by omega]
  have hsize := qs_size (m0 := m0)
  have hbound := countBytes c
  have hcond : againC.eval (envAt m0 d [(pow m0, 24)]) = !decide (count m0 = j + 1) := by
    change (!(CmpOp.apply .eq .W64 (reg d .r15) (BinOp.apply .add .W64 8#64 (reg d .r13)))) = _
    rw [show BinOp.apply .add .W64 8#64 (reg d .r13) = 8#64 + reg d .r13 by simp only [BinOp.apply, low_W64, ext_W64],
      re, hNext]
    simp only [CmpOp.apply, low_W64]
    rw [NativeRustcX64.Sym.ofNat_beq hbound (by omega)]
    simp only [show (8 * count m0 = 8 * (j + 1)) ↔ count m0 = j + 1 by omega]
  change st.pc = (if againC.eval (envAt m0 d [(pow m0, 24)]) then Labels.label label_2 else
    Host.addrOf (k + b9Offset + b9.length)) at pc
  rw [hcond] at pc
  by_cases he : count m0 = j + 1
  · have pc' : st.pc = Host.addrOf (k + b10Offset) := by simpa only [he, decide_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b9_next] using pc
    exact at_pc pc' (pass_worker hp c fr' (run.trans (remaining_end _ (by omega) _)) vals)
  · have pc' : st.pc = Host.addrOf (k + b3Offset) := by
      simpa only [he, decide_false, Bool.not_false, ↓reduceIte, hp.label label_2_at,
        show label_2Offset = b3Offset from rfl] using pc
    have hr14 := rv h r14'
    change reg st.data .r14 = pow m0 + 0#64 at hr14
    rw [BitVec.add_zero] at hr14
    have hl : LoopRegs m0 (j + 1) st.data :=
      ⟨(rv h (keeps_reg kr (r := .r12) (by simp))).trans ri,
        (rv h (keeps_reg kr (r := .r15) (by simp))).trans re,
        (rv h (keeps_reg kr (r := .rbp) (by simp))).trans regs.rbp, hr14,
        (rv h r13').trans ((eval_add _ _).trans hNext)⟩
    exact at_pc pc' (cont _ ⟨fr', fx', hl, vals, by omega, run⟩)

private theorem b8_power (hp : Placed code k) (c : Ctx a q rows m0)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {j : Nat} {d : MachineData} {acc : EW × EW} {ws : Array UInt64}
    (fr : FR m0 8 d) (fx : Fixed m0 d) (regs : Stable m0 j d) (vals : Acc m0 d acc)
    (r0 : reg d .rbx = acc.1.c0.toBitVec) (r1 : reg d .r15 = acc.1.c1.toBitVec)
    (r2 : reg d .r12 = acc.1.c2.toBitVec) (hterm : EWAt d.dmem (loc m0 16) (acc.2 * folded m0 ws))
    (pos : j < (qsOf m0).size) (run : remaining rows m0 0 (0, 1) = remaining rows m0 (j + 1) (rowStep m0 acc ws))
    (cont : ∀ d', Inv rows m0 (j + 1) d' (rowStep m0 acc ws) →
      Eventually (step1 Host.exe) (Done rows m0) ⟨d', Host.addrOf (k + b3Offset)⟩) :
    Eventually (step1 Host.exe) (Done rows m0) ⟨d, Host.addrOf (k + b8Offset)⟩ := by
  let ret := Host.addrOf (k + b8Offset + b8.length)
  have wf := outputWF c fr ret.toBitVec (bat m0) (.inl rfl)
  have hm : Match (envAt m0 d [(bat m0, 24)] ret.toBitVec) batchS d :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨fr.match_rsp, by change reg d .rbp = bat m0 + 0#64; rw [BitVec.add_zero]; exact regs.rbp, trivial⟩
      trivial trivial trivial
  refine exec_then (infix_of b8_in_code (by simp [b8]) hp) exit_b8 wf (fun _ _ ↦ rfl) hm
    fun st h pc ↦ ?_
  obtain ⟨mid, wr, kr, rbp', r15', r12', di, si, dx, w0, w1, w2⟩ := ok_b8
  obtain ⟨fr', fx', hs⟩ := step_output c fr fx wf h mid (by decide : 8 ≤ 8) wr (fun _ h ↦ .inl h)
  obtain ⟨hx0, hx1, hx2⟩ := NativeRustcVm.ewAt_iff.mp hterm
  have hx1' : NativeRustcVm.WordAt d.dmem (loc m0 24) (acc.2 * folded m0 ws).c1 := by
    simpa only [off_add] using hx1
  have hx2' : NativeRustcVm.WordAt d.dmem (loc m0 32) (acc.2 * folded m0 ws).c2 := by
    simpa only [off_add] using hx2
  have ha := ewAt_of_writes h (r := 1) (o := 0) rfl (by native_decide) w0 w1 w2
  simp only [batchLimb, eval_xor] at ha
  rw [fixedWord hx0, fixedWord hx1', fixedWord hx2', ewArg_xor, BitVec.add_zero] at ha
  change EWAt st.data.dmem (bat m0) (ewArg (reg d .rbx) (reg d .r15) (reg d .r12) + _) at ha
  rw [r0, r1, r2] at ha
  have vals' : Acc m0 st.data ((rowStep m0 acc ws).1, acc.2) :=
    ⟨by simpa [ewArg, rowStep] using ha, keep_other c (by native_decide) hs c.vin c.bin.1.2 (Apart.symm' c.apart) vals.power⟩
  have hrbp := rv h rbp'
  change reg st.data .rbp = bat m0 + 0#64 at hrbp
  rw [BitVec.add_zero] at hrbp
  have regs' : Stable m0 j st.data := ⟨hrbp,
    (rv h (keeps_reg kr (r := .r14) (by simp))).trans regs.r14,
    (rv h (keeps_reg kr (r := .r13) (by simp))).trans regs.r13⟩
  have hdi : reg st.data .rdi = loc m0 16 := (rv h di).trans (EachRow.eval_ptr0 16)
  have hsi : reg st.data .rsi = pow m0 := (rv h si).trans regs.r14
  have hdx : reg st.data .rdx = lam m0 := (rv h dx).trans (fixedWord fx.lamPtr)
  have hri : reg st.data .r12 = loc m0 1664 := (rv h r12').trans (EachRow.eval_ptr0 1664)
  have hre : reg st.data .r15 = BitVec.ofNat 64 (8 * count m0) := (rv h r15').trans (fixedWord fx.endPtr)
  refine mul_local c hmul pc.1 pc.2 fr' fx' vals' hdi hsi hdx
    (fr'.whirIn_input c.geo c.lin (by native_decide)) (lambda_at c fr') (fun st' pc' fr'' fx'' ax hx sv ↦ ?_)
  have pc'' : st'.pc = Host.addrOf (k + b9Offset) := by
    simpa only [ret, Nat.add_assoc, b8_next] using pc'
  exact at_pc pc'' (b9_latch hp c (acc := rowStep m0 acc ws) fr'' fx'' (regs'.call sv) ((sv.1 .r12 rfl).trans hri)
    ((sv.1 .r15 rfl).trans hre) ax.batch hx pos run cont)

/-- Execute the two pinned cubic multiplies and the batch/power stores for one row, then either
restart at the next query or take the successful exit. -/
theorem accumulate (hp : Placed code k) (c : Ctx a q rows m0)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {j : Nat} {d : MachineData} {acc : EW × EW} {ws : Array UInt64}
    (h : AtFold rows m0 j d acc ws)
    (cont : ∀ d', Inv rows m0 (j + 1) d' (rowStep m0 acc ws) →
      Eventually (step1 Host.exe) (Done rows m0) ⟨d', Host.addrOf (k + b3Offset)⟩) :
    Eventually (step1 Host.exe) (Done rows m0) ⟨d, Host.addrOf (k + b7Offset)⟩ := by
  let ret := Host.addrOf (k + b7Offset + b7.length)
  have wf := outputWF c h.fr ret.toBitVec (bat m0) (.inl rfl)
  have hm : Match (envAt m0 d [(bat m0, 24)] ret.toBitVec) batchS d :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨h.fr.match_rsp, by change reg d .rbp = bat m0 + 0#64; rw [BitVec.add_zero]; exact h.regs.rbp, trivial⟩
      trivial trivial trivial
  refine exec_then (infix_of b7_in_code (by simp [b7]) hp) exit_b7 wf (fun _ _ ↦ rfl) hm
    fun st hs pc ↦ ?_
  obtain ⟨mid, wr, kr, rbp', rbx', r15', r12', di, si, dx⟩ := ok_b7
  obtain ⟨fr', ch⟩ := stepLocal c h.fr wf hs mid (lo := 1632) (hi := 1640) (by native_decide) (by native_decide) wr
  have fx' : Fixed m0 st.data := keepFixed
    (fun ho hn hb ↦ keep_before c (s := 40) (by native_decide) (by native_decide) (by native_decide) ch ho (by omega) hb) h.fixed
  have vals' := keep_acc c (by native_decide) (by native_decide) ch h.vals
  have x' : EWAt st.data.dmem (loc m0 1640) (folded m0 ws) :=
    EachRow.keep_frame c.geo (by native_decide) (by native_decide) ch (by native_decide)
      (.inr ⟨le_rfl, by simp only [NativeRustcVm.length_ewBytes]; decide⟩) h.value
  have hrbp := rv hs rbp'
  change reg st.data .rbp = bat m0 + 0#64 at hrbp
  rw [BitVec.add_zero] at hrbp
  have regs' : Stable m0 j st.data := ⟨hrbp,
    (rv hs (keeps_reg kr (r := .r14) (by simp))).trans h.regs.r14,
    (rv hs (keeps_reg kr (r := .r13) (by simp))).trans h.regs.r13⟩
  have hdi : reg st.data .rdi = loc m0 16 := (rv hs di).trans (EachRow.eval_ptr0 16)
  have hsi : reg st.data .rsi = pow m0 := (rv hs si).trans h.regs.r14
  have hdx : reg st.data .rdx = loc m0 1640 := (rv hs dx).trans (EachRow.eval_ptr0 1640)
  obtain ⟨hb0, hb1, hb2⟩ := NativeRustcVm.ewAt_iff.mp h.vals.batch
  have r0 : reg st.data .rbx = acc.1.c0.toBitVec := (rv hs rbx').trans (load_ofMachine (r := 1) rfl
    (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hb0))
  have r1 : reg st.data .r15 = acc.1.c1.toBitVec := (rv hs r15').trans (load_ofMachine (r := 1) rfl hb1)
  have r2 : reg st.data .r12 = acc.1.c2.toBitVec := (rv hs r12').trans (load_ofMachine (r := 1) rfl hb2)
  refine mul_local c hmul pc.1 pc.2 fr' fx' vals' hdi hsi hdx
    (fr'.whirIn_frame c.geo (by native_decide) (by native_decide) (by native_decide)) x' (fun st' pc' fr'' fx'' ax hx sv ↦ ?_)
  have pc'' : st'.pc = Host.addrOf (k + b8Offset) := by
    simpa only [ret, Nat.add_assoc, b7_next] using pc'
  exact at_pc pc'' (b8_power hp c hmul fr'' fx'' (regs'.call sv) ax
    ((sv.1 .rbx rfl).trans r0) ((sv.1 .r15 rfl).trans r1) ((sv.1 .r12 rfl).trans r2) hx h.pos h.run cont)

end
end NativeRustcVmX64.Whir.EachRowOfNextLevel
