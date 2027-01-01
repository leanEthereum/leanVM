module

public import NativeRustcVmX64.Top.VerifyExecution.Basic

/-!
# `verify_execution`: the blocks between the calls (x86-64)

The blocks' places and labels; between the calls the blocks run from `bodyS` (`At.env`) or
`workS` (`At.envW`, region 1 the working area). A block ending in a call (`callBlock`) reaches the
callee with `AtCall`, its writes in the frame below its offset `hi`. The failure path at
`label_12` (`fail`: `0`, the epilogue), the test after a call (`branch`: to `fail` when the callee
returned `None`), the epilogue (`exit25`).
-/

namespace NativeRustcVmX64.Top.VerifyExecution

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyExecution NativeRustcVmX64.Transcript
open NativeRustcVmX64.Top NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region)
open NativeRustcVm.Top (workAreaBytes)

/-- The environment of the blocks reading the working area. -/
public abbrev wenv [Labels] (m0 d : MachineData) (ret : BitVec 64) : Env :=
  frameEnv m0 d 128 [(reg m0 .r8, lit% workAreaBytes)] (fun _ ↦ 0) ret

public section

section
variable [Labels] {a : Region} {m0 d : MachineData}

/-- **The blocks' start** between the calls. -/
theorem At.env {o : Nat} (h : At m0 d o) (g : Geo a m0) {ret : BitVec 64} :
    (frameEnv m0 d 128 [] (fun _ ↦ 0) ret).WF ∧
      Match (frameEnv m0 d 128 [] (fun _ ↦ 0) ret) (bodyAt o) d :=
  ⟨frame_wf ⟨Mapped.keeps g.fmapped h.frame.kept, g.fnw⟩ (by simp) (List.pairwise_singleton _ _),
    match_ofMachine ⟨rfl, trivial⟩ ⟨h.frame.rsp_eval, trivial⟩ trivial trivial trivial⟩

/-- **The blocks' start** between the calls, region 1 the working area. -/
theorem At.envW (h : At m0 d) (g : Geo a m0) {ret : BitVec 64} :
    (wenv m0 d ret).WF ∧ Match (wenv m0 d ret) workS d := by
  have hF := g.F
  refine ⟨frame_wf ⟨Mapped.keeps g.fmapped h.frame.kept, g.fnw⟩
    (fun x hx ↦ by
      rw [List.mem_singleton] at hx; subst hx
      exact ⟨Mapped.keeps g.mW h.frame.kept, by show (reg m0 .r8).toNat + lit% workAreaBytes ≤ 2 ^ 64; exact g.wN⟩)
    (List.pairwise_pair.mpr (by
      unfold NativeRustcVm.Apart; dsimp only; rw [hF]; have := g.wS; omega)), ?_⟩
  exact match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.frame.rsp_eval, known_ptr rfl h.rbx, trivial⟩ trivial
    trivial trivial

omit [Labels] in
theorem wptr [Labels] {d : MachineData} {ret : BitVec 64} (c : Nat) :
    (Sym.ptr 1 (OfNat.ofNat c)).eval (wenv m0 d ret) = off (reg m0 .r8) c := by
  show (wenv m0 d ret).base 1 + BitVec.ofInt 64 ((c : Nat) : Int) = _
  rw [BitVec.ofInt_natCast]; rfl

/-- A word of the working area loaded. -/
theorem wload {d : MachineData} {ret : BitVec 64} {o : Nat} {v : UInt64}
    (h : NativeRustcVm.WordAt d.dmem (off (reg m0 .r8) o) v) :
    (wenv m0 d ret).load 1 o 8 = v.toBitVec :=
  load_ofMachine (r := 1) (b := reg m0 .r8) (n := lit% workAreaBytes) rfl h

omit [Labels] in
/-- A word of the frame loaded. -/
theorem fload {d : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} {o : Nat}
    {v : UInt64} (h : NativeRustcVm.WordAt d.dmem (off (fb m0) o) v) :
    (frameEnv m0 d 128 rest (fun _ ↦ 0) ret).load 0 o 8 = v.toBitVec :=
  load_ofMachine (r := 0) (b := fb m0) (n := 136) rfl h

/-- The caller's frame contains the arguments just written by the call block. -/
theorem AtCall.stackArg_written {c : Nat} {d0 : MachineData} {ret : BitVec 64} {S : SState}
    (h : AtCall m0 d c) (hm : Match (wenv m0 d0 ret) S d) {i : Nat} {v : Sym}
    (hi : c + (8 + 8 * i) + 8 ≤ 136)
    (hw : ∀ j < 8, findWrite 0 (c + (8 + 8 * i) + j) S.mem = some (v, j)) :
    stackArg d i = v.eval (wenv m0 d0 ret) := by
  have hv := wordAt_write (r := 0) (b := fb m0) (sz := 136) hm rfl hi hw
  unfold stackArg
  rw [h.sp, show off (fb m0) c + BitVec.ofNat 64 (8 + 8 * i) =
    off (off (fb m0) c) (8 + 8 * i) from rfl, off_off, NativeRustcVm.wordOf_of_wordAt hv]

/-- Stack arguments fitting in the frame are readable and do not wrap. -/
theorem AtCall.argsOk {c : Nat} (h : AtCall m0 d c) (g : Geo a m0)
    {i : Nat} (hi : c + 8 + 8 * i ≤ 136) : ArgsOk d i := by
  unfold ArgsOk
  refine ⟨?_, by rw [h.sp_nat g]; have := g.e8; omega⟩
  rw [h.sp, show off (fb m0) c + 8#64 = off (off (fb m0) c) 8 from rfl, off_off]
  exact mapped_off (Mapped.keeps g.fmapped h.frame.kept) hi

/-- A test block keeps `At`, the memory and the callee-saved registers. -/
theorem At.block {o : Nat} (h : At m0 d o) (g : Geo a m0)
    {d' : MachineData} {S : SState} {ret : BitVec 64}
    (hm : Match (frameEnv m0 d 128 [] (fun _ ↦ 0) ret) S d') (hk : TestOk S = true) :
    At m0 d' ∧ d'.dmem = d.dmem ∧
      ∀ r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15, .rbp], reg d' r = reg d r := by
  simp only [TestOk, Bool.and_eq_true, List.isEmpty_iff] at hk
  obtain ⟨⟨hmid, hmem⟩, hkr⟩ := hk
  have hwf := (h.env g (ret := ret)).1
  have hd := hm.dmem_eq hwf hmem
  have kr : ∀ r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15, .rbp], reg d' r = reg d r :=
    fun r hr ↦ hm.regs r (.reg r) (by simpa using List.all_eq_true.mp hkr r hr)
  exact ⟨⟨Frame.of_block h.frame hwf hm hmid slots_le, by rw [hd]; exact h.same,
    (kr .rbx (by simp)).trans h.rbx, (kr .r12 (by simp)).trans h.r12,
    (kr .r15 (by simp)).trans h.r15⟩, hd, kr⟩

end

variable [Host] {k : Nat}

theorem lbl_entry (hp : Placed code k) :
    Labels.label NativeRustcVmX64.Vm.VerifyExecution.entryLabel = Host.addrOf (k + b0Offset) :=
  hp.label entry_at
theorem lbl_12 (hp : Placed code k) : Labels.label label_12 = Host.addrOf (k + b22Offset) :=
  hp.label label_12_at
theorem lbl_13 (hp : Placed code k) : Labels.label label_13 = Host.addrOf (k + b23Offset) :=
  hp.label label_13_at

/-- **A block ending in a call** (`CallOk`): the callee reached with `AtCall`, the block's writes
in the frame below its offset `hi`. -/
theorem callBlock (hp : Placed code k) {a : Region} {m0 : MachineData} (g : Geo a m0)
    {st : MachineState} (h : At m0 st.data) {b : List Directive} {j : Nat}
    (hin : b.IsInfixAt code j) (hne : b ≠ []) {l : Label} {c hi : Nat}
    (hx : exec b workS = some (after b workS, .call l)) (hok : CallOk c hi (after b workS) = true)
    (hc : c ≤ 32) (hhi : hi ≤ 80) (hpc : st.pc = Host.addrOf (k + j)) {R : MachineState → Prop}
    (cont : ∀ st1, Match (wenv m0 st.data (Host.addrOf (k + j + b.length)).toBitVec)
        (after b workS) st1.data → AtCall m0 st1.data c →
      Keeps st.data.dmem st1.data.dmem →
      NativeRustcVm.SameOutside st.data.dmem st1.data.dmem (ChgS m0 hi 0 0) →
      PcOk (wenv m0 st.data (Host.addrOf (k + j + b.length)).toBitVec) (.call l)
        (Host.addrOf (k + j + b.length)) st1 →
      Eventually (step1 Host.exe) R st1) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hwf, hm⟩ := h.envW g (ret := (Host.addrOf (k + j + b.length)).toBitVec)
  refine exec_at (infix_of hin hne hp) hx hwf (fun _ _ ↦ rfl) hpc hm fun st1 hm1 hpc1 ↦ ?_
  simp only [CallOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hmid, hw⟩, hrbx⟩, hr12⟩, hr15⟩ := hok
  have hs1 : NativeRustcVm.SameOutside st.data.dmem st1.data.dmem
      (NativeRustcVm.InRange (fb m0) hi) :=
    sameOutside_low hwf hm1 (r := 0) rfl (by omega) fun w hw' ↦ by
      have := hw w hw'
      exact ⟨by simpa using this.1, this.2⟩
  have hs1' : NativeRustcVm.SameOutside st.data.dmem st1.data.dmem (ChgS m0 hi 0 0) :=
    hs1.mono fun q hq ↦ Or.inl (by have := g.inF0 (by omega) hq; omega)
  refine cont st1 hm1 ⟨Frame.of_block h.frame hwf hm1 hmid slots_le, hc, fun q hq ↦ ?_,
    (hm1.regs .rbx _ hrbx).trans (eval_ptr rfl), (hm1.regs .r12 _ hr12).trans h.r12,
    (hm1.regs .r15 _ hr15).trans h.r15⟩ (fun p hp ↦ hm1.kept hwf p hp) hs1' hpc1
  rw [hs1' q fun h' ↦ hq (g.writable_of (L := hi) (by omega) (Nat.zero_le _) h'.chg)]
  exact h.same q hq

/-- **The epilogue** (`b23`), RSP at offset `40`, RAX kept. -/
theorem exit25 (hp : Placed code k) {a : Region} {m0 : MachineData} (g : Geo a m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b23Offset))
    (hf : Frame m0 128 slots 40 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧
      rspOf st'.data = rspOf m0 + 8#64 ∧ reg st'.data .rax = reg st.data .rax ∧
      st'.data.dmem = st.data.dmem ∧ Saved m0 st'.data) st := by
  have hwf := frame_wf (m0 := m0) (d := st.data) (F := 128) (rest := []) (vars := fun _ ↦ 0)
    (ret := 0) ⟨Mapped.keeps g.fmapped hf.kept, g.fnw⟩ (by simp) (List.pairwise_singleton _ _)
  refine exec_at (infix_of b23_in_code (by simp [b23]) hp) exit_b23 hwf nofun hpc
    (match_ofMachine ⟨rfl, trivial⟩ ⟨hf.rsp_eval, trivial⟩ trivial trivial trivial)
    fun st' hm hpc' ↦ ?_
  obtain ⟨hepi, hmem, hrax⟩ := ok_b23
  obtain ⟨hsv, hrsp⟩ := Frame.epilogue hf hwf hm hepi
  simp only [PcOk] at hpc'
  exact .done _ ⟨by rw [hpc']; exact hf.load_ret g.stackOk (by decide), hrsp,
    hm.regs .rax _ hrax, hm.dmem_eq hwf hmem, hsv⟩

/-- **The failure path** at `label_12`: `0`, returned. -/
theorem fail (hp : Placed code k) {a : Region} {m0 : MachineData} (g : Geo a m0)
    {st : MachineState} (h : At m0 st.data) (hpc : st.pc = Host.addrOf (k + b22Offset)) :
    Eventually (step1 Host.exe) (Done a m0 none) st := by
  obtain ⟨hwf, hm⟩ := h.env g (ret := 0)
  refine exec_at (infix_of b22_in_code (by simp [b22]) hp) exit_b22 hwf nofun hpc hm
    fun st' hm' hpc' ↦ ?_
  obtain ⟨hmid, hmem, hrax⟩ := ok_b22
  have hf' : Frame m0 128 slots 40 st'.data := Frame.of_block h.frame hwf hm' hmid slots_le
  have hd := hm'.dmem_eq hwf hmem
  simp only [PcOk] at hpc'
  refine Eventually.mono (exit25 hp g (hpc'.trans (by rw [Nat.add_assoc, b22_next])) hf')
    fun s ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, by
      unfold OkAl boolRet
      rw [h3, show reg st'.data .rax = BitVec.ofNat 64 0 from hm'.regs .rax _ hrax]
      rfl, fun _ _ h ↦ absurd h (by simp), by rw [h4, hd]; exact h.same, h5⟩

/-- **The test after a call** (`test %al, %al; je .LVerifyExecution_12`): to `fail` when the call
returned `None`, else on, `At` kept, the memory and the callee-saved registers unchanged. -/
theorem branchAt (hp : Placed code k) {a : Region} {m0 : MachineData} (g : Geo a m0)
    {b : List Directive} {j o : Nat} (hin : b.IsInfixAt code j) (hne : b ≠ [])
    (hx : exec b (bodyAt o) = some (after b (bodyAt o), testExit))
    (hk : TestOk (after b (bodyAt o)) = true)
    {st : MachineState} (h : At m0 st.data o) (hpc : st.pc = Host.addrOf (k + j)) {ok : Bool}
    (hok : OkAl st.data ok) {R : Option (Unit × TState)} (hnone : ok = false → R = none)
    (cont : ∀ st', ok = true → At m0 st'.data → st'.data.dmem = st.data.dmem →
      (∀ r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15, .rbp], reg st'.data r = reg st.data r) →
      st'.pc = Host.addrOf (k + j + b.length) → Eventually (step1 Host.exe) (Done a m0 R) st') :
    Eventually (step1 Host.exe) (Done a m0 R) st := by
  obtain ⟨hwf, hm⟩ := h.env g (ret := 0)
  refine exec_at (infix_of hin hne hp) hx hwf nofun hpc hm fun st' hm' hpc' ↦ ?_
  obtain ⟨h', hd, hkr⟩ := h.block g hm' hk
  simp only [PcOk, testExit] at hpc'
  have hc : (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)).eval
      (frameEnv m0 st.data 128 [] (fun _ ↦ 0) 0) = !ok := by
    simp only [SBool.eval, Sym.eval]
    exact testAl_okAl hok
  rw [hc] at hpc'
  cases ok with
  | false =>
    simp only [Bool.not_false, ↓reduceIte] at hpc'
    rw [hnone rfl]
    exact fail hp g h' (hpc'.trans (lbl_12 hp))
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc'
    exact cont st' rfl h' hd hkr hpc'

/-- A test after a call without outgoing stack arguments. -/
theorem branch (hp : Placed code k) {a : Region} {m0 : MachineData} (g : Geo a m0)
    {b : List Directive} {j : Nat} (hin : b.IsInfixAt code j) (hne : b ≠ [])
    (hb : b ∈ [b3, b5, b7, b9, b11, b13])
    {st : MachineState} (h : At m0 st.data) (hpc : st.pc = Host.addrOf (k + j)) {ok : Bool}
    (hok : OkAl st.data ok) {R : Option (Unit × TState)} (hnone : ok = false → R = none)
    (cont : ∀ st', ok = true → At m0 st'.data → st'.data.dmem = st.data.dmem →
      (∀ r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15, .rbp], reg st'.data r = reg st.data r) →
      st'.pc = Host.addrOf (k + j + b.length) → Eventually (step1 Host.exe) (Done a m0 R) st') :
    Eventually (step1 Host.exe) (Done a m0 R) st :=
  branchAt hp g hin hne (exit_test b hb).1 (exit_test b hb).2 h hpc hok hnone cont

end

end NativeRustcVmX64.Top.VerifyExecution
