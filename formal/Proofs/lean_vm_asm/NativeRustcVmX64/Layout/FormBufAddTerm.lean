module

public import NativeRustcVmX64.Layout.FormBufAddTerm.Exec
public import NativeRustcVmX64.Layout.Forms.Lemmas
public import Bridge.NativeRustcVmX64.Code.Vm.FormBufAddTerm.Names

/-!
# `FormBuf::add_term` on x86-64

`b0` reads the count `n` (at most `625`, so its `ja` is not taken); the prologue `b1` pushes
RBP, R15, R14, R12 and RBX and reads `t`'s degree `d`; no terms: on to `.L12`. The search (`.L5`,
`Head j`) compares term `j`'s degree with `d` (`b5`), then its 16-bit columns (`.L7`,
`Inner j c`: `b7`, `b8`); a mismatch goes on to the next term (`.L9`, `b4`). A term with `t`'s
columns gets `c` added to its coefficient (`.L13`, `b11`: `found`); past the last term (`.L10`,
`b12`), the term is appended (`.L12`, `b14`: `push`) if there is room, else AL = `0` (`b13`). The
model's `addTerm` finds the same term (`addTerm_found`, `addTerm_none`). `b15` sets AL = `1`,
`b16` pops and returns (`finish`). The frame (`Transcript.Frame`, RSP at offset `0` in the body)
carries the pushed registers.
-/

namespace NativeRustcVmX64.Layout.FormBufAddTerm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.FormBufAddTerm NativeVm.Model
open NativeRustcVm.Layout NativeRustcVmX64.Layout.Forms
open NativeRustcVmX64.Transcript (after after_eq exec_after infix_of Frame frameEnv)
open NativeRustcVmX64.Arrays (pc_cond regs_eq_of keepsRegs)
open NativeRustcVm.Transcript (off)
open NativeRustcVm (WordAt EWAt shortBytes length_wordBytes)

public section

/-! ## Arithmetic -/

theorem ofNat_beq {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x == BitVec.ofNat 64 y) = decide (x = y) :=
  NativeRustcX64.Sym.ofNat_beq hx hy

theorem ofNat_ult {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ult (BitVec.ofNat 64 y) = decide (x < y) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-- Two addresses of one range are equal iff their offsets are. -/
theorem addr_beq {b : BitVec 64} {x y : Nat} (hx' : x < 2 ^ 64) (hy' : y < 2 ^ 64) :
    (b + BitVec.ofNat 64 x == b + BitVec.ofNat 64 y) = decide (x = y) := by
  by_cases h : x = y
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    have := b.isLt
    omega

theorem toBitVec_toUInt64 (n : Nat) : n.toUInt64.toBitVec = BitVec.ofNat 64 n := rfl

private theorem shortBytes_eq (a : Nat) :
    shortBytes a = (List.range 2).map (byteOf (BitVec.ofNat 64 a)) := by
  have h := Hasher.wordBytes_ofBitVec (BitVec.ofNat 64 a)
  change NativeRustcVm.wordBytes a.toUInt64 = _ at h
  rw [shortBytes, h]
  rfl

private theorem load_short {env : Env} {r o a : Nat} (ha : a < 2 ^ 16)
    (h : NativeRustcVm.BytesAt env.mem0 (env.base r + BitVec.ofNat 64 o) (shortBytes a)) :
    env.load r o 2 = BitVec.ofNat 64 a := by
  rw [Env.load_of_bytesAt (by simp [shortBytes, length_wordBytes]) h, shortBytes_eq]
  have hbytes := ofBytes_byteOf (BitVec.ofNat 64 a) 0 2
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat] at hbytes
  rw [hbytes, BitVec.ofInt_natCast, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt ha]

private theorem trunc16_nat {a : Nat} (ha : a < 2 ^ 16) :
    UnOp.apply .trunc .W16 (BitVec.ofNat 64 a) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp [UnOp.apply, low, ext, BitVec.toNat_ofNat]
  omega

private theorem trunc32_nat {a : Nat} (ha : a < 2 ^ 32) :
    UnOp.apply .trunc .W32 (BitVec.ofNat 64 a) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp [UnOp.apply, low, ext, BitVec.toNat_ofNat]
  omega

private theorem zext16_nat {a : Nat} (ha : a < 2 ^ 16) :
    UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 a) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp [UnOp.apply, low, ext, BitVec.toNat_ofNat]
  omega

private theorem cmp16_small {a : Nat} (ha : a ≤ 2) :
    CmpOp.apply .ult .W16 (BitVec.ofNat 64 a) (BitVec.ofNat 64 3) = true := by
  simp [CmpOp.apply, low, BitVec.ult]
  omega

/-- Sub-ranges of two apart ranges are apart. -/
theorem apart_offs {a c : BitVec 64} {N M o n o' n' : Nat} (h : NativeRustcVm.Apart a N c M)
    (ha : NativeRustcVm.NoWrap a N) (hc : NativeRustcVm.NoWrap c M) (h1 : o + n ≤ N)
    (h2 : o' + n' ≤ M) (hn : 0 < n) (hn' : 0 < n') :
    NativeRustcVm.Apart (a + BitVec.ofNat 64 o) n (c + BitVec.ofNat 64 o') n' := by
  unfold NativeRustcVm.NoWrap at ha hc
  unfold NativeRustcVm.Apart at h ⊢
  rw [NativeRustcVm.toNat_add_ofNat (a := a) (i := o) (by omega),
    NativeRustcVm.toNat_add_ofNat (a := c) (i := o') (by omega)]
  omega

/-! ## The state -/

/-- The buffer. -/
abbrev bb (m0 : MachineData) : BitVec 64 := reg m0 .rdi
/-- The term. -/
abbrev pp (m0 : MachineData) : BitVec 64 := reg m0 .rsi
/-- The coefficient added. -/
abbrev cc (m0 : MachineData) : EW := NativeRustcVm.ewOf m0.dmem (reg m0 .rdx)
/-- The frame's base. -/
abbrev fb (m0 : MachineData) : BitVec 64 := stackBelow m0 58

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 58 := by decide
theorem slots_cs : ∀ p ∈ slots, calleeSaved p.2 = true := by decide

/-- The facts of the precondition the blocks use. -/
structure Facts (f : FormW) (t : TermW) (m0 : MachineData) : Prop where
  stack : StackOk m0 58
  form : FormBufAt m0.dmem (bb m0) f
  term : TermWAt m0.dmem (pp m0) t
  bm : NativeRustcVm.Mapped m0.dmem (bb m0) lit% formBufBytes
  bn : NativeRustcVm.NoWrap (bb m0) lit% formBufBytes
  bo : NativeRustcVm.Apart (bb m0) lit% formBufBytes (fb m0) (58 + 8)
  pm : NativeRustcVm.Mapped m0.dmem (pp m0) 32
  pn : NativeRustcVm.NoWrap (pp m0) 32
  po : NativeRustcVm.Apart (pp m0) 32 (fb m0) (58 + 8)
  apart : NativeRustcVm.Apart (bb m0) lit% formBufBytes (pp m0) 32
  cm : NativeRustcVm.Mapped m0.dmem (reg m0 .rdx) 24
  cn : NativeRustcVm.NoWrap (reg m0 .rdx) 24
  co : NativeRustcVm.Apart (reg m0 .rdx) 24 (fb m0) 66
  cb : NativeRustcVm.Apart (bb m0) lit% formBufBytes (reg m0 .rdx) 24

theorem Facts.of_pre {f : FormW} {t : TermW} {m0 : MachineData} (h : FormBufAddTermPre f t m0) :
    Facts f t m0 := by
  obtain ⟨hS, hF, hT, ⟨bm, bn⟩, bo, ⟨pm, pn⟩, po, hA, ⟨cm, cn, co⟩, cb⟩ := h
  exact ⟨hS, hF, hT, bm, bn, bo, pm, pn, po, hA, cm, cn, co, cb⟩

theorem Facts.size_le {f : FormW} {t : TermW} {m0 : MachineData} (h : Facts f t m0) :
    f.size ≤ lit% formCap := h.form.len_le

theorem Facts.deg_le {f : FormW} {t : TermW} {m0 : MachineData} (h : Facts f t m0) :
    t.cols.size ≤ 2 := h.term.degree_le

theorem Facts.bnat {f : FormW} {t : TermW} {m0 : MachineData} (h : Facts f t m0) :
    (bb m0).toNat + lit% formBufBytes ≤ 2 ^ 64 := h.bn

theorem Facts.fnw {f : FormW} {t : TermW} {m0 : MachineData} (h : Facts f t m0) :
    NativeRustcVm.NoWrap (fb m0) (58 + 8) := Transcript.frame_noWrap h.stack le_rfl

/-- A sub-range of the buffer is apart from the frame. -/
theorem Facts.bfr {f : FormW} {t : TermW} {m0 : MachineData} (h : Facts f t m0) {o n : Nat}
    (hon : o + n ≤ lit% formBufBytes) (hn : 0 < n) :
    NativeRustcVm.Apart (fb m0) (58 + 8) (bb m0 + BitVec.ofNat 64 o) n := by
  have := apart_offs (o' := 0) (n' := 66) h.bo h.bn h.fnw hon (by omega) hn (by omega)
  rw [BitVec.add_zero] at this
  exact Transcript.Apart.symm' this

/-- The term is apart from the frame. -/
theorem Facts.pfr {f : FormW} {t : TermW} {m0 : MachineData} (h : Facts f t m0) :
    NativeRustcVm.Apart (fb m0) (58 + 8) (pp m0) 32 := Transcript.Apart.symm' h.po

/-- **The body's registers and memory**: the frame, memory as at the entry outside the pushes,
the arguments, the count, the end of the terms, `t`'s degree. -/
structure Ctx (f : FormW) (t : TermW) (m0 st : MachineData) : Prop where
  frame : Frame m0 58 slots 0 st
  same : ∀ q, ¬InRange (fb m0) 58 q → st.dmem.get? q = m0.dmem.get? q
  rdi : reg st .rdi = bb m0
  rsi : reg st .rsi = pp m0
  rdx : reg st .rdx = reg m0 .rdx
  rax : reg st .rax = BitVec.ofNat 64 f.size
  rcx : reg st .rcx = bb m0 + BitVec.ofNat 64 (8 + 32 * f.size)
  r8 : reg st .r8 = BitVec.ofNat 64 t.cols.size

/-- **The search's registers**: `t`'s columns (R11), `2` (RBX), and the degree (R14). -/
structure Srch (f : FormW) (t : TermW) (m0 st : MachineData) : Prop extends Ctx f t m0 st where
  r10 : reg st .r10 = pp m0 + BitVec.ofNat 64 2
  r11 : reg st .r11 = BitVec.ofNat 64 2
  rbx : reg st .rbx = BitVec.ofNat 64 t.cols.size

/-- A quiet block keeps the context. -/
theorem Ctx.quiet [Labels] {f : FormW} {t : TermW} {m0 st st' : MachineData}
    {rest : List (BitVec 64 × Nat)} {S₀ S : SState} (hc : Ctx f t m0 st)
    (hwf : (frameEnv m0 st 58 rest).WF) (hm₀ : Match (frameEnv m0 st 58 rest) S₀ st)
    (hm : Match (frameEnv m0 st 58 rest) S st') (hq : Quiet S)
    (hk : keepsRegs S₀ S keepS = true) : Ctx f t m0 st' := by
  have e := regs_eq_of hm₀ hm hk
  have hd : st'.dmem = st.dmem := hm.dmem_eq hwf hq.2
  exact ⟨Frame.of_block hc.frame hwf hm hq.1 slots_le, fun q hq' ↦ by rw [hd]; exact hc.same q hq',
    (e .rdi (by simp [keepS])).trans hc.rdi, (e .rsi (by simp [keepS])).trans hc.rsi,
    (e .rdx (by simp [keepS])).trans hc.rdx,
    (e .rax (by simp [keepS])).trans hc.rax, (e .rcx (by simp [keepS])).trans hc.rcx,
    (e .r8 (by simp [keepS])).trans hc.r8⟩

/-- A quiet block keeps the search's registers. -/
theorem Srch.quiet [Labels] {f : FormW} {t : TermW} {m0 st st' : MachineData}
    {rest : List (BitVec 64 × Nat)} {S₀ S : SState} (hc : Srch f t m0 st)
    (hwf : (frameEnv m0 st 58 rest).WF) (hm₀ : Match (frameEnv m0 st 58 rest) S₀ st)
    (hm : Match (frameEnv m0 st 58 rest) S st') (hq : Quiet S)
    (hk : keepsRegs S₀ S keepL = true) : Srch f t m0 st' := by
  have e := regs_eq_of hm₀ hm hk
  have hk' : keepsRegs S₀ S keepS = true := by
    simp only [keepsRegs, keepL, List.all_append, Bool.and_eq_true] at hk ⊢; exact hk.1
  exact ⟨hc.toCtx.quiet hwf hm₀ hm hq hk', (e .r10 (by simp [keepL])).trans hc.r10,
    (e .r11 (by simp [keepL])).trans hc.r11, (e .rbx (by simp [keepL])).trans hc.rbx⟩

/-- The environment of a body block: the frame, then `rest`. -/
theorem Facts.wf {f : FormW} {t : TermW} {m0 st : MachineData} (hF : Facts f t m0)
    (hk : Kept m0.dmem st.dmem) {rest : List (BitVec 64 × Nat)}
    (hrest : ∀ x ∈ rest, NativeRustcVm.Mapped m0.dmem x.1 x.2 ∧ NativeRustcVm.NoWrap x.1 x.2)
    (hap : ((fb m0, 58 + 8) :: rest).Pairwise fun x y ↦ NativeRustcVm.Apart x.1 x.2 y.1 y.2) :
    (frameEnv m0 st 58 rest).WF :=
  Transcript.frame_wf ⟨NativeRustcVm.Transcript.Mapped.keeps
      (Transcript.frame_mapped hF.stack le_rfl) hk, hF.fnw⟩
    (fun x hx ↦ ⟨NativeRustcVm.Transcript.Mapped.keeps (hrest x hx).1 hk, (hrest x hx).2⟩) hap

/-- The frame alone. -/
theorem Facts.wf0 {f : FormW} {t : TermW} {m0 st : MachineData} (hF : Facts f t m0)
    (hk : Kept m0.dmem st.dmem) : (frameEnv m0 st 58 []).WF :=
  hF.wf hk (by simp) (List.pairwise_singleton _ _)

/-- Term `j`'s region. -/
theorem Facts.wf1 {f : FormW} {t : TermW} {m0 st : MachineData} (hF : Facts f t m0)
    (hk : Kept m0.dmem st.dmem) {j : Nat} (hj : j < lit% formCap) :
    (frameEnv m0 st 58 [(bb m0 + BitVec.ofNat 64 (8 + 32 * j), 32)]).WF :=
  hF.wf hk (by
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨hF.bm.sub (by omega), hF.bn.sub (by omega)⟩)
    (List.pairwise_pair.mpr (hF.bfr (by omega) (by omega)))

/-- Term `j`'s and `t`'s regions. -/
theorem Facts.wf2 {f : FormW} {t : TermW} {m0 st : MachineData} (hF : Facts f t m0)
    (hk : Kept m0.dmem st.dmem) {j : Nat} (hj : j < lit% formCap) :
    (frameEnv m0 st 58 [(bb m0 + BitVec.ofNat 64 (8 + 32 * j), 32), (pp m0, 32)]).WF :=
  hF.wf hk (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨hF.bm.sub (by omega), hF.bn.sub (by omega)⟩
      · exact ⟨hF.pm, hF.pn⟩)
    (Transcript.pairwise3 (hF.bfr (by omega) (by omega)) hF.pfr (by
      have := apart_offs (o := 8 + 32 * j) (n := 32) (o' := 0) (n' := 32) hF.apart hF.bn hF.pn
        (by omega) (by omega) (by omega) (by omega)
      rwa [BitVec.add_zero] at this))

/-- Term `j` of the buffer, in a body's memory. -/
theorem Ctx.termAt {f : FormW} {t : TermW} {m0 st : MachineData} (hF : Facts f t m0)
    (hc : Ctx f t m0 st) {j : Nat} (hj : j < f.size) :
    TermWAt st.dmem (bb m0 + BitVec.ofNat 64 (8 + 32 * j)) f[j] := by
  have := hF.form.terms j hj
  rw [term_addr] at this
  have hn := hF.size_le
  refine TermWAt.of_same this fun i hi ↦ hc.same _ fun h ↦ ?_
  have ha := hF.bfr (o := 8 + 32 * j + i) (n := 1) (by unfold termBytes at hi; omega) (by omega)
  have hfn := hF.fnw
  unfold NativeRustcVm.NoWrap at hfn
  unfold NativeRustcVm.Apart at ha
  rw [NativeRustcVm.addr_add_add] at h
  rw [Sym.inRange_iff (by omega)] at h
  omega

/-- `t`, in a body's memory. -/
theorem Ctx.tAt {f : FormW} {t : TermW} {m0 st : MachineData} (hF : Facts f t m0)
    (hc : Ctx f t m0 st) : TermWAt st.dmem (pp m0) t := by
  refine TermWAt.of_same hF.term fun i hi ↦ hc.same _ fun h ↦ ?_
  have ha := hF.pfr
  have hfn := hF.fnw
  have hpn : (pp m0).toNat + 32 ≤ 2 ^ 64 := hF.pn
  unfold NativeRustcVm.NoWrap at hfn
  unfold NativeRustcVm.Apart at ha
  unfold termBytes at hi
  rw [Sym.inRange_iff (by omega), NativeRustcVm.toNat_add_ofNat (a := pp m0) (i := i) (by omega)] at h
  omega

/-- The buffer, in a body's memory. -/
theorem Ctx.formAt {f : FormW} {t : TermW} {m0 st : MachineData} (hF : Facts f t m0)
    (hc : Ctx f t m0 st) : FormBufAt st.dmem (bb m0) f := by
  refine FormBufAt.of_same hF.form fun i hi ↦ hc.same _ fun h ↦ ?_
  have ha := hF.bo
  have hfn := hF.fnw
  have hb := hF.bnat
  unfold NativeRustcVm.NoWrap at hfn
  unfold NativeRustcVm.Apart at ha
  unfold formBufBytes formCap termBytes at hi
  rw [Sym.inRange_iff (by omega), NativeRustcVm.toNat_add_ofNat (a := bb m0) (i := i) (by omega)] at h
  omega

theorem Ctx.coeff {f : FormW} {t : TermW} {m0 st : MachineData} (hF : Facts f t m0)
    (hc : Ctx f t m0 st) : NativeRustcVm.ewOf st.dmem (reg m0 .rdx) = cc m0 :=
  NativeRustcVm.ewOf_congr fun i hi ↦ hc.same _ fun h ↦
    NativeRustcVm.Transcript.not_inRange_of_apart hF.co hF.cn hF.fnw
      (NativeRustcVm.Transcript.inRange_off_self hi (by decide)) (Transcript.inRange_mono h (by decide))

theorem Facts.term_coeff_apart {f : FormW} {t : TermW} {m0 : MachineData}
    (hF : Facts f t m0) {j : Nat} (hj : j < lit% formCap) :
    NativeRustcVm.Apart (bb m0 + BitVec.ofNat 64 (8 + 32 * j)) 32 (reg m0 .rdx) 24 := by
  have h := apart_offs (o := 8 + 32 * j) (n := 32) (o' := 0) (n' := 24) hF.cb hF.bn hF.cn
    (by omega) (by omega) (by omega) (by omega)
  rwa [BitVec.add_zero] at h

/-- **The search's head** `.L5`: terms before `j` have other columns. -/
structure Head (f : FormW) (t : TermW) (m0 : MachineData) (j : Nat) (st : MachineData) : Prop
    extends Srch f t m0 st where
  lt : j < f.size
  ne : ∀ j' (hj : j' < j), (f[j']'(Nat.lt_trans hj lt)).cols ≠ t.cols
  r9 : reg st .r9 = bb m0 + BitVec.ofNat 64 (8 + 32 * j)

/-- **At `.L9`**: terms up to `j` have other columns. -/
structure Next (f : FormW) (t : TermW) (m0 : MachineData) (j : Nat) (st : MachineData) : Prop
    extends Srch f t m0 st where
  lt : j < f.size
  ne : ∀ j' (hj : j' < j + 1), (f[j']'(Nat.lt_of_lt_of_le hj lt)).cols ≠ t.cols
  r9 : reg st .r9 = bb m0 + BitVec.ofNat 64 (8 + 32 * j)

/-- **The columns' comparison** `.L7`: term `j` has `t`'s degree, its first `c` columns are
`t`'s. -/
structure Inner (f : FormW) (t : TermW) (m0 : MachineData) (j c : Nat) (st : MachineData) :
    Prop extends Head f t m0 j st where
  deg : (f[j]'lt).cols.size = t.cols.size
  le : c ≤ t.cols.size
  pre : ∀ c' (hc : c' < c), (f[j]'lt).cols[c']'(by rw [deg]; omega) = t.cols[c']'(by omega)
  r15 : reg st .r15 = BitVec.ofNat 64 c
  r14 : reg st .r14 = bb m0 + BitVec.ofNat 64 (8 + 32 * j + 2)

/-- What the function leaves before its epilogue: the frame, AL and memory as the contract
says. -/
structure Done (f : FormW) (t : TermW) (m0 st : MachineData) : Prop where
  frame : Frame m0 58 slots 0 st
  res : let g := f.addTerm t.cols (cc m0)
    if g.size ≤ formCap then boolRet st = 1 ∧ FormBufAt st.dmem (bb m0) g else boolRet st = 0
  same : Changes m0 st formBufAddTermStack (bb m0) formBufBytes

variable [Host] {k : Nat}

/-- `add_term`'s postcondition, reached. -/
abbrev Post (f : FormW) (t : TermW) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ FormBufAddTermPost f t m0 st.data

/-- **The epilogue** `b16`. -/
theorem finish (hp : Placed code k) {f : FormW} {t : TermW} {m0 : MachineData}
    (hF : Facts f t m0) {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.FormBufAddTerm.b16Offset))
    (hD : Done f t m0 st.data) : Eventually (step1 Host.exe) (Post f t m0) st := by
  have hwf := hF.wf0 hD.frame.kept (st := st.data)
  refine exec_at (infix_of b16_in_code (by simp [b16]) hp) run_b16 hwf nofun hpc
    (match_ofMachine ⟨rfl, trivial⟩ ⟨hD.frame.rsp_eval, trivial⟩ trivial trivial trivial)
    fun st' hm' hpc' ↦ ?_
  obtain ⟨hepi, hmem, hax⟩ := after_eq run_b16 ▸ b16_facts
  obtain ⟨hsv, hrsp⟩ := Frame.epilogue hD.frame hwf hm' hepi
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
  have hal : boolRet st'.data = boolRet st.data := by
    unfold boolRet; rw [show reg st'.data .rax = _ from hm'.regs .rax _ hax]; rfl
  simp only [PcOk] at hpc'
  refine .done _ ⟨by rw [hpc']; exact hD.frame.load_ret hF.stack le_rfl, hrsp, ?_,
    fun q hq ↦ by rw [hd]; exact hD.same q hq, hsv⟩
  have hres := hD.res
  simp only at hres
  rw [hal, hd]
  exact hres

/-- **`b15`**: AL `1`, then the epilogue. -/
theorem ok (hp : Placed code k) {f : FormW} {t : TermW} {m0 : MachineData} (hF : Facts f t m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.FormBufAddTerm.b15Offset)) (hf : Frame m0 58 slots 0 st.data)
    (hle : (f.addTerm t.cols (cc m0)).size ≤ formCap)
    (hg : FormBufAt st.data.dmem (bb m0) (f.addTerm t.cols (cc m0)))
    (hs : Changes m0 st.data formBufAddTermStack (bb m0) formBufBytes) :
    Eventually (step1 Host.exe) (Post f t m0) st := by
  have hwf := hF.wf0 hf.kept (st := st.data)
  have hm : Match (frameEnv m0 st.data 58 []) regsS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hf.rsp_eval, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b15_in_code (by simp [b15]) hp) run_b15 hwf nofun hpc hm
    fun st' hm' hpc' ↦ ?_
  obtain ⟨hq, hax⟩ := after_eq run_b15 ▸ b15_facts
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hq.2
  simp only [PcOk] at hpc'
  refine finish hp hF (hpc'.trans (congrArg Host.addrOf (by rw [Nat.add_assoc]; exact congrArg (k + ·) NativeRustcVmX64.Vm.FormBufAddTerm.b15_next)))
    ⟨Frame.of_block hf hwf hm' hq.1 slots_le, ?_, fun q hq' ↦ by rw [hd]; exact hs q hq'⟩
  simp only [hle, ↓reduceIte]
  refine ⟨?_, by rw [hd]; exact hg⟩
  unfold boolRet
  rw [show reg st'.data .rax = _ from hm'.regs .rax _ hax]
  exact Transcript.merge_one_mod _

omit [Host] in
/-- A region pointer's value. -/
theorem ptr_eval [Labels] {rs : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {m : MachineData} {i o : Nat} {b : BitVec 64} {n : Nat} (hb : rs[i]? = some (b, n)) :
    (Sym.ptr i (o : Int)).eval (Env.ofMachine m rs vars ret) = b + BitVec.ofNat 64 o := by
  rw [Sym.eval, Env.base_ofMachine m rs vars ret hb, BitVec.ofInt_natCast]

omit [Host] in
private theorem byte_trunc16 (x : BitVec 64) {i : Nat} (hi : i < 2) :
    byteOf (UnOp.apply .trunc .W16 (UnOp.apply (.zext .W16) .W32 x)) i = byteOf x i := by
  interval_cases i <;>
    simp only [byteOf_mod, UnOp.apply, toNat_ext, toNat_low, BitVec.zeroExtend,
      BitVec.toNat_setWidth, Width.bits, Nat.reducePow, Nat.reduceMul, Nat.div_one] <;> congr 1 <;> omega

omit [Host] in
/-- The four overlapping-width stores copy the 24 source bytes, not the two unspecified
padding bytes preceding them in the temporary stack slot. -/
private theorem push_coeff_bytes [Labels] {env : Env} {d : MachineData} {u p b : BitVec 64}
    (hm : Match env (after b14b pushS) d) (hwf : env.WF)
    (hu : env.regions[1]? = some (u, 32)) (hp : env.base 2 = p) (hb : env.regions[0]? = some (b, 66))
    (i : Nat) (hi : i < 24) :
    d.dmem.get? (u + BitVec.ofNat 64 (8 + i)) = some ((env.mem0.get? (p + BitVec.ofNat 64 i)).getD 0) := by
  obtain ⟨hs, h0, h1, h2, h3⟩ := b14b_copy
  have hr {o n j : Nat} (hle : o + n ≤ 66) (hn : n ≤ 8) (hj : j < n) (ho : o + j = 2 + i) :
      byteOf ((loadSym (after b14b pushS).mem 0 o n).eval env) j =
        (env.mem0.get? (p + BitVec.ofNat 64 i)).getD 0 := by
    rw [hm.byteOf_loadSym hwf.toWFRo hb hle hn hj, ho]
    apply Option.some.inj
    rw [← memByte_eq hwf hb (by omega : 2 + i < 66), memByte, hs i hi]
    change some (byteOf (env.load 2 (8 * (i / 8)) 8) (i % 8)) = _
    rw [byteOf_load (Nat.mod_lt _ (by decide)) (by decide), hp, Nat.div_add_mod]
  rw [hm.mem 1 u 32 hu (8 + i) (by omega), memByte]
  if h6 : i < 6 then
    rw [h0 i h6]
    exact congrArg some (hr (o := 0) (n := 8) (j := 2 + i) (by decide) (by decide) (by omega) (by omega))
  else if h14 : i < 14 then
    rw [show 8 + i = 14 + (i - 6) by omega, h1 (i - 6) (by omega)]
    exact congrArg some (hr (o := 8) (n := 8) (j := i - 6) (by decide) (by decide) (by omega) (by omega))
  else if h22 : i < 22 then
    rw [show 8 + i = 22 + (i - 14) by omega, h2 (i - 14) (by omega)]
    exact congrArg some (hr (o := 16) (n := 8) (j := i - 14) (by decide) (by decide) (by omega) (by omega))
  else
    rw [show 8 + i = 30 + (i - 22) by omega, h3 (i - 22) (by omega)]
    exact congrArg some ((byte_trunc16 _ (by omega)).trans
      (hr (o := 24) (n := 2) (j := i - 22) (by decide) (by decide) (by omega) (by omega)))

/-- **No room**: `b13` sets AL = `0`; the model's form has `626` terms. -/
theorem full (hp : Placed code k) {f : FormW} {t : TermW} {m0 : MachineData} (hF : Facts f t m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.FormBufAddTerm.b13Offset)) (hc : Ctx f t m0 st.data)
    (hn : f.size = lit% formCap) (hne : ∀ j (hj : j < f.size), f[j].cols ≠ t.cols) :
    Eventually (step1 Host.exe) (Post f t m0) st := by
  have hwf := hF.wf0 hc.frame.kept (st := st.data)
  have hm : Match (frameEnv m0 st.data 58 []) regsS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hc.frame.rsp_eval, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b13_in_code (by simp [b13]) hp) run_b13 hwf nofun hpc hm
    fun st' hm' hpc' ↦ ?_
  obtain ⟨hq, hax⟩ := after_eq run_b13 ▸ b13_facts
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hq.2
  have hsize : (FormW.addTerm f t.cols (cc m0)).size = lit% (formCap + 1) := by
    rw [addTerm_none hne, Array.size_push, hn]
  simp only [PcOk] at hpc'
  refine finish hp hF (hpc'.trans (hp.label NativeRustcVmX64.Vm.FormBufAddTerm.label_15_at))
    ⟨Frame.of_block hc.frame hwf hm' hq.1 slots_le, ?_, fun q hq' ↦ by
      rw [hd]; exact hc.same q fun h ↦ hq' (Or.inr h)⟩
  have hle : ¬(FormW.addTerm f t.cols (cc m0)).size ≤ formCap := by
    rw [hsize]; unfold formCap; omega
  simp only [hle, ↓reduceIte]
  unfold boolRet
  rw [show reg st'.data .rax = _ from hm'.regs .rax _ hax]
  rfl

/-- **Room, a new monomial**: `b14` appends the term, the count plus one. -/
theorem push (hp : Placed code k) {f : FormW} {t : TermW} {m0 : MachineData} (hF : Facts f t m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.FormBufAddTerm.b14Offset)) (hc : Ctx f t m0 st.data)
    (hlt : f.size < lit% formCap) (hne : ∀ j (hj : j < f.size), f[j].cols ≠ t.cols) :
    Eventually (step1 Host.exe) (Post f t m0) st := by
  have hb := hF.bnat
  set n := f.size with hn
  set u := bb m0 + BitVec.ofNat 64 (8 + 32 * n) with hu
  let p := reg m0 .rdx
  let envA := frameEnv m0 st.data 58 [(pp m0, 32)]
  have hwfA : envA.WF := hF.wf hc.frame.kept (by
    intro x hx; obtain rfl := List.mem_singleton.mp hx
    exact ⟨hF.pm, hF.pn⟩) (List.pairwise_pair.mpr hF.pfr)
  have hmA : Match envA colsS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨hc.frame.rsp_eval, Transcript.known_ptr rfl hc.rsi, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of ((Transcript.infix_take b14 2).trans b14_in_code (by simp [b14])) (by simp [b14]) hp)
    run_b14a hwfA nofun hpc hmA fun sa hma hpca ↦ ?_
  obtain ⟨hqA, hkA, hcols⟩ := after_eq run_b14a ▸ b14a_facts
  have hfa := Frame.of_block hc.frame hwfA hma hqA.1 slots_le
  have hda : sa.data.dmem = st.data.dmem := hma.dmem_eq hwfA hqA.2
  have hra := regs_eq_of hmA hma hkA
  let rest : List (BitVec 64 × Nat) := [(u, 32), (p, 24), (bb m0, 8)]
  have a12 : NativeRustcVm.Apart u 32 p 24 := hF.term_coeff_apart hlt
  have a13 : NativeRustcVm.Apart u 32 (bb m0) 8 := by
    have := NativeRustcVm.apart_of_le (a := bb m0) (N := lit% formBufBytes) (o := 8 + 32 * n) (n := 32)
      (o' := 0) (n' := 8) hF.bn (by omega) (by omega) (by omega)
    rwa [BitVec.add_zero] at this
  have a23 : NativeRustcVm.Apart p 24 (bb m0) 8 := by
    have := apart_offs (o := 0) (n := 8) (o' := 0) (n' := 24) hF.cb hF.bn hF.cn
      (by omega) (by omega) (by omega) (by omega)
    rw [BitVec.add_zero, BitVec.add_zero] at this
    exact Transcript.Apart.symm' this
  have b0' : NativeRustcVm.Apart (fb m0) (58 + 8) (bb m0) 8 := by
    have := hF.bfr (o := 0) (n := 8) (by omega) (by omega)
    rwa [BitVec.add_zero] at this
  have hwf : (frameEnv m0 sa.data 58 rest).WF := hF.wf hfa.kept (by
      intro x hx
      simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨hF.bm.sub (by omega), hF.bn.sub (by omega)⟩
      · exact ⟨hF.cm, hF.cn⟩
      · exact ⟨hF.bm.mono (by omega), hF.bn.mono (by omega)⟩)
    (List.Pairwise.cons (by
        intro e he
        simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        exacts [hF.bfr (by omega) (by omega), Transcript.Apart.symm' hF.co, b0'])
      (Transcript.pairwise3 a12 a13 a23))
  have hm : Match (frameEnv m0 sa.data 58 rest) pushS sa.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩
      ⟨hfa.rsp_eval, Transcript.known_ptr rfl ((hra .rcx (by simp [keepCols])).trans hc.rcx),
        Transcript.known_ptr rfl ((hra .rdx (by simp [keepCols])).trans hc.rdx),
        Transcript.known_ptr rfl ((hra .rdi (by simp [keepCols])).trans hc.rdi), trivial⟩ trivial trivial trivial
  refine exec_at (infix_of ((Transcript.infix_drop b14 2).trans b14_in_code (by simp [b14])) (by simp [b14]) hp)
    run_b14b hwf nofun (by simpa only [PcOk, Nat.add_zero, Nat.add_assoc, show (b14.take 2).length = 2 from rfl] using hpca) hm fun st' hm' hpc' ↦ ?_
  obtain ⟨hmid, hw, hwc, hw0, hwcols⟩ := after_eq run_b14b ▸ b14b_facts
  have hf' := Frame.of_block hfa hwf hm' hmid slots_le
  have hadd := addTerm_none (c := cc m0) hne
  have hsize : (FormW.addTerm f t.cols (cc m0)).size = n + 1 := by rw [hadd, Array.size_push]
  -- what `b14` wrote
  have hws : SameOutside sa.data.dmem st'.data.dmem fun q ↦
      InRange (bb m0) 8 q ∨ InRange u 32 q ∨ InRange (fb m0) 26 q :=
    fun q hq ↦ hm'.get?_mem0 hwf fun hW ↦ hq (by
      obtain ⟨e, he, hin⟩ := written_in hwf (rs := [(1, 32), (3, 8), (0, 26)])
        (by
          intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl
          · exact ⟨32, rfl, le_rfl⟩
          · exact ⟨8, rfl, le_rfl⟩
          · exact ⟨66, rfl, by decide⟩)
        (fun w hw' ↦ by
          rcases hw w hw' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨(1, 32), by simp, h1, h2⟩
          · exact ⟨(3, 8), by simp, h1, h2⟩
          · exact ⟨(0, 26), by simp, h1, h2⟩) hW
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact .inr (.inl hin)
      · exact .inl hin
      · exact .inr (.inr hin))
  have hlen : WordAt st'.data.dmem (bb m0) (n + 1).toUInt64 := by
    have := Arrays.wordAt_of_write hm' (r := 3) (o := 0) (b := bb m0) (sz := 8) rfl (by omega) hwc
    rw [BitVec.add_zero] at this
    convert this using 1
    apply UInt64.toBitVec_inj.mp
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [show sa.data.regs.get64 .rax = reg st.data .rax from hra .rax (by simp [keepCols]),
      hc.rax, toBitVec_toUInt64, BitVec.ofNat_add]
  have hT := hc.tAt hF
  have hnew : TermWAt st'.data.dmem u ⟨t.cols, 0 + cc m0⟩ := by
    refine ⟨hT.degree_le, ?_, hT.cols_lt, fun i hi ↦ ?_, ?_⟩
    · have hwrite := hm'.bytesAt_write (r := 1) (o := 0) (n := 2) (b := u) (sz := 32)
        rfl (by omega) (after_eq run_b14b ▸ hw0)
      have hd : t.cols.size < 2 ^ 16 := by have := hT.degree_le; omega
      rw [BitVec.add_zero] at hwrite
      simp only [Sym.eval, Env.ofMachine_regs,
        show sa.data.regs.get64 .r8 = reg st.data .r8 from hra .r8 (by simp [keepCols]),
        hc.r8, trunc16_nat hd, ← shortBytes_eq] at hwrite
      exact hwrite
    · have hwrite := hm'.bytesAt_write (r := 1) (o := 2) (n := 4) (b := u) (sz := 32)
        rfl (by omega) (after_eq run_b14b ▸ hwcols)
      intro k hk'
      have hk : k < 2 := by simpa [shortBytes, length_wordBytes] using hk'
      have hi' := hT.degree_le
      change i < t.cols.size at hi
      have hw := hwrite (2 * i + k) (by simp; omega)
      simp only [Sym.eval, Env.ofMachine_regs, List.getElem_map, List.getElem_range] at hw
      rw [show sa.data.regs.get64 .rsi = envA.load 1 2 4 from hma.regs .rsi _ hcols] at hw
      have hl : byteOf (UnOp.apply .trunc .W32 (envA.load 1 2 4)) (2 * i + k) =
          byteOf (envA.load 1 2 4) (2 * i + k) := by
        have hK : 2 * i + k < 4 := by omega
        generalize 2 * i + k = j at hK ⊢
        interval_cases j <;> simp only [byteOf_mod, UnOp.apply, toNat_ext, toNat_low, Width.bits,
          Nat.reducePow, Nat.reduceMul, Nat.div_one] <;> congr 1 <;> omega
      rw [hl, byteOf_load (by omega) (by decide)] at hw
      have hv := hT.cols i hi k hk'
      simp only [off, NativeRustcVm.addr_add_add] at hv ⊢
      rw [show 2 + 2 * i + k = 2 + (2 * i + k) by omega] at hv ⊢
      rw [show envA.base 1 = pp m0 from rfl, show envA.mem0 = st.data.dmem from rfl, hv,
        NativeRustcVm.addr_add_add] at hw
      exact hw
    · rw [Forms.zero_add]
      have hsrc := NativeRustcVm.ewAt_of_mapped hF.cm
      have hbyte : ∀ i < 24, st'.data.dmem.get? (u + BitVec.ofNat 64 (8 + i)) =
          m0.dmem.get? (p + BitVec.ofNat 64 i) := by
        intro i hi
        have h := push_coeff_bytes hm' hwf rfl rfl rfl i hi
        change st'.data.dmem.get? (u + BitVec.ofNat 64 (8 + i)) =
          some ((sa.data.dmem.get? (p + BitVec.ofNat 64 i)).getD 0) at h
        rw [hda, hc.same _ (fun hq ↦ NativeRustcVm.Transcript.not_inRange_of_apart hF.co hF.cn hF.fnw
          (NativeRustcVm.Transcript.inRange_off_self hi (by decide)) (Transcript.inRange_mono hq (by decide)))] at h
        have hmapped : (m0.dmem.get? (p + BitVec.ofNat 64 i)).isSome = true := hF.cm i hi
        cases hx : m0.dmem.get? (p + BitVec.ofNat 64 i) with
        | none => rw [hx] at hmapped; cases hmapped
        | some x => rw [hx] at h; exact h
      rw [NativeRustcVm.ewAt_iff] at hsrc ⊢
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        rw [NativeRustcVm.Transcript.off_add, hbyte i (by rw [length_wordBytes] at hi; omega)]
        exact hsrc.1 i hi
      · intro i hi
        change st'.data.dmem.get? (off (off u 8) 8 + BitVec.ofNat 64 i) = _
        rw [NativeRustcVm.Transcript.off_add, NativeRustcVm.Transcript.off_off,
          hbyte (8 + i) (by rw [length_wordBytes] at hi; omega)]
        simpa only [NativeRustcVm.addr_add_add] using hsrc.2.1 i hi
      · intro i hi
        change st'.data.dmem.get? (off (off u 8) 16 + BitVec.ofNat 64 i) = _
        rw [NativeRustcVm.Transcript.off_add, NativeRustcVm.Transcript.off_off,
          hbyte (16 + i) (by rw [length_wordBytes] at hi; omega)]
        simpa only [NativeRustcVm.addr_add_add] using hsrc.2.2 i hi
  have hg : FormBufAt st'.data.dmem (bb m0) (FormW.addTerm f t.cols (cc m0)) := by
    rw [hadd]
    refine FormBufAt.push (hc.formAt hF) hlt hlen (fun j hj ↦ ?_) hnew
    refine Same.of_sameOutside (hda ▸ hws) fun i hi hq ↦ ?_
    rw [NativeRustcVm.addr_add_add] at hq
    have hqN := NativeRustcVm.toNat_add_ofNat (a := bb m0) (i := 8 + 32 * j + i) (by omega)
    rcases hq with hq | hq | hq
    · rw [Sym.inRange_iff (by omega), hqN] at hq; omega
    · rw [Sym.inRange_iff (by rw [hu, NativeRustcVm.toNat_add_ofNat (by omega)]; omega),
        hqN, hu, NativeRustcVm.toNat_add_ofNat (by omega)] at hq; omega
    · have hpart : NativeRustcVm.NoWrap (bb m0 + BitVec.ofNat 64 (8 + 32 * j + i)) 1 :=
        hF.bn.sub (o := 8 + 32 * j + i) (m := 1) (by omega)
      have hself : InRange (bb m0 + BitVec.ofNat 64 (8 + 32 * j + i)) 1
          (bb m0 + BitVec.ofNat 64 (8 + 32 * j + i)) := by
        apply (Sym.inRange_iff hpart).mpr; omega
      exact NativeRustcVm.Transcript.not_inRange_of_apart
        (hF.bfr (o := 8 + 32 * j + i) (n := 1) (by omega) (by decide)) hF.fnw hpart
        (Transcript.inRange_mono hq (by decide)) hself
  simp only [PcOk] at hpc'
  have hpc'' : st'.pc = Host.addrOf (k + b15Offset) := hpc'.trans (congrArg Host.addrOf (by
    exact congrArg (k + ·) (show b14Offset + 2 + (b14.drop 2).length = b15Offset by decide)))
  refine ok hp hF hpc'' hf' (by rw [hsize]; unfold formCap; omega) hg fun q hq ↦ ?_
  rw [hws q fun h ↦ hq ?_, hda]
  · exact hc.same q fun h ↦ hq (.inr h)
  · rcases h with h | h | h
    · exact .inl (NativeRustcVm.InRange.of_sub (o := 0) (by rw [BitVec.add_zero]; exact h) hF.bn (by decide))
    · exact .inl (NativeRustcVm.InRange.of_sub h hF.bn (by change 8 + 32 * n + 32 ≤ lit% formBufBytes; omega))
    · exact .inr (Transcript.inRange_mono h (by decide))

/-- **A term with `t`'s columns**: `b11` adds `c` to its coefficient. -/
theorem found (hp : Placed code k) {f : FormW} {t : TermW} {m0 : MachineData} (hF : Facts f t m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.FormBufAddTerm.b11Offset)) (hc : Ctx f t m0 st.data) {j : Nat}
    (hj : j < f.size) (heq : f[j].cols = t.cols) (hne : ∀ j' (hj : j' < j), f[j'].cols ≠ t.cols)
    (h10 : reg st.data .r9 = bb m0 + BitVec.ofNat 64 (8 + 32 * j)) :
    Eventually (step1 Host.exe) (Post f t m0) st := by
  have hb := hF.bnat
  have hn := hF.size_le
  set u := bb m0 + BitVec.ofNat 64 (8 + 32 * j) with hu
  let rest := [(u, 32), (reg m0 .rdx, 24)]
  have hwf : (frameEnv m0 st.data 58 rest).WF := hF.wf hc.frame.kept (by
    intro p hp
    simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨hF.bm.sub (by omega), hF.bn.sub (by omega)⟩
    · exact ⟨hF.cm, hF.cn⟩)
    (Transcript.pairwise3 (hF.bfr (by omega) (by omega)) (Transcript.Apart.symm' hF.co)
      (hF.term_coeff_apart (by omega)))
  have hm : Match (frameEnv m0 st.data 58 rest) foundS st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨hc.frame.rsp_eval, Transcript.known_ptr rfl h10, Transcript.known_ptr rfl hc.rdx, trivial⟩
      trivial trivial trivial
  refine exec_at (infix_of b11_in_code (by simp [b11]) hp) run_b11 hwf nofun hpc hm
    fun st' hm' hpc' ↦ ?_
  obtain ⟨hmid, hw, hw8, hw16, hw24⟩ := after_eq run_b11 ▸ b11_facts
  have hf' := Frame.of_block hc.frame hwf hm' hmid slots_le
  have hadd := addTerm_found (c := cc m0) hj heq hne
  have hT := hc.termAt hF hj
  have hunw : NativeRustcVm.NoWrap u 32 := hF.bn.sub (by omega)
  have hws : SameOutside st.data.dmem st'.data.dmem (InRange (u + BitVec.ofNat 64 8) 24) :=
    fun q hq ↦ hm'.get?_mem0 hwf fun ⟨w, hw', b', sz', hb', h1, h2⟩ ↦ hq (by
      obtain ⟨hr, h3, h4⟩ := hw w hw'
      rw [hr] at hb'
      change ([(fb m0, 66), (u, 32), (reg m0 .rdx, 24)] : List (BitVec 64 × Nat))[1]? = some (b', sz') at hb'
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact inRange_of_written hunw (by omega) h1 h2 h3 h4)
  have hcoef : EWAt st'.data.dmem (bb m0 + BitVec.ofNat 64 (8 + 32 * j + 8))
      (f[j].coeff + cc m0) := by
    have hW := Arrays.ewAt_of_writes hm' (r := 1) (o := 8) rfl (by omega) hw8 hw16 hw24
    rw [NativeRustcVm.addr_add_add] at hW
    simp only [Sym.eval, Arrays.xor_eval, Arrays.ewArg_xor] at hW
    rw [← Arrays.ewOf_loads, ← Arrays.ewOf_loads] at hW
    change EWAt st'.data.dmem _ (NativeRustcVm.ewOf st.data.dmem (u + 8#64) +
      NativeRustcVm.ewOf st.data.dmem (reg m0 .rdx + 0#64)) at hW
    have hf' : NativeRustcVm.ewOf st.data.dmem (u + 8#64) = f[j].coeff :=
      NativeRustcVm.ewOf_of_ewAt hT.coeff
    rwa [BitVec.add_zero, hc.coeff hF, hf'] at hW
  have hg : FormBufAt st'.data.dmem (bb m0) (FormW.addTerm f t.cols (cc m0)) := by
    rw [hadd]
    exact FormBufAt.modify hj (hc.formAt hF) hF.bn _ rfl
      (by rw [hu, NativeRustcVm.addr_add_add] at hws; exact hws) hcoef
  simp only [PcOk] at hpc'
  refine ok hp hF (hpc'.trans (hp.label NativeRustcVmX64.Vm.FormBufAddTerm.label_14_at)) hf'
    (by rw [hadd, Array.size_modify]; exact hF.form.len_le) hg fun q hq ↦ ?_
  rw [hws q fun h ↦ hq (Or.inl ?_)]
  · exact hc.same q fun h ↦ hq (Or.inr h)
  · show InRange (bb m0) lit% formBufBytes q
    rw [hu, NativeRustcVm.addr_add_add] at h
    exact NativeRustcVm.InRange.of_sub h hF.bn (by omega)

/-- What a turn of the search reaches: the end, or the head at the next term. -/
abbrev Turn (f : FormW) (t : TermW) (m0 : MachineData) (j : Nat) (st : MachineState) : Prop :=
  Post f t m0 st ∨ (st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.FormBufAddTerm.b5Offset) ∧ Head f t m0 (j + 1) st.data)

omit [Host] in
/-- The frame-only state of a body. -/
theorem match_regs [Labels] {f : FormW} {t : TermW} {m0 st : MachineData} (hc : Ctx f t m0 st) :
    Match (frameEnv m0 st 58 []) regsS st :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hc.frame.rsp_eval, trivial⟩ trivial trivial trivial

/-- **`.L9`** (`b4`): past the last term, `b12` appends or fails; else the head at the next term. -/
theorem next (hp : Placed code k) {f : FormW} {t : TermW} {m0 : MachineData} (hF : Facts f t m0)
    {j : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.FormBufAddTerm.b4Offset))
    (hN : Next f t m0 j st.data) : Eventually (step1 Host.exe) (Turn (k := k) f t m0 j) st := by
  have hb := hF.bnat
  have hn := hF.size_le
  have hlt := hN.lt
  have hwf := hF.wf0 hN.frame.kept (st := st.data)
  have hm := match_regs hN.toCtx
  refine exec_at (infix_of b4_in_code (by simp [b4]) hp) run_b4 hwf nofun hpc hm
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hq, hk, h10, hzf⟩ := after_eq run_b4 ▸ b4_facts
  have hs1 := hN.toSrch.quiet hwf hm hm1 hq hk
  have hr10 : reg st1.data .r9 = bb m0 + BitVec.ofNat 64 (8 + 32 * (j + 1)) := by
    rw [show reg st1.data .r9 = _ from hm1.regs .r9 _ h10]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .r9 = reg st.data .r9 from rfl, hN.r9, BitVec.add_comm,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  simp only [PcOk] at hpc1
  obtain ⟨hy, hn'⟩ := pc_cond hpc1
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
    Env.ofMachine_regs] at hy hn'
  rw [show st.data.regs.get64 .r9 = reg st.data .r9 from rfl, hN.r9,
    show st.data.regs.get64 .rcx = reg st.data .rcx from rfl, hN.rcx, BitVec.add_comm,
    BitVec.add_assoc, ← BitVec.ofNat_add, addr_beq (by omega) (by omega)] at hy hn'
  by_cases hend : j + 1 = f.size
  · have hpc2 := (hy (by simp; omega)).trans (hp.label NativeRustcVmX64.Vm.FormBufAddTerm.label_10_at)
    have hne : ∀ j' (hj : j' < f.size), f[j'].cols ≠ t.cols := fun j' hj ↦ hN.ne j' (by omega)
    -- `b12`
    have hwf2 := hF.wf0 hs1.frame.kept (st := st1.data)
    have hm2 := match_regs hs1.toCtx
    refine exec_at (infix_of b12_in_code (by simp [b12]) hp) run_b12 hwf2 nofun hpc2 hm2
      fun st2 hm2' hpc3 ↦ ?_
    obtain ⟨hq2, hk2, hzf2⟩ := after_eq run_b12 ▸ b12_facts
    have hc2 := (hs1.quiet hwf2 hm2 hm2' hq2 hk2).toCtx
    simp only [PcOk] at hpc3
    obtain ⟨hy3, hn3⟩ := pc_cond hpc3
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs] at hy3 hn3
    rw [show st1.data.regs.get64 .rax = reg st1.data .rax from rfl, hs1.rax,
      ofNat_beq (by omega) (by omega)] at hy3 hn3
    by_cases hcap : f.size = lit% formCap
    · exact Eventually.mono (full hp hF ((hn3 (by simpa using hcap)).trans
        (congrArg Host.addrOf (by rw [Nat.add_assoc]; exact congrArg (k + ·) NativeRustcVmX64.Vm.FormBufAddTerm.b12_next))) hc2 hcap hne)
        fun _ h ↦ Or.inl h
    · exact Eventually.mono (push hp hF ((hy3 (by simpa using hcap)).trans
        (hp.label NativeRustcVmX64.Vm.FormBufAddTerm.label_12_at)) hc2 (by omega) hne) fun _ h ↦ Or.inl h
  · have hpc2 := hn' (by simp; omega)
    exact .done _ (Or.inr ⟨hpc2.trans (congrArg Host.addrOf
      (by rw [Nat.add_assoc, NativeRustcVmX64.Vm.FormBufAddTerm.b4_next])), hs1, by omega, fun j' hj ↦ hN.ne j' hj, hr10⟩)

omit [Host] in
/-- Comparing two represented column indices at width 16 compares their natural values. -/
private theorem cmp16_eq {a b : Nat} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) :
    CmpOp.apply .eq .W16 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply]
  by_cases h : a = b
  · subst b; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro e
    have he := congrArg BitVec.toNat e
    simp [low] at he
    exact h (by omega)

/-- **A turn of the columns' comparison** `.L7`: all columns equal (`found`), a mismatch (`.L9`),
or the next column. -/
theorem inner_step (hp : Placed code k) {f : FormW} {t : TermW} {m0 : MachineData}
    (hF : Facts f t m0) {j c : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.FormBufAddTerm.b7Offset))
    (hI : Inner f t m0 j c st.data) :
    Eventually (step1 Host.exe) (fun s ↦ Turn (k := k) f t m0 j s ∨
      (s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.FormBufAddTerm.b7Offset) ∧ Inner f t m0 j (c + 1) s.data)) st := by
  have hb := hF.bnat
  have hn := hF.size_le
  have hd2 := hF.deg_le
  have hlt := hI.lt
  have hwf := hF.wf0 hI.frame.kept (st := st.data)
  have hm := match_regs hI.toCtx
  refine exec_at (infix_of b7_in_code (by simp [b7]) hp) run_b7 hwf nofun hpc hm
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hq, hk, hzf⟩ := after_eq run_b7 ▸ b7_facts
  have hk' : keepsRegs regsS (after b7 regsS) keepL = true := by
    simp only [keepsRegs, List.all_cons, Bool.and_eq_true] at hk ⊢; exact hk.2.2.2
  have hs1 := hI.toSrch.quiet hwf hm hm1 hq hk'
  have e1 := regs_eq_of hm hm1 hk
  simp only [PcOk] at hpc1
  obtain ⟨hy, hn'⟩ := pc_cond hpc1
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs] at hy hn'
  rw [show st.data.regs.get64 .rbx = reg st.data .rbx from rfl, hI.rbx,
    show st.data.regs.get64 .r15 = reg st.data .r15 from rfl, hI.r15,
    ofNat_beq (by omega) (by have := hI.le; omega)] at hy hn'
  have hdeg := hI.deg
  by_cases hend : t.cols.size = c
  · -- all columns equal
    have heq : f[j].cols = t.cols := Array.ext hdeg fun c' h1 h2 ↦ hI.pre c' (by omega)
    exact Eventually.mono (found hp hF ((hy (by simpa using hend)).trans (hp.label NativeRustcVmX64.Vm.FormBufAddTerm.label_13_at))
      hs1.toCtx hlt heq (fun j' hj ↦ hI.ne j' hj) ((e1 .r9 (by simp)).trans hI.r9))
      fun _ h ↦ Or.inl (Or.inl h)
  have hcl : c < t.cols.size := by have := hI.le; omega
  have hpc2 := hn' (by simpa using hend)
  -- `b8`: column `c`
  have hwf2 := hF.wf2 hs1.frame.kept (st := st1.data) (j := j) (by omega)
  have hr15 : reg st1.data .r14 = (bb m0 + BitVec.ofNat 64 (8 + 32 * j)) + BitVec.ofNat 64 2 := by
    rw [e1 .r14 (by simp), hI.r14, NativeRustcVm.addr_add_add]
  have hr12 : reg st1.data .r15 = BitVec.ofNat 64 c := (e1 .r15 (by simp)).trans hI.r15
  have hm2 : Match (frameEnv m0 st1.data 58 [((bb m0 + BitVec.ofNat 64 (8 + 32 * j)), 32), (pp m0, 32)]) colS st1.data := by
    refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hs1.frame.rsp_eval, ?_, ?_, trivial⟩ trivial
      ⟨?_, trivial⟩ trivial
    · show reg st1.data .r14 = (Sym.ptr 1 ((2 : Nat) : Int)).eval _
      rw [ptr_eval rfl]; exact hr15
    · show reg st1.data .r10 = (Sym.ptr 2 ((2 : Nat) : Int)).eval _
      rw [ptr_eval rfl]; exact hs1.r10
    · show (reg st1.data .r15).toNat < 2
      rw [hr12, BitVec.toNat_ofNat]; omega
  refine exec_at (infix_of b8_in_code (by simp [b8]) hp) run_b8 hwf2 nofun
    (hpc2.trans (congrArg Host.addrOf (by rw [Nat.add_assoc]; exact congrArg (k + ·) NativeRustcVmX64.Vm.FormBufAddTerm.b7_next))) hm2
    fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hq3, hk3, h12', hzf3⟩ := after_eq run_b8 ▸ b8_facts
  have hk3' : keepsRegs colS (after b8 colS) keepL = true := by
    simp only [keepsRegs, List.all_cons, Bool.and_eq_true] at hk3 ⊢; exact hk3.2.2
  have hs3 := hs1.quiet hwf2 hm2 hm3 hq3 hk3'
  have e3 := regs_eq_of hm2 hm3 hk3
  have hT := hs1.termAt hF hlt
  have htt := hs1.tAt hF
  have hidx : (BinOp.apply .mul .W64 ((frameEnv m0 st1.data 58
      [((bb m0 + BitVec.ofNat 64 (8 + 32 * j)), 32), (pp m0, 32)]).regs .r15)
      (BitVec.ofNat 64 2)).toNat = 2 * c := by
    simp only [BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, BitVec.toNat_mul,
      BitVec.toNat_ofNat]
    rw [show st1.data.regs.get64 .r15 = reg st1.data .r15 from rfl, hr12, BitVec.toNat_ofNat]
    omega
  have hcj : c < (f[j]'hlt).cols.size := by rw [hdeg]; exact hcl
  have l1 : (frameEnv m0 st1.data 58 [((bb m0 + BitVec.ofNat 64 (8 + 32 * j)), 32), (pp m0, 32)]).load 1 (2 + 2 * c) 2 =
      BitVec.ofNat 64 ((f[j]'hlt).cols[c]'hcj) := load_short (hT.cols_lt c hcj) (hT.cols c hcj)
  have l2 : (frameEnv m0 st1.data 58 [((bb m0 + BitVec.ofNat 64 (8 + 32 * j)), 32), (pp m0, 32)]).load 2 (2 + 2 * c) 2 =
      BitVec.ofNat 64 (t.cols[c]'hcl) := load_short (htt.cols_lt c hcl) (htt.cols c hcl)
  simp only [PcOk] at hpc3
  obtain ⟨hy3, hn3⟩ := pc_cond hpc3
  simp only [SBool.eval, Sym.eval] at hy3 hn3
  rw [hidx, l1, l2, zext16_nat (hT.cols_lt c hcj), cmp16_eq (hT.cols_lt c hcj) (htt.cols_lt c hcl)] at hy3 hn3
  have hr12' : reg st3.data .r15 = BitVec.ofNat 64 (c + 1) := by
    rw [show reg st3.data .r15 = _ from hm3.regs .r15 _ h12']
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [show st1.data.regs.get64 .r15 = reg st1.data .r15 from rfl, hr12, BitVec.ofNat_add]
  by_cases hceq : (f[j]'hlt).cols[c]'hcj = t.cols[c]'hcl
  · refine .done _ (Or.inr ⟨(hy3 (by simpa using hceq)).trans (hp.label NativeRustcVmX64.Vm.FormBufAddTerm.label_7_at),
      ⟨⟨hs3, hlt, fun j' hj ↦ hI.ne j' hj, (e3 .r9 (by simp)).trans (by
        rw [e1 .r9 (by simp)]; exact hI.r9)⟩, hdeg, by omega, fun c' hc' ↦ ?_, hr12',
        (e3 .r14 (by simp)).trans (by rw [hr15, NativeRustcVm.addr_add_add])⟩⟩)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc' with h | h
    · exact hI.pre c' h
    · subst h; exact hceq
  · -- a mismatch: `b9`, then `.L9`
    have hpc4 := hn3 (by simpa using hceq)
    have hwf4 := hF.wf0 hs3.frame.kept (st := st3.data)
    have hm4 := match_regs hs3.toCtx
    refine exec_at (infix_of b9_in_code (by simp [b9]) hp) run_b9 hwf4 nofun
      (hpc4.trans (congrArg Host.addrOf (by rw [Nat.add_assoc]; exact congrArg (k + ·) NativeRustcVmX64.Vm.FormBufAddTerm.b8_next))) hm4
      fun st5 hm5 hpc5 ↦ ?_
    obtain ⟨hq5, hk5⟩ := after_eq run_b9 ▸ b9_facts
    have hk5' : keepsRegs regsS (after b9 regsS) keepL = true := by
      simp only [keepsRegs, List.all_cons, Bool.and_eq_true] at hk5 ⊢; exact hk5.2
    have hs5 := hs3.quiet hwf4 hm4 hm5 hq5 hk5'
    have e5 := regs_eq_of hm4 hm5 hk5
    simp only [PcOk] at hpc5
    refine Eventually.mono (next hp hF (hpc5.trans (hp.label NativeRustcVmX64.Vm.FormBufAddTerm.label_9_at))
      ⟨hs5, hlt, fun j' hj ↦ ?_, ?_⟩) fun _ h ↦ Or.inl h
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact hI.ne j' h
      · subst h
        intro he
        exact hceq (by simp [he])
    · rw [e5 .r9 (by simp), e3 .r9 (by simp), e1 .r9 (by simp)]; exact hI.r9

/-- **The search's head** `.L5` (`b5`, `b6`): another degree goes on to `.L9`; else the columns'
comparison. -/
theorem head_step (hp : Placed code k) {f : FormW} {t : TermW} {m0 : MachineData}
    (hF : Facts f t m0) {j : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.FormBufAddTerm.b5Offset))
    (hH : Head f t m0 j st.data) :
    Eventually (step1 Host.exe) (fun s ↦ Turn (k := k) f t m0 j s ∨
      (s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.FormBufAddTerm.b7Offset) ∧ Inner f t m0 j 0 s.data)) st := by
  have hb := hF.bnat
  have hn := hF.size_le
  have hd2 := hF.deg_le
  have hlt := hH.lt
  have hwf := hF.wf1 hH.frame.kept (st := st.data) (j := j) (by omega)
  have hm : Match (frameEnv m0 st.data 58 [((bb m0 + BitVec.ofNat 64 (8 + 32 * j)), 32)]) degS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.frame.rsp_eval, Transcript.known_ptr rfl hH.r9, trivial⟩
      trivial trivial trivial
  refine exec_at (infix_of b5_in_code (by simp [b5]) hp) run_b5 hwf nofun hpc hm
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hq, hk, hzf⟩ := after_eq run_b5 ▸ b5_facts
  have hk' : keepsRegs degS (after b5 degS) keepL = true := by
    simp only [keepsRegs, List.all_cons, Bool.and_eq_true] at hk ⊢; exact hk.2
  have hs1 := hH.toSrch.quiet hwf hm hm1 hq hk'
  have e1 := regs_eq_of hm hm1 hk
  have hT := hH.termAt hF hlt
  have hdj := hT.degree_le
  have l0 : (frameEnv m0 st.data 58 [((bb m0 + BitVec.ofNat 64 (8 + 32 * j)), 32)]).load 1 0 2 =
      BitVec.ofNat 64 (f[j]'hlt).cols.size := load_short (by omega) (by simpa using hT.degree)
  simp only [PcOk] at hpc1
  obtain ⟨hy, hn'⟩ := pc_cond hpc1
  simp only [SBool.eval, Sym.eval, Env.ofMachine_regs] at hy hn'
  rw [l0, show st.data.regs.get64 .r8 = reg st.data .r8 from rfl, hH.r8,
    cmp16_eq (by omega) (by omega)] at hy hn'
  have hr10 : reg st1.data .r9 = (bb m0 + BitVec.ofNat 64 (8 + 32 * j)) := (e1 .r9 (by simp)).trans hH.r9
  by_cases hdeg : (f[j]'hlt).cols.size = t.cols.size
  · have hpc2 := hn' (by simpa using hdeg)
    -- `b6`
    have hwf2 := hF.wf0 hs1.frame.kept (st := st1.data)
    have hm2 := match_regs hs1.toCtx
    refine exec_at (infix_of b6_in_code (by simp [b6]) hp) run_b6 hwf2 nofun
      (hpc2.trans (congrArg Host.addrOf (by rw [Nat.add_assoc]; exact congrArg (k + ·) NativeRustcVmX64.Vm.FormBufAddTerm.b5_next))) hm2
      fun st3 hm3 hpc3 ↦ ?_
    obtain ⟨hq3, hk3, h15, h12⟩ := after_eq run_b6 ▸ b6_facts
    have hk3' : keepsRegs regsS (after b6 regsS) keepL = true := by
      simp only [keepsRegs, List.all_cons, Bool.and_eq_true] at hk3 ⊢; exact hk3.2
    have hs3 := hs1.quiet hwf2 hm2 hm3 hq3 hk3'
    have e3 := regs_eq_of hm2 hm3 hk3
    simp only [PcOk] at hpc3
    refine .done _ (Or.inr ⟨hpc3.trans (congrArg Host.addrOf
      (by rw [Nat.add_assoc, NativeRustcVmX64.Vm.FormBufAddTerm.b6_next])), ⟨⟨hs3, hlt, fun j' hj ↦ hH.ne j' hj,
        (e3 .r9 (by simp)).trans hr10⟩, hdeg, by omega, fun c' hc' ↦ absurd hc' (by omega),
        hm3.regs .r15 _ h12, ?_⟩⟩)
    rw [show reg st3.data .r14 = _ from hm3.regs .r14 _ h15]
    simp only [Sym.eval, SBool.eval, BinOp.apply, low_W64, ext_W64,
      Env.ofMachine_regs]
    rw [show st1.data.regs.get64 .r8 = reg st1.data .r8 from rfl, hs1.r8,
      show st1.data.regs.get64 .r9 = reg st1.data .r9 from rfl, hr10, cmp16_small hd2]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [NativeRustcVm.addr_add_add]
  · have hpc2 := (hy (by simpa using hdeg)).trans (hp.label NativeRustcVmX64.Vm.FormBufAddTerm.label_9_at)
    exact Eventually.mono (next hp hF hpc2 ⟨hs1, hlt, fun j' hj ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
        · exact hH.ne j' h
        · subst h
          intro he
          exact hdeg (by rw [he]), hr10⟩) fun _ h ↦ Or.inl h

/-- **A turn of the search**: from the head at term `j`, the end or the head at `j + 1`. -/
theorem turn (hp : Placed code k) {f : FormW} {t : TermW} {m0 : MachineData} (hF : Facts f t m0)
    {j : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.FormBufAddTerm.b5Offset))
    (hH : Head f t m0 j st.data) : Eventually (step1 Host.exe) (Turn (k := k) f t m0 j) st := by
  refine Eventually.bind (head_step hp hF hpc hH) fun s h ↦ ?_
  rcases h with h | ⟨hpc', hI⟩
  · exact .done _ h
  · refine Sym.loop (fun n s ↦ s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.FormBufAddTerm.b7Offset) ∧ ∃ c, t.cols.size - c = n ∧
      Inner f t m0 j c s.data) (fun n s ⟨hpc, c, hn, hI⟩ ↦ ?_) ⟨hpc', 0, rfl, hI⟩
    refine Eventually.mono (inner_step hp hF hpc hI) fun s' h ↦ ?_
    rcases h with h | ⟨hpc'', hI'⟩
    · exact Or.inl h
    · exact Or.inr ⟨t.cols.size - (c + 1), by have := hI'.le; omega, hpc'', c + 1, rfl, hI'⟩

/-- **`FormBuf::add_term`'s contract.** -/
theorem formBufAddTerm_spec (hp : Placed code k) (f : FormW) (t : TermW) :
    Spec (Labels.label NativeRustcVmX64.Vm.FormBufAddTerm.entryLabel) (FormBufAddTermPre f t) (FormBufAddTermPost f t) := by
  intro m0 hpre
  have hF := Facts.of_pre hpre
  have hb := hF.bnat
  have hn := hF.size_le
  have hd2 := hF.deg_le
  rw [show Labels.label NativeRustcVmX64.Vm.FormBufAddTerm.entryLabel = Host.addrOf (k + NativeRustcVmX64.Vm.FormBufAddTerm.b0Offset) from hp.label NativeRustcVmX64.Vm.FormBufAddTerm.entry_at]
  let rest : List (BitVec 64 × Nat) := [(bb m0, 8), (pp m0, 32)]
  have b0' : NativeRustcVm.Apart (fb m0) (58 + 8) (bb m0) 8 := by
    have := hF.bfr (o := 0) (n := 8) (by omega) (by omega)
    rwa [BitVec.add_zero] at this
  have a12 : NativeRustcVm.Apart (bb m0) 8 (pp m0) 32 := by
    have := apart_offs (o := 0) (n := 8) (o' := 0) (n' := 32) hF.apart hF.bn hF.pn
      (by omega) (by omega) (by omega) (by omega)
    rwa [BitVec.add_zero, BitVec.add_zero] at this
  have hwf : (frameEnv m0 m0 58 rest).WF := hF.wf (fun _ h ↦ h) (by
      intro x hx
      simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨hF.bm.mono (by omega), hF.bn.mono (by omega)⟩
      · exact ⟨hF.pm, hF.pn⟩)
    (Transcript.pairwise3 b0' hF.pfr a12)
  have hm : Match (frameEnv m0 m0 58 rest) entryS m0 :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨Transcript.match_rsp, Transcript.known_ptr rfl rfl,
      Transcript.known_ptr rfl rfl, trivial⟩ trivial trivial trivial
  have hcnt : (frameEnv m0 m0 58 rest).load 1 0 8 = BitVec.ofNat 64 f.size := by
    refine (Arrays.load_word ?_).trans (toBitVec_toUInt64 _)
    rw [show (frameEnv m0 m0 58 rest).base 1 = bb m0 from rfl, BitVec.add_zero]
    exact hF.form.len
  have hdeg : (frameEnv m0 m0 58 rest).load 2 0 2 = BitVec.ofNat 64 t.cols.size := by
    refine load_short (by omega) ?_
    rw [show (frameEnv m0 m0 58 rest).base 2 = pp m0 from rfl, BitVec.add_zero]
    exact hF.term.degree
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf nofun hm
    fun st0 hm0 hpc0 ↦ ?_
  simp only [PcOk, NativeRustcVmX64.Vm.FormBufAddTerm.b0_length] at hpc0
  obtain ⟨-, hn0⟩ := pc_cond hpc0
  have hpc1 := hn0 (by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hcnt]
    rw [ofNat_ult (x := f.size) (y := lit% formCap) (by omega) (by omega),
      ofNat_beq (x := f.size) (y := lit% formCap) (by omega) (by omega)]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_and, not_not]
    omega)
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) (exec_after run_b0 run_b1) hwf nofun hpc1
    hm0 fun st1 hm1 hpc2 ↦ ?_
  obtain ⟨hpro, hw, h8, h9, hax, hdi, hsi, hdx, hzf⟩ := after_eq run_b1 ▸ b1_facts
  have hf1 := Frame.of_prologue (Frame.entry (m0 := m0) (F := 58)) hwf hm1 hpro slots_le slots_cs
  have hc1 : Ctx f t m0 st1.data := by
    refine ⟨hf1, fun q hq ↦ hm1.get?_mem0 hwf fun hW ↦ hq ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Arrays.written_region0 (k := 58) rfl hwf (by omega) hw hW
    · rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ hdi]; exact Transcript.eval_ptr rfl
    · rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hsi]; exact Transcript.eval_ptr rfl
    · exact hm1.regs .rdx _ hdx
    · rw [show reg st1.data .rax = _ from hm1.regs .rax _ hax]; exact hcnt
    · rw [show reg st1.data .rcx = _ from hm1.regs .rcx _ h8]
      simp only [endS, nS, Sym.eval, BinOp.apply, low_W64, ext_W64, hcnt]
      rw [show (frameEnv m0 m0 58 rest).base 1 + BitVec.ofInt 64 0 = bb m0 by
        rw [Transcript.ofInt_zero64, BitVec.add_zero]; rfl]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
        show Width.W64.bits = 64 from rfl, show shiftCount .W64 5#64 = 5 from rfl]
      omega
    · rw [show reg st1.data .r8 = _ from hm1.regs .r8 _ h9]
      simp only [Sym.eval, hdeg, zext16_nat (by omega : t.cols.size < 2 ^ 16)]
  simp only [PcOk] at hpc2
  obtain ⟨hy, hn'⟩ := pc_cond hpc2
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hcnt,
    BitVec.and_self] at hy hn'
  rw [ofNat_beq (by omega) (by omega)] at hy hn'
  by_cases hz : f.size = 0
  · exact push hp hF ((hy (by simpa using hz)).trans (hp.label NativeRustcVmX64.Vm.FormBufAddTerm.label_12_at)) hc1 (by omega)
      fun j hj ↦ absurd hj (by omega)
  have hpc3 := hn' (by simpa using hz)
  -- `b2`
  have hwf2 := hF.wf0 hc1.frame.kept (st := st1.data)
  have hm2 := match_regs hc1
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) run_b2 hwf2 nofun
    (hpc3.trans (congrArg Host.addrOf (by rw [Nat.add_assoc]; exact congrArg (k + ·) NativeRustcVmX64.Vm.FormBufAddTerm.b1_next))) hm2
    fun st2 hm2' hpc4 ↦ ?_
  obtain ⟨hq, hk, h10, h11, hbx, h14⟩ := after_eq run_b2 ▸ b2_facts
  have hc2 := hc1.quiet hwf2 hm2 hm2' hq hk
  have hlt3 : CmpOp.apply .ult .W16 ((frameEnv m0 st1.data 58 []).regs .r8)
      (BitVec.ofNat 64 3) = true := by
    show CmpOp.apply .ult .W16 (reg st1.data .r8) _ = true
    rw [hc1.r8, cmp16_small hd2]
  have hH : Head f t m0 0 st2.data := by
    refine ⟨⟨hc2, ?_, hm2'.regs .r11 _ hbx, ?_⟩, Nat.pos_of_ne_zero hz, fun j' hj ↦ absurd hj (by omega), ?_⟩
    · rw [show reg st2.data .r10 = _ from hm2'.regs .r10 _ h11]
      simp only [Sym.eval, SBool.eval, BinOp.apply, low_W64, ext_W64, hlt3, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      show reg st1.data .rsi + _ = _
      rw [hc1.rsi]
    · rw [show reg st2.data .rbx = _ from hm2'.regs .rbx _ h14]
      simp only [Sym.eval, SBool.eval, cmp16_small hd2, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Env.ofMachine_regs, show st1.data.regs.get64 .r8 = reg st1.data .r8 from rfl, hc1.r8,
        trunc32_nat (by omega : t.cols.size < 2 ^ 32), zext16_nat (by omega : t.cols.size < 2 ^ 16)]
    · rw [show reg st2.data .r9 = _ from hm2'.regs .r9 _ h10]
      simp only [Sym.eval, Env.ofMachine_regs, BinOp.apply, low_W64, ext_W64]
      rw [show st1.data.regs.get64 .rdi = reg st1.data .rdi from rfl, hc1.rdi]
  simp only [PcOk] at hpc4
  refine Sym.loop (fun n s ↦ s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.FormBufAddTerm.b5Offset) ∧ ∃ j, f.size - j = n ∧
      Head f t m0 j s.data) (fun n s ⟨hpc, j, hnj, hH⟩ ↦ ?_)
    ⟨hpc4.trans (hp.label NativeRustcVmX64.Vm.FormBufAddTerm.label_5_at), 0, rfl, hH⟩
  refine Eventually.mono (turn hp hF hpc hH) fun s' h ↦ ?_
  rcases h with h | ⟨hpc', hH'⟩
  · exact Or.inl h
  · exact Or.inr ⟨f.size - (j + 1), by have := hH'.lt; omega, hpc', j + 1, rfl, hH'⟩

end

end NativeRustcVmX64.Layout.FormBufAddTerm
