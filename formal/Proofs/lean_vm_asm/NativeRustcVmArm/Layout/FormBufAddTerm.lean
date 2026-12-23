module

public import Bridge.NativeRustcVmArm.Code.Vm.FormBufAddTerm.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Memcpy.Names
public import NativeRustcVmArm.Layout.FormBufAddTerm.Exec
public import NativeRustcVmArm.Layout.Frame
public import NativeRustcVmArm.Layout.FormBufAddTerm.Lemmas
public import NativeRustcVmArm.Arrays.Common

/-!
# `FormBuf::add_term`

`b0`, `b1` read the count `n` and the degree `d` of `t`. The search (`.L4`, `Head i`) compares
term `i`'s degree with `d` (`b4`), then its columns with `t`'s, one halfword a turn
(`.L6`, `Inner i j`: `b6`, `b7`); a mismatch goes on to the next term (`.L3`, `Next i`: `b3`). A
term with `t`'s columns gets `c` added to its coefficient (`.L8`, `b9`: `found`); past the last
term (`b10`), the term is appended (`.L11`, `b12`: `push`) if there is room, else `None`
(`b11`: `full`). The model's `addTerm` finds the same term (`addTerm_found`, `addTerm_none`).
-/

namespace NativeRustcVmArm.Layout.FormBufAddTerm

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.FormBufAddTerm
open NativeVm.Model NativeRustcVm.Layout NativeRustcVmArm.Layout.Forms
open NativeRustcVm.Transcript (off)
open NativeRustcVm (WordAt EWAt addr_add_add addr_add_zero toNat_add_ofNat shortBytes wordBytes)

public section

theorem ptr_zero_eval [Labels] (env : Env) (r : Nat) : (Sym.ptr r 0).eval env = env.base r := by
  simp [Sym.eval]

theorem toBitVec_toUInt64 (n : Nat) : n.toUInt64.toBitVec = BitVec.ofNat 64 n := rfl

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

/-- A register no block's run changed. -/
theorem reg_keep [Labels] {env : Env} {S₀ S₁ : SState} {m₀ m : MachineData} (hm₀ : Match env S₀ m₀)
    (hm : Match env S₁ m) (x : XReg) (h₀ : S₀.reg x = some (.reg x))
    (h : S₁.reg x = some (.reg x)) : m.regs.getXReg x = m₀.regs.getXReg x :=
  Match.reg_eq hm₀ hm h₀ h

/-- A register kept, then its value. -/
theorem tb {a b : UInt64} {c : BitVec 64} (h : a = b) (h' : b.toBitVec = c) : a.toBitVec = c :=
  h ▸ h'

theorem ofNat_beq {w : Nat} {x y : Nat} (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    (BitVec.ofNat w x == BitVec.ofNat w y) = decide (x = y) := by
  by_cases h : x = y
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
    exact h this

theorem ofNat_ult {w : Nat} {x y : Nat} (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    (BitVec.ofNat w x).ult (BitVec.ofNat w y) = decide (x < y) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem low32 (n : Nat) :
    (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd _ (by native_decide)

private theorem degree_lt3 {d : Nat} (hd : d ≤ 2) :
    ((BitVec.ofNat 64 d).setWidth 32).ult ((3#64).setWidth 32) = true := by
  rw [low32, show (3#64).setWidth 32 = 3#32 from rfl, ofNat_ult (by omega) (by native_decide)]
  exact decide_eq_true (by omega)

/-- The caller's arguments and memory outside the save/temporary frame, until the search ends. -/
abbrev Fr (m0 st : MachineData) := Layout.Frame m0 96 formBufAddTermStack slots
  (InRange m0.regs.X0.toBitVec formBufBytes) st

structure Ctx (m0 st : MachineData) : Prop where
  frame : Fr m0 st
  same : SameOutside m0.dmem st.dmem (InRange (fbase m0 96) 96)
  regs : ∀ r ∈ args, st.regs.getXReg r = m0.regs.getXReg r

theorem Ctx.step [Labels] {m0 st st' : MachineData} {rs : List (BitVec 64 × Nat)} {S₀ S₁ : SState}
    (hc : Ctx m0 st) (hm₀ : Match (Env.ofMachine st rs) S₀ st)
    (hm : Match (Env.ofMachine st rs) S₁ st') (hwf : (Env.ofMachine st rs).WF)
    (hk : ok S₀ S₁ = true) : Ctx m0 st' := by
  simp only [ok, Bool.and_eq_true, List.isEmpty_iff] at hk
  obtain ⟨⟨hk, ha⟩, hmem⟩ := hk
  have hs := Match.saved hm₀ hm hwf rfl hk
  have hd := hm.dmem_eq hwf hmem
  exact ⟨hc.frame.call (NativeRustcVm.SameOutside.of_eq hd (fun _ ↦ False)) hs
      (fun _ h ↦ False.elim h) (fun _ _ _ _ h ↦ h),
    fun p hp ↦ hd ▸ hc.same p hp,
    fun r hr ↦ (Arrays.regs_eq_of hm₀ hm args ha r hr).trans (hc.regs r hr)⟩

theorem Ctx.x0 {m0 st : MachineData} (hc : Ctx m0 st) : st.regs.X0 = m0.regs.X0 :=
  hc.regs .X0 (by simp [args])
theorem Ctx.x1 {m0 st : MachineData} (hc : Ctx m0 st) : st.regs.X1 = m0.regs.X1 :=
  hc.regs .X1 (by simp [args])
theorem Ctx.x2 {m0 st : MachineData} (hc : Ctx m0 st) : st.regs.X2 = m0.regs.X2 :=
  hc.regs .X2 (by simp [args])

/-- The value of a register a block's final state gives. -/
theorem reg_val [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r : XReg}
    {v : Sym} (h : S.reg r = some v) : (m.regs.getXReg r).toBitVec = v.eval env :=
  hm.regs r v h

/-- The buffer. -/
abbrev bb (m0 : MachineData) : BitVec 64 := m0.regs.X0.toBitVec
/-- The term. -/
abbrev pp (m0 : MachineData) : BitVec 64 := m0.regs.X1.toBitVec
/-- The coefficient added. -/
abbrev cc (m0 : MachineData) : EW := NativeRustcVm.ewOf m0.dmem m0.regs.X2.toBitVec

/-- **The search's head** `.L4`: terms before `i` have other columns. -/
structure Head (f : FormW) (t : TermW) (m0 : MachineData) (i : Nat) (st : MachineData) : Prop where
  ctx : Ctx m0 st
  lt : i < f.size
  ne : ∀ j (hj : j < i), (f[j]'(Nat.lt_trans hj lt)).cols ≠ t.cols
  x19 : st.regs.X19 = f.size.toUInt64
  x20 : st.regs.X20.toBitVec = bb m0 + BitVec.ofNat 64 (8 + 32 * f.size)
  x21 : st.regs.X21 = t.cols.size.toUInt64
  x10 : st.regs.X10.toBitVec = pp m0 + BitVec.ofNat 64 2
  x11 : st.regs.X11 = t.cols.size.toUInt64
  x8 : st.regs.X8.toBitVec = bb m0 + BitVec.ofNat 64 (8 + 32 * i)
  x12 : st.regs.X12.toBitVec = bb m0 + BitVec.ofNat 64 (8 + 32 * i)

/-- **At `.L3`**: terms up to `i` have other columns, X12 at the next. -/
structure Next (f : FormW) (t : TermW) (m0 : MachineData) (i : Nat) (st : MachineData) : Prop where
  ctx : Ctx m0 st
  lt : i < f.size
  ne : ∀ j (hj : j < i + 1), (f[j]'(Nat.lt_of_lt_of_le hj lt)).cols ≠ t.cols
  x19 : st.regs.X19 = f.size.toUInt64
  x20 : st.regs.X20.toBitVec = bb m0 + BitVec.ofNat 64 (8 + 32 * f.size)
  x21 : st.regs.X21 = t.cols.size.toUInt64
  x10 : st.regs.X10.toBitVec = pp m0 + BitVec.ofNat 64 2
  x11 : st.regs.X11 = t.cols.size.toUInt64
  x12 : st.regs.X12.toBitVec = bb m0 + BitVec.ofNat 64 (8 + 32 * (i + 1))

/-- **The columns' comparison** `.L6`: term `i` has `t`'s degree, its first `j` columns are
`t`'s. -/
structure Inner (f : FormW) (t : TermW) (m0 : MachineData) (i j : Nat) (st : MachineData) :
    Prop where
  ctx : Ctx m0 st
  lt : i < f.size
  ne : ∀ j' (hj : j' < i), (f[j']'(Nat.lt_trans hj lt)).cols ≠ t.cols
  deg : (f[i]'lt).cols.size = t.cols.size
  le : j ≤ t.cols.size
  pre : ∀ j' (hj : j' < j), (f[i]'lt).cols[j']'(by rw [deg]; omega) = t.cols[j']'(by omega)
  x19 : st.regs.X19 = f.size.toUInt64
  x20 : st.regs.X20.toBitVec = bb m0 + BitVec.ofNat 64 (8 + 32 * f.size)
  x21 : st.regs.X21 = t.cols.size.toUInt64
  x10 : st.regs.X10.toBitVec = pp m0 + BitVec.ofNat 64 2
  x11 : st.regs.X11 = t.cols.size.toUInt64
  x8 : st.regs.X8.toBitVec = bb m0 + BitVec.ofNat 64 (8 + 32 * i)
  x12 : st.regs.X12.toBitVec = bb m0 + BitVec.ofNat 64 (8 + 32 * (i + 1))
  x13 : st.regs.X13.toBitVec = bb m0 + BitVec.ofNat 64 (8 + 32 * i + (2 + 2 * j))
  x15 : st.regs.X15.toBitVec = pp m0 + BitVec.ofNat 64 (2 + 2 * j)
  x14 : st.regs.X14.toNat = t.cols.size - j

/-- `add_term`'s postcondition, reached. -/
abbrev Post (f : FormW) (t : TermW) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ FormBufAddTermPost f t m0 st.data
/-- The facts of the precondition the blocks use. -/
structure Facts (f : FormW) (t : TermW) (m0 : MachineData) : Prop where
  stack : StackOk m0 formBufAddTermStack
  form : FormBufAt m0.dmem (bb m0) f
  term : TermWAt m0.dmem (pp m0) t
  bm : NativeRustcVm.Mapped m0.dmem (bb m0) 7912
  bn : NativeRustcVm.NoWrap (bb m0) 7912
  bo : OffStack m0 (bb m0) 7912 formBufAddTermStack
  pm : NativeRustcVm.Mapped m0.dmem (pp m0) 32
  pn : NativeRustcVm.NoWrap (pp m0) 32
  po : OffStack m0 (pp m0) 32 formBufAddTermStack
  cm : NativeRustcVm.Mapped m0.dmem m0.regs.X2.toBitVec 24
  cn : NativeRustcVm.NoWrap m0.regs.X2.toBitVec 24
  co : OffStack m0 m0.regs.X2.toBitVec 24 formBufAddTermStack
  apart : NativeRustcVm.Apart (bb m0) 7912 (pp m0) 32
  coefApart : NativeRustcVm.Apart (bb m0) 7912 m0.regs.X2.toBitVec 24

theorem Facts.of_pre {f : FormW} {t : TermW} {m0 : MachineData} (h : FormBufAddTermPre f t m0) :
    Facts f t m0 := by
  obtain ⟨hs, hf, ht, hB, hbo, hP, hpo, hC, hco, hbp, hbc⟩ := h
  exact ⟨hs, hf, ht, hB.1, hB.2, hbo, hP.1, hP.2, hpo, hC.1, hC.2, hco, hbp, hbc⟩

theorem Facts.size_le {f : FormW} {t : TermW} {m0 : MachineData} (h : Facts f t m0) :
    f.size ≤ 247 := h.form.len_le

theorem Facts.deg_le {f : FormW} {t : TermW} {m0 : MachineData} (h : Facts f t m0) :
    t.cols.size ≤ 2 := h.term.degree_le

theorem Facts.bnat {f : FormW} {t : TermW} {m0 : MachineData} (h : Facts f t m0) :
    (bb m0).toNat + 7912 ≤ 2 ^ 64 := h.bn

theorem Facts.pnat {f : FormW} {t : TermW} {m0 : MachineData} (h : Facts f t m0) :
    (pp m0).toNat + 32 ≤ 2 ^ 64 := h.pn

/-- A sub-range of the buffer, readable in a state that kept memory. -/
theorem Facts.sub_b {f : FormW} {t : TermW} {m0 st : MachineData} (h : Facts f t m0)
    (hk : Kept m0.dmem st.dmem) {o n : Nat} (hon : o + n ≤ 7912) :
    NativeRustcVm.Mapped st.dmem (bb m0 + BitVec.ofNat 64 o) n ∧
      NativeRustcVm.NoWrap (bb m0 + BitVec.ofNat 64 o) n :=
  ⟨fun i hi ↦ hk _ ((h.bm.sub hon) i hi), h.bn.sub hon⟩

theorem Facts.sub_p {f : FormW} {t : TermW} {m0 st : MachineData} (h : Facts f t m0)
    (hk : Kept m0.dmem st.dmem) {o n : Nat} (hon : o + n ≤ 32) :
    NativeRustcVm.Mapped st.dmem (pp m0 + BitVec.ofNat 64 o) n ∧
      NativeRustcVm.NoWrap (pp m0 + BitVec.ofNat 64 o) n :=
  ⟨fun i hi ↦ hk _ ((h.pm.sub hon) i hi), h.pn.sub hon⟩

theorem Ctx.sameOff {m0 st : MachineData} (hc : Ctx m0 st) {b : BitVec 64} {n : Nat}
    (hS : StackOk m0 formBufAddTermStack) (hn : NativeRustcVm.NoWrap b n)
    (hap : OffStack m0 b n formBufAddTermStack) : Same m0.dmem st.dmem b n :=
  NativeRustcVm.Layout.Same.of_sameOutside hc.same fun _ hj ↦
    Arrays.not_inRange_of_apart hap hn (Arrays.stack_noWrap hS) hj

/-- A sub-range of the buffer and one of the term are apart. -/
theorem Facts.apart_bp {f : FormW} {t : TermW} {m0 : MachineData} (h : Facts f t m0) {o n o' n' : Nat}
    (hon : o + n ≤ 7912) (hon' : o' + n' ≤ 32) (hn : 0 < n) (hn' : 0 < n') :
    NativeRustcVm.Apart (bb m0 + BitVec.ofNat 64 o) n (pp m0 + BitVec.ofNat 64 o') n' := by
  have hb := h.bnat
  have hp := h.pnat
  have h1 := toNat_add_ofNat (a := bb m0) (i := o) (by omega)
  have h2 := toNat_add_ofNat (a := pp m0) (i := o') (by omega)
  have := h.apart
  unfold NativeRustcVm.Apart at *
  omega

/-- Term `i` of the buffer. -/
theorem Facts.termAt {f : FormW} {t : TermW} {m0 : MachineData} (h : Facts f t m0) {i : Nat}
    (hi : i < f.size) : TermWAt m0.dmem (bb m0 + BitVec.ofNat 64 (8 + 32 * i)) f[i] := by
  have := h.form.terms i hi
  rwa [term_addr] at this

variable [Host] {k : Nat}

/-! ## The ends -/
theorem pc_of {pc : Int64} {a b : Nat} (h : pc = Host.addrOf a) (e : a = b) : pc = Host.addrOf b :=
  e ▸ h

omit [Host] in
/-- The scan's frame and a disjoint, mapped operand. -/
private theorem wf_frame_pair [Labels] {f : FormW} {t : TermW} {m0 st : MachineData}
    (hF : Facts f t m0) (hf : Fr m0 st) {b : BitVec 64} {n : Nat}
    (hr : Readable st b n) (ha : NativeRustcVm.Apart (fbase m0 96) 96 b n) :
    (Env.ofMachine st [(fbase m0 96, 96), (b, n)]).WF := by
  obtain ⟨hm, hn, _⟩ := Arrays.frame_ok hF.stack (F := 96) (by native_decide)
  exact Env.wf_of ⟨⟨fun i hi ↦ hf.kept _ (hm i hi), hn⟩, hr, trivial⟩ (List.pairwise_pair.mpr ha)

omit [Host] in
private theorem frame_match [Labels] {f : FormW} {t : TermW} {m0 st : MachineData}
    (hF : Facts f t m0) (hf : Fr m0 st) :
    (Env.ofMachine st [(fbase m0 96, 96)]).WF ∧
      Match (Env.ofMachine st [(fbase m0 96, 96)]) exitS st := by
  obtain ⟨hm, hn, _⟩ := Arrays.frame_ok hF.stack (F := 96) (by native_decide)
  refine ⟨Arrays.wf_one (fun i hi ↦ hf.kept _ (hm i hi)) hn,
    match_ofMachine ⟨rfl, fun _ ↦ Arrays.frame_aligned hF.stack (by native_decide) rfl, trivial⟩ ?_
      trivial trivial trivial trivial⟩
  rw [hf.sp]; simp [Sym.eval]

omit [Host] in
private theorem bytes_copied {d d' : Mem 64} {b p : BitVec 64} {n o : Nat} {xs : List UInt8}
    (h : BytesAt d' b (NativeRustcArm.bytesOf d p n))
    (hx : BytesAt d (p + BitVec.ofNat 64 o) xs) (ho : o + xs.length ≤ n) :
    BytesAt d' (b + BitVec.ofNat 64 o) xs := by
  intro i hi
  have hw := h (o + i) (by simp [NativeRustcArm.bytesOf]; omega)
  simp only [NativeRustcArm.bytesOf, List.getElem_map, List.getElem_range] at hw
  have hv := hx i hi
  rw [addr_add_add] at hv
  rw [hv, Option.getD_some] at hw
  simpa only [addr_add_add] using hw

omit [Host] in
private theorem ew_copied {d d' : Mem 64} {b p : BitVec 64} {n o : Nat} {x : EW}
    (h : BytesAt d' b (NativeRustcArm.bytesOf d p n))
    (hx : EWAt d (p + BitVec.ofNat 64 o) x) (ho : o + 24 ≤ n) :
    EWAt d' (b + BitVec.ofNat 64 o) x :=
  bytes_copied h hx (by rwa [NativeRustcVm.length_ewBytes])

omit [Host] in
private theorem slotA {f : FormW} {t : TermW} {m0 : MachineData} (hF : Facts f t m0) {o n : Nat}
    (h : o + n ≤ 7912) (hn : 0 < n) : OffStack m0 (bb m0 + BitVec.ofNat 64 o) n formBufAddTermStack :=
  offStack_sub hF.bo hF.bn h hn

omit [Host] in
private theorem half_write [Labels] {m st : MachineData} {fb u : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine m [(fb, 96), (u, 32)]) S st)
    {o v : Nat} {s : Sym} (ho : o + 2 ≤ 32)
    (hw : ∀ i < 2, findWrite 1 (o + i) S.mem = some (s, i))
    (hv : s.eval (Env.ofMachine m [(fb, 96), (u, 32)]) = BitVec.ofNat 64 v) :
    BytesAt st.dmem (u + BitVec.ofNat 64 o) (shortBytes v) := by
  have h := hm.bytesAt_write (r := 1) (o := o) (n := 2) rfl ho hw
  rw [hv] at h
  unfold shortBytes wordBytes
  rw [show v.toUInt64 = UInt64.ofBitVec (BitVec.ofNat 64 v) from rfl, Hasher.wordBytes_ofBitVec]
  exact h

/-- A new monomial: copy the packed coefficient without assuming anything about padding bytes. -/
theorem push (hp : Placed code k) (hmc : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost) {f : FormW} {t : TermW} {m0 : MachineData} (hF : Facts f t m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b12Offset)) (hc : Ctx m0 st.data)
    (hlt : f.size < 247) (hne : ∀ j (hj : j < f.size), f[j].cols ≠ t.cols)
    (h19 : st.data.regs.X19 = f.size.toUInt64)
    (h20 : st.data.regs.X20.toBitVec = bb m0 + BitVec.ofNat 64 (8 + 32 * f.size))
    (h21 : st.data.regs.X21 = t.cols.size.toUInt64) : Eventually (step1 Host.exe) (Post f t m0) st := by
  let u := bb m0 + BitVec.ofNat 64 (8 + 32 * f.size)
  let fb := fbase m0 96
  let c := m0.regs.X2.toBitVec
  have hS := hF.stack
  have hb := hF.bnat
  have hFle : 96 ≤ formBufAddTermStack := by native_decide
  have hpa : OffStack m0 (pp m0) 6 formBufAddTermStack := by
    have h := offStack_sub hF.po hF.pn (o := 0) (j := 6) (by omega) (by native_decide)
    rwa [addr_add_zero] at h
  have hp6 := hF.sub_p hc.frame.kept (o := 0) (n := 6) (by omega)
  rw [addr_add_zero] at hp6
  let ep := Env.ofMachine st.data [(fb, 96), (pp m0, 6)]
  have ewf : ep.WF := wf_frame_pair hF hc.frame hp6 (Layout.apart_frame hS hFle hpa)
  have em : Match ep appendS st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ Arrays.frame_aligned hS hFle rfl, rfl, nofun, trivial⟩
      (by rw [hc.frame.sp, ptr_zero_eval]; rfl)
      ⟨by show _ = (Sym.ptr 1 0).eval ep; rw [ptr_zero_eval]; exact congrArg UInt64.toBitVec hc.x1,
        trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b12_in_code (by simp [b12]) hp) run_b12 ewf hpc em fun st1 hm1 hpc1 ↦ ?_
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq ewf rfl
  have hf1 := Frame.of_block hc.frame hS hFle em hm1 ewf (by native_decide)
    (fun p _ ↦ by rw [hd1]) (fun _ _ _ _ ↦ by rw [hd1])
  have r10 : st1.data.regs.X0.toBitVec = fb + BitVec.ofNat 64 8 := hm1.regs .X0 _ rfl
  have r11 : st1.data.regs.X1.toBitVec = c := (hm1.regs .X1 _ rfl).trans (congrArg UInt64.toBitVec hc.x2)
  have r12 : st1.data.regs.X2.toNat = 24 := congrArg BitVec.toNat (hm1.regs .X2 _ rfl)
  have hk19 := (Match.reg_eq em hm1 (r := .X19) rfl rfl).trans h19
  have hk20 := (congrArg UInt64.toBitVec (Match.reg_eq em hm1 (r := .X20) rfl rfl)).trans h20
  have hk21 := (Match.reg_eq em hm1 (r := .X21) rfl rfl).trans h21
  have hk24 : st1.data.regs.X24 = m0.regs.X0 := (UInt64.toBitVec_inj.mp (hm1.regs .X24 _ rfl)).trans hc.x0
  have hv22 : st1.data.regs.X22.toBitVec = ep.load 1 2 2 := hm1.regs .X22 _ rfl
  have hv23 : st1.data.regs.X23.toBitVec = ep.load 1 4 2 := hm1.regs .X23 _ rfl
  have hrc := Layout.frame_readable hS hFle hf1 (o := 8) (k := 24) (by native_decide)
  have hmc1 : MemcpyPre st1.data := by
    unfold MemcpyPre
    rw [r10, r11, r12]
    exact ⟨hrc.1, fun j hj ↦ hf1.kept _ (hF.cm j hj), hrc.2, hF.cn,
      Layout.apart_frame_sub hS hFle hF.co (by native_decide)⟩
  refine call_then hpc1 hmc hmc1 fun st2 hpc2 ⟨_, hcop1, hch1, hsv2⟩ ↦ ?_
  rw [r10, r11, r12] at hcop1
  rw [r10, r12] at hch1
  have hf2 : Fr m0 st2.data := hf1.call_local hS (C := 0) (o := 8) (n := 24) (by native_decide) (by native_decide) (by native_decide)
    (NativeRustcVm.SameOutside.mono hch1 fun _ h ↦ .inl h) hsv2
  have hcv : EWAt st1.data.dmem c (cc m0) := hd1 ▸
    EWAt.of_same (NativeRustcVm.ewAt_of_mapped hF.cm) (hc.sameOff hS hF.cn hF.co) le_rfl
  have hval0 : EWAt st2.data.dmem (fb + BitVec.ofNat 64 8) (cc m0) := by
    have h := ew_copied (o := 0) hcop1 (by rwa [addr_add_zero]) (by decide : 0 + 24 ≤ 24)
    rwa [addr_add_zero] at h
  have hForm2 : FormBufAt st2.data.dmem (bb m0) f := by
    have h := FormBufAt.of_same hF.form (hc.sameOff hS hF.bn hF.bo)
    have hap := Layout.apart_frame_sub hS hFle hF.bo (o := 8) (k := 24) (by native_decide)
    exact FormBufAt.of_same (hd1 ▸ h) (NativeRustcVm.Layout.Same.of_sameOutside hch1 fun j hj ↦
      Arrays.not_inRange_of_apart hap.symm hF.bn hrc.2 hj)
  have hua := slotA hF (o := 8 + 32 * f.size) (n := 32) (by omega) (by native_decide)
  have hru : Readable st2.data u 32 := hF.sub_b hf2.kept (by omega)
  let en := Env.ofMachine st2.data [(fb, 96), (u, 32)]
  have nwf : en.WF := wf_frame_pair hF hf2 hru (Layout.apart_frame hS hFle hua)
  have nm : Match en placeS st2.data :=
    match_ofMachine ⟨rfl, fun _ ↦ Arrays.frame_aligned hS hFle rfl, rfl, nofun, trivial⟩
      (by rw [hf2.sp, ptr_zero_eval]; rfl)
      ⟨by show _ = (Sym.ptr 1 0).eval en; rw [ptr_zero_eval]
          exact (congrArg UInt64.toBitVec (hsv2.1 .X20 rfl)).trans hk20,
        trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b13_in_code (by simp [b13]) hp) run_b13 nwf (pc_of hpc2 rfl)
    nm fun st3 hm3 hpc3 ↦ ?_
  have hch3 : SameOutside st2.data.dmem st3.data.dmem (InRange u 6) :=
    Match.sameOutside_of hm3 nwf _ fun p ⟨w, hw, b, sz, hr, h1, h2⟩ ↦ by
      obtain ⟨h0, hn⟩ := (after_eq run_b13 ▸ b13_prefix) w hw
      rw [h0] at hr
      change some (u, 32) = some (b, sz) at hr
      obtain ⟨rfl, rfl⟩ := Option.some.inj hr
      have he := inRange_of_written (o := 0) (k := 6) hru.2 (by native_decide) h1 h2 (by omega) hn
      rwa [addr_add_zero] at he
  have hf3 : Fr m0 st3.data := hf2.call hch3 (Match.saved nm hm3 nwf rfl (by native_decide))
    (fun _ h ↦ .inl (Arrays.inRange_mono (c := 8 + 32 * f.size) h (by rw [formBufBytes_eq]; omega))) (by
      intro p hp i hi
      rw [addr_add_add]
      have h := (show ∀ p ∈ slots, p.1 + 8 ≤ 96 from by native_decide) p hp
      exact Arrays.not_inRange_of_apart (Layout.apart_frame hS hFle (a := u) (n := 6)
        (by exact offStack_sub (o := 8 + 32 * f.size) hF.bo hF.bn (by omega) (by native_decide)))
        (Arrays.frame_ok hS hFle).2.1 (NativeRustcVm.NoWrap.mono hru.2 (by native_decide)) (by omega))
  have hsrc3 : EWAt st3.data.dmem (fb + BitVec.ofNat 64 8) (cc m0) :=
    EWAt.of_same hval0 (NativeRustcVm.Layout.Same.of_sameOutside hch3 fun j hj ↦
      Arrays.not_inRange_of_apart (Layout.apart_frame_sub hS hFle (o := 8) (k := 24)
        (offStack_sub (o := 8 + 32 * f.size) (j := 6) hF.bo hF.bn (by omega) (by native_decide)) (by native_decide))
        hrc.2 (NativeRustcVm.NoWrap.mono hru.2 (by native_decide)) hj) le_rfl
  have r30 : st3.data.regs.X0.toBitVec = u + BitVec.ofNat 64 6 := hm3.regs .X0 _ rfl
  have r31 : st3.data.regs.X1.toBitVec = fb + BitVec.ofNat 64 6 := hm3.regs .X1 _ rfl
  have r32 : st3.data.regs.X2.toNat = 26 := congrArg BitVec.toNat (hm3.regs .X2 _ rfl)
  have hr6 := Layout.frame_readable hS hFle hf3 (o := 6) (k := 26) (by native_decide)
  have hu6 := readable_sub hru (hm3.kept nwf) (o := 6) (j := 26) (by native_decide)
  have hpre3 : MemcpyPre st3.data := by
    unfold MemcpyPre
    rw [r30, r31, r32]
    exact ⟨hu6.1, hr6.1, hu6.2, hr6.2, (Layout.apart_frame_sub hS hFle
      (offStack_sub hua hru.2 (o := 6) (j := 26) (by native_decide) (by native_decide)) (by native_decide)).symm⟩
  obtain ⟨hw0, hw2, hw4⟩ := after_eq run_b13 ▸ b13_words
  have hdeg3 : BytesAt st3.data.dmem u (shortBytes t.cols.size) := by
    have he := half_write hm3 (o := 0) (by native_decide) hw0 (congrArg UInt64.toBitVec
      ((hsv2.1 .X21 rfl).trans hk21))
    rwa [addr_add_zero] at he
  have hcols3 : ∀ j (hj : j < t.cols.size), BytesAt st3.data.dmem (u + BitVec.ofNat 64 (2 + 2 * j))
      (shortBytes t.cols[j]) := by
    intro j hj
    have hj2 := hF.deg_le
    have hw : BytesAt st.data.dmem (pp m0 + BitVec.ofNat 64 (2 + 2 * j)) (shortBytes t.cols[j]) :=
      BytesAt.of_same (hF.term.cols j hj) ((hc.sameOff hS hF.pn hF.po).sub (k := 2) (by omega))
        (by simp [shortBytes, NativeRustcVm.length_wordBytes])
    have hl := load_short (env := ep) (r := 1) (hF.term.cols_lt j hj) hw
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact half_write hm3 (o := 2) (by native_decide) hw2
        ((congrArg UInt64.toBitVec (hsv2.1 .X22 rfl)).trans (hv22.trans hl))
    · exact half_write hm3 (o := 4) (by native_decide) hw4
        ((congrArg UInt64.toBitVec (hsv2.1 .X23 rfl)).trans (hv23.trans hl))
  refine call_then hpc3 hmc hpre3 fun st4 hpc4 ⟨_, hcop2, hch2, hsv4⟩ ↦ ?_
  rw [r30, r31, r32] at hcop2
  rw [r30, r32] at hch2
  have hch2' : SameOutside st3.data.dmem st4.data.dmem (InRange u 32) :=
    NativeRustcVm.SameOutside.mono hch2 fun _ h ↦ Arrays.inRange_mono h (by native_decide)
  have hapUF := Layout.apart_frame hS hFle hua
  have hf4 : Fr m0 st4.data := hf3.call hch2' hsv4
    (fun _ h ↦ .inl (Arrays.inRange_mono (c := 8 + 32 * f.size) h (by rw [formBufBytes_eq]; omega))) (by
      intro p hp i hi
      rw [addr_add_add]
      have h := (show ∀ p ∈ slots, p.1 + 8 ≤ 96 from by native_decide) p hp
      exact Arrays.not_inRange_of_apart hapUF (Arrays.frame_ok hS hFle).2.1 hru.2 (by omega))
  have hval4 := ew_copied (o := 2) hcop2 (by rw [addr_add_add]; exact hsrc3) (by decide : 2 + 24 ≤ 26)
  rw [addr_add_add] at hval4
  have h6 : Same st3.data.dmem st4.data.dmem u 6 :=
    same_of_outside (o := 6) (k := 26) (o' := 0) (k' := 6) hch2 hru.2 (by native_decide) (by native_decide)
      (by native_decide) |> fun h ↦ by rwa [addr_add_zero] at h
  have hnew4 : TermWAt st4.data.dmem u ⟨t.cols, 0 + cc m0⟩ :=
    ⟨hF.deg_le, BytesAt.of_same hdeg3 h6 (by simp [shortBytes, NativeRustcVm.length_wordBytes]), hF.term.cols_lt,
      (fun j hj ↦ by
        change j < t.cols.size at hj
        exact BytesAt.of_same (hcols3 j hj) (h6.sub (k := 2) (by have := hF.deg_le; omega))
          (by simp [shortBytes, NativeRustcVm.length_wordBytes])), by rw [Forms.zero_add]; exact hval4⟩
  have hrb := hF.sub_b hf4.kept (o := 0) (n := 8) (by omega)
  rw [addr_add_zero] at hrb
  have hba := offStack_sub hF.bo hF.bn (o := 0) (j := 8) (by omega) (by native_decide)
  rw [addr_add_zero] at hba
  let eo := Env.ofMachine st4.data [(fb, 96), (bb m0, 8)]
  have owf : eo.WF := wf_frame_pair hF hf4 hrb (Layout.apart_frame hS hFle hba)
  have e24 := (hsv4.1 .X24 rfl).trans ((Match.reg_eq nm hm3 (r := .X24) rfl rfl).trans
    ((hsv2.1 .X24 rfl).trans hk24))
  have e19 := (hsv4.1 .X19 rfl).trans ((Match.reg_eq nm hm3 (r := .X19) rfl rfl).trans
    ((hsv2.1 .X19 rfl).trans hk19))
  have om : Match eo countS st4.data :=
    match_ofMachine ⟨rfl, fun _ ↦ Arrays.frame_aligned hS hFle rfl, rfl, nofun, trivial⟩
      (by rw [hf4.sp, ptr_zero_eval]; rfl)
      ⟨by show _ = (Sym.ptr 1 0).eval eo; rw [ptr_zero_eval]; exact congrArg UInt64.toBitVec e24, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b14_in_code (by simp [b14]) hp) run_b14 owf (pc_of hpc4 rfl) om
    fun st5 hm5 hpc5 ↦ .done _ ?_
  obtain ⟨hres, hmem, hlen⟩ := after_eq run_b14 ▸ b14_facts
  obtain ⟨hsv5, hx30⟩ := hf4.saved hm5 owf (by simp [slots]) hres
  have hn5 : WordAt st5.data.dmem (bb m0) (f.size + 1).toUInt64 := by
    have hw := Layout.Match.wordAt_write hm5 (r := 1) (o := 0) rfl (by native_decide) hlen
    sym_simp at hw
    rw [show eo.regs .X19 = BitVec.ofNat 64 f.size from congrArg UInt64.toBitVec e19,
      addr_add_zero, ← BitVec.ofNat_add] at hw
    exact hw
  have hs5 := same_of_region hm5 owf (r := 1) rfl hmem
  have hnew5 := TermWAt.of_same hnew4 (by
    have h : SameOutside st4.data.dmem st5.data.dmem (InRange (bb m0 + BitVec.ofNat 64 0) 8) := by
      rw [addr_add_zero]; exact hs5
    exact same_of_outside h hF.bn (by omega) (by unfold termBytes; omega) (by omega))
  have hsOut : SameOutside st2.data.dmem st5.data.dmem fun p ↦
      InRange (bb m0 + BitVec.ofNat 64 0) 8 p ∨ InRange u 32 p := fun p hp ↦ by
    rw [hs5 p (by rw [addr_add_zero] at hp; exact fun h ↦ hp (.inl h)),
      hch2' p (fun h ↦ hp (.inr h)), hch3 p (fun h ↦ hp (.inr (
        Arrays.inRange_mono (c := 0) (by rwa [addr_add_zero]) (by native_decide))))]
  have hadd := addTerm_none (c := cc m0) hne
  have hl : (f.addTerm t.cols (cc m0)).size ≤ formCap := by rw [hadd, Array.size_push]; exact hlt
  refine ⟨?_, ?_, ?_, hsv5⟩
  · simp only [PcOk] at hpc5; rw [hpc5]; simp only [retOf, hx30]
  · simp only [hl, ↓reduceIte]
    rw [hadd]
    exact ⟨UInt64.toBitVec_inj.mp (hm5.regs .X0 _ rfl), FormBufAt.push hForm2 hlt hF.bn hn5 hsOut hnew5⟩
  · intro p hp
    rw [hsOut p (by rintro (h | h) <;> exact hp (.inl (Arrays.inRange_mono h (by rw [formBufBytes_eq]; omega))))]
    exact hf2.same p hp

/-- A missing monomial in a full buffer cannot be appended. -/
theorem full (hp : Placed code k) {f : FormW} {t : TermW} {m0 : MachineData} {st : MachineState}
    (hF : Facts f t m0) (hpc : st.pc = Host.addrOf (k + b11Offset)) (hc : Ctx m0 st.data) (hn : f.size = 247)
    (hne : ∀ j (hj : j < f.size), f[j].cols ≠ t.cols) : Eventually (step1 Host.exe) (Post f t m0) st := by
  obtain ⟨hwf, hm⟩ := frame_match hF hc.frame
  obtain ⟨hres, hmem⟩ := after_eq run_b11 ▸ b11_restores
  refine exec_at (infix_of b11_in_code (by simp [b11]) hp) run_b11 hwf hpc hm fun st' hm' hpc' ↦ .done _ ?_
  obtain ⟨hsv, hx30⟩ := hc.frame.saved hm' hwf (by simp [slots]) hres
  have hdm := hm'.dmem_eq hwf hmem
  have hsize : ¬(f.addTerm t.cols (cc m0)).size ≤ formCap := by rw [addTerm_none hne, Array.size_push, hn]; native_decide
  refine ⟨?_, ?_, ?_, hsv⟩
  · simp only [PcOk] at hpc'; rw [hpc']; simp only [retOf, hx30]
  · simp only [hsize, ↓reduceIte]
    exact UInt64.toBitVec_inj.mp (hm'.regs .X0 _ rfl)
  · intro p hq
    rw [hdm]
    exact hc.frame.same p hq

/-- A matching monomial adds all three limbs and returns. -/
theorem found (hp : Placed code k) {f : FormW} {t : TermW} {m0 : MachineData} (hF : Facts f t m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b9Offset)) (hc : Ctx m0 st.data) {i : Nat}
    (hi : i < f.size) (heq : f[i].cols = t.cols) (hne : ∀ j (hj : j < i), f[j].cols ≠ t.cols)
    (hx8 : st.data.regs.X8.toBitVec = bb m0 + BitVec.ofNat 64 (8 + 32 * i)) :
    Eventually (step1 Host.exe) (Post f t m0) st := by
  have hb := hF.bnat
  have hn := hF.size_le
  let u := bb m0 + BitVec.ofNat 64 (8 + 32 * i)
  let a := m0.regs.X2.toBitVec
  let fb := fbase m0 96
  let env := Env.ofMachine st.data [(fb, 96), (u, 32), (a, 24)]
  obtain ⟨hfm, hfn, _⟩ := Arrays.frame_ok hF.stack (F := 96) (by native_decide)
  obtain ⟨hmu, hnu⟩ := hF.sub_b hc.frame.kept (o := 8 + 32 * i) (n := 32) (by omega)
  have hapF := Layout.apart_frame hF.stack (F := 96) (by native_decide) (slotA hF (o := 8 + 32 * i) (n := 32) (by omega) (by native_decide))
  have hapC := Layout.apart_frame hF.stack (F := 96) (by native_decide) hF.co
  have hapUC : NativeRustcVm.Apart u 32 a 24 := by
    have h := hF.coefApart
    have e := toNat_add_ofNat (a := bb m0) (i := 8 + 32 * i) (by omega)
    unfold NativeRustcVm.Apart at h ⊢
    dsimp only [u, a]
    rw [e]
    omega
  have hwf : env.WF := Env.wf_of
    ⟨⟨fun j hj ↦ hc.frame.kept _ (hfm j hj), hfn⟩, ⟨hmu, hnu⟩,
      ⟨fun j hj ↦ hc.frame.kept _ (hF.cm j hj), hF.cn⟩, trivial⟩
    (.cons (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
               rcases hr with rfl | rfl; exacts [hapF, hapC]) (List.pairwise_pair.mpr hapUC))
  have hm : Match env foundS st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ Arrays.frame_aligned hF.stack (by native_decide) rfl, rfl, nofun, rfl, nofun, trivial⟩
      (by rw [hc.frame.sp, ptr_zero_eval]; rfl)
      ⟨by show _ = (Sym.ptr 1 0).eval env; rw [ptr_zero_eval]; exact hx8,
        by show _ = (Sym.ptr 2 0).eval env; rw [ptr_zero_eval]; exact congrArg UInt64.toBitVec hc.x2,
        trivial⟩
      trivial trivial trivial
  have hF0 := FormBufAt.of_same hF.form (hc.sameOff hF.stack hF.bn hF.bo)
  have ht := hF0.terms i hi
  rw [term_addr] at ht
  have hcv : EWAt st.data.dmem a (cc m0) :=
    EWAt.of_same (NativeRustcVm.ewAt_of_mapped hF.cm) (hc.sameOff hF.stack hF.cn hF.co) le_rfl
  obtain ⟨w8, w16, w24⟩ := NativeRustcVm.ewAt_iff.mp ht.coeff
  obtain ⟨c0, c1, c2⟩ := NativeRustcVm.ewAt_iff.mp hcv
  rw [off, addr_add_add] at w16 w24
  have l8 : env.load 1 8 8 = f[i].coeff.c0.toBitVec := load_word w8
  have l16 : env.load 1 16 8 = f[i].coeff.c1.toBitVec := load_word w16
  have l24 : env.load 1 24 8 = f[i].coeff.c2.toBitVec := load_word w24
  have l0 : env.load 2 0 8 = (cc m0).c0.toBitVec := load_word (by rw [addr_add_zero]; exact c0)
  have l1 : env.load 2 8 8 = (cc m0).c1.toBitVec := load_word c1
  have l2 : env.load 2 16 8 = (cc m0).c2.toBitVec := load_word c2
  refine exec_at (infix_of b9_in_code (by simp [b9]) hp) run_b9 hwf hpc hm fun st' hm' hpc' ↦ .done _ ?_
  obtain ⟨hres, hmem⟩ := after_eq run_b9 ▸ b9_restores
  obtain ⟨hsv, hx30⟩ := hc.frame.saved hm' hwf (by simp [slots]) hres
  have hws : SameOutside st.data.dmem st'.data.dmem (InRange (u + BitVec.ofNat 64 8) 24) :=
    Match.sameOutside_of hm' hwf _ fun p ⟨w, hw, b, sz, hbs, h1, h2⟩ ↦ by
      obtain ⟨hr, hlo, hhi⟩ := hmem w hw
      rw [hr] at hbs
      change some (u, 32) = some (b, sz) at hbs
      obtain ⟨rfl, rfl⟩ := Option.some.inj hbs
      exact inRange_of_written hnu (by native_decide) h1 h2 hlo hhi
  have sw8 := Layout.Match.wordAt_write hm' (r := 1) (o := 8) rfl (by native_decide)
    (after_eq run_b9 ▸ b9_coeff 8 (by simp))
  have sw16 := Layout.Match.wordAt_write hm' (r := 1) (o := 16) rfl (by native_decide)
    (after_eq run_b9 ▸ b9_coeff 16 (by simp))
  have sw24 := Layout.Match.wordAt_write hm' (r := 1) (o := 24) rfl (by native_decide)
    (after_eq run_b9 ▸ b9_coeff 24 (by simp))
  sym_simp at sw8 sw16 sw24
  rw [l0, l8, ← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec, UInt64.xor_comm] at sw8
  rw [l1, l16, ← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec, UInt64.xor_comm] at sw16
  rw [l2, l24, ← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec, UInt64.xor_comm] at sw24
  have ea : u + BitVec.ofNat 64 8 = bb m0 + BitVec.ofNat 64 (8 + 32 * i + 8) := by
    unfold u; rw [addr_add_add]
  have hcoef : EWAt st'.data.dmem (bb m0 + BitVec.ofNat 64 (8 + 32 * i + 8)) (f[i].coeff + cc m0) := by
    rw [← ea, NativeRustcVm.ewAt_iff]
    refine ⟨sw8, ?_, ?_⟩
    · rw [addr_add_add u 8 8]; exact sw16
    · rw [addr_add_add u 8 16]; exact sw24
  have hadd := addTerm_found (c := cc m0) hi heq hne
  have hl : (f.addTerm t.cols (cc m0)).size ≤ formCap := by rw [hadd, Array.size_modify]; exact hF.form.len_le
  refine ⟨?_, ?_, ?_, hsv⟩
  · simp only [PcOk] at hpc'; rw [hpc']; simp only [retOf, hx30]
  · simp only [hl, ↓reduceIte]
    rw [hadd]
    exact ⟨UInt64.toBitVec_inj.mp (hm'.regs .X0 _ rfl), FormBufAt.modify hi hF0 hF.bn _ rfl (ea ▸ hws) hcoef⟩
  · intro p hp
    have hbound : 8 + 32 * i + 8 + 24 ≤ formBufBytes := by rw [formBufBytes_eq]; omega
    rw [hws p (fun h ↦ hp (.inl (NativeRustcVm.InRange.of_sub (ea ▸ h) hF.bn hbound)))]
    exact hc.frame.same p hp

/-- What a turn of the search reaches: the end, or the head at the next term. -/
abbrev Turn (f : FormW) (t : TermW) (m0 : MachineData) (i : Nat) (st : MachineState) : Prop :=
  Post f t m0 st ∨ (st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.FormBufAddTerm.b4Offset) ∧ Head f t m0 (i + 1) st.data)

omit [Host] in
theorem env_nil_regs (m : MachineData) (r : XReg) :
    (Env.ofMachine m []).regs r = (m.regs.getXReg r).toBitVec := rfl

/-- **`.L3`**: past the last term, `b10` appends or fails; else the head at the next term. -/
theorem next (hp : Placed code k) (hmc : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost) {f : FormW} {t : TermW} {m0 : MachineData} (hF : Facts f t m0)
    {i : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.FormBufAddTerm.b3Offset))
    (hN : Next f t m0 i st.data) : Eventually (step1 Host.exe) (Turn (k := k) f t m0 i) st := by
  have hb := hF.bnat
  have hn := hF.size_le
  have hlt := hN.lt
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) run_b3 (Env.wf_nil _) hpc (match_nil _)
    fun st1 hm1 hpc1 ↦ ?_
  have hc1 := hN.ctx.step (match_nil _) hm1 (Env.wf_nil _) (after_eq run_b3 ▸ b3_ok)
  simp only [PcOk] at hpc1
  sym_simp at hpc1
  have e15 : (Env.ofMachine st.data []).regs .X12 = bb m0 + BitVec.ofNat 64 (8 + 32 * (i + 1)) :=
    hN.x12
  have e9 : (Env.ofMachine st.data []).regs .X20 = bb m0 + BitVec.ofNat 64 (8 + 32 * f.size) :=
    hN.x20
  rw [e15, e9, addr_beq (by omega) (by omega)] at hpc1
  obtain ⟨hpa, hpb⟩ := Arrays.pc_cond hpc1
  have r8 := Match.reg_eq (match_nil _) hm1 (r := .X19) rfl rfl
  have r9 := Match.reg_eq (match_nil _) hm1 (r := .X20) rfl rfl
  have r10 := Match.reg_eq (match_nil _) hm1 (r := .X21) rfl rfl
  have r13 := Match.reg_eq (match_nil _) hm1 (r := .X10) rfl rfl
  have r14 := Match.reg_eq (match_nil _) hm1 (r := .X11) rfl rfl
  have r15 := Match.reg_eq (match_nil _) hm1 (r := .X12) rfl rfl
  by_cases hend : i + 1 = f.size
  · have hpc2 := (hpa (by simpa using hend)).trans (hp.label (j := NativeRustcVmArm.Vm.FormBufAddTerm.b10Offset) NativeRustcVmArm.Vm.FormBufAddTerm.label_9_at)
    refine exec_at (infix_of b10_in_code (by simp [b10]) hp) run_b10 (Env.wf_nil _) hpc2
      (match_nil _) fun st2 hm2 hpc3 ↦ ?_
    have hc2 := hc1.step (match_nil _) hm2 (Env.wf_nil _) (after_eq run_b10 ▸ b10_ok)
    simp only [PcOk] at hpc3
    sym_simp at hpc3
    have e8 : (Env.ofMachine st1.data []).regs .X19 = BitVec.ofNat 64 f.size := by
      rw [env_nil_regs, r8]; exact congrArg UInt64.toBitVec hN.x19
    rw [e8, ofNat_beq (w := 64) (by omega) (by omega)] at hpc3
    obtain ⟨hpa', hpb'⟩ := Arrays.pc_cond hpc3
    have hne : ∀ j (hj : j < f.size), f[j].cols ≠ t.cols := fun j hj ↦ hN.ne j (by omega)
    by_cases hfull : f.size = 247
    · refine Eventually.mono (full hp hF (pc_of (hpb' (by simpa using hfull)) rfl) hc2 hfull hne)
        fun _ h ↦ Or.inl h
    · refine Eventually.mono (push hp hmc hF ((hpa' (by simpa using hfull)).trans
        (hp.label (j := NativeRustcVmArm.Vm.FormBufAddTerm.b12Offset) NativeRustcVmArm.Vm.FormBufAddTerm.label_11_at)) hc2 (by omega) hne ?_ ?_ ?_) fun _ h ↦ Or.inl h
      · rw [show st2.data.regs.X19 = st.data.regs.X19 from
          (Match.reg_eq (match_nil _) hm2 (r := .X19) rfl rfl).trans r8]
        exact hN.x19
      · rw [show st2.data.regs.X20 = st.data.regs.X20 from
          (Match.reg_eq (match_nil _) hm2 (r := .X20) rfl rfl).trans r9]
        exact hN.x20
      · rw [show st2.data.regs.X21 = st.data.regs.X21 from
          (Match.reg_eq (match_nil _) hm2 (r := .X21) rfl rfl).trans r10]
        exact hN.x21
  · have hpc2 := pc_of (hpb (by simpa using hend)) rfl
    have h11 := hm1.regs .X8 _ rfl
    sym_simp at h11
    refine .done _ (Or.inr ⟨hpc2, hc1, by omega, fun j hj ↦ hN.ne j hj, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · rw [show st1.data.regs.X19 = _ from r8]; exact hN.x19
    · rw [show st1.data.regs.X20 = _ from r9]; exact hN.x20
    · rw [show st1.data.regs.X21 = _ from r10]; exact hN.x21
    · rw [show st1.data.regs.X10 = _ from r13]; exact hN.x10
    · rw [show st1.data.regs.X11 = _ from r14]; exact hN.x11
    · exact h11.trans e15
    · rw [show st1.data.regs.X12 = _ from r15]; exact hN.x12

omit [Host] in
theorem ofNat_sub_one {x : BitVec 64} {n : Nat} (h : x.toNat = n) (hn : 0 < n) :
    (x - 1#64).toNat = n - 1 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega), h]
  rfl

/-- **`.L6`**: the columns compared one halfword a turn; all equal: `found`; one unequal: `next`. -/
theorem inner (hp : Placed code k) (hmc : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost) {f : FormW} {t : TermW} {m0 : MachineData} (hF : Facts f t m0)
    {i : Nat} : ∀ (fuel j : Nat) {st : MachineState}, t.cols.size - j = fuel →
    st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.FormBufAddTerm.b6Offset) → Inner f t m0 i j st.data →
    Eventually (step1 Host.exe) (Turn (k := k) f t m0 i) st := by
  have hb := hF.bnat
  have hpn := hF.pnat
  have hn := hF.size_le
  have hd2 := hF.deg_le
  intro fuel
  induction fuel with
  | zero =>
    intro j st hfj hpc hI
    have hlt := hI.lt
    refine exec_at (infix_of b6_in_code (by simp [b6]) hp) run_b6 (Env.wf_nil _) hpc (match_nil _)
      fun st1 hm1 hpc1 ↦ ?_
    have hc1 := hI.ctx.step (match_nil _) hm1 (Env.wf_nil _) (after_eq run_b6 ▸ b6_ok)
    simp only [PcOk] at hpc1
    sym_simp at hpc1
    have hj : j = t.cols.size := by have := hI.le; omega
    have e17 : (Env.ofMachine st.data []).regs .X14 = 0#64 :=
      BitVec.eq_of_toNat_eq (by rw [env_nil_regs]; show st.data.regs.X14.toNat = 0; rw [hI.x14]; omega)
    rw [e17] at hpc1
    have hpc2 := (Arrays.pc_cond hpc1).1 (by native_decide)
    have heq : f[i].cols = t.cols := Array.ext hI.deg fun j' h1 h2 ↦ hI.pre j' (by omega)
    refine Eventually.mono (found hp hF (hpc2.trans (hp.label (j := NativeRustcVmArm.Vm.FormBufAddTerm.b9Offset) NativeRustcVmArm.Vm.FormBufAddTerm.label_8_at)) hc1 hlt heq hI.ne ?_)
      fun _ h ↦ Or.inl h
    rw [show st1.data.regs.X8 = st.data.regs.X8 from
      Match.reg_eq (match_nil _) hm1 (r := .X8) rfl rfl]
    exact hI.x8
  | succ fuel ih =>
    intro j st hfj hpc hI
    have hlt := hI.lt
    have hjd : j < t.cols.size := by omega
    refine exec_at (infix_of b6_in_code (by simp [b6]) hp) run_b6 (Env.wf_nil _) hpc (match_nil _)
      fun st1 hm1 hpc1 ↦ ?_
    have hc1 := hI.ctx.step (match_nil _) hm1 (Env.wf_nil _) (after_eq run_b6 ▸ b6_ok)
    simp only [PcOk] at hpc1
    sym_simp at hpc1
    have e17 : (Env.ofMachine st.data []).regs .X14 = BitVec.ofNat 64 (t.cols.size - j) :=
      BitVec.eq_of_toNat_eq (by
        rw [env_nil_regs, BitVec.toNat_ofNat]; show st.data.regs.X14.toNat = _; rw [hI.x14]; omega)
    rw [e17, ofNat_beq (w := 64) (by omega) (by omega)] at hpc1
    have hpc2 := pc_of ((Arrays.pc_cond hpc1).2 (by simp; omega)) rfl
    have r := reg_keep (match_nil _) hm1
    -- `b7`: column `j` of term `i` and of `t`
    have hT := hF.termAt hlt
    have hjt : j < f[i].cols.size := by rw [hI.deg]; exact hjd
    obtain ⟨hm0, hn0⟩ := hF.sub_b hc1.frame.kept (o := 8 + 32 * i + (2 + 2 * j)) (n := 2) (by omega)
    obtain ⟨hm1', hn1⟩ := hF.sub_p hc1.frame.kept (o := 2 + 2 * j) (n := 2) (by omega)
    have a01 := hF.apart_bp (o := 8 + 32 * i + (2 + 2 * j)) (n := 2) (o' := 2 + 2 * j) (n' := 2)
      (by omega) (by omega) (by omega) (by omega)
    let env := Env.ofMachine st1.data [(bb m0 + BitVec.ofNat 64 (8 + 32 * i + (2 + 2 * j)), 2),
      (pp m0 + BitVec.ofNat 64 (2 + 2 * j), 2)]
    have hwf : env.WF := Env.wf_of ⟨⟨hm0, hn0⟩, ⟨hm1', hn1⟩, trivial⟩
      (List.Pairwise.cons (by
          intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          subst he
          exact a01)
        (List.Pairwise.cons nofun .nil))
    have hm : Match env cmpS st1.data := match_ofMachine ⟨rfl, nofun, rfl, nofun, trivial⟩ rfl
      ⟨by
        show _ = (Sym.ptr 0 0).eval env
        rw [ptr_zero_eval]
        exact (congrArg UInt64.toBitVec (r .X13 rfl rfl)).trans hI.x13,
       by
        show _ = (Sym.ptr 1 0).eval env
        rw [ptr_zero_eval]
        exact (congrArg UInt64.toBitVec (r .X15 rfl rfl)).trans hI.x15, trivial⟩
      trivial trivial trivial
    refine exec_at (infix_of b7_in_code (by simp [b7]) hp) run_b7 hwf hpc2 hm
      fun st2 hm2 hpc3 ↦ ?_
    have hc2 := hc1.step hm hm2 hwf (after_eq run_b7 ▸ b7_ok)
    have hcol0 := hT.cols_lt j hjt
    have hcol1 := hF.term.cols_lt j hjd
    have l0 : env.load 0 0 2 = BitVec.ofNat 64 (f[i].cols[j]) := load_short hcol0 (by
      have hw := hT.cols j hjt
      simp only [off] at hw
      rw [addr_add_add] at hw
      rw [addr_add_zero]
      exact BytesAt.of_same hw ((hc1.sameOff hF.stack hF.bn hF.bo).sub (k := 2) (by omega))
        (by simp [shortBytes, NativeRustcVm.length_wordBytes]))
    have l1 : env.load 1 0 2 = BitVec.ofNat 64 (t.cols[j]) := load_short hcol1 (by
      rw [addr_add_zero]
      exact BytesAt.of_same (hF.term.cols j hjd) ((hc1.sameOff hF.stack hF.pn hF.po).sub (k := 2) (by omega))
        (by simp [shortBytes, NativeRustcVm.length_wordBytes]))
    simp only [PcOk] at hpc3
    sym_simp at hpc3
    rw [l0, l1, low32, low32, ofNat_beq (w := 32) (by omega) (by omega)] at hpc3
    obtain ⟨hpa, hpb⟩ := Arrays.pc_cond hpc3
    have r' := reg_keep hm hm2
    have k8 : st2.data.regs.X19 = st.data.regs.X19 := (r' .X19 rfl rfl).trans (r .X19 rfl rfl)
    have k9 : st2.data.regs.X20 = st.data.regs.X20 := (r' .X20 rfl rfl).trans (r .X20 rfl rfl)
    have k10 : st2.data.regs.X21 = st.data.regs.X21 := (r' .X21 rfl rfl).trans (r .X21 rfl rfl)
    have k11 : st2.data.regs.X8 = st.data.regs.X8 := (r' .X8 rfl rfl).trans (r .X8 rfl rfl)
    have k13 : st2.data.regs.X10 = st.data.regs.X10 := (r' .X10 rfl rfl).trans (r .X10 rfl rfl)
    have k14 : st2.data.regs.X11 = st.data.regs.X11 := (r' .X11 rfl rfl).trans (r .X11 rfl rfl)
    have k15 : st2.data.regs.X12 = st.data.regs.X12 := (r' .X12 rfl rfl).trans (r .X12 rfl rfl)
    by_cases hce : f[i].cols[j] = t.cols[j]
    · -- equal: on to column `j + 1`
      have hpc4 := (hpa (by simpa using hce)).trans (hp.label (j := NativeRustcVmArm.Vm.FormBufAddTerm.b6Offset) NativeRustcVmArm.Vm.FormBufAddTerm.label_6_at)
      have h16 := hm2.regs .X13 _ rfl
      have h18 := hm2.regs .X15 _ rfl
      have h17 := hm2.regs .X14 _ rfl
      sym_simp at h16 h18 h17
      refine ih (j + 1) (by omega) hpc4 ⟨hc2, hlt, hI.ne, hI.deg, by omega, fun j' hj' ↦ ?_,
        k8 ▸ hI.x19, k9 ▸ hI.x20, k10 ▸ hI.x21, k13 ▸ hI.x10, k14 ▸ hI.x11, k11 ▸ hI.x8,
        k15 ▸ hI.x12, ?_, ?_, ?_⟩
      · rcases Nat.lt_or_ge j' j with h | h
        · exact hI.pre j' h
        · obtain rfl : j' = j := by omega
          exact hce
      · show (st2.data.regs.getXReg .X13).toBitVec = _
        rw [h16]
        show bb m0 + BitVec.ofNat 64 (8 + 32 * i + (2 + 2 * j)) + BitVec.ofNat 64 2 = _
        rw [addr_add_add]
        congr 2
      · show (st2.data.regs.getXReg .X15).toBitVec = _
        rw [h18]
        show pp m0 + BitVec.ofNat 64 (2 + 2 * j) + BitVec.ofNat 64 2 = _
        rw [addr_add_add]
        congr 2
      · show (st2.data.regs.getXReg .X14).toBitVec.toNat = _
        rw [h17]
        rw [ofNat_sub_one (n := t.cols.size - j) (by
          rw [Env.ofMachine_regs, r .X14 rfl rfl]; exact hI.x14) (by omega)]
        omega
    · -- unequal: `b8` back to `.L3`
      have hpc4 := pc_of (hpb (by simpa using hce)) rfl
      refine exec_at (infix_of b8_in_code (by simp [b8]) hp) run_b8 (Env.wf_nil _) hpc4
        (match_nil _) fun st3 hm3 hpc5 ↦ ?_
      have hc3 := hc2.step (match_nil _) hm3 (Env.wf_nil _) (after_eq run_b8 ▸ b8_ok)
      simp only [PcOk] at hpc5
      have r'' := reg_keep (match_nil _) hm3
      refine next hp hmc hF (hpc5.trans (hp.label (j := NativeRustcVmArm.Vm.FormBufAddTerm.b3Offset) NativeRustcVmArm.Vm.FormBufAddTerm.label_3_at)) ⟨hc3, hlt, fun j' hj' ↦ ?_,
        ((r'' .X19 rfl rfl).trans k8).trans hI.x19, tb ((r'' .X20 rfl rfl).trans k9) hI.x20,
        ((r'' .X21 rfl rfl).trans k10).trans hI.x21, tb ((r'' .X10 rfl rfl).trans k13) hI.x10,
        ((r'' .X11 rfl rfl).trans k14).trans hI.x11, tb ((r'' .X12 rfl rfl).trans k15) hI.x12⟩
      rcases Nat.lt_or_ge j' i with h | h
      · exact hI.ne j' h
      · obtain rfl : j' = i := by omega
        intro he
        exact hce (by simp only [he])

/-- **`.L4`**: term `i`'s degree against `d` (`b4`): unequal, `next`; equal, `b5` sets up the
columns' comparison. -/
theorem head (hp : Placed code k) (hmc : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost) {f : FormW} {t : TermW} {m0 : MachineData} (hF : Facts f t m0)
    {i : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.FormBufAddTerm.b4Offset))
    (hH : Head f t m0 i st.data) : Eventually (step1 Host.exe) (Turn (k := k) f t m0 i) st := by
  have hb := hF.bnat
  have hn := hF.size_le
  have hlt := hH.lt
  have hd2 := hF.deg_le
  have hT := hF.termAt hlt
  obtain ⟨hmu, hnu⟩ := hF.sub_b hH.ctx.frame.kept (o := 8 + 32 * i) (n := 2) (by omega)
  let env := Env.ofMachine st.data [(bb m0 + BitVec.ofNat 64 (8 + 32 * i), 2)]
  have hwf : env.WF := Arrays.wf_one hmu hnu
  have hm : Match env headS st.data := match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
    ⟨by show _ = (Sym.ptr 0 0).eval env; rw [ptr_zero_eval]; exact hH.x12, trivial⟩
    trivial trivial trivial
  refine exec_at (infix_of b4_in_code (by simp [b4]) hp) run_b4 hwf hpc hm fun st1 hm1 hpc1 ↦ ?_
  have hc1 := hH.ctx.step hm hm1 hwf (after_eq run_b4 ▸ b4_ok)
  have hdeg : env.load 0 0 2 = BitVec.ofNat 64 (f[i].cols.size) := load_short
    (by have := hT.degree_le; omega) (by
    rw [addr_add_zero]
    exact BytesAt.of_same hT.degree ((hH.ctx.sameOff hF.stack hF.bn hF.bo).sub (k := 2) (by omega))
      (by simp [shortBytes, NativeRustcVm.length_wordBytes]))
  simp only [PcOk] at hpc1
  sym_simp at hpc1
  have e10 : env.regs .X21 = BitVec.ofNat 64 t.cols.size := congrArg UInt64.toBitVec hH.x21
  rw [hdeg, e10, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
    BitVec.setWidth_eq, low32, low32, ofNat_beq (w := 32) (by have := hT.degree_le; omega) (by omega)] at hpc1
  obtain ⟨hpa, hpb⟩ := Arrays.pc_cond hpc1
  have r := reg_keep hm hm1
  have h15 : st1.data.regs.X12.toBitVec = bb m0 + BitVec.ofNat 64 (8 + 32 * (i + 1)) := by
    have := hm1.regs .X12 _ rfl
    sym_simp at this
    show (st1.data.regs.getXReg .X12).toBitVec = _
    rw [this]
    show bb m0 + BitVec.ofNat 64 (8 + 32 * i) + BitVec.ofNat 64 32 = _
    rw [addr_add_add]
    congr 2
  by_cases hdeq : f[i].cols.size = t.cols.size
  · -- `b5`, then the comparison from column `0`
    have hpc2 := pc_of (hpb (by simpa using hdeq)) rfl
    refine exec_at (infix_of b5_in_code (by simp [b5]) hp) run_b5 (Env.wf_nil _) hpc2
      (match_nil _) fun st2 hm2 hpc3 ↦ ?_
    have hc2 := hc1.step (match_nil _) hm2 (Env.wf_nil _) (after_eq run_b5 ▸ b5_ok)
    simp only [PcOk] at hpc3
    have r' := reg_keep (match_nil _) hm2
    have h16 := hm2.regs .X13 _ rfl
    have h17 := hm2.regs .X14 _ rfl
    have h18 := hm2.regs .X15 _ rfl
    sym_simp at h16 h17 h18
    have e10' : (Env.ofMachine st1.data []).regs .X21 = BitVec.ofNat 64 t.cols.size := by
      rw [env_nil_regs, r .X21 rfl rfl]; exact congrArg UInt64.toBitVec hH.x21
    rw [Arrays.ite_bool, e10', degree_lt3 hd2, Bool.cond_true] at h16
    refine inner hp hmc hF (t.cols.size - 0) 0 rfl (pc_of hpc3 rfl) ⟨hc2, hlt, hH.ne, hdeq, by omega,
      fun _ h ↦ absurd h (Nat.not_lt_zero _), ((r' .X19 rfl rfl).trans (r .X19 rfl rfl)).trans hH.x19,
      tb ((r' .X20 rfl rfl).trans (r .X20 rfl rfl)) hH.x20,
      ((r' .X21 rfl rfl).trans (r .X21 rfl rfl)).trans hH.x21,
      tb ((r' .X10 rfl rfl).trans (r .X10 rfl rfl)) hH.x10,
      ((r' .X11 rfl rfl).trans (r .X11 rfl rfl)).trans hH.x11,
      tb ((r' .X8 rfl rfl).trans (r .X8 rfl rfl)) hH.x8, tb (r' .X12 rfl rfl) h15, ?_, ?_, ?_⟩
    · show (st2.data.regs.getXReg .X13).toBitVec = _
      rw [h16, env_nil_regs, r .X8 rfl rfl]
      show st.data.regs.X8.toBitVec + BitVec.ofNat 64 2 = _
      rw [hH.x8, addr_add_add]
    · show (st2.data.regs.getXReg .X15).toBitVec = _
      rw [h18, env_nil_regs, r .X10 rfl rfl]
      exact hH.x10
    · show (st2.data.regs.getXReg .X14).toBitVec.toNat = _
      rw [h17, env_nil_regs, r .X11 rfl rfl, show st.data.regs.getXReg .X11 = _ from hH.x11]
      show t.cols.size % 2 ^ 64 = _
      omega
  · -- unequal degrees: `.L3`
    have hpc2 := (hpa (by simpa using hdeq)).trans (hp.label (j := NativeRustcVmArm.Vm.FormBufAddTerm.b3Offset) NativeRustcVmArm.Vm.FormBufAddTerm.label_3_at)
    refine next hp hmc hF hpc2 ⟨hc1, hlt, fun j hj ↦ ?_, (r .X19 rfl rfl).trans hH.x19,
      tb (r .X20 rfl rfl) hH.x20, (r .X21 rfl rfl).trans hH.x21, tb (r .X10 rfl rfl) hH.x10,
      (r .X11 rfl rfl).trans hH.x11, h15⟩
    rcases Nat.lt_or_ge j i with h | h
    · exact hH.ne j h
    · obtain rfl : j = i := by omega
      intro he
      exact hdeq (by rw [he])

omit [Host] in
/-- The end of the buffer's terms, as `b1` computes it. -/
theorem end_addr (b : BitVec 64) (n : Nat) :
    (b + BitVec.ofInt 64 8) + (BitVec.ofNat 64 n <<< 5) = b + BitVec.ofNat 64 (8 + 32 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl]
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

/-- **`FormBuf::add_term`'s contract.** -/
theorem formBufAddTerm_spec (hp : Placed code k) (hmc : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost) {f : FormW} {t : TermW} :
    Spec (Labels.label NativeRustcVmArm.Vm.FormBufAddTerm.entryLabel) (FormBufAddTermPre f t) (FormBufAddTermPost f t) := by
  intro m0 hpre
  have hF := Facts.of_pre hpre
  have hb := hF.bnat
  have hn := hF.size_le
  have hd2 := hF.deg_le
  have hK : Kept m0.dmem m0.dmem := fun _ h ↦ h
  obtain ⟨hbm, hbn⟩ := hF.sub_b (st := m0) hK (o := 0) (n := 8) (by omega)
  obtain ⟨hpm, hpn⟩ := hF.sub_p (st := m0) hK (o := 0) (n := 2) (by omega)
  rw [addr_add_zero] at hbm hbn hpm hpn
  have hfa := Arrays.frame_ok hF.stack (F := 96) (by native_decide)
  have hbp := hF.apart_bp (o := 0) (n := 8) (o' := 0) (n' := 2) (by omega) (by omega) (by native_decide) (by native_decide)
  rw [addr_add_zero, addr_add_zero] at hbp
  have hbo := offStack_sub hF.bo hF.bn (o := 0) (j := 8) (by omega) (by native_decide)
  have hpo := offStack_sub hF.po hF.pn (o := 0) (j := 2) (by omega) (by native_decide)
  rw [addr_add_zero] at hbo hpo
  let env := Env.ofMachine m0 [(fbase m0 96, 96), (bb m0, 8), (pp m0, 2)]
  have hwf : env.WF := Env.wf_of ⟨⟨hfa.1, hfa.2.1⟩, ⟨hbm, hbn⟩, ⟨hpm, hpn⟩, trivial⟩
    (.cons (by intro r hm
               simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
               rcases hm with rfl | rfl
               · exact Layout.apart_frame hF.stack (by native_decide) hbo
               · exact Layout.apart_frame hF.stack (by native_decide) hpo) (List.pairwise_pair.mpr hbp))
  have hm : Match env entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ Arrays.frame_aligned hF.stack (F := 96) (by native_decide) rfl,
      rfl, nofun, rfl, nofun, trivial⟩
      (by show _ = fbase m0 96 + 96#64; unfold fbase; rw [BitVec.sub_add_cancel])
      ⟨by show _ = (Sym.ptr 1 0).eval env; rw [ptr_zero_eval]; rfl,
       by show _ = (Sym.ptr 2 0).eval env; rw [ptr_zero_eval]; rfl, trivial⟩ trivial trivial trivial
  have hlen : env.load 1 0 8 = BitVec.ofNat 64 f.size := load_word (by rw [addr_add_zero]; exact hF.form.len)
  rw [hp.label (j := entryOffset) entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf hm fun st0 hm0 hpc0 ↦ ?_
  obtain ⟨hw, hmem, hregs⟩ := after_eq run_b0 ▸ b0_frame
  have hf0 : Fr m0 st0.data := Frame.of_entry hF.stack (by native_decide) hm0 hwf rfl hw hregs hmem
  have hc0 : Ctx m0 st0.data := by
    refine ⟨hf0, same_of_region hm0 hwf (r := 0) rfl hmem, ?_⟩
    intro r hr
    simp only [args, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact Match.reg_eq hm hm0 (r := .X0) rfl rfl
    · exact Match.reg_eq hm hm0 (r := .X1) rfl rfl
    · exact Match.reg_eq hm hm0 (r := .X2) rfl rfl
  simp only [PcOk] at hpc0
  sym_simp at hpc0
  rw [hlen, ofNat_ult (w := 64) (by omega) (by omega), ofNat_beq (w := 64) (by omega) (by omega)] at hpc0
  have hpc1 := pc_of ((Arrays.pc_cond hpc0).2 (by simp; omega)) rfl
  have hx19 : st0.data.regs.X19 = f.size.toUInt64 := UInt64.toBitVec_inj.mp ((hm0.regs .X19 _ rfl).trans hlen)
  let eenv := Env.ofMachine st0.data [(pp m0, 2)]
  have ewf : eenv.WF := Arrays.wf_one (fun j hj ↦ hf0.kept _ (hpm j hj)) hpn
  have em : Match eenv degreeS st0.data := match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
    ⟨by show _ = (Sym.ptr 0 0).eval eenv; rw [ptr_zero_eval]; exact congrArg UInt64.toBitVec hc0.x1,
      trivial⟩ trivial trivial trivial
  have hdg : eenv.load 0 0 2 = BitVec.ofNat 64 t.cols.size := load_short (by omega) (by
    change BytesAt st0.data.dmem (pp m0 + BitVec.ofNat 64 0) _
    rw [addr_add_zero]
    exact BytesAt.of_same hF.term.degree (hc0.sameOff hF.stack hF.pn hF.po)
      (by simp [shortBytes, NativeRustcVm.length_wordBytes]))
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) run_b1 ewf hpc1 em fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hkeep1, hmem1, hargs1⟩ := after_eq run_b1 ▸ b1_ok
  have hd1 : st1.data.dmem = st0.data.dmem := hm1.dmem_eq ewf hmem1
  have hf1 := Frame.of_block hc0.frame hF.stack (by native_decide) em hm1 ewf hkeep1
    (fun p _ ↦ by rw [hd1]) (fun _ _ _ _ ↦ by rw [hd1])
  have hc1 : Ctx m0 st1.data := ⟨hf1, fun p hp ↦ hd1 ▸ hc0.same p hp,
    fun r hr ↦ (Arrays.regs_eq_of em hm1 args hargs1 r hr).trans (hc0.regs r hr)⟩
  have h19 := (Match.reg_eq em hm1 (r := .X19) rfl rfl).trans hx19
  have h20 : st1.data.regs.X20.toBitVec = bb m0 + BitVec.ofNat 64 (8 + 32 * f.size) := by
    have h := hm1.regs .X20 _ rfl
    sym_simp at h
    rw [show eenv.regs .X19 = BitVec.ofNat 64 f.size from congrArg UInt64.toBitVec hx19,
      show eenv.regs .X0 = bb m0 from congrArg UInt64.toBitVec hc0.x0] at h
    exact h.trans (end_addr _ _)
  have h21 : st1.data.regs.X21 = t.cols.size.toUInt64 := UInt64.toBitVec_inj.mp ((hm1.regs .X21 _ rfl).trans hdg)
  have hx8 : st1.data.regs.X8.toBitVec = bb m0 + BitVec.ofNat 64 8 := by
    have h := hm1.regs .X8 _ rfl
    sym_simp at h
    rw [show eenv.regs .X0 = bb m0 from congrArg UInt64.toBitVec hc0.x0] at h
    exact h
  simp only [PcOk] at hpc1
  sym_simp at hpc1
  rw [show eenv.regs .X19 = BitVec.ofNat 64 f.size from congrArg UInt64.toBitVec hx19,
    ofNat_beq (w := 64) (by omega) (by omega)] at hpc1
  obtain ⟨hpa, hpb⟩ := Arrays.pc_cond hpc1
  by_cases hz : f.size = 0
  · exact push hp hmc hF ((hpa (by simpa using hz)).trans (hp.label (j := b12Offset) label_11_at)) hc1 (by omega)
      (fun j hj ↦ absurd hj (by omega)) h19 h20 h21
  · refine exec_at (infix_of b2_in_code (by simp [b2]) hp) run_b2 (Env.wf_nil _)
      (pc_of (hpb (by simpa using hz)) rfl) (match_nil _) fun st2 hm2 hpc2 ↦ ?_
    have hc2 := hc1.step (match_nil _) hm2 (Env.wf_nil _) (after_eq run_b2 ▸ b2_ok)
    simp only [PcOk] at hpc2
    have hH : Head f t m0 0 st2.data := by
      have h10 := hm2.regs .X10 _ rfl
      have h11 := hm2.regs .X11 _ rfl
      sym_simp at h10 h11
      rw [Arrays.ite_bool, show (Env.ofMachine st1.data []).regs .X21 = BitVec.ofNat 64 t.cols.size
        from congrArg UInt64.toBitVec h21, degree_lt3 hd2, Bool.cond_true] at h10 h11
      refine ⟨hc2, by omega, fun _ h ↦ absurd h (Nat.not_lt_zero _),
        (Match.reg_eq (match_nil _) hm2 (r := .X19) rfl rfl).trans h19,
        (hm2.regs .X20 _ rfl).trans h20, (Match.reg_eq (match_nil _) hm2 (r := .X21) rfl rfl).trans h21,
        ?_, ?_, (hm2.regs .X8 _ rfl).trans hx8, (hm2.regs .X12 _ rfl).trans hx8⟩
      · change (st2.data.regs.getXReg .X10).toBitVec = _
        rw [h10]; show st1.data.regs.X1.toBitVec + 2#64 = _; rw [hc1.x1]
      · apply UInt64.toBitVec_inj.mp
        change (st2.data.regs.getXReg .X11).toBitVec = _
        rw [h11]; apply BitVec.eq_of_toNat_eq
        simp only [toBitVec_toUInt64, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
    refine Sym.loop (fun n st ↦ st.pc = Host.addrOf (k + b4Offset) ∧ ∃ i, f.size - i = n ∧ Head f t m0 i st.data)
      (fun n st ⟨hpc, i, hn', hH⟩ ↦ ?_)
      ⟨hpc2.trans (hp.label (j := b4Offset) label_4_at), 0, rfl, hH⟩
    refine Eventually.mono (head hp hmc hF hpc hH) fun st' h ↦ ?_
    rcases h with h | ⟨hpc', hH'⟩
    · exact Or.inl h
    · exact Or.inr ⟨f.size - (i + 1), by have := hH.lt; omega, hpc', i + 1, rfl, hH'⟩

end

end NativeRustcVmArm.Layout.FormBufAddTerm
