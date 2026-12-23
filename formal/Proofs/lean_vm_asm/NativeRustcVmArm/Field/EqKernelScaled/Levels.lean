module

public import NativeRustcVmArm.Field.EqKernelScaled.Steps
public import Bridge.NativeRustcVmArm.Code.Vm.ScaledFill.Names
public import Bridge.NativeRustcVmArm.Code.Vm.ScaledMul.Names

/-! Compose the unrolled levels from checked blocks. The compiler specializes the output to
8192 entries; the reciprocal arithmetic in each count block is checked with its actual inputs
256 and (after the first level) 768. -/

namespace NativeRustcVmArm.Field.EqKernelScaled

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVmArm.Vm.FieldEqKernelScaled
open NativeRustcVm (EWsAt)

@[expose] public section

def RegsAre (S : SState) (xs : List (XReg × Sym)) : Prop :=
  ∀ p ∈ xs, S.reg p.1 = some p.2

instance (S : SState) (xs : List (XReg × Sym)) : Decidable (RegsAre S xs) := by
  unfold RegsAre; infer_instance

def Unchanged (S : SState) (except : List XReg) : Prop :=
  (calleeRegs.all fun r ↦ except.any (· == r) || S.reg r == some (.reg r)) = true

instance (S : SState) (xs : List XReg) : Decidable (Unchanged S xs) := by
  unfold Unchanged; infer_instance

def Straight (S : SState) (xs : List (XReg × Sym)) (except : List XReg) : Prop :=
  S.sp = .ptr 0 0 ∧ S.mem = [] ∧ RegsAre S xs ∧ Unchanged S except

instance (S : SState) (xs : List (XReg × Sym)) (except : List XReg) :
    Decidable (Straight S xs except) := by unfold Straight; infer_instance

def BlockOk (d : List Directive) (s : SState) (x : Exit) (P : SState → Prop) : Prop :=
  match exec d s with
  | some (s', x') => x' = x ∧ P s'
  | none => False

instance (d : List Directive) (s : SState) (x : Exit) (P : SState → Prop)
    [∀ s', Decidable (P s')] : Decidable (BlockOk d s x P) := by
  unfold BlockOk; split <;> infer_instance

def Block [Host] (s : SState) (x : Exit) (P : SState → Prop) (pc next : Int64) : Prop :=
  ∃ (d : List Directive) (k : Nat), d.IsInfixAt Host.prog k ∧ pc = Host.addrOf k ∧
    next = Host.addrOf (k + d.length) ∧ BlockOk d s x P

structure Carry (m s : MachineData) : Prop where
  body : BK m s
  size : s.regs.X19.toBitVec = BitVec.ofNat 64 (2 ^ np m)
  scale : s.regs.X20.toBitVec = sc m
  output : s.regs.X21.toBitVec = out m

structure Later (m s : MachineData) : Prop extends Carry m s where
  base : s.regs.X22.toBitVec = pt m + 192#64
  x24 : s.regs.X24.toBitVec = 256#64
  x25 : s.regs.X25.toBitVec = 768#64
  x26 : s.regs.X26.toBitVec = 192#64
  endp : s.regs.X27.toBitVec = BitVec.ofNat 64 (24 * np m)

structure First (m s : MachineData) : Prop extends Carry m s where
  point : s.regs.X22.toBitVec = pt m
  npv : s.regs.X23.toBitVec = m.regs.X1.toBitVec
  plain : s.regs.X24.toBitVec = 8#64
  kernelSize : s.regs.X1.toBitVec = 256#64

/-- The first four loops use `X23/X29/X28`; the last reuses `X21/X23/X22`. -/
def lowReg (last : Bool) : XReg := if last then .X21 else .X23
def highReg (last : Bool) : XReg := if last then .X23 else .X29
def countReg (last : Bool) : XReg := if last then .X22 else .X28

/-- The blocks containing the `Scaled::mul` call and the back edge must be adjacent. -/
def PairCode [Host] (last : Bool) (loopPc endPc : Int64) : Prop :=
  ∃ (hd tl : List Directive) (k : Nat) (lb : Label) (S1 S2 : SState),
    hd.IsInfixAt Host.prog k ∧ tl.IsInfixAt Host.prog (k + hd.length) ∧
    loopPc = Host.addrOf k ∧ Labels.label lb = Host.addrOf k ∧
    endPc = Host.addrOf (k + hd.length + tl.length) ∧
    exec hd (hdS (lowReg last)) = some (S1, .call NativeRustcVmArm.Vm.ScaledMul.entryLabel) ∧
    hdOk (lowReg last) S1 = true ∧
    exec tl (tlS (lowReg last) (highReg last)) = some (S2,
      .cond (.not (.cmp .eq .W64 (.reg (countReg last)) (.lit 1))) lb) ∧
    tlOk (lowReg last) (highReg last) (countReg last) S2 = true

end

public section

abbrev FillSpec [Host] := Spec (Labels.label NativeRustcVmArm.Vm.ScaledFill.entryLabel)
  ScaledFillPre ScaledFillPost
abbrev MulSpec [Host] := Spec (Labels.label NativeRustcVmArm.Vm.ScaledMul.entryLabel)
  ScaledMulPre ScaledMulPost

variable [Host]

theorem placedBlock {k : Nat} (hp : Placed code k) {d : List Directive} {i : Nat}
    (hin : d.IsInfixAt code i) (hne : d ≠ []) {s : SState} {x : Exit} {P : SState → Prop}
    {pc next : Int64} (hpc : pc = Host.addrOf (k + i))
    (hn : next = Host.addrOf (k + (i + d.length))) (h : BlockOk d s x P) : Block s x P pc next :=
  ⟨d, k + i, hin.trans hp.1 hne, hpc, by simpa only [Nat.add_assoc] using hn, h⟩

omit [Host] in
private theorem Unchanged.reg {S : SState} {rs : List XReg} (h : Unchanged S rs)
    {r : XReg} (hr : r ∈ calleeRegs) (hn : r ∉ rs) : S.reg r = some (.reg r) := by
  have h0 := List.all_eq_true.mp h r hr
  have hnone : rs.any (· == r) = false := List.any_eq_false.mpr fun x hx he ↦ by
    have hxr : x = r := XReg.eq_of_beq he
    exact hn (hxr ▸ hx)
  rw [hnone, Bool.false_or, beq_iff_eq] at h0
  exact h0

omit [Host] in
private theorem BlockOk.run {d s x P} (h : BlockOk d s x P) :
    ∃ S, exec d s = some (S, x) ∧ P S := by
  unfold BlockOk at h
  split at h
  · obtain ⟨rfl, hp⟩ := h
    exact ⟨_, ‹_›, hp⟩
  · cases h

theorem Block.straight {m : MachineData} {pc next : Int64} {known xs except x}
    (h : Block (knownS known) x (fun S ↦ Straight S xs except) pc next)
    (hS : StackOk m 848) {s : MachineState} (hpc : s.pc = pc) (hb : BK m s.data)
    (hknown : AllOf (fun p ↦ (s.data.regs.getXReg p.1).toBitVec = p.2.eval (fE m s.data)) known)
    {G : MachineState → Prop}
    (cont : ∀ s', PcOk (fE m s.data) x next s' → BK m s'.data → s'.data.dmem = s.data.dmem →
      (∀ r v, (r,v) ∈ xs → (s'.data.regs.getXReg r).toBitVec = v.eval (fE m s.data)) →
      (∀ r ∈ calleeRegs, r ∉ except → s'.data.regs.getXReg r = s.data.regs.getXReg r) →
      Eventually (step1 Host.exe) G s') : Eventually (step1 Host.exe) G s := by
  obtain ⟨d, k, hk, rfl, rfl, h⟩ := h
  obtain ⟨S, hx, hsp, hm, hr, hkeep⟩ := h.run
  exact regs_step hS hk hx hsp hm hpc hb hknown fun s' hs hp hb' hd ↦
    cont s' hp hb' hd (fun r v hrv ↦ hs.regs _ _ (hr _ hrv)) fun r hrc hne ↦
      UInt64.toBitVec_inj.mp (hs.regs _ _ (hkeep.reg hrc hne))

private theorem Block.fill {m : MachineData} {pc next : Int64} {known xs except arg}
    (h : Block (knownS known) (.call NativeRustcVmArm.Vm.ScaledFill.entryLabel)
      (fun S ↦ Straight S ((.X0, .reg .X20) :: (.X1, arg) :: xs) except) pc next)
    (hpre : EqKernelScaledPre m) (hfill : FillSpec) {l : Nat} (hl : l < np m)
    {s : MachineState} (hpc : s.pc = pc) (hb : Carry m s.data)
    (harg : arg.eval (fE m s.data) = pt m + BitVec.ofNat 64 (24 * l))
    (hknown : AllOf (fun p ↦ (s.data.regs.getXReg p.1).toBitVec = p.2.eval (fE m s.data)) known)
    {G : MachineState → Prop}
    (cont : ∀ s', s'.pc = next → BK m s'.data →
      NativeRustcVm.Field.ScaledAt s'.data.dmem (sc m) (Scaled.fill (rr m l)) →
      (∀ r v, (r,v) ∈ xs → calleeSaved r = true → (s'.data.regs.getXReg r).toBitVec = v.eval (fE m s.data)) →
      (∀ r ∈ calleeRegs, r ∉ except → s'.data.regs.getXReg r = s.data.regs.getXReg r) →
      (∀ p, ¬InRange (sc m) 50688 p → ¬(m.regs.SP.toNat - 848 ≤ p.toNat ∧ p.toNat < (fb m).toNat) →
        s'.data.dmem.get? p = s.data.dmem.get? p) → Eventually (step1 Host.exe) G s') :
    Eventually (step1 Host.exe) G s := by
  obtain ⟨d, k, hk, rfl, rfl, h⟩ := h
  obtain ⟨S, hx, hsp, hm, hr, hkeep⟩ := h.run
  exact fill_step hpre (nums hpre) hfill hk hx (hr (.X0, .reg .X20) (by simp))
    (hr (.X1, arg) (by simp)) hsp hm
    hl hpc hb.body hb.scale harg hknown fun s' hp hb' hs hreg hmem ↦
      cont s' hp hb' hs (fun r v hv hc ↦ hreg r v hc (hr _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))))
        (fun r hrc hn ↦ UInt64.toBitVec_inj.mp (hreg r _ (callee_of_mem hrc) (hkeep.reg hrc hn))) hmem

omit [Host] in
theorem ker_after_fill {m : MachineData} {s s' : MachineData} {l : Nat}
    (hn : Nums m) (hl8 : 8 ≤ l) (hl : l < np m)
    (hker : EWsAt s.dmem (out m) (KS m l).toList)
    (hk : ∀ p, ¬InRange (sc m) 50688 p → ¬(m.regs.SP.toNat - 848 ≤ p.toNat ∧ p.toNat < (fb m).toNat) →
      s'.dmem.get? p = s.dmem.get? p) : EWsAt s'.dmem (out m) (KS m l).toList := by
  have hw := hn.ow; have hs := hn.os; have hc := hn.co; have hcw := hn.cw; have hf := hn.fbv
  have h2 := pow_le_len (m0 := m) (by exact Nat.pow_le_pow_right (by native_decide) hn.np13) hl
  refine ewsAt_congr' hker fun j hj ↦ ?_
  rw [length_KS m hl8 hl.le] at hj
  have haddr := toNat_add_ofNat (out m) j (by omega)
  exact hk _ (not_inRange_of_toNat hcw (by rw [haddr]; omega)) (by rw [haddr]; omega)

/-- The loop contract is independent of which unrolled level called it. -/
theorem PairCode.run {m : MachineData} {last : Bool} {loopPc endPc : Int64}
    (code : PairCode last loopPc endPc) (hpre : EqKernelScaledPre m) (hmul : MulSpec)
    {l : Nat} (h8 : 8 ≤ l) (hl : l < np m) {s : MachineState} (hpc : s.pc = loopPc)
    (hb : BK m s.data) (h20 : s.data.regs.X20.toBitVec = sc m)
    (hker : EWsAt s.data.dmem (out m) (KS m l).toList)
    (hs : NativeRustcVm.Field.ScaledAt s.data.dmem (sc m) (Scaled.fill (rr m l)))
    (hP : (s.data.regs.getXReg (lowReg last)).toBitVec = out m)
    (hQ : (s.data.regs.getXReg (highReg last)).toBitVec = out m + BitVec.ofNat 64 (24 * 2 ^ l))
    (hC : (s.data.regs.getXReg (countReg last)).toBitVec = BitVec.ofNat 64 (2 ^ l))
    {G : MachineState → Prop}
    (cont : ∀ s', s'.pc = endPc → BK m s'.data → EWsAt s'.data.dmem (out m) (KS m (l + 1)).toList →
      (∀ r ∈ calleeRegs, r ≠ lowReg last → r ≠ highReg last → r ≠ countReg last →
        s'.data.regs.getXReg r = s.data.regs.getXReg r) → Eventually (step1 Host.exe) G s') :
    Eventually (step1 Host.exe) G s := by
  obtain ⟨hd, tl, k, lb, S1, S2, hhd, htl, rfl, hlb, rfl, hhx, hhf, htx, htf⟩ := code
  have hn := nums hpre
  have hle : 2 ^ np m ≤ len m := Nat.pow_le_pow_right (by native_decide) hn.np13
  have hok := loop_ok hpre hn hle h8 hl hb h20 hs
  have hI := pinv0 hok hker hP hQ hC
  refine Eventually.bind (pairs (P := lowReg last) (Q := highReg last) (C := countReg last)
    (by cases last <;> simp [lowReg, calleeRegs]) (by cases last <;> simp [highReg, calleeRegs])
    (by cases last <;> simp [countReg, calleeRegs])
    (by cases last <;> native_decide) (by cases last <;> native_decide) (by cases last <;> native_decide)
    (by cases last <;> native_decide) (by cases last <;> native_decide) hhd htl hlb hmul hhx hhf htx htf hok hpc hI) ?_
  intro s' ⟨hp, hD⟩
  obtain ⟨hb', hk⟩ := loop_end hn hle h8 hl hok hb hD
  exact cont s' hp hb' hk fun r hr ↦ hD.regs r (callee_of_mem hr)

/-- The arithmetic used by the first count block to save the byte offset of the end. -/
abbrev pointBytes : Sym := .un (.ubfm 61 60) .W64
  (.bin .add .W64 (.reg .X23) (.un (.shift .LSL 1) .W64 (.reg .X23)))

private theorem pointBytes_eval (m s : MachineData) (h : np m ≤ 13)
    (hr : s.regs.X23.toBitVec = m.regs.X1.toBitVec) :
    pointBytes.eval (fE m s) = BitVec.ofNat 64 (24 * np m) := by
  have tab : ∀ i : Fin 14,
      UnOp.apply (.ubfm 61 60) .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 i.val)
        (UnOp.apply (.shift .LSL 1) .W64 (BitVec.ofNat 64 i.val))) =
          BitVec.ofNat 64 (24 * i.val) := by native_decide
  convert tab ⟨np m, by omega⟩ using 1
  change UnOp.apply (.ubfm 61 60) .W64 (BinOp.apply .add .W64 s.regs.X23.toBitVec
    (UnOp.apply (.shift .LSL 1) .W64 s.regs.X23.toBitVec)) = _
  have hnat : m.regs.X1.toBitVec = BitVec.ofNat 64 (np m) := by
    apply BitVec.eq_of_toNat_eq
    rw [UInt64.toNat_toBitVec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt m.regs.X1.toNat_lt]
  rw [hr, hnat]

abbrev countKnown (first : Bool) : List (XReg × Sym) :=
  if first then [(.X24, .lit 256)] else [(.X24, .lit 256), (.X25, .lit 768)]

abbrev offsetReg (first : Bool) : XReg := if first then .X9 else .X8

abbrev countExtra (first : Bool) : List (XReg × Sym) :=
  [(.X24, .lit 256), (.X25, .lit 768)] ++ (if first then [(.X27, pointBytes)] else [])

abbrev countExcept (first last : Bool) : List XReg :=
  [countReg last, .X24, .X25] ++ (if first then [.X27] else [])

abbrev CountCode (first last : Bool) (l : Nat) (skip : Label) (pc next : Int64) :=
  Block (knownS (countKnown first)) (.cond (.lit false) skip) (fun S ↦
    Straight S ([(countReg last, .lit (2 ^ l)), (offsetReg first, .lit (24 * 2 ^ l))] ++ countExtra first)
      (countExcept first last)) pc next

abbrev StartCode (first last : Bool) (pc next : Int64) :=
  Block midS .fall (fun S ↦ Straight S [(lowReg last, .reg .X21),
    (highReg last, .bin .add .W64 (.reg .X21) (.reg (offsetReg first)))]
    [lowReg last, highReg last]) pc next

abbrev GuardCode (pc next : Int64) := Block (knownS [(.X24, .lit 256)]) (.cond (.lit false) label_27)
  (fun S ↦ Straight S [(.X24, .lit 256)] [.X24]) pc next

omit [Host] in
private theorem regEq {a b : MachineData} {r : XReg}
    (h : a.regs.getXReg r = b.regs.getXReg r) :
    (a.regs.getXReg r).toBitVec = (b.regs.getXReg r).toBitVec := congrArg UInt64.toBitVec h

/-- The capacity check preserves every register: X24 is already known to be 256. -/
private theorem guard_run {m : MachineData} {pc next : Int64} (code : GuardCode pc next)
    (hS : StackOk m 848) {s : MachineState} (hpc : s.pc = pc) (hb : BK m s.data)
    (h24 : s.data.regs.X24.toBitVec = 256#64) {G : MachineState → Prop}
    (cont : ∀ s', s'.pc = next → BK m s'.data → s'.data.dmem = s.data.dmem →
      (∀ r ∈ calleeRegs, s'.data.regs.getXReg r = s.data.regs.getXReg r) →
      Eventually (step1 Host.exe) G s') : Eventually (step1 Host.exe) G s := by
  refine code.straight hS hpc hb ⟨h24, trivial⟩ fun s' hp hb' hd hx hk ↦ ?_
  refine cont s' hp hb' hd fun r hr ↦ ?_
  by_cases he : r = .X24
  · subst r
    exact UInt64.toBitVec_inj.mp ((hx .X24 (.lit 256) (by simp)).trans h24.symm)
  · exact hk r hr (by simpa using he)

/-- Run pointer setup, then the pairs; register exceptions are exactly the moving pointers and
remaining count. -/
private theorem start_pairs {m : MachineData} {first last : Bool} {pc loopPc endPc : Int64}
    (code : StartCode first last pc loopPc) (pair : PairCode last loopPc endPc)
    (hpre : EqKernelScaledPre m) (hmul : MulSpec) {l : Nat} (h8 : 8 ≤ l) (hl : l < np m)
    {s : MachineState} (hpc : s.pc = pc) (hb : Carry m s.data)
    (hker : EWsAt s.data.dmem (out m) (KS m l).toList)
    (hs : NativeRustcVm.Field.ScaledAt s.data.dmem (sc m) (Scaled.fill (rr m l)))
    (hc : (s.data.regs.getXReg (countReg last)).toBitVec = BitVec.ofNat 64 (2 ^ l))
    (ho : (s.data.regs.getXReg (offsetReg first)).toBitVec = BitVec.ofNat 64 (24 * 2 ^ l))
    {G : MachineState → Prop}
    (cont : ∀ s', s'.pc = endPc → BK m s'.data → EWsAt s'.data.dmem (out m) (KS m (l + 1)).toList →
      (∀ r ∈ calleeRegs, r ≠ lowReg last → r ≠ highReg last → r ≠ countReg last →
        s'.data.regs.getXReg r = s.data.regs.getXReg r) → Eventually (step1 Host.exe) G s') :
    Eventually (step1 Host.exe) G s := by
  refine code.straight hpre.1 hpc hb.body trivial fun s' hp hb' hd hx hk ↦ ?_
  have h20 : s'.data.regs.X20.toBitVec = sc m :=
    (regEq (hk .X20 (by simp [calleeRegs]) (by cases last <;> simp [lowReg, highReg]))).trans hb.scale
  have hP : (s'.data.regs.getXReg (lowReg last)).toBitVec = out m :=
    (hx _ (.reg .X21) (by simp)).trans hb.output
  have hQ : (s'.data.regs.getXReg (highReg last)).toBitVec = out m + BitVec.ofNat 64 (24 * 2 ^ l) := by
    rw [hx _ (.bin .add .W64 (.reg .X21) (.reg (offsetReg first))) (by simp)]
    show BinOp.apply .add .W64 s.data.regs.X21.toBitVec (s.data.regs.getXReg (offsetReg first)).toBitVec = _
    simp only [hb.output, ho, BinOp.apply, low_W64, ext_W64]
  have hC := (regEq (hk (countReg last) (by cases last <;> simp [countReg, calleeRegs])
    (by cases last <;> simp [lowReg, highReg, countReg]))).trans hc
  exact pair.run hpre hmul h8 hl hp hb' (h20) (by rwa [hd]) (by rwa [hd]) hP hQ hC
    fun st hpc' hf hker' hr ↦ cont st hpc' hf hker' fun r hrc h1 h2 h3 ↦
      (hr r hrc h1 h2 h3).trans (hk r hrc (by simp [h1, h2]))

/-- Test the capacity, compute the loop length, and walk the entire level. -/
private theorem count_pairs {m : MachineData} {first last : Bool} {skip : Label}
    {pg pc ps ph pe : Int64} (guard : GuardCode pg pc) {l : Nat}
    (count : CountCode first last l skip pc ps) (start : StartCode first last ps ph)
    (pair : PairCode last ph pe) (hpre : EqKernelScaledPre m) (hmul : MulSpec)
    (h8 : 8 ≤ l) (hl : l < np m) {s : MachineState} (hpc : s.pc = pg) (hb : Carry m s.data)
    (h24 : s.data.regs.X24.toBitVec = 256#64) (h25 : first = false → s.data.regs.X25.toBitVec = 768#64)
    (hker : EWsAt s.data.dmem (out m) (KS m l).toList)
    (hs : NativeRustcVm.Field.ScaledAt s.data.dmem (sc m) (Scaled.fill (rr m l)))
    {G : MachineState → Prop}
    (cont : ∀ s', s'.pc = pe → BK m s'.data → EWsAt s'.data.dmem (out m) (KS m (l + 1)).toList →
      (∀ r v, (r,v) ∈ countExtra first → r ∈ calleeRegs → r ≠ lowReg last → r ≠ highReg last →
        r ≠ countReg last → (s'.data.regs.getXReg r).toBitVec = v.eval (fE m s.data)) →
      (∀ r ∈ calleeRegs, r ∉ countExcept first last → r ≠ lowReg last → r ≠ highReg last →
        r ≠ countReg last → s'.data.regs.getXReg r = s.data.regs.getXReg r) →
      Eventually (step1 Host.exe) G s') : Eventually (step1 Host.exe) G s := by
  refine guard_run guard hpre.1 hpc hb.body h24 fun sg hpcg hbg hdg hrg ↦ ?_
  have hknown : AllOf (fun p ↦ (sg.data.regs.getXReg p.1).toBitVec = p.2.eval (fE m sg.data))
      (countKnown first) := by
    cases first
    · exact ⟨(regEq (hrg .X24 (by simp [calleeRegs]))).trans h24,
        (regEq (hrg .X25 (by simp [calleeRegs]))).trans (h25 rfl), trivial⟩
    · exact ⟨(regEq (hrg .X24 (by simp [calleeRegs]))).trans h24, trivial⟩
  refine count.straight hpre.1 hpcg hbg hknown fun sc' hpcs hbs hds hxs hrs ↦ ?_
  have hrsc (r : XReg) (hr : r ∈ calleeRegs) (hn : r ∉ countExcept first last) :
      sc'.data.regs.getXReg r = s.data.regs.getXReg r := (hrs r hr hn).trans (hrg r hr)
  have hbs' : Carry m sc'.data := ⟨hbs,
    (regEq (hrsc .X19 (by simp [calleeRegs]) (by cases first <;> cases last <;> simp [countReg]))).trans hb.size,
    (regEq (hrsc .X20 (by simp [calleeRegs]) (by cases first <;> cases last <;> simp [countReg]))).trans hb.scale,
    (regEq (hrsc .X21 (by simp [calleeRegs]) (by cases first <;> cases last <;> simp [countReg]))).trans hb.output⟩
  refine start_pairs start pair hpre hmul h8 hl hpcs hbs' (by rwa [hds, hdg]) (by rwa [hds, hdg])
    (hxs (countReg last) (.lit (2 ^ l)) (by simp))
    (hxs (offsetReg first) (.lit (24 * 2 ^ l)) (by simp)) ?_
  intro st hp hf hk hr
  refine cont st hp hf hk (fun r v hrv hrc h1 h2 h3 ↦ ?_)
    (fun r hrc hn h1 h2 h3 ↦ (hr r hrc h1 h2 h3).trans (hrsc r hrc hn))
  rw [regEq (hr r hrc h1 h2 h3), hxs r v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrv))]
  -- The only nonliteral output of the count computation depends on X23, which the guard keeps.
  cases first <;> simp only [countExtra, Bool.false_eq_true, ↓reduceIte, List.append_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrv
  · rcases hrv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · rcases hrv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rfl
    · simp only [Sym.eval, Env.ofMachine_regs]
      rw [hrg .X23 (by simp [calleeRegs])]

abbrev fillLabel : Label := NativeRustcVmArm.Vm.ScaledFill.entryLabel
abbrev firstArg : Sym := .bin .add .W64 (.reg .X22) (.lit 192)
abbrev laterArg (l : Nat) : Sym := .bin .add .W64 (.reg .X22) (.lit (24 * (l - 8)))

abbrev FirstFill (pc next : Int64) :=
  Block (knownS [(.X24, .lit 8), (.X1, .lit 256)]) (.call fillLabel) (fun S ↦
    Straight S [(.X0, .reg .X20), (.X1, firstArg), (.X22, firstArg), (.X24, .lit 256), (.X26, .lit 192)]
      [.X22, .X24, .X26]) pc next

abbrev LaterFill (l : Nat) (pc next : Int64) := Block midS (.call fillLabel)
  (fun S ↦ Straight S [(.X0, .reg .X20), (.X1, laterArg l)] []) pc next

structure LevelCode (first last : Bool) (l : Nat) (pg pe : Int64) : Prop where
  blocks : ∃ (pc ps ph : Int64) (skip : Label), GuardCode pg pc ∧ CountCode first last l skip pc ps ∧
    StartCode first last ps ph ∧ PairCode last ph pe

theorem first_level {m : MachineData} {pc pg pe : Int64} (fill : FirstFill pc pg)
    (level : LevelCode true false 8 pg pe) (hpre : EqKernelScaledPre m)
    (hfill : FillSpec) (hmul : MulSpec) (hl : 8 < np m) {s : MachineState}
    (hpc : s.pc = pc) (hF : First m s.data) (hker : EWsAt s.data.dmem (out m) (KS m 8).toList)
    {G : MachineState → Prop}
    (cont : ∀ s', s'.pc = pe → Later m s'.data → EWsAt s'.data.dmem (out m) (KS m 9).toList →
      Eventually (step1 Host.exe) G s') : Eventually (step1 Host.exe) G s := by
  have hn := nums hpre
  obtain ⟨pc', ps, ph, skip, guard, count, start, pair⟩ := level.blocks
  have ha : firstArg.eval (fE m s.data) = pt m + BitVec.ofNat 64 (24 * 8) := by
    show BinOp.apply .add .W64 s.data.regs.X22.toBitVec 192#64 = _
    simp only [hF.point, BinOp.apply, low_W64, ext_W64]
  refine Block.fill fill hpre hfill hl hpc hF.toCarry ha ⟨hF.plain, hF.kernelSize, trivial⟩
    fun st hp hb hs hnew hk hmem ↦ ?_
  have hc : Carry m st.data := ⟨hb,
    (regEq (hk .X19 (by simp [calleeRegs]) (by simp))).trans hF.size,
    (regEq (hk .X20 (by simp [calleeRegs]) (by simp))).trans hF.scale,
    (regEq (hk .X21 (by simp [calleeRegs]) (by simp))).trans hF.output⟩
  have h24 := hnew .X24 (.lit 256) (by simp) rfl
  refine count_pairs guard count start pair hpre hmul (by native_decide) hl hp hc h24 (fun h ↦ by cases h)
    (ker_after_fill hn (by native_decide) hl hker hmem) hs ?_
  intro st' hp' hb' hk' hx hr
  have hkeep (r : XReg) (hrc : r ∈ calleeRegs) (hn : r ∉ [.X28, .X24, .X25, .X27, .X23, .X29]) :
      st'.data.regs.getXReg r = st.data.regs.getXReg r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    exact hr r hrc (by simp [countReg, hn]) hn.2.2.2.2.1 hn.2.2.2.2.2 hn.1
  refine cont st' hp' ⟨⟨hb', (regEq (hkeep .X19 (by simp [calleeRegs]) (by simp))).trans hc.size,
    (regEq (hkeep .X20 (by simp [calleeRegs]) (by simp))).trans hc.scale,
    (regEq (hkeep .X21 (by simp [calleeRegs]) (by simp))).trans hc.output⟩, ?_, ?_, ?_, ?_, ?_⟩ hk'
  · exact (regEq (hkeep .X22 (by simp [calleeRegs]) (by simp))).trans
      ((hnew .X22 firstArg (by simp) rfl).trans ha)
  · exact hx .X24 (.lit 256) (by simp) (by simp [calleeRegs]) (by native_decide) (by native_decide) (by native_decide)
  · exact hx .X25 (.lit 768) (by simp) (by simp [calleeRegs]) (by native_decide) (by native_decide) (by native_decide)
  · exact (regEq (hkeep .X26 (by simp [calleeRegs]) (by simp))).trans
      (hnew .X26 (.lit 192) (by simp) rfl)
  · exact (hx .X27 pointBytes (by simp) (by simp [calleeRegs]) (by native_decide) (by native_decide) (by native_decide)).trans
      (pointBytes_eval m st.data hn.np13 ((regEq (hk .X23 (by simp [calleeRegs]) (by simp))).trans hF.npv))

theorem later_level {m : MachineData} {last : Bool} {pc pg pe : Int64} {l : Nat}
    (fill : LaterFill l pc pg) (level : LevelCode false last l pg pe) (hpre : EqKernelScaledPre m)
    (hfill : FillSpec) (hmul : MulSpec) (h8 : 8 ≤ l) (hl : l < np m) {s : MachineState}
    (hpc : s.pc = pc) (hL : Later m s.data) (hker : EWsAt s.data.dmem (out m) (KS m l).toList)
    {G : MachineState → Prop}
    (cont : ∀ s', s'.pc = pe → BK m s'.data → s'.data.regs.X19.toBitVec = BitVec.ofNat 64 (2 ^ np m) →
      (last = false → Later m s'.data) → EWsAt s'.data.dmem (out m) (KS m (l + 1)).toList →
      Eventually (step1 Host.exe) G s') : Eventually (step1 Host.exe) G s := by
  have hn := nums hpre
  obtain ⟨pc', ps, ph, skip, guard, count, start, pair⟩ := level.blocks
  have ha : (laterArg l).eval (fE m s.data) = pt m + BitVec.ofNat 64 (24 * l) := by
    show BinOp.apply .add .W64 s.data.regs.X22.toBitVec (BitVec.ofNat 64 (24 * (l - 8))) = _
    simp only [hL.base, BinOp.apply, low_W64, ext_W64]
    rw [show (192#64) = BitVec.ofNat 64 192 from rfl, addr_add,
      show 192 + 24 * (l - 8) = 24 * l by omega]
  refine Block.fill fill hpre hfill hl hpc hL.toCarry ha trivial fun st hp hb hs _ hk hmem ↦ ?_
  have kr (r : XReg) (hr : r ∈ calleeRegs) := regEq (hk r hr (by simp))
  have hc : Carry m st.data := ⟨hb, (kr .X19 (by simp [calleeRegs])).trans hL.size,
    (kr .X20 (by simp [calleeRegs])).trans hL.scale, (kr .X21 (by simp [calleeRegs])).trans hL.output⟩
  refine count_pairs guard count start pair hpre hmul h8 hl hp hc ((kr .X24 (by simp [calleeRegs])).trans hL.x24)
    (fun _ ↦ (kr .X25 (by simp [calleeRegs])).trans hL.x25) (ker_after_fill hn h8 hl hker hmem) hs ?_
  intro st' hp' hb' hk' hx hr
  have hsize := (regEq (hr .X19 (by simp [calleeRegs]) (by cases last <;> simp [countReg])
    (by cases last <;> native_decide) (by cases last <;> native_decide) (by cases last <;> native_decide))).trans hc.size
  refine cont st' hp' hb' hsize ?_ hk'
  intro h; subst last
  have he (r : XReg) (hrc : r ∈ calleeRegs) (hne : r ∉ [.X28, .X24, .X25, .X23, .X29]) :
      (st'.data.regs.getXReg r).toBitVec = (s.data.regs.getXReg r).toBitVec := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hne
    exact (regEq (hr r hrc (by simp [countReg, hne]) hne.2.2.2.1 hne.2.2.2.2 hne.1)).trans (kr r hrc)
  exact ⟨⟨hb', hsize, (he .X20 (by simp [calleeRegs]) (by simp)).trans hL.scale,
    (he .X21 (by simp [calleeRegs]) (by simp)).trans hL.output⟩,
    (he .X22 (by simp [calleeRegs]) (by simp)).trans hL.base,
    hx .X24 (.lit 256) (by simp) (by simp [calleeRegs]) (by native_decide) (by native_decide) (by native_decide),
    hx .X25 (.lit 768) (by simp) (by simp [calleeRegs]) (by native_decide) (by native_decide) (by native_decide),
    (he .X26 (by simp [calleeRegs]) (by simp)).trans hL.x26,
    (he .X27 (by simp [calleeRegs]) (by simp)).trans hL.endp⟩

abbrev nextTest (l : Nat) : SBool := .cmp .eq .W64
  (.bin .add .W64 (.reg .X26) (.lit (24 * (l - 8)))) (.reg .X27)

abbrev NextCode (invert : Bool) (l : Nat) (target : Label) (atPc fallPc : Int64) :=
  Block midS (.cond (if invert then (nextTest l).not else nextTest l) target)
    (fun S ↦ Straight S [] []) atPc fallPc

theorem next_level {m : MachineData} {invert : Bool} {l : Nat} {target : Label} {pc fallPc : Int64}
    (code : NextCode invert l target pc fallPc) (hpre : EqKernelScaledPre m) (h8 : 8 ≤ l) (hl : l ≤ np m)
    {s : MachineState} (hpc : s.pc = pc) (hL : Later m s.data) (hker : EWsAt s.data.dmem (out m) (KS m l).toList)
    {G : MachineState → Prop}
    (cont : ∀ s', s'.pc = (if (l = np m) ↔ invert = false then Labels.label target else fallPc) →
      Later m s'.data → EWsAt s'.data.dmem (out m) (KS m l).toList → Eventually (step1 Host.exe) G s') :
    Eventually (step1 Host.exe) G s := by
  have hn := nums hpre
  have hc : (nextTest l).eval (fE m s.data) = decide (l = np m) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 s.data.regs.X26.toBitVec
      (BitVec.ofNat 64 (24 * (l - 8)))) s.data.regs.X27.toBitVec = _
    simp only [hL.x26, hL.endp, BinOp.apply, CmpOp.apply, low_W64, ext_W64]
    rw [show (192#64) = BitVec.ofNat 64 192 from rfl, ← BitVec.ofNat_add,
      show 192 + 24 * (l - 8) = 24 * l by omega, ofNat_beq (by have := hn.np13; omega) (by have := hn.np13; omega)]
    simp only [decide_eq_decide]; omega
  refine code.straight hpre.1 hpc hL.body trivial fun s' hp hb hd _ hr ↦ ?_
  have he (r : XReg) (h : r ∈ calleeRegs) := regEq (hr r h (by simp))
  refine cont s' ?_ ⟨⟨hb, (he .X19 (by simp [calleeRegs])).trans hL.size,
    (he .X20 (by simp [calleeRegs])).trans hL.scale, (he .X21 (by simp [calleeRegs])).trans hL.output⟩,
    (he .X22 (by simp [calleeRegs])).trans hL.base, (he .X24 (by simp [calleeRegs])).trans hL.x24,
    (he .X25 (by simp [calleeRegs])).trans hL.x25, (he .X26 (by simp [calleeRegs])).trans hL.x26,
    (he .X27 (by simp [calleeRegs])).trans hL.endp⟩ (by rwa [hd])
  cases invert
  · change s'.pc = (if (nextTest l).eval (fE m s.data) then Labels.label target else fallPc) at hp
    simpa [hc] using hp
  · change s'.pc = (if !(nextTest l).eval (fE m s.data) then Labels.label target else fallPc) at hp
    rw [hc] at hp
    by_cases h : l = np m <;> simpa [h] using hp

end

end NativeRustcVmArm.Field.EqKernelScaled
