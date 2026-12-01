module

public import X86.Pilot.FvPGOpCase

/-!
# `leanvm_fv_prove`'s guest: the push's kit

`A119`: the store's point (the vector not full, RBP its buffer). `opAt_shift`, `opOk_shift`: an instruction read
through copied bytes. `RegsOp.congr`: the fields through registers that keep their low bytes. The symbolic values the
saves and restores around `grow_one` take (`ev_tr`, `ev_b01`, `ev_rb`), a narrow frame load at a leaf (`wN_of`).
-/

namespace X86.Pilot.FvPG

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn X86.Pilot.FvPOut X86.Pilot.FvPGOpWalks

@[expose] public section

/-! ## Instructions through copied bytes -/

theorem opAt_shift {d d' : DataMem} {a a' : BitVec 64}
    (hs : ∀ i < 40, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    IsaFrom.opAt d' a' = IsaFrom.opAt d a := by
  have hb : ∀ o < 4, IsaFrom.byteAt d' a' o = IsaFrom.byteAt d a o := fun o ho => by
    unfold IsaFrom.byteAt
    congr 1
    exact FvPHd.wordN_shift fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using hs o (by omega)
  have hu : ∀ o, o + 4 ≤ 40 → IsaFrom.u32At d' a' o = IsaFrom.u32At d a o := fun o ho => by
    unfold IsaFrom.u32At
    congr 1
    exact FvPHd.wordN_shift fun i hi => by rw [← add_ofNat_add, ← add_ofNat_add]; exact hs _ (by omega)
  have hw : ∀ o, o + 8 ≤ 40 → word d' (a' + BitVec.ofNat 64 o) = word d (a + BitVec.ofNat 64 o) := fun o ho =>
    FvPHd.word_shift fun i hi => by rw [← add_ofNat_add, ← add_ofNat_add]; exact hs _ (by omega)
  unfold IsaFrom.opAt
  simp only [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hu 4 (by omega),
    hu 8 (by omega), hu 12 (by omega), hu 16 (by omega), hu 20 (by omega), hu 24 (by omega), hu 28 (by omega),
    hu 32 (by omega), hw 8 (by omega), hw 16 (by omega)]

theorem opOk_shift {d d' : DataMem} {a a' : BitVec 64} (h : IsaFrom.OpOk d a)
    (hs : ∀ i < 4, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : IsaFrom.OpOk d' a' := by
  have hb : ∀ o < 4, IsaFrom.byteAt d' a' o = IsaFrom.byteAt d a o := fun o ho => by
    unfold IsaFrom.byteAt
    congr 1
    exact FvPHd.wordN_shift fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using hs o ho
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [hb 0 (by omega)]; exact h1, fun e => ?_, fun e => ?_⟩
  · rw [hb 0 (by omega)] at e; rw [hb 1 (by omega)]; exact h2 e
  · rw [hb 0 (by omega)] at e; rw [hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]; exact h3 e

theorem OpM.shift {d d' : DataMem} {a a' : BitVec 64} {w : List Nat} (h : OpM d a w)
    (hs : ∀ i < 40, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : OpM d' a' w :=
  ⟨(opAt_shift hs).trans h.1, opOk_shift h.2.1 fun i hi => hs i (by omega), h.2.2⟩

/-! ## The fields through registers -/

/-- **The fields through registers** keeping the bytes the store reads. -/
theorem RegsOp.congr {d d' : MachineData} {w : List Nat} (h : RegsOp d w)
    (c : (reg d' .rcx).toNat % 256 = (reg d .rcx).toNat % 256)
    (dx : (reg d' .rdx).toNat % 2 ^ 32 = (reg d .rdx).toNat % 2 ^ 32) (si : reg d' .rsi = reg d .rsi)
    (di : (reg d' .rdi).toNat % 2 ^ 32 = (reg d .rdi).toNat % 2 ^ 32)
    (r8 : (reg d' .r8).toNat % 2 ^ 32 = (reg d .r8).toNat % 2 ^ 32)
    (r15 : (reg d' .r15).toNat % 256 = (reg d .r15).toNat % 256)
    (r11 : (reg d' .r11).toNat % 256 = (reg d .r11).toNat % 256)
    (r14 : (reg d' .r14).toNat % 256 = (reg d .r14).toNat % 256)
    (bx : (reg d' .rbx).toNat % 2 ^ 32 = (reg d .rbx).toNat % 2 ^ 32)
    (r10 : (reg d' .r10).toNat % 2 ^ 32 = (reg d .r10).toNat % 2 ^ 32)
    (r9 : (reg d' .r9).toNat % 2 ^ 32 = (reg d .r9).toNat % 2 ^ 32) : RegsOp d' w := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨c.trans h1, dx.trans h2, by rw [si]; exact h3, di.trans h4, fun e => r8.trans (h5 e),
    fun e => r15.trans (h6 e), fun e => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h7 e
  exact ⟨r15.trans a1, r11.trans a2, r14.trans a3, bx.trans a4, r10.trans a5, r9.trans a6⟩

/-! ## Symbolic values -/

theorem ev_tr [Labels] (env : Sym.Env) (w : Width) (r : Reg64) :
    ((Sym.un .trunc w (.reg r)).eval env).toNat = (env.regs r).toNat % 2 ^ w.bits := by
  show (ext w (low w (env.regs r))).toNat = _
  rw [toNat_ext, toNat_low]

theorem ev_b01 [Labels] (env : Sym.Env) (x : Sym) :
    ((Sym.un (.bytes 0 1) .W64 x).eval env).toNat = (x.eval env).toNat % 256 := by
  show (Sym.bytesOf (x.eval env) 0 1).toNat = _
  unfold Sym.bytesOf
  rw [BitVec.toNat_ofNat]
  simp
  omega

/-- A restored byte (`movb` from the frame into a register's low byte). -/
theorem ev_rb [Labels] (env : Sym.Env) (r : Reg64) (y : Sym) :
    ((Sym.bin .merge .W8 (.reg r) (.un .trunc .W8 y)).eval env).toNat % 256 = (y.eval env).toNat % 256 := by
  show ((env.regs r).replaceLow (low .W8 (ext .W8 (low .W8 (y.eval env))))).toNat % 256 = _
  rw [merge8, toNat_ext, toNat_low]
  simp [Width.bits]

/-- **A narrow load of region 0** at a leaf: the leaf's value. -/
theorem wN_of [Labels] {env : Sym.Env} {S : SState} {d : MachineData} (hm : Match env S d) (hwf : env.WF)
    {b : BitVec 64}
    (hb : env.regions[0]? = some (b, 19680)) {o n : Nat} (ho : o + n ≤ 19680) (hn : n ≤ 8) :
    wordN d.dmem (b + BitVec.ofNat 64 o) n = (loadSym S.mem 0 o n).eval env := by
  obtain ⟨h1, h2⟩ := Match.loadSym hm hwf hb ho hn
  unfold wordN
  rw [h1, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [XHostV] [AllocModel] {k K Kn Kc : Nat} {M : Ms} {m : MachineData}

/-- **At 119**: the record's slot in the vector's block (not full), RBP its buffer. -/
structure A119 (k K : Nat) (m : MachineData) (i : Nat) (hd : List Nat) (ops : List (List Nat)) (rest : List UInt8)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 119)
  bd : Body K m st
  ls : LS m i hd ops rest st.data
  lt : lenAt st.data.dmem (fa m 480) < capAt st.data.dmem (fa m 480)
  rbp : reg st.data .rbp = ptrAt st.data.dmem (fa m 480)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (32 + 40 * i)
  r13 : reg st.data .r13 = BitVec.ofNat 64 i
  len : 48 ≤ rest.length
  ok : opOk (opW rest) = true
  rd : RdAt m st.data.dmem (rest.drop 48)
  regs : RegsOp st.data (opW rest)

end

end

end X86.Pilot.FvPG
