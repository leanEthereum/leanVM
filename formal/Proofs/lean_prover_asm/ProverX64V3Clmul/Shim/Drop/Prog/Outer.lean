module

public import ProverX64V3Clmul.Shim.Drop.Prog.Steps

/-!
# The `Program` drop: `bytecode.blocks`

`bytecode.blocks` is a `Vec<Vec<(K, Vec<u16>)>>`. From `b16` the drop keeps the program's address
at `8(%rsp)` (frame word `16`) and the outer length at `16(%rsp)` (frame word `24`), the outer
buffer in R14, the index in R13, `free` in RBP; for each inner `Vec` (`OAt`), `b20` reads it, the
inner loop `L2` frees its elements' buffers, `b28` to `b30` its buffer, `b19` moves on (`Cx.ostep`);
`Cx.outer` is the loop, `Cx.s_bc` its start (`b16`, `b17`), at its end the run is at `b31` (`EAt`).
-/

namespace ProverX64V3Clmul.Shim.Drop.Prog

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverAsm.Model.End ProverX64V3Clmul.Isa.ProgramProgramProgram
open ProverX64V3Clmul.Shim.Drop.Hints (ups ups_succ ups_zero ups_prefix jtA)

@[expose] public section

/-- An inner `Vec`'s loop: R14 the cursor, R12 the count, RBP `free`; R13, R15, RBX, RBP kept. -/
def L2 (k : Nat) : Loop where
  cur := .r14
  cnt := .r12
  fr := .rbp
  ks := [.r13, .r15, .rbx, .rbp]
  bA := b24
  bB := b25
  bC := b26
  bD := b23
  kA := k + b24Offset
  kD := k + b23Offset
  kE := k + b28Offset
  lD := label_19
  lE := label_20

/-- The registers the inner loop keeps: the index, the inner buffer, the outer buffer, `free`. -/
def kv2 [Kraken.Labels] (j p q : BitVec 64) : Reg64 → BitVec 64
  | .r13 => j
  | .r15 => p
  | .rbx => q
  | _ => (Kraken.label! "free").toBitVec

/-- **At the `j`th inner `Vec`** (`b20`): the first `j` inner `Vec`s' blocks given back, R13 the
index, R14 the outer buffer, RBP `free`, the program's address and the outer length in the frame. -/
structure OAt [Host] (rt : Runtime) (S : Nat) (σ : RtState) (a : BitVec 64) (m0 mp : MachineData) (j : Nat)
    (st : MachineState) : Prop where
  tail : Tail pF rt S σ (programBlocks m0.dmem a) m0 mp (D6 m0 a j) st
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 j
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (bf m0 a 1)
  rbp : st.data.regs.get64 .rbp = (Kraken.label! "free").toBitVec
  l16 : LW m0 st.data.dmem 16 a.toNat
  l24 : LW m0 st.data.dmem 24 (bf m0 a 2)
  lt : j < bf m0 a 2

/-- **At the end** (`b31`): every inner `Vec`'s blocks given back, R14 the outer buffer, the
program's address in the frame. -/
structure EAt [Host] (rt : Runtime) (S : Nat) (σ : RtState) (a : BitVec 64) (m0 mp : MachineData)
    (st : MachineState) : Prop where
  tail : Tail pF rt S σ (programBlocks m0.dmem a) m0 mp (D6 m0 a (bf m0 a 2)) st
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (bf m0 a 1)
  l16 : LW m0 st.data.dmem 16 a.toNat

end

public section

theorem D6_succ (m0 : MachineData) (a : BitVec 64) (j : Nat) :
    D6 m0 a (j + 1) = D6 m0 a j ++ ups (ib m0 a j) (of m0 a j 2) ++ vecBlock 32 (of m0 a j 0) (of m0 a j 1) := by
  simp only [D6, ups_succ, ob, List.append_assoc]

/-- The outer `Vec`'s word `j`, the program's word `19 + j`. -/
theorem bf_eq (m0 : MachineData) (a : BitVec 64) (j : Nat) : bf m0 a j = pf m0 a (19 + j) := by
  unfold bf pf fieldOf
  rw [add_add_ofNat, show 152 + 8 * j = 8 * (19 + j) by omega]

theorem add16 (x : BitVec 64) :
    BinOp.apply .add .W64 x (BitVec.ofNat 64 16) = Loop.w (x + BitVec.ofNat 64 8) 0 + BitVec.ofInt 64 8 := by
  simp only [BinOp.apply, low_W64, ext_W64, Loop.w, Nat.mul_zero]
  rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 by decide, show BitVec.ofNat 64 0 = 0#64 from rfl,
    BitVec.add_zero, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem inc_eval (j : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (j + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.ofNat_add_ofNat]

variable [Host] {k kh : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {a : BitVec 64}
  {m0 mp : MachineData} {d : List Blk} {st : MachineState}

section
variable (C : Cx k kh rt S Sf σ a m0 mp)
include C

theorem Cx.L2_ok : (L2 k).Ok pF where
  hA := b24_in_code.trans C.hp.1 (List.cons_ne_nil _ _)
  hB := by
    have e : (L2 k).kA + (L2 k).bA.length = k + b25Offset := by
      simp only [L2]; have := b24_next; omega
    rw [e]; exact b25_in_code.trans C.hp.1 (List.cons_ne_nil _ _)
  hC := by
    have e : (L2 k).kA + (L2 k).bA.length + (L2 k).bB.length = k + b26Offset := by
      simp only [L2]; have := b24_next; have := b25_next; omega
    rw [e]; exact b26_in_code.trans C.hp.1 (List.cons_ne_nil _ _)
  hD := b23_in_code.trans C.hp.1 (List.cons_ne_nil _ _)
  next := by show k + b23Offset + b23.length = k + b24Offset; rw [Nat.add_assoc, b23_next]
  lD := by show Kraken.label! label_19 = _; rw [C.lbl label_19_at, label_19_eq]; rfl
  lE := by show Kraken.label! label_20 = _; rw [C.lbl label_20_at, label_20_eq]; rfl
  xA := ⟨_, q24_exit ▸ q24.run, q24_mem, q24_keep⟩
  xB := ⟨_, q25_exit ▸ q25.run, q25_mem, q25_regs.1, q25_keeps, q25_regs.2⟩
  xC := ⟨_, q26_exit ▸ q26.run, q26_mem, q26_keep⟩
  xD := ⟨_, q23_exit ▸ q23.run, q23_mem, q23_regs.1, q23_regs.2, q23_keep⟩
  saved := by simp only [L2]; decide

/-- The outer buffer, when the outer `Vec` has elements: a block of the program's, given back last. -/
theorem Cx.obuf_blk (hpos : 0 < bf m0 a 2) :
    obuf m0 a = [(BitVec.ofNat 64 (bf m0 a 1), 24 * bf m0 a 0)] ∧
      (BitVec.ofNat 64 (bf m0 a 1), 24 * bf m0 a 0) ∈ programBlocks m0.dmem a ∧
      ∀ d, d <+: D6 m0 a (bf m0 a 2) → (BitVec.ofNat 64 (bf m0 a 1), 24 * bf m0 a 0) ∉ d := by
  have hle : bf m0 a 2 ≤ bf m0 a 0 := C.ok.2.2.1
  have hv : obuf m0 a = [(BitVec.ofNat 64 (bf m0 a 1), 24 * bf m0 a 0)] := by
    simp [obuf, vecBlock, show bf m0 a 0 ≠ 0 by omega]
  have hp : D6 m0 a (bf m0 a 2) ++ obuf m0 a <+: programBlocks m0.dmem a := by rw [all_eq]
  refine ⟨hv, by rw [all_eq, hv]; exact List.mem_append_right _ List.mem_cons_self, fun d hd h ↦ ?_⟩
  exact notin_of_pfx hp C.V.nodup (by rw [hv]; exact List.mem_cons_self) (hd.subset h)

/-- The `j`th inner `Vec`'s word `f`, at any state before the outer buffer is given back. -/
theorem Cx.oword (T : Tail pF rt S σ (programBlocks m0.dmem a) m0 mp d st) (hd : d <+: D6 m0 a (bf m0 a 2))
    {j : Nat} (hj : j < bf m0 a 2) {o f : Nat} (ho : o = 8 * f) (hf : f < 3) :
    wordOf st.data.dmem (oe m0 a j + BitVec.ofNat 64 o) 8 = of m0 a j f := by
  subst ho
  obtain ⟨-, hBa, hBn⟩ := C.obuf_blk (by omega)
  have hle : bf m0 a 2 ≤ bf m0 a 0 := C.ok.2.2.1
  refine T.wordOf_blk C.V C.P hBa (hBn d hd) ?_
  show Within (BitVec.ofNat 64 (bf m0 a 1) + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 (8 * f)) 8 _ _
  rw [add_add_ofNat]
  exact within_add (C.V.blk hBa).2.2 (by simp only; omega) (by decide)

/-- The `j`th inner `Vec`'s 24 bytes, the frame apart. -/
theorem Cx.oArea (T : Tail pF rt S σ (programBlocks m0.dmem a) m0 mp d st) (hd : d <+: D6 m0 a (bf m0 a 2))
    {j : Nat} (hj : j < bf m0 a 2) :
    (Mapped st.data.dmem (oe m0 a j) 24 ∧ NoWrap (oe m0 a j) 24) ∧
      Apart (frm pF m0).1 (frm pF m0).2 (oe m0 a j) 24 := by
  obtain ⟨-, hBa, hBn⟩ := C.obuf_blk (by omega)
  have hle : bf m0 a 2 ≤ bf m0 a 0 := C.ok.2.2.1
  exact C.V.area_blk (T.kept C.P) hBa (hBn d hd) (within_add (C.V.blk hBa).2.2 (by simp only; omega) (by decide))
    (by decide)

/-! ## The `j`th inner `Vec` -/

/-- **`b19`**: the index moved on; the next inner `Vec`, or the end after the last. -/
theorem Cx.o19 {j : Nat} (T : Tail pF rt S σ (programBlocks m0.dmem a) m0 mp (D6 m0 a (j + 1)) st)
    (h13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 j)
    (h14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (bf m0 a 1))
    (hbp : st.data.regs.get64 .rbp = (Kraken.label! "free").toBitVec)
    (l16 : LW m0 st.data.dmem 16 a.toNat) (l24 : LW m0 st.data.dmem 24 (bf m0 a 2)) (hj : j < bf m0 a 2)
    (hpc : st.pc = Host.addrOf (k + b19Offset)) {R : MachineState → Prop}
    (next : ∀ st', OAt rt S σ a m0 mp (j + 1) st' → st'.pc = Host.addrOf (k + b20Offset) →
      Eventually (step1 Host.exe) R st')
    (done : ∀ st', EAt rt S σ a m0 mp st' → st'.pc = Host.addrOf (k + b31Offset) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hwf := wf0 (ret := 0) (C.frmOk T)
  have hm := m_n T.rsp 0
  obtain ⟨hrsp, hr13, hkp⟩ := q19_regs
  refine T.test C.hdk (b19_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q19_exit ▸ q19.run) hwf hm rfl q19_mem
    ⟨hrsp.trans (by decide), by decide⟩ hpc fun st1 T1 hm1 hd1 hpc1 ↦ ?_
  have hlt2 : bf m0 a 2 < 2 ^ 64 := fieldOf_lt _ _ _
  have hc : (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r13) (.lit 1)) (.load 0 24 8)).eval
      (E m0 st.data [] 0) = decide (j + 1 = bf m0 a 2) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 1))
      ((E m0 st.data [] 0).load 0 24 8) = _
    rw [h13, inc_eval, load_frameN l24, cmp_eq_nat (by omega) hlt2]
  have h13' : st1.data.regs.get64 .r13 = BitVec.ofNat 64 (j + 1) := by
    rw [hm1.regs _ _ hr13]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 1) = _
    rw [h13, inc_eval]
  have h14' : st1.data.regs.get64 .r14 = _ := (hm1.regs .r14 _ (hkp .r14 (by simp))).trans h14
  have hbp' : st1.data.regs.get64 .rbp = _ := (hm1.regs .rbp _ (hkp .rbp (by simp))).trans hbp
  rw [hc] at hpc1
  by_cases he : j + 1 = bf m0 a 2
  · simp only [he, decide_true, ↓reduceIte, C.lbl label_23_at, label_23_eq] at hpc1
    exact done st1 ⟨by rw [← he]; exact T1, h14', by unfold LW; rw [hd1]; exact l16⟩ hpc1
  · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b19_next] at hpc1
    exact next st1 ⟨T1, h13', h14', hbp', by unfold LW; rw [hd1]; exact l16, by unfold LW; rw [hd1]; exact l24,
      by omega⟩ hpc1

/-- **`b28` to `b30`**: the inner `Vec`'s buffer freed if its capacity is not zero; then `b19`. -/
theorem Cx.o28 {j : Nat}
    (T : Tail pF rt S σ (programBlocks m0.dmem a) m0 mp (D6 m0 a j ++ ups (ib m0 a j) (of m0 a j 2)) st)
    (h13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 j)
    (hbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (bf m0 a 1))
    (h15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (of m0 a j 1))
    (hbp : st.data.regs.get64 .rbp = (Kraken.label! "free").toBitVec)
    (l16 : LW m0 st.data.dmem 16 a.toNat) (l24 : LW m0 st.data.dmem 24 (bf m0 a 2)) (hj : j < bf m0 a 2)
    (hpc : st.pc = Host.addrOf (k + b28Offset)) {R : MachineState → Prop}
    (next : ∀ st', OAt rt S σ a m0 mp (j + 1) st' → st'.pc = Host.addrOf (k + b20Offset) →
      Eventually (step1 Host.exe) R st')
    (done : ∀ st', EAt rt S σ a m0 mp st' → st'.pc = Host.addrOf (k + b31Offset) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hpj : D6 m0 a (j + 1) <+: programBlocks m0.dmem a := pfx_D6 (by omega)
  have hd : D6 m0 a j ++ ups (ib m0 a j) (of m0 a j 2) <+: D6 m0 a (bf m0 a 2) :=
    (pfx_app (by rw [← D6_succ])).trans
      ((List.prefix_append_right_inj _).mpr (ups_prefix _ (by omega)))
  have hwf := wf1 (ret := 0) (a := (oe m0 a j, 24)) (C.frmOk T) (C.oArea T hd hj)
  have hm := m_o T.rsp 0 (r := .rbx) (e := oe m0 a j) (oAddr_eval hbx h13)
  obtain ⟨hrsp, hr14, hkp⟩ := q28_regs
  refine T.test C.hdk (b28_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q28_exit ▸ q28.run) hwf hm rfl q28_mem
    ⟨hrsp.trans (by decide), by decide⟩ hpc fun st1 T1 hm1 hd1 hpc1 ↦ ?_
  have hc : (cz 1 0).eval (E m0 st.data [(oe m0 a j, 24)] 0) = decide (of m0 a j 0 = 0) := by
    show CmpOp.apply .eq .W64 ((E m0 st.data [(oe m0 a j, 24)] 0).load 1 0 8) (BitVec.ofNat 64 0) = _
    rw [load_rest (r := 0) rfl, eq0, toNat_ofNat_word, C.oword T hd hj (o := 0) (f := 0) rfl (by decide)]
  have hk1 : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r15], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ hm1.regs r _ (hkp r hr)
  have h14' : st1.data.regs.get64 .r14 = BitVec.ofNat 64 (bf m0 a 1) := (hm1.regs _ _ hr14).trans hbx
  have hbp1 := (hk1 .rbp (by simp)).trans hbp
  have h131 := (hk1 .r13 (by simp)).trans h13
  have l16' : LW m0 st1.data.dmem 16 a.toNat := by unfold LW; rw [hd1]; exact l16
  have l24' : LW m0 st1.data.dmem 24 (bf m0 a 2) := by unfold LW; rw [hd1]; exact l24
  rw [hc] at hpc1
  by_cases h0 : of m0 a j 0 = 0
  · simp only [h0, decide_true, ↓reduceIte, C.lbl label_22_at, label_22_eq] at hpc1
    have hv : vecBlock 32 (of m0 a j 0) (of m0 a j 1) = [] := by simp [vecBlock, h0]
    refine C.o19 (j := j) ?_ h131 h14' hbp1 l16' l24' hj hpc1 next done
    rw [D6_succ, hv, List.append_nil]
    exact T1
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b28_next] at hpc1
  -- `b29`: the buffer freed; `b30`: on to `b19`.
  have hv : vecBlock 32 (of m0 a j 0) (of m0 a j 1) = [(BitVec.ofNat 64 (of m0 a j 1), 32 * of m0 a j 0)] := by
    simp [vecBlock, h0]
  have hwf2 := wf0 (ret := ra (k := k) b29Offset b29.length) (C.frmOk T1)
  refine T1.call C.V C.P C.hdk C.hSf C.hfree (b := (BitVec.ofNat 64 (of m0 a j 1), 32 * of m0 a j 0))
    (b29_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q29_exit ▸ q29.run) hwf2 rfl (m_b T1.rsp _ hbp1) rfl rfl
    q29_mem q29_regs.1 q29_keeps q29_regs.2 ((hk1 .r15 (by simp)).trans h15) hpc1 (r := [])
    (by rw [← hv, ← D6_succ]; exact hpj) fun st3 T3 hpc3 hsv hloc ↦ ?_
  rw [← hv, ← D6_succ] at T3
  rw [Nat.add_assoc, b29_next] at hpc3
  have l16'' : LW m0 st3.data.dmem 16 a.toNat := (C.V.loc_word hloc (by decide) (by decide)).trans l16'
  have l24'' : LW m0 st3.data.dmem 24 (bf m0 a 2) := (C.V.loc_word hloc (by decide) (by decide)).trans l24'
  have hwf3 := wf0 (ret := 0) (C.frmOk T3)
  refine T3.jump C.hdk (b30_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q30_exit ▸ q30.run) hwf3
    (m_n T3.rsp 0) rfl q30_mem ⟨(q30_regs .rsp (by simp)), by decide⟩ hpc3 fun st4 T4 hm4 hd4 hpc4 ↦ ?_
  rw [C.lbl label_22_at, label_22_eq] at hpc4
  have hs : ∀ r ∈ pRegs, (nS.reg r).isSome = true := by decide
  have hk4 : ∀ r, r ∈ pRegs → calleeSaved r = true → st4.data.regs.get64 r = st1.data.regs.get64 r :=
    fun r hr hc ↦ (reg_kept (m_n T3.rsp 0) hm4 (q30_regs r hr) (hs r hr)).trans (hsv r hc)
  exact C.o19 (j := j) T4 ((hk4 .r13 (by simp) rfl).trans h131) ((hk4 .r14 (by simp) rfl).trans h14')
    ((hk4 .rbp (by simp) rfl).trans hbp1) (by unfold LW; rw [hd4]; exact l16'') (by unfold LW; rw [hd4]; exact l24'')
    hj hpc4 next done

/-- **The `j`th inner `Vec`** (`b20`, `b21`, the inner loop, `b28` on): its blocks given back; the
next, or the end after the last. -/
theorem Cx.ostep {j : Nat} (O : OAt rt S σ a m0 mp j st) (hpc : st.pc = Host.addrOf (k + b20Offset))
    {R : MachineState → Prop}
    (next : ∀ st', OAt rt S σ a m0 mp (j + 1) st' → st'.pc = Host.addrOf (k + b20Offset) →
      Eventually (step1 Host.exe) R st')
    (done : ∀ st', EAt rt S σ a m0 mp st' → st'.pc = Host.addrOf (k + b31Offset) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hj := O.lt
  have T := O.tail
  have hd : D6 m0 a j <+: D6 m0 a (bf m0 a 2) :=
    (List.prefix_append_right_inj _).mpr (ups_prefix _ hj.le)
  have hwf := wf1 (ret := 0) (a := (oe m0 a j, 24)) (C.frmOk T) (C.oArea T hd hj)
  have hm := m_o T.rsp 0 (r := .r14) (e := oe m0 a j) (oAddr_eval O.r14 O.r13)
  obtain ⟨hrsp, hr15, hr12, hrbx, hkp⟩ := q20_regs
  refine T.test C.hdk (b20_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q20_exit ▸ q20.run) hwf hm rfl q20_mem
    ⟨hrsp.trans (by decide), by decide⟩ hpc fun st1 T1 hm1 hd1 hpc1 ↦ ?_
  have hw : ∀ {o f : Nat}, o = 8 * f → f < 3 → (E m0 st.data [(oe m0 a j, 24)] 0).load 1 o 8 =
      BitVec.ofNat 64 (of m0 a j f) := fun ho hf ↦ by
    rw [load_rest (r := 0) rfl, C.oword T hd hj ho hf]
  have hc : (tz 1 16).eval (E m0 st.data [(oe m0 a j, 24)] 0) = decide (of m0 a j 2 = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((E m0 st.data [(oe m0 a j, 24)] 0).load 1 16 8)
      ((E m0 st.data [(oe m0 a j, 24)] 0).load 1 16 8)) (BitVec.ofNat 64 0) = _
    rw [hw (o := 16) (f := 2) rfl (by decide), and_self_eq0, toNat_field]
  have h15 : st1.data.regs.get64 .r15 = BitVec.ofNat 64 (of m0 a j 1) := by
    rw [hm1.regs _ _ hr15]; exact hw (o := 8) (f := 1) rfl (by decide)
  have h12 : st1.data.regs.get64 .r12 = BitVec.ofNat 64 (of m0 a j 2) := by
    rw [hm1.regs _ _ hr12]; exact hw (o := 16) (f := 2) rfl (by decide)
  have hbx : st1.data.regs.get64 .rbx = BitVec.ofNat 64 (bf m0 a 1) := (hm1.regs _ _ hrbx).trans O.r14
  have hk1 : ∀ r ∈ [Reg64.rbp, .r13, .r14], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ hm1.regs r _ (hkp r hr)
  have h13 := (hk1 .r13 (by simp)).trans O.r13
  have hbp := (hk1 .rbp (by simp)).trans O.rbp
  have l16 : LW m0 st1.data.dmem 16 a.toNat := by unfold LW; rw [hd1]; exact O.l16
  have l24 : LW m0 st1.data.dmem 24 (bf m0 a 2) := by unfold LW; rw [hd1]; exact O.l24
  rw [hc] at hpc1
  by_cases h0 : of m0 a j 2 = 0
  · simp only [h0, decide_true, ↓reduceIte, C.lbl label_20_at, label_20_eq] at hpc1
    exact C.o28 (j := j) (by rw [h0, ups_zero, List.append_nil]; exact T1) h13 hbx h15 hbp l16 l24 hj hpc1 next done
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b20_next] at hpc1
  -- `b21`: the inner loop's start.
  have hwf2 := wf0 (ret := 0) (C.frmOk T1)
  obtain ⟨hrsp21, hr14, hk21⟩ := q21_regs
  refine T1.jump C.hdk (b21_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q21_exit ▸ q21.run) hwf2 (m_n T1.rsp 0)
    rfl q21_mem ⟨hrsp21.trans (by decide), by decide⟩ hpc1 fun st2 T2 hm2 hd2 hpc2 ↦ ?_
  rw [C.lbl label_17_at, label_17_eq] at hpc2
  have hk2 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st2.data.regs.get64 r = st1.data.regs.get64 r :=
    fun r hr ↦ hm2.regs r _ (hk21 r hr)
  -- The inner loop.
  have hle : of m0 a j 2 ≤ of m0 a j 0 := C.ok.2.2.2 j hj
  have hcap : of m0 a j 0 ≠ 0 := by omega
  have hB : (BitVec.ofNat 64 (of m0 a j 1), 32 * of m0 a j 0) ∈ vecBlock 32 (of m0 a j 0) (of m0 a j 1) := by
    simp [vecBlock, hcap]
  have hpj : D6 m0 a j ++ ups (ib m0 a j) (of m0 a j 2) ++ vecBlock 32 (of m0 a j 0) (of m0 a j 1) <+:
      programBlocks m0.dmem a := by rw [← D6_succ]; exact pfx_D6 (by omega)
  have hBa := hpj.subset (List.mem_append_right _ hB)
  have hBn := notin_of_pfx hpj C.V.nodup hB
  rw [ib_eq] at hpj hBn
  have hnw := (C.V.blk hBa).2.2
  refine Loop.run C.V C.P C.hdk C.hSf C.hfree C.L2_ok
    (kv := kv2 (BitVec.ofNat 64 j) (BitVec.ofNat 64 (of m0 a j 1)) (BitVec.ofNat 64 (bf m0 a 1)))
    (L0 := fun x ↦ st2.data.dmem.get? x) (sz := 2)
    (w0 := BitVec.ofNat 64 (of m0 a j 1) + BitVec.ofNat 64 8) (n := of m0 a j 2) (d0 := D6 m0 a j)
    (pfx_app hpj) (fun i hi ↦ ⟨_, hBa, hBn, by
      show Within (BitVec.ofNat 64 (of m0 a j 1) + BitVec.ofNat 64 8 + BitVec.ofNat 64 (32 * i)) 16 _ _
      rw [add_add_ofNat]
      exact within_add hnw (by simp only; omega) (by decide)⟩)
    (fieldOf_lt _ _ _) _ 0 st2 rfl ⟨by rw [ups_zero, List.append_nil]; exact T2, ?_, ?_, ?_, ⟨?_, fun _ _ ↦ rfl⟩,
      Nat.pos_of_ne_zero h0⟩ hpc2 fun st3 T3 K3 hpc3 ↦ ?_
  · show st2.data.regs.get64 .r14 = _
    rw [hm2.regs _ _ hr14]
    show BinOp.apply .add .W64 (st1.data.regs.get64 .r15) (BitVec.ofNat 64 16) = _
    rw [h15, add16]
  · show st2.data.regs.get64 .r12 = _
    rw [hk2 .r12 (by simp), h12, Nat.sub_zero]
  · show st2.data.regs.get64 .rbp = _
    rw [hk2 .rbp (by simp), hbp]
  · intro r hr
    simp only [L2, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (hk2 .r13 (by simp)).trans h13
    · exact (hk2 .r15 (by simp)).trans h15
    · exact (hk2 .rbx (by simp)).trans hbx
    · exact (hk2 .rbp (by simp)).trans hbp
  · rw [← ib_eq] at T3
    have hl : ∀ off, 8 ≤ off → off + 8 ≤ 32 → wordOf st3.data.dmem (stackBelow m0 (pF.P + 8) + BitVec.ofNat 64 off) 8 =
        wordOf st1.data.dmem (stackBelow m0 (pF.P + 8) + BitVec.ofNat 64 off) 8 := fun off h8 hle ↦ by
      rw [C.V.loc_word (d := st2.data.dmem) K3.2 h8 hle]
      rw [hd2]
    exact C.o28 (j := j) T3 (K3.1 .r13 (by simp [L2])) (K3.1 .rbx (by simp [L2])) (K3.1 .r15 (by simp [L2]))
      (K3.1 .rbp (by simp [L2])) ((hl 16 (by decide) (by decide)).trans l16) ((hl 24 (by decide) (by decide)).trans l24)
      hj hpc3 next done

/-- **`bytecode.blocks`' loop**, from the `j`th inner `Vec` on: at the end, `b31`. -/
theorem Cx.outer : ∀ N j st, bf m0 a 2 - j = N → OAt rt S σ a m0 mp j st →
    st.pc = Host.addrOf (k + b20Offset) → ∀ {R : MachineState → Prop},
    (∀ st', EAt rt S σ a m0 mp st' → st'.pc = Host.addrOf (k + b31Offset) → Eventually (step1 Host.exe) R st') →
    Eventually (step1 Host.exe) R st := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro j st hN O hpc R done
  exact C.ostep O hpc (fun st' O' hpc' ↦ ih (bf m0 a 2 - (j + 1)) (by have := O.lt; omega) (j + 1) st' rfl O' hpc'
    done) done

/-- **`b16`, `b17`**: the program's address and the outer length saved, the outer loop; then `b31`. -/
theorem Cx.s_bc (T : Tail pF rt S σ (programBlocks m0.dmem a) m0 mp (D5 m0 a) st)
    (h13 : st.data.regs.get64 .r13 = a) (hpc : st.pc = Host.addrOf (k + b16Offset)) {R : MachineState → Prop}
    (done : ∀ st', EAt rt S σ a m0 mp st' → st'.pc = Host.addrOf (k + b31Offset) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hwf := wf1 (ret := 0) (a := (a, 216)) (C.frmOk T) (C.pArea T)
  have hm := m_p T.rsp 0 h13
  have hld : ∀ {o j : Nat}, o = 8 * j → j < 27 → (E m0 st.data [(a, 216)] 0).load 1 o 8 = BitVec.ofNat 64 (pf m0 a j) :=
    fun ho hj ↦ by rw [load_rest (r := 0) rfl, C.pword T ho hj]
  refine T.write C.V C.P C.hdk (b16_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q16_exit ▸ q16.run)
    (fun _ h ↦ by cases h) hwf hm rfl rfl q16_written ⟨q16_regs.1.trans (by decide), by decide⟩ hpc
    fun st1 T1 hm1 _ hpc1 ↦ ?_
  have l16 : LW m0 st1.data.dmem 16 a.toNat := by
    unfold LW
    rw [loc_written hm1 rfl (by decide) q16_find16]
    show (a + BitVec.ofInt 64 0).toNat = a.toNat
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have l24 : LW m0 st1.data.dmem 24 (bf m0 a 2) := by
    unfold LW
    rw [loc_written hm1 rfl (by decide) q16_find24]
    show ((E m0 st.data [(a, 216)] 0).load 1 168 8).toNat = _
    rw [hld (o := 168) (j := 21) rfl (by decide), toNat_field, bf_eq]
  have h14 : st1.data.regs.get64 .r14 = BitVec.ofNat 64 (bf m0 a 1) := by
    rw [hm1.regs _ _ q16_regs.2]
    show (E m0 st.data [(a, 216)] 0).load 1 160 8 = _
    rw [hld (o := 160) (j := 20) rfl (by decide), bf_eq]
  have hc : (tz 1 168).eval (E m0 st.data [(a, 216)] 0) = decide (bf m0 a 2 = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((E m0 st.data [(a, 216)] 0).load 1 168 8)
      ((E m0 st.data [(a, 216)] 0).load 1 168 8)) (BitVec.ofNat 64 0) = _
    rw [hld (o := 168) (j := 21) rfl (by decide), and_self_eq0, toNat_field, bf_eq]
  simp only [PcOk, hc] at hpc1
  by_cases h0 : bf m0 a 2 = 0
  · simp only [h0, decide_true, ↓reduceIte, C.lbl label_23_at, label_23_eq] at hpc1
    exact done st1 ⟨by rw [h0, D6, ups_zero, List.append_nil]; exact T1, h14, l16⟩ hpc1
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b16_next] at hpc1
  -- `b17`: the outer loop's start.
  have hwf2 := wf1 (ret := 0) (a := got) (C.frmOk T1) (C.gotArea T1)
  obtain ⟨hrsp, hr13, hrbp, hr14⟩ := q17_regs
  refine T1.jump C.hdk (b17_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q17_exit ▸ q17.run) hwf2
    (m_g T1.rsp 0 fun _ hj ↦ C.got_byte T1 hj) rfl q17_mem ⟨hrsp.trans (by decide), by decide⟩ hpc1
    fun st2 T2 hm2 hd2 hpc2 ↦ ?_
  rw [C.lbl label_15_at, label_15_eq] at hpc2
  refine C.outer _ 0 st2 rfl ⟨by rw [D6, ups_zero, List.append_nil]; exact T2, by rw [hm2.regs _ _ hr13]; rfl,
    (hm2.regs _ _ hr14).trans h14, by rw [hm2.regs _ _ hrbp]; rfl, by unfold LW; rw [hd2]; exact l16,
    by unfold LW; rw [hd2]; exact l24, Nat.pos_of_ne_zero h0⟩ hpc2 done

end

end

end ProverX64V3Clmul.Shim.Drop.Prog
