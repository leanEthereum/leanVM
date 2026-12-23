module

public import ProverX64V3Clmul.Shim.Drop.Prog.Env

/-!
# The `Program` drop: from `prog`'s buffer to `stacked_bytecode`'s

The steps of the drop before `bytecode.blocks`, each from a state of the run (`Tail`) with the
program in R13:

- `Cx.s_b1`: `prog`'s buffer freed (`b1`);
- `Cx.s_b2`: the hint map's drop called (`b2`), its contract `Hints.hints_spec`;
- `Cx.s_fn`: `fn_ranges`' names freed, the loop `L1` (`b3`, `b4`, then `Loop.run`);
- `Cx.capfree`: a field's buffer freed if its capacity is not zero, a test and a call; `Cx.s_bufs`
  does it for `fn_ranges`', `src_lines`' and `stacked_bytecode`'s (`b10` to `b15`).
-/

namespace ProverX64V3Clmul.Shim.Drop.Prog

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverAsm.Model.End ProverX64V3Clmul.Isa.ProgramProgramProgram
open ProverX64V3Clmul.Shim.Drop.Hints (ups ups_succ ups_zero ups_prefix jtA)

@[expose] public section

/-- `fn_ranges`' loop: R15 the cursor, RBX the count, R12 `free`, R13 and R14 kept. -/
def L1 (k : Nat) : Loop where
  cur := .r15
  cnt := .rbx
  fr := .r12
  ks := [.r13, .r14]
  bA := b7
  bB := b8
  bC := b9
  bD := b6
  kA := k + b7Offset
  kD := k + b6Offset
  kE := k + b10Offset
  lD := label_6
  lE := label_7

/-- The registers `fn_ranges`' loop keeps: the program, the names' buffer. -/
def kv1 (a p : BitVec 64) : Reg64 → BitVec 64
  | .r13 => a
  | _ => p

end

/-! ## The blocks in the drop's stages -/

public section

theorem pfx_app {l₁ l₂ l : List Blk} (h : l₁ ++ l₂ <+: l) : l₁ <+: l := (List.prefix_append _ _).trans h

theorem pfx_D6 {m0 : MachineData} {a : BitVec 64} {j : Nat} (hj : j ≤ bf m0 a 2) :
    D6 m0 a j <+: programBlocks m0.dmem a := by
  rw [all_eq]
  exact ((List.prefix_append_right_inj _).mpr (ups_prefix _ hj)).trans (List.prefix_append _ _)

theorem pfx_D5 {m0 : MachineData} {a : BitVec 64} : D5 m0 a <+: programBlocks m0.dmem a :=
  pfx_app (l₂ := ups (ob m0 a) 0) (pfx_D6 (Nat.zero_le _))

theorem pfx_fn {m0 : MachineData} {a : BitVec 64} :
    D2 m0 a ++ ups (fnb m0 a) (pf m0 a 5) ++ vecBlock 32 (pf m0 a 3) (pf m0 a 4) <+: programBlocks m0.dmem a :=
  pfx_app (pfx_app pfx_D5)

theorem pfx_D2 {m0 : MachineData} {a : BitVec 64} : D2 m0 a <+: programBlocks m0.dmem a :=
  pfx_app (pfx_app pfx_fn)

/-- The callee-saved registers are the frame's pushed ones. -/
theorem pF_cover {m0 : MachineData} {st : MachineState} {Sx : SState} : Cover pF m0 st Sx := by
  intro r hr
  left
  revert hr
  cases r <;> intro hr <;> first
    | exact absurd hr (by decide)
    | exact ⟨32, List.mem_cons_self⟩
    | exact ⟨40, List.mem_cons_of_mem _ List.mem_cons_self⟩
    | exact ⟨48, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    | exact ⟨56, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
    | exact ⟨64, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))⟩
    | exact ⟨72, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))⟩

theorem pS_some : ∀ r ∈ pRegs, (pS.reg r).isSome = true := by decide

theorem add8 (x : BitVec 64) :
    BinOp.apply .add .W64 x (BitVec.ofNat 64 8) = Loop.w x 0 + BitVec.ofInt 64 8 := by
  simp only [BinOp.apply, low_W64, ext_W64, Loop.w, Nat.mul_zero]
  rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 by decide, show BitVec.ofNat 64 0 = 0#64 from rfl,
    BitVec.add_zero]

variable [Host] {k kh : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {a : BitVec 64}
  {m0 mp : MachineData} {d : List Blk} {st : MachineState}

section
variable (C : Cx k kh rt S Sf σ a m0 mp)
include C

theorem Cx.hSf : Sf ≤ S := by have := C.hS; omega

/-- `free`'s call returns to the next block. -/
abbrev ra (j n : Nat) : BitVec 64 := (Host.addrOf (k + j + n)).toBitVec

/-! ## `prog`'s buffer -/

/-- **`b1`**: `prog`'s buffer freed (its capacity not zero); then `b2`. -/
theorem Cx.s_b1 (T : Tail pF rt S σ (programBlocks m0.dmem a) m0 mp [] st)
    (h13 : st.data.regs.get64 .r13 = a) (h0 : pf m0 a 0 ≠ 0)
    (hpc : st.pc = Host.addrOf (k + b1Offset)) {R : MachineState → Prop}
    (cont : ∀ st', Tail pF rt S σ (programBlocks m0.dmem a) m0 mp (b1s m0 a) st' →
      st'.data.regs.get64 .r13 = a → st'.pc = Host.addrOf (k + b2Offset) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hv : b1s m0 a = [(BitVec.ofNat 64 (pf m0 a 1), 48 * pf m0 a 0)] := by simp [b1s, vecBlock, h0]
  have hwf := wf2 (ret := ra (k := k) b1Offset b1.length) (a := (a, 216)) (b := got) (C.frmOk T) (C.pArea T) (C.gotArea T) C.p_got
  refine T.call C.V C.P C.hdk C.hSf C.hfree (b := (BitVec.ofNat 64 (pf m0 a 1), 48 * pf m0 a 0))
    (b1_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q1_exit ▸ q1.run) hwf rfl
    (m_pg T.rsp _ h13 fun _ hj ↦ C.got_byte T hj) rfl rfl q1_mem q1_regs.1 q1_keeps q1_regs.2 ?_ hpc (r := [])
    (by rw [List.nil_append, ← hv]; exact pfx_app pfx_D2) fun st3 T3 hpc3 hsv _ ↦ ?_
  · show (E m0 st.data [(a, 216), got] _).load 1 8 8 = _
    rw [load_rest (r := 0) rfl, C.pword T (j := 1) rfl (by decide)]
  · rw [List.nil_append, ← hv] at T3
    rw [Nat.add_assoc, b1_next] at hpc3
    exact cont st3 T3 ((hsv.1 .r13 rfl).trans h13) hpc3

/-! ## The hint map -/

/-- **`b2`**: the hint map's drop; then `b3`. -/
theorem Cx.s_b2 (T : Tail pF rt S σ (programBlocks m0.dmem a) m0 mp (b1s m0 a) st)
    (h13 : st.data.regs.get64 .r13 = a) (hpc : st.pc = Host.addrOf (k + b2Offset)) {R : MachineState → Prop}
    (cont : ∀ st', Tail pF rt S σ (programBlocks m0.dmem a) m0 mp (D2 m0 a) st' →
      st'.data.regs.get64 .r13 = a → st'.pc = Host.addrOf (k + b3Offset) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hnw := (C.V.obj _ Cx.obj_a).2.1
  have hw72 : Within (a + BitVec.ofNat 64 72) 32 a 216 := within_add hnw (by omega) (by decide)
  have hwf := wf1 (ret := ra (k := k) b2Offset b2.length) (a := (a, 216)) (C.frmOk T) (C.pArea T)
  have hall : ∀ b ∈ hb m0 a, b ∈ programBlocks m0.dmem a ∧ b ∉ b1s m0 a := fun b hb ↦
    ⟨pfx_D2.subset (List.mem_append_right _ hb), notin_of_pfx pfx_D2 C.V.nodup hb⟩
  refine T.callDrop C.V C.P C.hdk (Fc := Hints.hF) (Sc := S - 96) (by have := C.hS; show S - 96 + 88 + 8 ≤ S; omega) Hints.hF_ok
    (objsC := Hints.objs (a + BitVec.ofNat 64 72)) (dsC := hb m0 a)
    (X := Hints.HX (a + BitVec.ofNat 64 72) (hb m0 a))
    (fun σc ↦ Hints.hints_spec C.hph C.hdk C.hfree (by have := C.hS; omega) _ _ σc) ?_ ?_
    (b2_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q2_exit ▸ q2.run) hwf rfl (m_p T.rsp _ h13) rfl rfl
    q2_mem q2_regs.1 q2_keeps hpc (r := []) (by rw [List.append_nil]; exact pfx_D2) ?_
    fun st3 T3 hpc3 hsv _ ↦ ?_
  · intro o ho
    simp only [Hints.objs, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact ⟨hw72.noWrap hnw, gotApart_within hw72 hnw (C.V.obj _ Cx.obj_a).2.2.2,
        fun i hi ↦ ⟨_, Cx.obj_a, hw72.inRange hnw hi⟩⟩
    · have hj := C.V.obj _ Cx.obj_jt
      exact ⟨hj.2.1, hj.2.2.2, fun i hi ↦ ⟨_, Cx.obj_jt, within_self.inRange hj.2.1 hi⟩⟩
  · have hap : Apart a 216 jtA 64 := (List.pairwise_cons.mp C.V.objsApart).1 _ List.mem_cons_self
    exact List.pairwise_pair.mpr (hw72.apart hap)
  · intro m hm hso
    -- The bytes the hint map's drop reads, as at the entry.
    have hslot : ∀ x, ¬ scratchRet m0 (S + pF.P + 8) x →
        m.dmem.get? x = st.data.dmem.get? x := fun x hx ↦ hso x fun h ↦ hx (slot_scratch C.V T.rsp h)
    have hobj : ∀ o ∈ objs a, ∀ x, InRange o.1 o.2 x → m.dmem.get? x = m0.dmem.get? x := fun o ho x hx ↦
      (hslot x (C.V.obj_off ho hx).2.1).trans (C.obj_get T ho hx)
    have hag : Agree m0.dmem m.dmem (hb m0 a) := fun b hb i hi ↦ by
      obtain ⟨hba, hbn⟩ := hall b hb
      have hx := within_self.inRange (C.V.blk hba).2.2 hi
      exact (hslot _ (C.V.blk_off hba hx)).trans (T.get_blk C.V C.P hba hbn hx)
    have hf : ∀ j < 4, fieldOf m.dmem (a + BitVec.ofNat 64 72) j = fieldOf m0.dmem (a + BitVec.ofNat 64 72) j :=
      fun j hj ↦ wordOf_eq_of fun i hi ↦ by
        rw [add_add_ofNat, add_add_ofNat]
        exact hobj _ Cx.obj_a _ (within_self.inRange hnw (by omega))
    obtain ⟨heq, hok⟩ := hints_congr hag (fun _ h ↦ h) hf C.ok.1
    refine ⟨?_, heq.symm, hok, jtAt_congr C.jt fun i hi ↦ hobj _ Cx.obj_jt _
      (within_self.inRange (C.V.obj _ Cx.obj_jt).2.1 hi)⟩
    show m.regs.get64 .rdi = _
    rw [hm.regs .rdi _ q2_regs.2]
    show a + BitVec.ofInt 64 72 = _
    rw [show BitVec.ofInt 64 72 = BitVec.ofNat 64 72 by decide]
  · rw [Nat.add_assoc, b2_next] at hpc3
    exact cont st3 T3 ((hsv.1 .r13 rfl).trans h13) hpc3

/-! ## `fn_ranges`' names -/

theorem Cx.L1_ok : (L1 k).Ok pF where
  hA := b7_in_code.trans C.hp.1 (List.cons_ne_nil _ _)
  hB := by
    have e : (L1 k).kA + (L1 k).bA.length = k + b8Offset := by
      simp only [L1]; have := b7_next; omega
    rw [e]; exact b8_in_code.trans C.hp.1 (List.cons_ne_nil _ _)
  hC := by
    have e : (L1 k).kA + (L1 k).bA.length + (L1 k).bB.length = k + b9Offset := by
      simp only [L1]; have := b7_next; have := b8_next; omega
    rw [e]; exact b9_in_code.trans C.hp.1 (List.cons_ne_nil _ _)
  hD := b6_in_code.trans C.hp.1 (List.cons_ne_nil _ _)
  next := by show k + b6Offset + b6.length = k + b7Offset; rw [Nat.add_assoc, b6_next]
  lD := by show Kraken.label! label_6 = _; rw [C.lbl label_6_at, label_6_eq]; rfl
  lE := by show Kraken.label! label_7 = _; rw [C.lbl label_7_at, label_7_eq]; rfl
  xA := ⟨_, q7_exit ▸ q7.run, q7_mem, q7_keep⟩
  xB := ⟨_, q8_exit ▸ q8.run, q8_mem, q8_regs.1, q8_keeps, q8_regs.2⟩
  xC := ⟨_, q9_exit ▸ q9.run, q9_mem, q9_keep⟩
  xD := ⟨_, q6_exit ▸ q6.run, q6_mem, q6_regs.1, q6_regs.2, q6_keep⟩
  saved := by simp only [L1]; decide

/-- **`fn_ranges`' names** (`b3`, `b4`, the loop): each name's buffer freed; then `b10`, R14 the
names' buffer. -/
theorem Cx.s_fn (T : Tail pF rt S σ (programBlocks m0.dmem a) m0 mp (D2 m0 a) st)
    (h13 : st.data.regs.get64 .r13 = a) (hpc : st.pc = Host.addrOf (k + b3Offset)) {R : MachineState → Prop}
    (cont : ∀ st', Tail pF rt S σ (programBlocks m0.dmem a) m0 mp (D2 m0 a ++ ups (fnb m0 a) (pf m0 a 5)) st' →
      st'.data.regs.get64 .r13 = a → st'.data.regs.get64 .r14 = BitVec.ofNat 64 (pf m0 a 4) →
      st'.pc = Host.addrOf (k + b10Offset) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hwf := wf1 (ret := 0) (a := (a, 216)) (C.frmOk T) (C.pArea T)
  have hm := m_p T.rsp 0 h13
  obtain ⟨hrsp3, h13q, hr14, hrbx⟩ := q3_regs
  refine T.test C.hdk (b3_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q3_exit ▸ q3.run) hwf hm rfl q3_mem
    ⟨hrsp3.trans (by decide), by decide⟩ hpc fun st1 T1 hm1 _ hpc1 ↦ ?_
  have h13a : st1.data.regs.get64 .r13 = a := (reg_kept hm hm1 (h13q.trans (by decide)) (by decide)).trans h13
  have h14a : st1.data.regs.get64 .r14 = BitVec.ofNat 64 (pf m0 a 4) := by
    rw [hm1.regs _ _ hr14]
    show (E m0 st.data [(a, 216)] 0).load 1 32 8 = _
    rw [load_rest (r := 0) rfl, C.pword T (j := 4) rfl (by decide)]
  have hbxa : st1.data.regs.get64 .rbx = BitVec.ofNat 64 (pf m0 a 5) := by
    rw [hm1.regs _ _ hrbx]
    show (E m0 st.data [(a, 216)] 0).load 1 40 8 = _
    rw [load_rest (r := 0) rfl, C.pword T (j := 5) rfl (by decide)]
  have hc : (tz 1 40).eval (E m0 st.data [(a, 216)] 0) = decide (pf m0 a 5 = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((E m0 st.data [(a, 216)] 0).load 1 40 8)
      ((E m0 st.data [(a, 216)] 0).load 1 40 8)) (BitVec.ofNat 64 0) = _
    rw [load_rest (r := 0) rfl, and_self_eq0, toNat_ofNat_word, C.pword T (j := 5) rfl (by decide)]
  rw [hc] at hpc1
  by_cases h5 : pf m0 a 5 = 0
  · simp only [h5, decide_true, ↓reduceIte, C.lbl label_7_at, label_7_eq] at hpc1
    exact cont st1 (by rw [h5, ups_zero, List.append_nil]; exact T1) h13a h14a hpc1
  simp only [h5, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b3_next] at hpc1
  -- `b4`: the loop's start.
  have hwf4 := wf1 (ret := 0) (a := got) (C.frmOk T1) (C.gotArea T1)
  have hm4 := m_g T1.rsp 0 fun _ hj ↦ C.got_byte T1 hj
  obtain ⟨hrsp4, hr15, hr12, hk4⟩ := q4_regs
  refine T1.jump C.hdk (b4_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q4_exit ▸ q4.run) hwf4 hm4 rfl q4_mem
    ⟨hrsp4.trans (by decide), by decide⟩ hpc1 fun st2 T2 hm2 hd2 hpc2 ↦ ?_
  rw [C.lbl label_4_at, label_4_eq] at hpc2
  have hk2 : ∀ r ∈ [Reg64.rbx, .r13, .r14], st2.data.regs.get64 r = st1.data.regs.get64 r :=
    fun r hr ↦ hm2.regs r _ (hk4 r hr)
  -- The loop.
  have hle : pf m0 a 5 ≤ pf m0 a 3 := C.ok.2.1
  have hcap : pf m0 a 3 ≠ 0 := by omega
  have hB : (BitVec.ofNat 64 (pf m0 a 4), 32 * pf m0 a 3) ∈ vecBlock 32 (pf m0 a 3) (pf m0 a 4) := by
    simp [vecBlock, hcap]
  have hBa := pfx_fn.subset (List.mem_append_right _ hB)
  have hBn := notin_of_pfx pfx_fn C.V.nodup hB
  refine Loop.run C.V C.P C.hdk C.hSf C.hfree (C.L1_ok) (kv := kv1 a (BitVec.ofNat 64 (pf m0 a 4)))
    (L0 := fun x ↦ st2.data.dmem.get? x) (sz := 1) (w0 := BitVec.ofNat 64 (pf m0 a 4)) (n := pf m0 a 5)
    (d0 := D2 m0 a) (pfx_app pfx_fn) (fun i hi ↦ ⟨_, hBa, hBn, within_add (C.V.blk hBa).2.2 (by omega) (by decide)⟩)
    (fieldOf_lt _ _ _) _ 0 st2 rfl ⟨by rw [ups_zero, List.append_nil]; exact T2, ?_, ?_, ?_, ⟨?_, fun _ _ ↦ rfl⟩,
      Nat.pos_of_ne_zero h5⟩ hpc2 fun st' T' K' hpc' ↦ cont st' T' (K'.1 .r13 List.mem_cons_self)
      (K'.1 .r14 (.tail _ List.mem_cons_self)) hpc'
  · show st2.data.regs.get64 .r15 = _
    rw [hm2.regs _ _ hr15]
    show BinOp.apply .add .W64 (st1.data.regs.get64 .r14) (BitVec.ofNat 64 8) = _
    rw [h14a, add8]
  · show st2.data.regs.get64 .rbx = _
    rw [hk2 .rbx List.mem_cons_self, hbxa, Nat.sub_zero]
  · show st2.data.regs.get64 .r12 = _
    rw [hm2.regs _ _ hr12]
    rfl
  · intro r hr
    simp only [L1, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (hk2 .r13 (.tail _ List.mem_cons_self)).trans h13a
    · exact (hk2 .r14 (.tail _ (.tail _ List.mem_cons_self))).trans h14a

/-! ## A field's buffer -/

/-- **A field's buffer freed if its capacity (word `jc`) is not zero**: the test `bt` at `kt`, the
call `bc` after it, on to `kn`; R13 and R14 kept. -/
theorem Cx.capfree (T : Tail pF rt S σ (programBlocks m0.dmem a) m0 mp d st)
    (h13 : st.data.regs.get64 .r13 = a) {v14 : BitVec 64} (h14 : st.data.regs.get64 .r14 = v14)
    {bt bc : List Directive} {kt kn jc jp sz : Nat} {St Sc : SState} {ln : Label} {dv : Sym}
    (hkt : bt.IsInfixAt ProverX64V3Clmul.Isa.ProgramProgramProgram.code kt)
    (hkc : bc.IsInfixAt ProverX64V3Clmul.Isa.ProgramProgramProgram.code (kt + bt.length))
    (hne : bt ≠ []) (hnc : bc ≠ [])
    (hxt : exec bt pS = some (St, .cond (cz 1 (8 * jc)) ln)) (hmt : St.mem = [])
    (hrt : ∀ r ∈ pRegs, St.reg r = pS.reg r)
    (hln : Kraken.label! ln = Host.addrOf (k + kn)) (hnext : kt + bt.length + bc.length = kn)
    (hxc : exec bc pgS = some (Sc, .call "free")) (hmc : Sc.mem = [⟨0, 0, 8, .retAddr⟩])
    (hrc : Sc.reg .rsp = some (.ptr 0 0)) (hkc' : keeps pgS Sc = true) (hdc : Sc.reg .rdi = some dv)
    (hjc : jc < 27)
    (hdv : ∀ st' d', Tail pF rt S σ (programBlocks m0.dmem a) m0 mp d' st' →
      st'.data.regs.get64 .r14 = v14 →
      dv.eval (E m0 st'.data [(a, 216), got] (ra (k := k) (kt + bt.length) bc.length)) = BitVec.ofNat 64 (pf m0 a jp))
    (hp : d ++ vecBlock sz (pf m0 a jc) (pf m0 a jp) <+: programBlocks m0.dmem a)
    (hpc : st.pc = Host.addrOf (k + kt)) {R : MachineState → Prop}
    (cont : ∀ st', Tail pF rt S σ (programBlocks m0.dmem a) m0 mp (d ++ vecBlock sz (pf m0 a jc) (pf m0 a jp)) st' →
      st'.data.regs.get64 .r13 = a → st'.data.regs.get64 .r14 = v14 → st'.pc = Host.addrOf (k + kn) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hwf := wf1 (ret := 0) (a := (a, 216)) (C.frmOk T) (C.pArea T)
  have hm := m_p T.rsp 0 h13
  refine T.test C.hdk (hkt.trans C.hp.1 hne) hxt hwf hm rfl hmt ⟨hrt .rsp List.mem_cons_self, pS_some .rsp List.mem_cons_self⟩ hpc
    fun st1 T1 hm1 _ hpc1 ↦ ?_
  have hreg : ∀ r ∈ pRegs, st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ reg_kept hm hm1 (hrt r hr) (pS_some r hr)
  have h13a := (hreg .r13 (by simp)).trans h13
  have h14a := (hreg .r14 (by simp)).trans h14
  have hc : (cz 1 (8 * jc)).eval (E m0 st.data [(a, 216)] 0) = decide (pf m0 a jc = 0) := by
    show CmpOp.apply .eq .W64 ((E m0 st.data [(a, 216)] 0).load 1 (8 * jc) 8) (BitVec.ofNat 64 0) = _
    rw [load_rest (r := 0) rfl, eq0, toNat_ofNat_word, C.pword T rfl hjc]
  rw [hc] at hpc1
  by_cases h0 : pf m0 a jc = 0
  · simp only [h0, decide_true, ↓reduceIte, hln] at hpc1
    have hv : vecBlock sz (pf m0 a jc) (pf m0 a jp) = [] := by simp [vecBlock, h0]
    exact cont st1 (by rw [hv, List.append_nil]; exact T1) h13a h14a hpc1
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc] at hpc1
  have hv : vecBlock sz (pf m0 a jc) (pf m0 a jp) = [(BitVec.ofNat 64 (pf m0 a jp), sz * pf m0 a jc)] := by
    simp [vecBlock, h0]
  have hwf2 := wf2 (ret := ra (k := k) (kt + bt.length) bc.length) (a := (a, 216)) (b := got) (C.frmOk T1) (C.pArea T1) (C.gotArea T1) C.p_got
  refine T1.call C.V C.P C.hdk C.hSf C.hfree (b := (BitVec.ofNat 64 (pf m0 a jp), sz * pf m0 a jc))
    (hkc.trans C.hp.1 hnc) hxc hwf2 rfl (m_pg T1.rsp _ h13a fun _ hj ↦ C.got_byte T1 hj) rfl rfl
    hmc hrc hkc' hdc (hdv st1 _ T1 h14a) hpc1 (r := []) (by rw [← hv]; exact hp) fun st3 T3 hpc3 hsv _ ↦ ?_
  rw [← hv] at T3
  rw [Nat.add_assoc, hnext] at hpc3
  exact cont st3 T3 ((hsv.1 .r13 rfl).trans h13a) ((hsv.1 .r14 rfl).trans h14a) hpc3

/-- **`fn_ranges`', `src_lines`' and `stacked_bytecode`'s buffers** (`b10` to `b15`); then `b16`. -/
theorem Cx.s_bufs
    (T : Tail pF rt S σ (programBlocks m0.dmem a) m0 mp (D2 m0 a ++ ups (fnb m0 a) (pf m0 a 5)) st)
    (h13 : st.data.regs.get64 .r13 = a) (h14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (pf m0 a 4))
    (hpc : st.pc = Host.addrOf (k + b10Offset)) {R : MachineState → Prop}
    (cont : ∀ st', Tail pF rt S σ (programBlocks m0.dmem a) m0 mp (D5 m0 a) st' →
      st'.data.regs.get64 .r13 = a → st'.pc = Host.addrOf (k + b16Offset) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hq := q10_14
  refine C.capfree T h13 h14 (bt := b10) (bc := b11) (jc := 3) (jp := 4) (sz := 32) b10_in_code (by rw [b10_next]; exact b11_in_code)
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (q10_exit ▸ q10.run) hq.1 (fun r hr ↦ (hq.2.2.2 r hr).1)
    (by rw [C.lbl label_9_at, label_9_eq]) (by rw [b10_next, b11_next]) (q11_exit ▸ q11.run) q11_mem q11_regs.1
    q11_keeps q11_regs.2 (by decide) (fun st' _ _ h ↦ h) pfx_fn hpc fun st1 T1 h13a h14a hpc1 ↦ ?_
  refine C.capfree T1 h13a h14a (bt := b12) (bc := b13) (jc := 6) (jp := 7) (sz := 4) b12_in_code (by rw [b12_next]; exact b13_in_code)
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (q12_exit ▸ q12.run) hq.2.1 (fun r hr ↦ (hq.2.2.2 r hr).2.1)
    (by rw [C.lbl label_11_at, label_11_eq]) (by rw [b12_next, b13_next]) (q13_exit ▸ q13.run) q13_mem q13_regs.1
    q13_keeps q13_regs.2 (by decide) (fun st' _ T' _ ↦ by
      show (E m0 st'.data [(a, 216), got] _).load 1 56 8 = _
      rw [load_rest (r := 0) rfl, C.pword T' (j := 7) rfl (by decide)]) (pfx_app pfx_D5) hpc1
    fun st2 T2 h13b h14b hpc2 ↦ ?_
  refine C.capfree T2 h13b h14b (bt := b14) (bc := b15) (jc := 16) (jp := 17) (sz := 8) b14_in_code (by rw [b14_next]; exact b15_in_code)
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (q14_exit ▸ q14.run) hq.2.2.1 (fun r hr ↦ (hq.2.2.2 r hr).2.2)
    (by rw [C.lbl label_13_at, label_13_eq]) (by rw [b14_next, b15_next]) (q15_exit ▸ q15.run) q15_mem q15_regs.1
    q15_keeps q15_regs.2 (by decide) (fun st' _ T' _ ↦ by
      show (E m0 st'.data [(a, 216), got] _).load 1 136 8 = _
      rw [load_rest (r := 0) rfl, C.pword T' (j := 17) rfl (by decide)]) pfx_D5 hpc2
    fun st3 T3 h13c _ hpc3 ↦ cont st3 T3 h13c hpc3

end

end

end ProverX64V3Clmul.Shim.Drop.Prog
