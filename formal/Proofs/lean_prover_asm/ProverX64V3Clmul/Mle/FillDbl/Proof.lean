module

public import ProverX64V3Clmul.Mle.FillDbl.LevelStep
public import ProverX64V3Clmul.Pool.FillEq.Vec
public meta import ProverX64V3Clmul.Mle.FillDbl.Contract

/-!
# `fill_eq_doubling` on x86-64

**`fill_eq_doubling_spec`**: rustc's `primitives::multilinear::fill_eq_doubling`, placed anywhere in
the program, meets its contract (`FillDblPre`, `FillDblPost`): `out[x] = eq(r, x)`.

- The entry (`wEntry`) saves the callee-saved registers to the frame, stores `out[0] = ONE` and
  loads `G_SPILL_256` to YMM1 (`entry_mem`, `entry_table`). With `r` empty it returns; else it
  reaches the level loop's head with `LevelAt r m0 0 0`.
- `levels`: each level is `level_step`, then `.LBB758_2` (`wNext`, `next_step`) goes on to the next
  level's head, or, after the last, restores the registers and returns (`final_of_exit`).

**`fill_eq_doubling_df`**: it also keeps the direction flag, its code having no `cld` or `std`: the
contract in the host stripped of them (`stripDfHost`), lifted back.
-/

namespace ProverX64V3Clmul.Mle.FillDbl

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Mle
  ProverX64V3Clmul.Field.MultilinearFillEqDoubling
open ProverX64V3Clmul.Mle.EqEval (EAt load_eq_wordOf' load_of_wordAt' ofNat_toNat_eq)
open ProverX64V3Clmul.Calib (frameEnv frame_noWrap frame_add load_ret)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll wordAt16)
open ProverAsm.Runtime (WordAt addrOf)

@[expose] public section

/-- Back at the caller with the contract's postcondition. -/
def Final [Kraken.Labels] (r : List E) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ FillDblPost r m0 st.data

/-- The entry's environment: region 0 the frame, region 1 `out[0]`, regions 2 and 3 the constants
(read-only). -/
abbrev entryEnv [Kraken.Labels] (m0 : MachineData) : Env :=
  { Env.ofMachine m0 [(stackBelow m0 152, 160), (reg m0 .rdx, 24), (addrOf oneConst, 16),
      (addrOf spill32, 32)] with roRegions := [2, 3] }

end

public section

/-! ## The entry -/

theorem entryWrites_out : ∀ t < 8, findWrite 1 t entryWrites = some (.load 2 0 8, t) ∧
    findWrite 1 (8 + t) entryWrites = some (.load 2 8 8, t) ∧
    findWrite 1 (16 + t) entryWrites = some (.lit 0, t) := by
  decide

theorem entryWrites_saved : ∀ j < 6, ∀ t < 8,
    findWrite 0 (104 + 8 * j + t) entryWrites = some (.reg (savedAt j), t) := by
  decide

theorem entryWrites_in : ∀ w ∈ entryWrites,
    (w.r = 0 ∧ w.off + w.n ≤ 152) ∨ (w.r = 1 ∧ w.off + w.n ≤ 24) := by
  decide

variable [Kraken.Labels] {r : List E} {m0 : MachineData}

theorem entry_wf (hpre : FillDblPre r m0) : (entryEnv m0).WFRo := by
  have h1n : 1 ≤ 2 ^ r.length := Nat.one_le_two_pow
  refine Env.wf_of_ro ⟨⟨hpre.stack.2.2, frame_noWrap hpre.stack⟩,
    ⟨fun j hj ↦ hpre.out j (by omega), noWrap_mono hpre.nwO (by omega)⟩,
    ⟨hpre.one.1, hpre.nwOne⟩, ⟨hpre.s32.1, hpre.nwS32⟩, trivial⟩ ?_
  intro q q' b b' n n' hq hne h1 h2
  have hq4 : q < 4 := (List.getElem?_eq_some_iff.mp h1).1
  have hq4' : q' < 4 := (List.getElem?_eq_some_iff.mp h2).1
  have hq2 : q < 2 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
  have a1 := hpre.apOF
  have a2 := hpre.apFOne
  have a3 := hpre.apFS32
  have a4 := hpre.apOOne
  have a5 := hpre.apOS32
  unfold Apart at a1 a2 a3 a4 a5 ⊢
  rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;>
    rcases (by omega : q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3) with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hne
    | simp only [Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      omega

theorem entry_match (hpre : FillDblPre r m0) : Match (entryEnv m0) entryS m0 := by
  refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, rfl, trivial⟩
    ⟨?_, trivial⟩ trivial
  · show reg m0 .rsp = stackBelow m0 152 + BitVec.ofInt 64 152
    rw [show BitVec.ofInt 64 152 = BitVec.ofNat 64 (152 + 0) from rfl, frame_add]
    simp [rspOf]
  · show reg m0 .rdx = reg m0 .rdx + BitVec.ofInt 64 0
    simp
  · show ((BinOp.apply .and .W64 (addrOf spill32 + BitVec.ofInt 64 0)
      (BitVec.ofNat 64 31))).toNat < 1
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    rw [show (31 : Nat) % 2 ^ 64 = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have := hpre.s32A
    simp
    omega

/-- **What the entry's writes leave**: `out[0] = ONE`, the callee-saved registers in the frame,
memory as at the entry outside `out[0]` and the frame. -/
theorem entry_mem (hpre : FillDblPre r m0) {S : SState} {d : MachineData}
    (hm : Match (entryEnv m0) S d) (hmem : S.mem = entryWrites) :
    EAt d.dmem (reg m0 .rdx) 1 ∧
      (∀ p, ¬ InRange (reg m0 .rdx) (24 * 2 ^ r.length) p → ¬ InRange (stackBelow m0 152) 152 p →
        d.dmem.get? p = m0.dmem.get? p) ∧
      (∀ j < 6, WordAt d.dmem (stackBelow m0 152 + BitVec.ofNat 64 (104 + 8 * j)) 8
        (reg m0 (savedAt j)).toNat) ∧
      Kept m0.dmem d.dmem := by
  have hwf := entry_wf hpre
  have h1n : 1 ≤ 2 ^ r.length := Nat.one_le_two_pow
  obtain ⟨wlo, whi⟩ := wordAt16 hpre.one
  have l0 : (entryEnv m0).load 2 0 8 = 1#64 := by
    rw [load_eq_wordOf', show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact (congrArg (BitVec.ofNat 64) wlo).trans rfl
  have l1 : (entryEnv m0).load 2 8 8 = 0#64 := by
    rw [load_eq_wordOf']
    exact (congrArg (BitVec.ofNat 64) whi).trans rfl
  have hout : ∀ o v, o + 8 ≤ 24 → (∀ t < 8, findWrite 1 (o + t) entryWrites = some (v, t)) →
      WordAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 o) 8 (v.eval (entryEnv m0)).toNat :=
    fun o v ho hf ↦ wordAt_of_find (q := 1) hm rfl ho fun t ht ↦ by rw [hmem]; exact hf t ht
  have w0 := hout 0 (.load 2 0 8) (by omega) fun t ht ↦ by
    rw [Nat.zero_add]; exact (entryWrites_out t ht).1
  have w8 := hout 8 (.load 2 8 8) (by omega) fun t ht ↦ (entryWrites_out t ht).2.1
  have w16 := hout 16 (.lit 0) (by omega) fun t ht ↦ (entryWrites_out t ht).2.2
  simp only [Sym.eval, l0, l1] at w0 w8 w16
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
  refine ⟨⟨w0, w8, w16⟩, fun p hO hF ↦ ?_, fun j hj ↦ ?_, hm.kept_ro hwf⟩
  · refine hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ ?_
    rw [hmem] at hw
    have hnwF := frame_noWrap hpre.stack
    have hnwO := hpre.nwO
    unfold NoWrap at hnwF hnwO
    rcases entryWrites_in w hw with ⟨hr, hn⟩ | ⟨hr, hn⟩ <;> rw [hr] at hb <;>
      simp only [Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
    · exact hF ((inRange_iff (show (stackBelow m0 152).toNat + 152 ≤ 2 ^ 64 by omega)).mpr
        ⟨by omega, by omega⟩)
    · exact hO ((inRange_iff (show (reg m0 .rdx).toNat + 24 * 2 ^ r.length ≤ 2 ^ 64 by omega)).mpr
        ⟨by omega, by omega⟩)
  · exact wordAt_of_find (q := 0) (sz := 160) (o := 104 + 8 * j) hm rfl (by omega) fun t ht ↦ by
      rw [hmem]; exact entryWrites_saved j hj t ht

/-- **The table**: YMM1 as the entry loads it from `.LCPI758_0`. -/
theorem entry_table (hpre : FillDblPre r m0) {S : SState} {d : MachineData}
    (hm : Match (entryEnv m0) S d)
    (hv : S.vreg .mm1 = some [.load 3 0 8, .load 3 8 8, .load 3 16 8, .load 3 24 8]) :
    TableReg d.zmms := by
  have hq : ∀ q < 4, (entryEnv m0).load 3 (8 * q) 8 =
      BitVec.ofNat 64 (spill32Word / 2 ^ (64 * q) % 2 ^ 64) := fun q hq ↦ by
    rw [load_eq_wordOf', ← hpre.s32.2]
    exact congrArg _ (ProverX64V3Clmul.Pool.FillEq.wordOf_qword m0.dmem q 4 (addrOf spill32) hq)
  have e0 := hq 0 (by omega)
  have e1 := hq 1 (by omega)
  have e2 := hq 2 (by omega)
  have e3 := hq 3 (by omega)
  simp only [Nat.reduceMul, Nat.reducePow] at e0 e1 e2 e3
  refine table_of_vecOk (env := entryEnv m0) fun j hj ↦ ?_
  rw [hm.vregs .mm1 _ hv j hj]
  have : j < 8 := by simp only [AvxWidth.bits] at hj; omega
  interval_cases j <;>
    simp only [vlaneAt, spill4, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Sym.eval]
  · rw [e0]; decide +kernel
  · rw [e1]; decide +kernel
  · rw [e2]; decide +kernel
  · rw [e3]; decide +kernel

/-- RAX at the head: `r`'s end. -/
theorem endS_eval {env : Env} {n : Nat}
    (hsi : env.regs .rsi = BitVec.ofNat 64 n) :
    endS.eval env = env.regs .rdi + BitVec.ofNat 64 (24 * n) := by
  simp only [endS, Sym.eval, BinOp.apply, low_W64, ext_W64, hsi]
  rw [BitVec.ofNat_mul_ofNat, BitVec.ofNat_add_ofNat, BitVec.ofNat_mul_ofNat,
    show (n + n * 2) * 8 = 24 * n by omega]

/-- The entry's test of `r` empty. -/
theorem entry_cond (hpre : FillDblPre r m0) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)).eval (entryEnv m0) =
      decide (r.length = 0) := by
  have hn := length_lt hpre.nwO
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rw [show (entryEnv m0).regs .rsi = BitVec.ofNat 64 r.length from hpre.rsi]
  by_cases h : r.length = 0
  · simp [h]
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
    omega

/-- `.LBB758_2`'s test of the last level: `r_{i+1}`'s address is `r`'s end. -/
theorem next_cond {env : Env} {a : BitVec 64} {i n : Nat} (hi : i < n)
    (hnw : a.toNat + 24 * n ≤ 2 ^ 64) (hdi : env.regs .rdi = a + BitVec.ofNat 64 (24 * i))
    (hax : env.regs .rax = a + BitVec.ofNat 64 (24 * n)) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 24) (.reg .rdi)) (.reg .rax)).eval env =
      decide (i + 1 = n) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hdi, hax]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
  by_cases h : i + 1 = n
  · subst h
    rw [show 24 * (i + 1) = 24 * i + 24 by omega]
    simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he
    have h24 : 24 * n < 2 ^ 64 := by omega
    have h24i : 24 * i + 24 < 2 ^ 64 := by omega
    have := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp he)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h24i,
      Nat.mod_eq_of_lt h24] at this
    omega

/-! ## The return -/

/-- **The return**: RSP 8 above the entry's, memory and the callee-saved registers as the contract
says. -/
theorem final_of_exit (hpre : FillDblPre r m0) {d : MachineData} {st' : MachineState}
    (hret : ∀ j < 8, d.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j))
    (hpc : st'.pc = Int64.ofBitVec ((frameEnv m0 d 152 []).load 0 152 8))
    (hrsp : reg st'.data .rsp = stackBelow m0 152 + BitVec.ofInt 64 160)
    (hvals : ∀ x < 2 ^ r.length,
      EAt st'.data.dmem (reg m0 .rdx + BitVec.ofNat 64 (24 * x)) (eqWeight r x))
    (hsame : ∀ p, ¬ InRange (reg m0 .rdx) (24 * 2 ^ r.length) p →
      ¬ InRange (stackBelow m0 152) 152 p → st'.data.dmem.get? p = m0.dmem.get? p)
    (hsaved : ∀ q ∈ savedRegs, reg st'.data q = reg m0 q) (hkept : Kept m0.dmem st'.data.dmem) :
    Final r m0 st' := by
  refine ⟨hpc.trans (load_ret hpre.stack hret), ?_, hvals,
    fun p hp ↦ hsame p (fun h ↦ hp (.inl h)) (fun h ↦ hp (.inr h)), fun q hq ↦ ?_, hkept⟩
  · show reg st'.data .rsp = _
    rw [hrsp, show BitVec.ofInt 64 160 = BitVec.ofNat 64 (152 + 8) from rfl, frame_add]
  · have hq' : q ∈ savedRegs := by cases q <;> simp_all [calleeSaved, savedRegs]
    exact hsaved q hq'

/-- The return address's bytes, as at the entry while the level loop runs. -/
theorem ret_same (hpre : FillDblPre r m0) {i w : Nat} {d : MachineData} (hL : LevelAt r m0 i w d) :
    ∀ j < 8, d.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) := by
  intro j hj
  have hnwF := frame_noWrap hpre.stack
  unfold NoWrap at hnwF
  rw [← frame_add (m0 := m0) 152 j]
  refine hL.same _ (not_inRange_add (Or.symm hpre.apOF) (frame_noWrap hpre.stack) hpre.nwO
    (by omega) le_rfl) fun h ↦ ?_
  have hp : (stackBelow m0 152 + BitVec.ofNat 64 (152 + j)).toNat =
      (stackBelow m0 152).toNat + (152 + j) := toNat_add_ofNat (by omega)
  rw [inRange_iff (show (stackBelow m0 152).toNat + 152 ≤ 2 ^ 64 by omega), hp] at h
  omega

/-- The callee-saved registers, as `wNext`'s epilogue reloads them from the frame. -/
theorem saved_load {i w : Nat} {d : MachineData} (hL : LevelAt r m0 i w d) {j : Nat} (hj : j < 6) :
    (frameEnv m0 d 152 []).load 0 (104 + 8 * j) 8 = reg m0 (savedAt j) := by
  rw [load_of_wordAt' (hL.saved j hj), ofNat_toNat_eq]

end

/-! ## The level loop -/

public section

variable [Host] {k : Nat} {r : List E} {m0 : MachineData}

/-- **`.LBB758_2`**: after level `i`, the next level's head, or, after the last, the return. -/
theorem next_step (hp : Placed code k) (hpre : FillDblPre r m0) {i : Nat} (hi : i < r.length)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 22)) (hL : LevelAt r m0 i (i + 1) st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 27) ∧ i + 1 < r.length ∧
      LevelAt r m0 (i + 1) (i + 1) st'.data) ∨ Final r m0 st') st := by
  have hn := length_lt hpre.nwO
  have hnwR := hpre.nwR
  unfold NoWrap at hnwR
  let env := frameEnv m0 st.data 152 []
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨fun j hj ↦ hL.kept _ (hpre.stack.2.2 j hj), frame_noWrap hpre.stack⟩,
      trivial⟩ fun q q' _ _ _ _ _ hne h1 h2 ↦ ?_
    have := (List.getElem?_eq_some_iff.mp h1).1
    have := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at *
    omega
  have hm : Match env nextS st.data :=
    (match_ofMachine (m := st.data) (regions := [(stackBelow m0 152, 152 + 8)])
      (vars := fun _ ↦ 0) (ret := 0) (sregions := [160]) (known := [(.rsp, .ptr 0 0)])
      (labels := []) (bounds := []) (aliases := []) ⟨rfl, trivial⟩
      ⟨by show reg st.data .rsp = stackBelow m0 152 + BitVec.ofInt 64 0; simp [hL.rsp], trivial⟩
      trivial trivial trivial).withVReg .mm1 (vecOk_table hL.tab)
  have hrdi : env.regs .rdi = reg m0 .rdi + BitVec.ofNat 64 (24 * i) := hL.rdi
  have hrax : env.regs .rax = reg m0 .rdi + BitVec.ofNat 64 (24 * r.length) := hL.rax
  refine walk_then hp wNext hwf (by simp [AllOf, Stop.RetOk]) hpc hm
    ⟨fun st' h ↦ ?_, fun st' h ↦ ?_, trivial⟩
  · -- The return.
    obtain ⟨hm', hc, hpc'⟩ := h
    simp only [CondsOk, AllOf, and_true] at hc
    have hlast : i + 1 = r.length := by
      rw [next_cond hi hnwR hrdi hrax] at hc
      exact of_decide_eq_true hc
    obtain ⟨hmem, hsp, hbx, h12, h13, h14, h15, hbp⟩ := nextRet
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq_ro hwf hmem
    refine .done _ (.inr (final_of_exit hpre (ret_same hpre hL) hpc' (hm'.regs _ _ hsp)
      (fun x hx ↦ ?_) (fun p hO hF ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)))
    · rw [hd]
      have := hL.vals x (by rwa [hlast])
      rwa [hlast, List.take_length] at this
    · rw [hd]
      exact hL.same p hO hF
    · simp only [savedRegs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hm'.regs _ _ hbx).trans (saved_load hL (j := 0) (by omega))
      · exact (hm'.regs _ _ hbp).trans (saved_load hL (j := 5) (by omega))
      · exact (hm'.regs _ _ h12).trans (saved_load hL (j := 1) (by omega))
      · exact (hm'.regs _ _ h13).trans (saved_load hL (j := 2) (by omega))
      · exact (hm'.regs _ _ h14).trans (saved_load hL (j := 3) (by omega))
      · exact (hm'.regs _ _ h15).trans (saved_load hL (j := 4) (by omega))
    · rw [hd]
      exact hL.kept p hp
  · -- The next level.
    obtain ⟨hm', hc, hpc'⟩ := h
    simp only [CondsOk, AllOf, and_true] at hc
    have hnl : i + 1 < r.length := by
      rw [next_cond hi hnwR hrdi hrax] at hc
      have := of_decide_eq_false hc
      omega
    obtain ⟨hmem, hsp, hdi, h10, hkeep, h1⟩ := nextHead
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq_ro hwf hmem
    have hk : ∀ q ∈ [Reg64.rax, .rbx, .rcx, .rdx, .r8, .r11], reg st'.data q = reg st.data q :=
      fun q hq ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep hq
    refine .done _ (.inl ⟨hpc', hnl, {
      rsp := (hm'.regs _ _ hsp).trans (by show stackBelow m0 152 + BitVec.ofInt 64 0 = _; simp)
      rdx := (hk .rdx (by simp)).trans hL.rdx
      rcx := (hk .rcx (by simp)).trans hL.rcx
      rdi := (hm'.regs _ _ hdi).trans ?_
      rax := (hk .rax (by simp)).trans hL.rax
      r10 := (hm'.regs _ _ h10).trans ?_
      r11 := (hk .r11 (by simp)).trans hL.r11
      rbx := (hk .rbx (by simp)).trans hL.rbx
      r8 := (hk .r8 (by simp)).trans hL.r8
      tab := table_of_vecOk (hm'.vregs _ _ h1)
      vals := fun x hx ↦ by rw [hd]; exact hL.vals x hx
      same := fun p hO hF ↦ by rw [hd]; exact hL.same p hO hF
      saved := fun j hj ↦ by rw [hd]; exact hL.saved j hj
      kept := fun p hp ↦ by rw [hd]; exact hL.kept p hp }⟩)
    · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hrdi]
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
    · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64,
        show env.regs .r10 = BitVec.ofNat 64 i from hL.r10]
      rw [← BitVec.ofNat_add]

/-- **The level loop**: from the head of level `i`, the return. -/
theorem levels (hp : Placed code k) (hpre : FillDblPre r m0) :
    ∀ (e i : Nat) (st : MachineState), e = r.length - i → i < r.length →
      st.pc = Host.addrOf (k + 27) → LevelAt r m0 i i st.data →
      Eventually (step1 Host.exe) (Final r m0) st := by
  intro e
  induction e with
  | zero => intro i st he hi; omega
  | succ e ih =>
    intro i st he hi hpc hL
    refine Eventually.bind (level_step hp hpre hi hpc hL) fun st1 ⟨hpc1, hE⟩ ↦ ?_
    refine Eventually.bind (next_step hp hpre hi hpc1 (hE.levelAt hpre hi hL)) fun st2 h ↦ ?_
    rcases h with ⟨hpc2, hi', hL'⟩ | hf
    · exact ih (i + 1) st2 (by omega) hi' hpc2 hL'
    · exact .done _ hf

/-! ## The function -/

/-- **`fill_eq_doubling` meets its contract.** -/
theorem fill_eq_doubling_spec (hp : Placed code k) (r : List E) :
    Spec (Kraken.label! entryLabel) (FillDblPre r) (FillDblPost r) := by
  intro m hpre
  rw [hp.label entry_at, show entryOffset = 0 from rfl]
  have hn := length_lt hpre.nwO
  show Eventually _ (Final r m) _
  refine walk_then hp wEntry (entry_wf hpre) (by simp [AllOf, Stop.RetOk]) rfl (entry_match hpre)
    ⟨fun st h ↦ ?_, fun st h ↦ ?_, trivial⟩
  · -- `r` empty: the return.
    obtain ⟨hm, hc, hpc⟩ := h
    simp only [CondsOk, AllOf, and_true] at hc
    have hn0 : r.length = 0 := by
      rw [entry_cond hpre] at hc
      exact of_decide_eq_true hc
    obtain rfl := List.eq_nil_of_length_eq_zero hn0
    obtain ⟨hmem, hsp, hkeep⟩ := entryRet
    obtain ⟨hO1, hsame, -, hkept⟩ := entry_mem hpre hm hmem
    refine .done _ (final_of_exit hpre (d := m) (fun _ _ ↦ rfl) hpc (hm.regs _ _ hsp)
      (fun x hx ↦ ?_) hsame (fun q hq ↦ reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hkeep hq)
      hkept)
    obtain rfl : x = 0 := by simp at hx; omega
    rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hO1
  · -- The level loop's head.
    obtain ⟨hm, hc, hpc⟩ := h
    simp only [CondsOk, AllOf, and_true] at hc
    have hn0 : r.length ≠ 0 := by
      rw [entry_cond hpre] at hc
      exact of_decide_eq_false hc
    obtain ⟨hmem, hsp, hdx, hbx, h8, h10, h11, hax, hkeep, h1⟩ := entryHead
    obtain ⟨hO1, hsame, hsav, hkept⟩ := entry_mem hpre hm hmem
    have hk : ∀ q ∈ [Reg64.rcx, .rsi, .rdi], reg st.data q = reg m q :=
      fun q hq ↦ reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hkeep hq
    refine levels hp hpre _ 0 st rfl (by omega) hpc {
      rsp := (hm.regs _ _ hsp).trans (by show stackBelow m 152 + BitVec.ofInt 64 0 = _; simp)
      rdx := (hm.regs _ _ hdx).trans (by show reg m .rdx + BitVec.ofInt 64 0 = _; simp)
      rcx := hk .rcx (by simp)
      rdi := (hk .rdi (by simp)).trans (by simp)
      rax := (hm.regs _ _ hax).trans (endS_eval hpre.rsi)
      r10 := hm.regs _ _ h10
      r11 := hm.regs _ _ h11
      rbx := hm.regs _ _ hbx
      r8 := hm.regs _ _ h8
      tab := entry_table hpre hm h1
      vals := fun x hx ↦ ?_
      same := hsame
      saved := hsav
      kept := hkept }
    obtain rfl : x = 0 := by simp at hx; omega
    rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hO1

end

public section

/-- The function has no `cld` or `std`. -/
theorem code_noDf : code.all noDf = true := by decide +kernel

/-- **`fill_eq_doubling` meets its contract and keeps the direction flag**, in any host. -/
theorem fill_eq_doubling_df [h : Host] {k : Nat} (hp : Placed code k) (r : List E) :
    Spec (Kraken.label! entryLabel) (FillDblPre r)
      (fun m m' ↦ FillDblPost r m m' ∧ m'.df = m.df) := by
  have hspec := @fill_eq_doubling_spec (stripDfHost h) k (hp.toStripDf code_noDf) r
  rw [stripDfHost_labels h] at hspec
  exact fun m hm ↦ (Eventually.lift_stripDf (hspec m hm)).mono
    fun _ ⟨⟨hpc, hrsp, hpost⟩, hdf⟩ ↦ ⟨hpc, hrsp, hpost, hdf⟩

end

end ProverX64V3Clmul.Mle.FillDbl
