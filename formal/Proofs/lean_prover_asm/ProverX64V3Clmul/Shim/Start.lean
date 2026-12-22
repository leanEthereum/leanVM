module

public import ProverX64V3Clmul.Shim.Prove
import ProverAsm.Heavy
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.Shim.Cuts
public meta import ProverX64V3Clmul.Shim.Contracts
public meta import ProverX64V3Clmul.Shim.Heap

/-!
# `leanvm_prover_prove`: past `start`

`started_final`: from `started` (`QStarted`, `start`'s post-state) to the entry's end. On
`start`'s failure, the return with its status (`entryPost_err`); on its success, the run (`Run`,
`RunOk`) and `startOk` (`QStartOk`), then (`startOk_final`) the rate's and the buffer's checks: a
bad input to the second drop loop with the status `1`, else the call of `cpu::prove`
(`prove_final`).
-/

namespace ProverX64V3Clmul.Shim

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

variable {Trace Block : Type}

/-- `start`'s result slot, `40(%rsp)`: the frame's offset `48`. -/
def Ctx.res (c : Ctx) : BitVec 64 := c.base + BitVec.ofNat 64 48

/-- **The walk's hypotheses**: the entry state, the code placed, the callees' contracts. -/
structure Hyps [Host] (PR : ProgramRepr) (C : Callees (EntryTypes Trace Block)) (c : Ctx)
    (x : Input) (R : BitVec 64 → Prop) : Prop where
  he : EntryHyp c x R
  hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code c.k
  hstart : StartSpec PR c.rt c.S
  hcpu : CpuProveSpec PR C c.rt c.S x
  hfree : FreeSpec c.rt c.S
  hdrop : ProgramDropSpec PR c.rt c.S
  hmemcpy : MemcpySpec c.S

/-- The hypotheses past `start`'s success, its run `r`. -/
theorem Hyps.hyp [Host] {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {c : Ctx}
    {x : Input} {R : BitVec 64 → Prop} (G : Hyps PR C c x R) {r : Run} (hr : RunOk PR c x r) :
    Hyp PR c x R r :=
  ⟨G.he, hr, G.hp, G.hfree, G.hdrop, G.hmemcpy⟩

/-- **After `start`**: the direction flag clear, the output's `length` and `fault_pc` (ghosts `66`,
`67`) zero, and `start`'s post-state from the call's state `m1` (the runtime at `σ`, the entry's
data memory kept) to the runtime at `σ'`. -/
def QStarted [Kraken.Labels] (PR : ProgramRepr) (c : Ctx) (x : Input) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ g 66 = 0#64 ∧ g 67 = 0#64 ∧ ∃ σ m1 σ', RtNow c σ m1.dmem ∧
    Kept c.m0.dmem m1.dmem ∧ RtNow c σ' d.dmem ∧ StartPost PR x c.outp c.res σ m1 σ' d.dmem

/-- **The slot's words `start` returned** in `r.dh`: the program's bytes, the witness's `Vec`, the
output's address and the public input. -/
structure SlotOk (c : Ctx) (x : Input) (r : Run) : Prop where
  prog : BytesAt r.dh c.res r.pbytes
  wcap : fieldOf r.dh c.res 27 = r.wcap
  wptr : fieldOf r.dh c.res 28 = r.wptr
  wlen : fieldOf r.dh c.res 29 = r.wlen
  outp : fieldOf r.dh c.res 30 = c.outp.toNat
  pub : ∀ j < 6, fieldOf r.dh c.res (31 + j) = (publicInputWords x.input).getD j 0

/-- **Past `start`'s success** (`startOk`): the run, the runtime with its blocks to give back, the
memory the one `start` left, the slot's words. -/
def QStartOk [Kraken.Labels] (PR : ProgramRepr) (c : Ctx) (x : Input) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∃ r : Run, RunOk PR c x r ∧ Rt c (r.elems 0 ++ r.wb ++ r.bl) r.dh d.dmem ∧ d.df = false ∧
    g 66 = 0#64 ∧ g 67 = 0#64 ∧ (∀ p, d.dmem.get? p = r.dh.get? p) ∧ SlotOk c x r

/-! ## Words -/

theorem wordOf_add' (d : DataMem) (a : BitVec 64) (n m : Nat) :
    wordOf d a (n + m) = wordOf d a n + 256 ^ n * wordOf d (a + BitVec.ofNat 64 n) m := by
  unfold wordOf
  rw [List.range_add, List.map_append, List.sum_append, List.map_map, ← List.sum_map_mul_left]
  congr 2
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.add_assoc, ← BitVec.ofNat_add, pow_add]
  ring

theorem wordOf_lt' (d : DataMem) (a : BitVec 64) (n : Nat) : wordOf d a n < 256 ^ n := by
  induction n with
  | zero => simp [wordOf]
  | succ n ih =>
    rw [wordOf_add', pow_succ]
    have h1 : wordOf d (a + BitVec.ofNat 64 n) 1 < 256 := by
      simp only [wordOf, List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        pow_zero, mul_one, add_zero]
      exact UInt8.toNat_lt _
    have : 256 ^ n * wordOf d (a + BitVec.ofNat 64 n) 1 ≤ 256 ^ n * 255 :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-- A word's low four bytes. -/
theorem wordOf_four (d : DataMem) (a : BitVec 64) : wordOf d a 4 = wordOf d a 8 % 2 ^ 32 := by
  rw [show (8 : Nat) = 4 + 4 from rfl, wordOf_add', show (2 : Nat) ^ 32 = 256 ^ 4 from rfl,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (wordOf_lt' d a 4)]

theorem and15' (v : BitVec 64) : (v &&& BitVec.ofNat 64 15).toNat = v.toNat % 16 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- The test `a >> 32 = 0`. -/
theorem shr32_eval [Kraken.Labels] (env : Env) (a : Sym) :
    (SBool.cmp .eq .W64 (.bin .shr .W64 a (.lit 32)) (.lit 0)).eval env =
      decide ((a.eval env).toNat < 2 ^ 32) := by
  rw [eval_cmp0]
  show (BinOp.apply .shr .W64 (a.eval env) (BitVec.ofNat 64 32) == 0#64) = _
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  simp only [BinOp.apply, ext_W64, low_W64, hs]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  show ((a.eval env) >>> 32).toNat = (0#64).toNat ↔ _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  constructor
  · intro h
    have := (a.eval env).isLt
    rcases Nat.lt_or_ge (a.eval env).toNat (2 ^ 32) with h' | h'
    · exact h'
    · have : 1 ≤ (a.eval env).toNat / 2 ^ 32 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
      omega
  · intro h
    rw [Nat.div_eq_of_lt h]

section
variable [Host] {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {c : Ctx} {x : Input}
  {R : BitVec 64 → Prop} {r : Run}

/-! ## A cut's reads -/

/-- **A word of the slot**: the frame's offset `48 + 8 k`, in memory that agrees with `dh`. -/
theorem slot_load {A : Cut2} (hA0 : A.rs[0]? = some (17, frameSize + 8)) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 frameSize g) {d : MachineData} {dh : DataMem}
    (hd : ∀ p, d.dmem.get? p = dh.get? p) (k : Nat) :
    (Sym.load 0 (48 + 8 * k) 8).eval (A.envAt c.k g d) = BitVec.ofNat 64 (fieldOf dh c.res k) := by
  have hb : (A.envAt c.k g d).base 0 = c.base := Env.base_eq (base0 hA0 hfx d _)
  show (A.envAt c.k g d).load 0 (48 + 8 * k) 8 = _
  rw [load8, hb]
  show BitVec.ofNat 64 (wordOf d.dmem _ 8) = _
  unfold fieldOf Ctx.res
  rw [addr_add, wordOf_congr fun i _ ↦ hd _]

/-- The input's bytes at a cut past `start` are the entry's. -/
theorem inp_kept (he : EntryHyp c x R) {A : Cut2} (hA0 : A.rs[0]? = some (17, frameSize + 8))
    (hA2 : A.rs[2]? = some (Reg64.rsi.idx, 32)) (hdirty : A.dirty = dirty0)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH A P g s) {i : Nat} (hi : i < 192) :
    s.data.dmem.get? (c.inp + BitVec.ofNat 64 i) = c.m0.dmem.get? (c.inp + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hsi, -, -, -, hio, -, hib, -, -, -⟩, -, hnwi, hnwo, -, hnwb⟩ := objs_apart he
  refine kept_of he hA0 hA2 hdirty hA (held_inp he hi) (not_inRange_of_apart hib hnwi hnwb hi)
    (not_stack he hsi hnwi hi) ?_
  have hap : Apart c.inp 192 (at' c.outp 16) 16 := by
    unfold Apart at hio ⊢
    unfold NoWrap at hnwo
    rw [at', toNat_add_ofNat _ _ (by omega)]
    omega
  exact not_inRange_of_apart hap hnwi
    (by unfold NoWrap at hnwo ⊢; rw [at', toNat_add_ofNat _ _ (by omega)]; omega) hi

/-- **The rate word**: the input's word `23`. -/
theorem input_rho (he : EntryHyp c x R) : WordAt R c.m0.dmem (at' c.inp 184) x.rho := by
  obtain ⟨-, -, -, A', pI, pH, pA, pNB, pNL, pS, pE, pV, -, hw, -⟩ := he.input
  have hw23 := hw.2 23 (by simp [publicInputWords, limbWords])
  have h23 : ([pI, A'.instructions.length, pH, A'.hints.length, pA, A'.armSizes.length,
      pNB, (nameBytes A'.names).length, pNL, A'.names.length, pS, A'.streams.length,
      pE, A'.entries.length, pV, A'.values.length, x.adv.mainFrame] ++
      publicInputWords x.input ++ [x.rho])[23]'(by simp [publicInputWords, limbWords]) = x.rho := by
    simp [publicInputWords, limbWords]
  rwa [h23] at hw23

/-- **The rate word** at a cut past `start`. -/
theorem rho_load (he : EntryHyp c x R) {A : Cut2} (hA0 : A.rs[0]? = some (17, frameSize + 8))
    (hA1 : A.rs[1]? = some (Reg64.rdi.idx, 192)) (hA2 : A.rs[2]? = some (Reg64.rsi.idx, 32))
    (hdirty : A.dirty = dirty0) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : At2 c.k c.m0 frameSize c.Out NoH A P g s) :
    (Sym.load 1 184 8).eval (A.envAt c.k g s.data) = BitVec.ofNat 64 x.rho := by
  have hb1 : (A.envAt c.k g s.data).base 1 = c.inp := by
    refine Env.base_eq (n := 192) ?_
    show (A.regions g)[1]? = _
    rw [Cut.regions_get, hA1]
    simp only [Option.map_some]
    rw [hA.fixed.regs .rdi]
    rfl
  show (A.envAt c.k g s.data).load 1 184 8 = _
  rw [load8, hb1]
  congr 1
  rw [← natAt_wordOf (input_rho he)]
  exact wordOf_congr fun i hi ↦ by
    show s.data.dmem.get? _ = _
    rw [addr_add, inp_kept he hA0 hA2 hdirty hA (by omega)]

theorem rho_lt (he : EntryHyp c x R) : x.rho < 2 ^ 64 := (input_rho he).1

/-- The bound `startOk` and `started` state: `344(%rsp)` 16-byte aligned. -/
theorem align344 (he : EntryHyp c x R) {A : Cut2} (hA0 : A.rs[0]? = some (17, frameSize + 8))
    {g : Nat → BitVec 64} (hfx : Fixed c.m0 frameSize g) {d : MachineData} :
    ∀ q ∈ [alignFactAt 0 344 16], (q.1.eval (A.envAt c.k g d)).toNat < q.2 := by
  intro q hq
  simp only [List.mem_singleton] at hq
  subst hq
  have hp : (Sym.ptr 0 ((344 : Nat) : Int)).eval (A.envAt c.k g d) = c.base + BitVec.ofNat 64 344 :=
    eval_ptr (base0 hA0 hfx d _) 344
  show (BinOp.apply .and .W64 ((Sym.ptr 0 ((344 : Nat) : Int)).eval (A.envAt c.k g d))
    (BitVec.ofNat 64 (16 - 1))).toNat < 1
  rw [hp]
  simp only [BinOp.apply, ext_W64, low_W64, show (16 - 1 : Nat) = 15 from rfl]
  rw [and15', BitVec.toNat_add, BitVec.toNat_ofNat, Ctx.base_toNat he]
  have := he.rsp
  have := he.align
  have hfs : frameSize = 912 := rfl
  omega

/-! ## The run -/

theorem TodoOk.perm [Kraken.Labels] {σ : RtState} {l l' : List HeapBlock} {dh d : DataMem}
    (hp : l.Perm l') (h : TodoOk c σ l dh d) : TodoOk c σ l' dh d :=
  ⟨hp.nodup_iff.mp h.1, fun b hb ↦ h.2 b (hp.mem_iff.mpr hb)⟩

theorem wBlocks_eq (r : Run) : wBlocks r.dh r.wptr r.wlen r.wcap = r.elems 0 ++ r.wb := by
  rw [wBlocks, Run.elems, Run.wb, Nat.sub_zero]

/-- The writes of a bad input (`statusBadInput`): a rate past `2 ^ 32`. -/
theorem W_rate {r : Run} (h : 2 ^ 32 ≤ x.rho) :
    r.W C c x = ⟨ProverAsm.Model.Shim.statusBadInput, 0, 0, none⟩ := by
  simp only [Run.W, entryWrites, h, ↓reduceIte]

/-- The writes of a bad input: a buffer of nonzero capacity at `0`. -/
theorem W_buf {r : Run} (h : x.rho < 2 ^ 32) (hb : c.cap ≠ 0 ∧ c.buf.toNat = 0) :
    r.W C c x = ⟨ProverAsm.Model.Shim.statusBadInput, 0, 0, none⟩ := by
  rw [Run.W_eq h]
  unfold ProverAsm.Model.Shim.proveWrites
  simp only [hb, ne_eq, not_false_eq_true, and_self, ↓reduceIte]

/-- The substitution of an edge from `startOk` to the drop loops or `cpu::prove`: the witness's
`Vec` (ghosts `21`, `24`, `25`), the output's address (`22`), the rate (`23`), the program's words
(`100` on) and the public input's (`60` on), from the slot and the input. -/
def sigStart : List (Nat × Sym) :=
  [(21, .load 0 (48 + 8 * 28) 8), (24, .load 0 (48 + 8 * 29) 8), (25, .load 0 (48 + 8 * 27) 8),
    (22, .load 0 (48 + 8 * 30) 8), (23, .load 1 184 8)] ++
  (List.range 27).map (fun k ↦ (100 + k, .load 0 (48 + 8 * k) 8)) ++
  (List.range 6).map (fun j ↦ (60 + j, .load 0 (48 + 8 * (31 + j)) 8))

/-- To the second drop loop: `sigStart`, the status `1`. -/
def sigBad : List (Nat × Sym) := sigStart ++ [(29, .lit 1)]

theorem sigStart_prog {k : Nat} (hk : k < 27) :
    sigStart.lookup (100 + k) = some (.load 0 (48 + 8 * k) 8) := by
  interval_cases k <;> rfl

theorem sigStart_pub {j : Nat} (hj : j < 6) :
    sigStart.lookup (60 + j) = some (.load 0 (48 + 8 * (31 + j)) 8) := by
  interval_cases j <;> rfl

theorem lookup_append_of {l l' : List (Nat × Sym)} {j : Nat} {v : Sym} (h : l.lookup j = some v) :
    (l ++ l').lookup j = some v := by
  induction l with
  | nil => cases h
  | cons q l ih =>
    simp only [List.lookup, List.cons_append] at h ⊢
    split at h
    · exact h
    · exact ih h

/-- **The ghosts past `startOk`'s edge** under a substitution that starts with `sigStart`: the
run's (`GW`), the output's address, the rate and the public input. -/
theorem start_ghosts (he : EntryHyp c x R) (hr : RunOk PR c x r) (hso : SlotOk c x r)
    {σ : List (Nat × Sym)} (hσ : ∀ j v, sigStart.lookup j = some v → σ.lookup j = some v)
    (h66 : σ.lookup 66 = none) (h67 : σ.lookup 67 = none)
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH startOk (QStartOk PR c x) g s) (hg66 : g 66 = 0#64)
    (hg67 : g 67 = 0#64) (hd : ∀ p, s.data.dmem.get? p = r.dh.get? p) :
    GW r 0 0 (gOf σ (startOk.envAt c.k g s.data)) ∧
      gOf σ (startOk.envAt c.k g s.data) 22 = c.outp ∧
      gOf σ (startOk.envAt c.k g s.data) 23 = BitVec.ofNat 64 x.rho ∧
      ∀ j < 6, (gOf σ (startOk.envAt c.k g s.data) (60 + j)).toNat =
        (publicInputWords x.input).getD j 0 := by
  have hl : ∀ k, (Sym.load 0 (48 + 8 * k) 8).eval (startOk.envAt c.k g s.data) =
      BitVec.ofNat 64 (fieldOf r.dh c.res k) := slot_load rfl hA.fixed hd
  have hv : ∀ j v, sigStart.lookup j = some v →
      gOf σ (startOk.envAt c.k g s.data) j = v.eval (startOk.envAt c.k g s.data) := fun j v h ↦ by
    simp only [gOf, sv, hσ j v h, Option.getD_some]
  have hfl : ∀ k, fieldOf r.dh c.res k < 2 ^ 64 := fun k ↦ LibcWitness.wordOf_lt _ _
  refine ⟨⟨?_, ?_, ?_, fun i hi ↦ ?_, ?_, ?_, by decide⟩, ?_, ?_, fun j hj ↦ ?_⟩
  · rw [hv 21 (.load 0 (48 + 8 * 28) 8) rfl, hl, hso.wptr]
  · rw [hv 24 (.load 0 (48 + 8 * 29) 8) rfl, hl, hso.wlen]
  · rw [hv 25 (.load 0 (48 + 8 * 27) 8) rfl, hl, hso.wcap]
  · -- The program's bytes: the slot's first 27 words.
    have hlen := hr.pbytes
    have hb := hso.prog
    have hmap : Mapped r.dh (c.res + BitVec.ofNat 64 (8 * (i / 8))) 8 := fun t ht ↦ by
      rw [addr_add, hb _ (by omega)]
      rfl
    have h := byteOf_wordOf hmap (i := i % 8) (by omega)
    rw [addr_add, show 8 * (i / 8) + i % 8 = i by omega, hb i (by omega)] at h
    rw [hv _ _ (sigStart_prog (k := i / 8) (by omega)), hl]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact Option.some.inj h
  · show (sv σ 66).eval _ = _
    simp only [sv, h66, Option.getD_none]
    exact hg66
  · show (sv σ 67).eval _ = _
    simp only [sv, h67, Option.getD_none]
    exact hg67
  · rw [hv 22 (.load 0 (48 + 8 * 30) 8) rfl, hl, hso.outp]
    simp
  · rw [hv 23 (.load 1 184 8) rfl]
    exact rho_load he rfl rfl rfl rfl hA
  · rw [hv _ _ (sigStart_pub hj), hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hfl _), hso.pub j hj]

end

end

end ProverX64V3Clmul.Shim
