module

public import ProverX64V3Clmul.Shim.Kept
import ProverAsm.Heavy
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.Shim.Cuts
import all ProverX64V3Clmul.Shim.Cuts
public meta import ProverX64V3Clmul.Shim.Contracts
public meta import ProverX64V3Clmul.Shim.Heap
public meta import ProverX64V3Clmul.Shim.Targets

/-!
# `leanvm_prover_prove`: the dispatch on `cpu::prove`'s result

`afterProve_final`: past `cpu::prove`, its result a proof (to `okPath`) or an error (`dispatch`);
`dispatch_final`: the `jmpq *%rax` through the jump table (`JumpTableAt`, the walk's
`Stop.jmpAt`) to the error variant's block.
-/

namespace ProverX64V3Clmul.Shim

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

variable {Trace Block : Type}

/-- At the jump: the result an error, RAX (ghost 47) its variant's index, R15 (48) its first word
`xor` `2^63`. -/
def QDispatch [Kraken.Labels] (C : Callees (EntryTypes Trace Block)) (c : Ctx) (x : Input)
    (r : Run) (dp : DataMem) (rb : List HeapBlock) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PF C c x r dp rb rb 0 0 g d ∧ (∀ bs, r.cpu C x ≠ .ok bs) ∧
    g 47 = BitVec.ofNat 64 (errIdx (r.cpu C x)) ∧ g 48 = BitVec.ofNat 64 (2 ^ 63) ^^^ g 70

/-- At `.LBB32_27`: the result a proof. -/
def QOk [Kraken.Labels] (C : Callees (EntryTypes Trace Block)) (c : Ctx) (x : Input) (r : Run)
    (dp : DataMem) (rb : List HeapBlock) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PF C c x r dp rb rb 0 0 g d ∧ ∃ bs, r.cpu C x = .ok bs

/-- A 4-byte load is the word `wordOf` reads. -/
theorem load4 [Kraken.Labels] (env : Env) (r off : Nat) :
    env.load r off 4 = BitVec.ofNat 64 (wordOf env.mem0 (env.base r + BitVec.ofNat 64 off) 4) := by
  rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast, LibcWitness.wordOf_eq_ofBytes]
  congr 3
  funext i
  rw [addr_add]

/-- A word compared with a literal below `2 ^ 64`. -/
theorem beq_ofNat (v : BitVec 64) {n : Nat} (hn : n < 2 ^ 64) :
    (v == BitVec.ofNat 64 n) = decide (v.toNat = n) := by
  by_cases h : v.toNat = n
  · subst h
    simp
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro he
    apply h
    rw [he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

section
variable [Host] {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {c : Ctx} {x : Input}
  {R : BitVec 64 → Prop} {r : Run}

/-- **The jump table's target**: at the dispatch, RAX the index `j` below `5`, the jump's
address is the `j`th target's. -/
theorem jump_target (he : EntryHyp c x R) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : At2 c.k c.m0 frameSize c.Out NoH dispatch P g s (rtRel c.σ₀.own))
    {j : Nat} (hj : j < 5) (h47 : g 47 = BitVec.ofNat 64 j) :
    Int64.ofBitVec ((Sym.bin .add .W64 (.label ".LJTI32_0") (.un (.sext .W32) .W64
      (.loadx 5 0 (.bin .mul .W64 (.var 47) (.lit 4)) 4))).eval (dispatch.envAt c.k g s.data)) =
      Host.addrOf (c.k + jumpTargets[j]) := by
  obtain ⟨-, -, hjt⟩ := he.jt
  obtain ⟨v, hbytes, hv⟩ := hjt j hj
  have hb5 : (dispatch.envAt c.k g s.data).base 5 = c.jt :=
    hA.m.labels ".LJTI32_0" 5 rfl
  have hidx : ((Sym.bin .mul .W64 (.var 47) (.lit 4)).eval (dispatch.envAt c.k g s.data)).toNat =
      4 * j := by
    show (BinOp.apply .mul .W64 (g 47) (BitVec.ofNat 64 4)).toNat = _
    rw [h47]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  -- The four bytes at the table's entry are `v`'s.
  have hword : wordOf s.data.dmem (c.jt + BitVec.ofNat 64 (4 * j)) 4 = v.toNat := by
    have hw := wordAt_of_digits (d := c.m0.dmem) (a := c.jt + BitVec.ofNat 64 (4 * j)) (n := 4)
      (v := v.toNat) (by simpa using v.isLt) fun i hi ↦
        (hbytes i (by simpa using hi)).trans (by
          simp only [List.getElem_map, List.getElem_range, Option.some.injEq]
          apply UInt8.toNat.inj
          simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
          omega)
    rw [← hw.2]
    exact wordOf_congr fun i hi ↦ by
      rw [addr_add, jt_kept he rfl rfl rfl hA (by omega)]
  have hload : (Sym.loadx 5 0 (.bin .mul .W64 (.var 47) (.lit 4)) 4).eval
      (dispatch.envAt c.k g s.data) = BitVec.ofNat 64 v.toNat := by
    show (dispatch.envAt c.k g s.data).load 5 (0 + _) 4 = _
    rw [hidx, load4, hb5, Nat.zero_add]
    exact congrArg _ hword
  show Int64.ofBitVec (BinOp.apply .add .W64 (Kraken.Labels.label! ".LJTI32_0").toBitVec
    (UnOp.apply (.sext .W32) .W64 _)) = _
  rw [hload]
  simp only [BinOp.apply, UnOp.apply, low, ext]
  have hsx : ((BitVec.ofNat 64 v.toNat).setWidth 32).signExtend 64 = v.signExtend 64 := by
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp
  rw [BitVec.setWidth_eq, hsx]
  show Int64.ofBitVec ((Kraken.label! jumpTableLabel).toBitVec + v.signExtend 64) = _
  rw [hv]
  rfl

/-- **The dispatch to an error's block.** -/
theorem dispatch_final (H : Hyp PR c x R r) {dp : DataMem} {rb : List HeapBlock}
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH dispatch (QDispatch C c x r dp rb) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) s := by
  obtain ⟨hp, hnok, h47, h48⟩ := hA.p
  have hlt := errIdx_lt (r.cpu C x)
  refine At2.walk H.hp hA wDispatch ⟨trivial, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hpc' : s1.pc = Host.addrOf (c.k + jumpTargets[errIdx (r.cpu C x)]) :=
    hpc.trans (jump_target H.he hA hlt h47)
  -- The edge to the target `i`, the variant `j`.
  have edge : ∀ (i j : Nat), errIdx (r.cpu C x) = j → s1.pc = Host.addrOf (c.k + (target i).i) →
      edgeOk2 [] dispatch (target i) 6 _ [] = true →
      ((dispatch).dirty ++ []).all (covered [] [] dispatch (target i)) = true →
      At2 c.k c.m0 frameSize c.Out NoH (target i) (QTarget C c x r j dp rb) g s1 (rtRel c.σ₀.own) :=
    fun i j hj hpc hok hcv ↦ by
      have h := PF.next H.he (B := target i) rfl rfl rfl hA hp hm hpc hok rfl hcv
        (fun _ _ _ _ _ _ _ ↦ rfl) hp.gw.len hp.gw.fpc hp.gw.lt
        (fun q hq ↦ by simpa [target, mk] using hq) (fun _ h ↦ by cases h)
        (P' := QTarget C c x r j dp rb) fun hp' ↦ ⟨hp', hnok, hj, h48⟩
      rwa [gOf_nil] at h
  generalize hj : errIdx (r.cpu C x) = j at hlt hpc'
  match j, hlt, hpc' with
  | 0, _, hpc' => exact t87_final H (edge 87 0 hj hpc' (by heavy_decide) (by heavy_decide))
  | 1, _, hpc' => exact t177_final H (edge 177 1 hj hpc' (by heavy_decide) (by heavy_decide))
  | 2, _, hpc' => exact t171_final H (edge 171 2 hj hpc' (by heavy_decide) (by heavy_decide))
  | 3, _, hpc' => exact t174_final H (edge 174 3 hj hpc' (by heavy_decide) (by heavy_decide))
  | 4, _, hpc' => exact t168_final H (edge 168 4 hj hpc' (by heavy_decide) (by heavy_decide))

/-- **Past `cpu::prove`**: its result a proof, or an error to the dispatch. -/
theorem afterProve_final (H : Hyp PR c x R r) {dp : DataMem} {rb : List HeapBlock}
    (KO : ∀ g s, At2 c.k c.m0 frameSize c.Out NoH okPath (QOk C c x r dp rb) g s (rtRel c.σ₀.own) →
      Eventually (step1 Host.exe) (Final C c x) s)
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH afterProve (PF C c x r dp rb rb 0 0) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) s := by
  have hp := hA.p
  have h70 := (g 70).isLt
  refine At2.walk H.hp hA wAfterProve ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ ↦ ?_, fun _ ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- The niche `-1`: a proof.
    have hw : resF g 0 = 2 ^ 64 - 1 := by
      have := hc.1
      beta_reduce at this
      rw [eval_cmp, eval_var, eval_lit, beq_ofNat _ (by decide)] at this
      simpa [resF] using this
    have hok : ∃ bs, r.cpu C x = .ok bs := by
      rcases res_word0 hp.res with ⟨bs, h, -⟩ | ⟨e, -, h⟩ | ⟨-, -, h⟩
      · exact ⟨bs, h⟩
      · omega
      · have := errIdx_lt (r.cpu C x)
        unfold errTag at h
        omega
    have h := PF.next H.he (B := okPath) rfl rfl rfl hA hp hm hpc (σ := []) (lim := [])
      (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) rfl (by heavy_decide)
      (fun _ _ _ _ _ _ _ ↦ rfl) hp.gw.len hp.gw.fpc hp.gw.lt
      (fun q hq ↦ by simpa [okPath, mk] using hq) (fun _ h ↦ by cases h)
      (P' := QOk C c x r dp rb) fun hp' ↦ ⟨hp', hok⟩
    rw [gOf_nil] at h
    exact KO _ _ h
  · -- An error: its index in RAX.
    have hw : resF g 0 ≠ 2 ^ 64 - 1 := by
      have := hc.1
      beta_reduce at this
      rw [eval_cmp, eval_var, eval_lit, beq_ofNat _ (by decide)] at this
      simpa [resF] using this
    have hnok : ∀ bs, r.cpu C x ≠ .ok bs := fun bs h ↦ by
      have hr := hp.res
      rw [h] at hr
      exact hw hr.1
    let σ : List (Nat × Sym) :=
      [(47, .ite (.msb .W64 (.bin .and .W64 (.var 70) (.var 70)))
        (.bin .xor .W64 (.lit 9223372036854775808) (.var 70)) (.lit 1)),
       (48, .bin .xor .W64 (.lit 9223372036854775808) (.var 70))]
    have hk : Keeps g (gOf σ (afterProve.envAt c.k g s.data)) := fun j _ h47 h48 _ _ _ ↦
      gOf_notin _ (by simp [σ]; omega)
    have hx : ∀ {v : BitVec 64}, BinOp.apply .xor .W64 (BitVec.ofNat 64 9223372036854775808) v =
        BitVec.ofNat 64 (2 ^ 63) ^^^ v := fun {_} ↦ by simp [BinOp.apply]
    have h48 : gOf σ (afterProve.envAt c.k g s.data) 48 = BitVec.ofNat 64 (2 ^ 63) ^^^ g 70 := hx
    have h47 : gOf σ (afterProve.envAt c.k g s.data) 47 = BitVec.ofNat 64 (errIdx (r.cpu C x)) := by
      show (if (SBool.msb .W64 (.bin .and .W64 (.var 70) (.var 70))).eval _ then
        BinOp.apply .xor .W64 (BitVec.ofNat 64 9223372036854775808) (g 70) else BitVec.ofNat 64 1) = _
      rw [msb_var (g := g) rfl, hx]
      rcases res_word0 hp.res with ⟨bs, h, -⟩ | ⟨e, h, h0⟩ | ⟨-, hne, h0⟩
      · exact absurd h (hnok bs)
      · rw [h]
        simp only [show ¬ (2 ^ 63 ≤ resF g 0) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        rfl
      · have hl := errIdx_lt (r.cpu C x)
        unfold errTag at h0
        simp only [show 2 ^ 63 ≤ resF g 0 by omega, decide_true, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp only [resF] at h0
        rw [h0]
        generalize errIdx (r.cpu C x) = n at hl ⊢
        interval_cases n <;> decide
    have h := PF.next H.he (B := dispatch) rfl rfl rfl hA hp hm hpc (σ := σ) (lim := [])
      (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) rfl (by heavy_decide) hk
      ((gOf_notin _ (by simp [σ])).trans hp.gw.len) ((gOf_notin _ (by simp [σ])).trans hp.gw.fpc)
      hp.gw.lt (fun q hq ↦ by simpa [dispatch, mk] using hq)
      (fun q hq ↦ by
        simp only [dispatch, mk, List.mem_singleton] at hq
        subst hq
        show (gOf σ _ 47).toNat < 5
        rw [h47, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := errIdx_lt (r.cpu C x); omega)]
        exact errIdx_lt _)
      (P' := QDispatch C c x r dp rb) fun hp' ↦ ⟨hp', hnok, h47, h48⟩
    exact dispatch_final H h

end

end

end ProverX64V3Clmul.Shim
