module

public import NativeRustcVmX64.Whir.NovelEval.Mid
public meta import Bridge.NativeRustcVmX64.Code.Vm.NovelEval
public meta import NativeRustcVmX64.Whir.MathFrame

namespace NativeRustcVmX64.Whir.NovelEval

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.NovelEval NativeVm.Model
open NativeRustcVmX64.Ring NativeRustcVmX64.Program NativeRustcVmX64.Whir.Leaf
open NativeRustcVmX64.Transcript (after after_eq)
open NativeRustcVmX64.Field (midS frameEnv)
open NativeRustcVmX64.Arrays (load8_eq eval_load eval_reg eval_lit eval_add eval_cmp_eq eval_not
  wordAt_of_write keepsRegs freeRegs wf_two)
open NativeRustcVm (WordAt WordsAt wordOf)

@[expose] public section

abbrev coefficientPtr (m0 : MachineData) (t : Nat) := reg m0 .rsi + BitVec.ofNat 64 (24 * t)

def t48S : SState := init [F + 8, 24] [(.rsp, .ptr 0 8), (.r14, .ptr 1 16)] [] [(.reg .rbx, 32)]
abbrev ts : SState := midS F

def basisRead : Sym := .loadx 0 128 (.bin .mul .W64 (.reg .rbx) (.lit 8)) 8

def OutPtr (m0 d : MachineData) : Prop :=
  WordAt d.dmem (fbOf m0 + BitVec.ofNat 64 120) (.ofBitVec (reg m0 .rdi))

def BasisAt (m0 d : MachineData) : Prop :=
  WordsAt d.dmem (fbOf m0 + BitVec.ofNat 64 128) (basisOf m0 (wn m0)).toList

def LenAt (m0 d : MachineData) : Prop :=
  WordAt d.dmem (fbOf m0 + BitVec.ofNat 64 32) (.ofNat (lenOf m0))

structure AccRegs (a : EW) (d : MachineData) : Prop where
  c0 : reg d .r15 = a.c0.toBitVec
  c1 : reg d .r13 = a.c1.toBitVec
  c2 : reg d .rbp = a.c2.toBitVec

structure LoopInv (m0 : MachineData) (t : Nat) (d : MachineData) : Prop where
  fr : NFrame m0 d
  out : OutPtr m0 d
  basis : BasisAt m0 d
  len : LenAt m0 d
  index : reg d .rbx = BitVec.ofNat 64 t
  coeff : reg d .r14 = coefficientPtr m0 t + 16#64
  acc : AccRegs (accOf m0 t) d
  lt : t < lenOf m0

structure Done (m0 d : MachineData) : Prop where
  fr : NFrame m0 d
  out : OutPtr m0 d
  acc : AccRegs (accOf m0 (lenOf m0)) d

end

set_option Elab.async false

sym_block run_b48 := exec b48 t48S
sym_block run_b49 := exec b49 ts
sym_block run_b50 := exec b50 ts
sym_block run_b51 := exec b51 ts

public section

/-- The only writes of each calling block are the return slot and the term's scalar spills. -/
def lowCall (S : SState) (max : Nat) : Prop :=
  S.reg .rsp = some (.ptr 0 0) ∧
    ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ max

theorem b48_call : lowCall (after b48 t48S) 24 := by unfold lowCall; native_decide
theorem b49_call : lowCall (after b49 ts) 32 := by unfold lowCall; native_decide
theorem b50_call : lowCall (after b50 ts) 16 := by unfold lowCall; native_decide

theorem b51_keeps : keepsRegs ts (after b51 ts) (freeRegs slots) = true ∧ (after b51 ts).mem = [] := by
  native_decide

variable [Host] {m0 : MachineData} {k : Nat}

/-- The result of any scalar call in the accumulation loop. Positions in the frame that the
calling block did not touch, and the block's newly written positions, remain valid. -/
theorem scalarStep (hp : Placed code k) (hkmul : Spec (Labels.label scalarLabel) KmulPre KmulPost)
    (hpre : NovelEvalPre m0) {d : MachineState} {ds : List Directive} {o next : Nat}
    (hd : ds.IsInfixAt code o) (hne : ds ≠ []) (hn : o + ds.length = next)
    {rs : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {T S : SState} (hr : exec ds T = some (S, .call scalarLabel))
    (hf : NFrame m0 d.data) (hpc : d.pc = Host.addrOf (k + o)) (hm : Match (envS m0 d.data F rs vars ret) T d.data)
    (hwf : (envS m0 d.data F rs vars ret).WF)
    (hret : ret = (Host.addrOf (k + next)).toBitVec) {l : Nat} (hl : l ≤ 384) (hc : lowCall S l)
    {Q : MachineState → Prop}
    (cont : ∀ (mc : MachineData) (d' : MachineState), d'.pc = Host.addrOf (k + next) →
      Match (envS m0 d.data F rs vars ret) S mc → NFrame m0 d'.data →
      KmulPost mc d'.data →
      (∀ {off : Nat} {bs : List UInt8}, off + bs.length ≤ F + 8 →
        NativeRustcVm.BytesAt mc.dmem (fbOf m0 + BitVec.ofNat 64 off) bs →
        NativeRustcVm.BytesAt d'.data.dmem (fbOf m0 + BitVec.ofNat 64 off) bs) →
      (∀ {off : Nat} {bs : List UInt8}, l ≤ off → off + bs.length ≤ F + 8 →
        NativeRustcVm.BytesAt d.data.dmem (fbOf m0 + BitVec.ofNat 64 off) bs →
        NativeRustcVm.BytesAt d'.data.dmem (fbOf m0 + BitVec.ofNat 64 off) bs) →
      Eventually (step1 Host.exe) Q d') : Eventually (step1 Host.exe) Q d := by
  have hS := hpre.1
  have hle : F + kmulStack ≤ N := by native_decide
  refine exec_at (hd.trans hp.1 hne) hr hwf (fun _ _ ↦ by rwa [Nat.add_assoc, hn]) hpc hm fun mc hm' hpc' ↦ ?_
  have hs : rspOf mc.data = stackBelow m0 F := rsp_call hm' hc.1
  have hk : Kept m0.dmem mc.data.dmem := fun p hp ↦ hm'.kept hwf p (hf.kept p hp)
  have hkeep : keepsRegs T S (freeRegs slots) = true := by rw [freeRegs_nil]; rfl
  refine Frame.call hkmul hf hS hle (L := 384) (by native_decide) slots_ok out_nil hwf hm hm' hpc'
    hkeep hc.1 (fun w hw ↦ ⟨(hc.2 w hw).1, (hc.2 w hw).2.trans hl⟩)
    (stackOk_callee hS hk hs hle) (fun d' hq ↦ ⟨hq.2.2, fun p hp ↦ hq.2.1 p fun h ↦ hp (.inr (.inr h))⟩)
    fun d' hd' hfr' hq ↦ ?_
  refine cont mc.data d' ?_ hm' hfr' hq
    (fun hlen ↦ bytesAt_callee hS hs hle hq.2.1 hlen)
    (fun hlo hlen h ↦ bytesAt_callee hS hs hle hq.2.1 hlen
      (bytesAt_block hm' hwf rfl hlen (fun w hw ↦ ⟨(hc.2 w hw).1, .inl ((hc.2 w hw).2.trans hlo)⟩) h))
  simpa only [Nat.add_assoc, hn] using hd'

/-- The coefficient loop does not write the input arrays, even when they alias the result. -/
theorem readCoeff (hpre : NovelEvalPre m0) {d : MachineData} (hf : NFrame m0 d) {t : Nat}
    (ht : t < cnt m0) {o : Nat} (ho : o + 8 ≤ 24) :
    wordOf d.dmem (coefficientPtr m0 t + BitVec.ofNat 64 o) =
      wordOf m0.dmem (coefficientPtr m0 t + BitVec.ofNat 64 o) := by
  apply NativeRustcVm.wordOf_congr
  intro i hi
  have hh := hf.get?_arg hpre.1 hpre.2.1 (fun _ hr ↦ absurd hr List.not_mem_nil)
  rw [addr_add, addr_add]
  exact hh _ (by unfold cnt at ht; omega)

omit [Host] in
theorem basisBytes {d : MachineData} (hb : BasisAt m0 d) {t : Nat} (ht : t < (basisOf m0 (wn m0)).size) :
    WordAt d.dmem (fbOf m0 + BitVec.ofNat 64 (128 + 8 * t)) (basisOf m0 (wn m0))[t] := by
  have h := NativeRustcVm.WordsAt.getElem hb (i := t) (by simpa using ht)
  simpa only [addr_add, Array.getElem_toList] using h

omit [Host] in
theorem basisByteLen (m0 : MachineData) :
    ((basisOf m0 (wn m0)).toList.flatMap NativeRustcVm.wordBytes).length =
      8 * (basisOf m0 (wn m0)).size := by
  rw [NativeRustcVm.length_wordsBytes, Array.length_toList]

set_option maxHeartbeats 1500000 in
theorem sumTurn (hp : Placed code k) (hkmul : Spec (Labels.label scalarLabel) KmulPre KmulPost)
    (hpre : NovelEvalPre m0) (hn : (basisOf m0 (wn m0)).size ≤ 32) {d : MachineState} {t : Nat}
    (hpc : d.pc = Host.addrOf (k + b48Offset)) (h : LoopInv m0 t d.data) :
    Eventually (step1 Host.exe) (fun s ↦
      (s.pc = Host.addrOf (k + b48Offset) ∧ LoopInv m0 (t + 1) s.data) ∨
        (s.pc = Host.addrOf (k + b52Offset) ∧ Done m0 s.data)) d := by
  have hF : F ≤ N := by native_decide
  have hS := hpre.1
  have hlt := h.lt
  have hlen : lenOf m0 ≤ (basisOf m0 (wn m0)).size ∧ lenOf m0 ≤ cnt m0 :=
    ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩
  have htb : t < (basisOf m0 (wn m0)).size := by omega
  have htc : t < (csOf m0).size := by rw [csOf_size]; omega
  let b := (basisOf m0 (wn m0))[t]'htb
  let c := (csOf m0)[t]'htc
  let e := EW.scale b c
  have hc : c = NativeRustcVm.ewOf m0.dmem (coefficientPtr m0 t) := csOf_get m0 htc
  have hacc : accOf m0 (t + 1) = accOf m0 t + e := accOf_succ m0 hlt
  have hL : WhirIn m0 (coefficientPtr m0 t) 24 N := WhirIn.sub hpre.2.1 (by unfold cnt at hlen; omega)
  let env := envS m0 d.data F [(coefficientPtr m0 t, 24)] (fun _ ↦ 0) (Host.addrOf (k + b49Offset)).toBitVec
  have hwf : env.WF := wf_two (Arrays.stackOk_mono hS hF) h.fr.kept (Readable.keep hL.1 h.fr.kept)
    (Arrays.apart_symm (apart_frame' hS hF hL.2))
  have hm : Match env t48S d.data := by
    unfold env t48S
    exact match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.fr.rsp, h.coeff, trivial⟩ trivial ⟨by
      change (reg d.data .rbx).toNat < 32
      rw [h.index, BitVec.toNat_ofNat]; omega, trivial⟩ trivial
  have hcr {o : Nat} (ho : o + 8 ≤ 24) : env.load 1 o 8 =
      (wordOf m0.dmem (coefficientPtr m0 t + BitVec.ofNat 64 o)).toBitVec := by
    rw [load8_eq]
    exact congrArg UInt64.toBitVec (readCoeff hpre h.fr (by omega) ho)
  have hbr : basisRead.eval env = b.toBitVec := by
    change env.load 0 (128 + (BinOp.apply .mul .W64 (reg d.data .rbx) (8#64)).toNat) 8 = _
    rw [mul64, h.index, ← BitVec.ofNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), load8_eq]
    rw [Nat.mul_comm t 8]
    exact congrArg UInt64.toBitVec (NativeRustcVm.wordOf_of_wordAt (basisBytes h.basis htb))
  refine scalarStep hp hkmul hpre b48_in_code (by native_decide) (by native_decide) run_b48 h.fr hpc
    hm hwf rfl (by native_decide) (after_eq run_b48 ▸ b48_call) fun mc d1 hpc1 hm1 hf1 hq1 hk1 hp1 ↦ ?_
  have a1 : reg d1.data .rax = e.c0.toBitVec := by
    rw [hq1.1, show reg mc .rdi = basisRead.eval env from hm1.regs .rdi _ rfl,
      show reg mc .rsi = env.load 1 0 8 from hm1.regs .rsi _ rfl, hbr, hcr (o := 0) (by native_decide)]
    change (kmul b (wordOf m0.dmem (coefficientPtr m0 t + 0#64))).toBitVec = (kmul b c.c0).toBitVec
    rw [BitVec.add_zero, hc]; rfl
  have hb1 : reg d1.data .r12 = b.toBitVec := (hq1.2.2.1 _ rfl).trans ((hm1.regs .r12 _ rfl).trans hbr)
  have hindex1 : reg d1.data .rbx = BitVec.ofNat 64 (t + 1) := by
    rw [show reg d1.data .rbx = reg mc .rbx from hq1.2.2.1 .rbx rfl,
      show reg mc .rbx = _ from hm1.regs .rbx _ rfl,
      eval_add, eval_reg, eval_lit]
    change reg d.data .rbx + 1#64 = _
    rw [h.index, ← BitVec.ofNat_add]
  have hcoef1 : reg d1.data .r14 = coefficientPtr m0 t + 16#64 :=
    (hq1.2.2.1 _ rfl).trans ((hm1.regs .r14 _ rfl).trans rfl)
  have ac1 : AccRegs (accOf m0 t) d1.data :=
    ⟨(hq1.2.2.1 _ rfl).trans ((hm1.regs .r15 _ rfl).trans h.acc.c0),
      (hq1.2.2.1 _ rfl).trans ((hm1.regs .r13 _ rfl).trans h.acc.c1),
      (hq1.2.2.1 _ rfl).trans ((hm1.regs .rbp _ rfl).trans h.acc.c2)⟩
  have hw1 : WordAt d1.data.dmem (fbOf m0 + BitVec.ofNat 64 8) c.c1 := by
    apply hk1 (by rw [NativeRustcVm.length_wordBytes]; native_decide)
    have he := wordAt_of_write hm1 (r := 0) (o := 8) rfl (by native_decide) (v := .load 1 8 8) (by native_decide)
    rw [eval_load, hcr (by native_decide), UInt64.ofBitVec_toBitVec] at he
    rw [show c.c1 = wordOf m0.dmem (coefficientPtr m0 t + 8#64) from congrArg EW.c1 hc]
    exact he
  have hw2 : WordAt d1.data.dmem (fbOf m0 + BitVec.ofNat 64 16) c.c2 := by
    apply hk1 (by rw [NativeRustcVm.length_wordBytes]; native_decide)
    have he := wordAt_of_write hm1 (r := 0) (o := 16) rfl (by native_decide) (v := .load 1 16 8) (by native_decide)
    rw [eval_load, hcr (by native_decide), UInt64.ofBitVec_toBitVec] at he
    have hc2 := congrArg EW.c2 hc
    change c.c2 = wordOf m0.dmem (coefficientPtr m0 t + 16#64) at hc2
    rw [hc2]
    exact he
  let env2 := frameEnv m0 d1.data F (fun _ ↦ 0) (Host.addrOf (k + b50Offset)).toBitVec
  refine scalarStep (next := b50Offset) hp hkmul hpre b49_in_code (by native_decide) (by native_decide) run_b49 hf1 hpc1
    (rs := []) (vars := fun _ ↦ 0) hf1.mid_match (hf1.wf hS hF) rfl (by native_decide) (after_eq run_b49 ▸ b49_call)
    fun mc2 d2 hpc2 hm2 hf2 hq2 hk2 hp2 ↦ ?_
  have a2 : reg d2.data .rax = e.c1.toBitVec := by
    rw [hq2.1, show reg mc2 .rdi = reg d1.data .r12 from hm2.regs .rdi _ rfl,
      show reg mc2 .rsi = env2.load 0 8 8 from hm2.regs .rsi _ rfl, hb1, load8_eq,
      show env2.base 0 = fbOf m0 from rfl, show env2.mem0 = d1.data.dmem from rfl,
      NativeRustcVm.wordOf_of_wordAt hw1]
    rfl
  have keep2 (r : Reg64) (hr : calleeSaved r = true) (hM : (after b49 ts).reg r = some (.reg r)) :
      reg d2.data r = reg d1.data r := (hq2.2.2.1 r hr).trans (hm2.regs r (.reg r) (after_eq run_b49 ▸ hM))
  have hpx : WordAt d2.data.dmem (fbOf m0 + BitVec.ofNat 64 24) e.c0 := by
    apply hk2 (by rw [NativeRustcVm.length_wordBytes]; native_decide)
    have he := wordAt_of_write hm2 (r := 0) (o := 24) rfl (by native_decide) (v := .reg .rax) (by native_decide)
    rw [eval_reg, show env2.regs .rax = _ from a1, UInt64.ofBitVec_toBitVec] at he
    exact he
  have hw2' : WordAt d2.data.dmem (fbOf m0 + BitVec.ofNat 64 16) c.c2 :=
    hk2 (by rw [NativeRustcVm.length_wordBytes]; native_decide)
      (bytesAt_block hm2 (hf1.wf hS hF) (r := 0) (sz := F + 8) rfl
        (by rw [NativeRustcVm.length_wordBytes]; native_decide)
        (by simp only [NativeRustcVm.length_wordBytes]; native_decide) hw2)
  let env3 := frameEnv m0 d2.data F (fun _ ↦ 0) (Host.addrOf (k + b51Offset)).toBitVec
  refine scalarStep (next := b51Offset) hp hkmul hpre b50_in_code (by native_decide) (by native_decide) run_b50 hf2 hpc2
    (rs := []) (vars := fun _ ↦ 0) hf2.mid_match (hf2.wf hS hF) rfl (by native_decide) (after_eq run_b50 ▸ b50_call)
    fun mc3 d3 hpc3 hm3 hf3 hq3 hk3 hp3 ↦ ?_
  have a3 : reg d3.data .rax = e.c2.toBitVec := by
    rw [hq3.1, show reg mc3 .rdi = reg d2.data .r12 from hm3.regs .rdi _ rfl,
      show reg mc3 .rsi = env3.load 0 16 8 from hm3.regs .rsi _ rfl, keep2 .r12 rfl rfl, hb1, load8_eq,
      show env3.base 0 = fbOf m0 from rfl, show env3.mem0 = d2.data.dmem from rfl,
      NativeRustcVm.wordOf_of_wordAt hw2']
    rfl
  have keep3 (r : Reg64) (hr : calleeSaved r = true) (hM : (after b50 ts).reg r = some (.reg r)) :
      reg d3.data r = reg d2.data r := (hq3.2.2.1 r hr).trans (hm3.regs r (.reg r) (after_eq run_b50 ▸ hM))
  have hp0 : WordAt d3.data.dmem (fbOf m0 + BitVec.ofNat 64 24) e.c0 :=
    hp3 (by native_decide) (by rw [NativeRustcVm.length_wordBytes]; native_decide) hpx
  have hp1' : WordAt d3.data.dmem (fbOf m0 + BitVec.ofNat 64 8) e.c1 := by
    apply hk3 (by rw [NativeRustcVm.length_wordBytes]; native_decide)
    have he := wordAt_of_write hm3 (r := 0) (o := 8) rfl (by native_decide) (v := .reg .rax) (by native_decide)
    rw [eval_reg, show env3.regs .rax = _ from a2, UInt64.ofBitVec_toBitVec] at he
    exact he
  have keep (off : Nat) {bs : List UInt8} (ho : 32 ≤ off) (hb : off + bs.length ≤ F + 8)
      (hs : NativeRustcVm.BytesAt d.data.dmem (fbOf m0 + BitVec.ofNat 64 off) bs) :
      NativeRustcVm.BytesAt d3.data.dmem (fbOf m0 + BitVec.ofNat 64 off) bs :=
    hp3 (by omega) hb (hp2 ho hb (hp1 (by omega) hb hs))
  have hlen' : LenAt m0 d3.data := keep 32 (by native_decide) (by rw [NativeRustcVm.length_wordBytes]; native_decide) h.len
  have hout' : OutPtr m0 d3.data := keep 120 (by native_decide) (by rw [NativeRustcVm.length_wordBytes]; native_decide) h.out
  let env4 := frameEnv m0 d3.data F (fun _ ↦ 0) 0
  have hwf4 := hf3.wf (vars := fun _ ↦ 0) (ret := 0) hS hF
  refine exec_at (b51_in_code.trans hp.1 (by native_decide)) run_b51 hwf4 (by intro l hh; cases hh) hpc3
    hf3.mid_match fun d4 hm4 hpc4 ↦ ?_
  have hcert := after_eq run_b51 ▸ b51_keeps
  have hd4 : d4.data.dmem = d3.data.dmem := hm4.dmem_eq hwf4 hcert.2
  have hf4 := hf3.of_block hf3.mid_match hm4 hwf4 rfl hcert.1
  have hr0 := (keep3 .r15 rfl rfl).trans ((keep2 .r15 rfl rfl).trans ac1.c0)
  have hr1 := (keep3 .r13 rfl rfl).trans ((keep2 .r13 rfl rfl).trans ac1.c1)
  have hr2 := (keep3 .rbp rfl rfl).trans ((keep2 .rbp rfl rfl).trans ac1.c2)
  have hA : AccRegs (accOf m0 (t + 1)) d4.data := by
    rw [hacc]
    refine ⟨?_, ?_, ?_⟩
    · rw [show reg d4.data .r15 = _ from hm4.regs .r15 _ rfl, Arrays.eval_xor, eval_reg, eval_load,
        show env4.regs .r15 = _ from hr0, load8_eq, show env4.base 0 = fbOf m0 from rfl,
        show env4.mem0 = d3.data.dmem from rfl, NativeRustcVm.wordOf_of_wordAt hp0]; rfl
    · rw [show reg d4.data .r13 = _ from hm4.regs .r13 _ rfl, Arrays.eval_xor, eval_reg, eval_load,
        show env4.regs .r13 = _ from hr1, load8_eq, show env4.base 0 = fbOf m0 from rfl,
        show env4.mem0 = d3.data.dmem from rfl, NativeRustcVm.wordOf_of_wordAt hp1']; rfl
    · rw [show reg d4.data .rbp = _ from hm4.regs .rbp _ rfl, Arrays.eval_xor, eval_reg, eval_reg,
        show env4.regs .rbp = _ from hr2, show env4.regs .rax = _ from a3]; rfl
  have hx := (keep3 .rbx rfl rfl).trans ((keep2 .rbx rfl rfl).trans hindex1)
  have hlim : env4.load 0 32 8 = BitVec.ofNat 64 (lenOf m0) := by
    rw [load8_eq, show env4.base 0 = fbOf m0 from rfl, show env4.mem0 = d3.data.dmem from rfl,
      NativeRustcVm.wordOf_of_wordAt hlen']; rfl
  have hcmp : (SBool.not (.cmp .eq .W64 (.load 0 32 8) (.reg .rbx))).eval env4 =
      decide (t + 1 ≠ lenOf m0) := by
    rw [eval_not, eval_cmp_eq, eval_load, eval_reg, hlim, show env4.regs .rbx = _ from hx,
      bv_beq_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    by_cases h : t + 1 = lenOf m0 <;> simp [h, Ne.symm]
  simp only [PcOk] at hpc4
  rw [hcmp] at hpc4
  by_cases hlast : t + 1 = lenOf m0
  · have hpc4' : d4.pc = Host.addrOf (k + b52Offset) := by
      simpa [hlast, Nat.add_assoc, show b51Offset + b51.length = b52Offset by native_decide] using hpc4
    exact .done _ (.inr ⟨hpc4', hf4, by unfold OutPtr at *; rwa [hd4], hlast ▸ hA⟩)
  · have hpc4' : d4.pc = Host.addrOf (k + b48Offset) :=
      (by simpa [hlast] using hpc4 : d4.pc = Labels.label label_17).trans (hp.label label_17_at)
    have hb' : BasisAt m0 d3.data := keep 128 (by native_decide)
      (by rw [basisByteLen m0]; change 128 + 8 * (basisOf m0 (wn m0)).size ≤ 440; omega) h.basis
    have hr14 := (keep3 .r14 rfl rfl).trans ((keep2 .r14 rfl rfl).trans hcoef1)
    refine .done _ (.inl ⟨hpc4', hf4, by unfold OutPtr at *; rwa [hd4],
      by unfold BasisAt at *; rwa [hd4], by unfold LenAt at *; rwa [hd4],
      (Match.reg_eq hf3.mid_match hm4 rfl rfl).trans hx, ?_, hA, by omega⟩)
    rw [show reg d4.data .r14 = _ from hm4.regs .r14 _ rfl, eval_add, eval_reg, eval_lit,
      show env4.regs .r14 = _ from hr14]
    simp only [coefficientPtr, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]
    ac_rfl

end

end NativeRustcVmX64.Whir.NovelEval
