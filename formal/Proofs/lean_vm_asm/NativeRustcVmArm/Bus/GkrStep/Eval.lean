module

public import Bridge.NativeRustcVmArm.Code.Vm.MultilinearEvalByOfMultilinearEval.Names
public import NativeRustcVmArm.Bus.GkrStep.Tail
public import NativeRustcVmArm.Field.EWMem

/-! Indirect multilinear calls use the frame's common result word. Output blocks affect only a
certified window of the caller's GKR state. -/

namespace NativeRustcVmArm.Bus.GkrStep

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.GkrStep
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVmArm.Bus.Gkr
open NativeRustcVm (EWAt EWsAt WordAt)

set_option linter.concreteInstances false

public section

abbrev MleSpec [Host] := Spec
  (Labels.label NativeRustcVmArm.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
  MleOfMultilinearEvalPre MleOfMultilinearEvalPost

variable [Labels] {a : NativeRustcVm.Region} {s0 : TState} {g0 : GkrStateW} {m0 : MachineData}

theorem dst_in (h : GkrStepPre a s0 g0 m0) {o n : Nat} (ho : o + n ≤ 1592) {q : BitVec 64}
    (hq : InRange (dst m0 o) n q) : InRange m0.regs.X2.toBitVec gkrStateBytes q :=
  NativeRustcVm.InRange.of_sub hq (pre_gk h).2.1 ho

/-- A write to a window of the GKR state preserves the caller's stack and the transcript. -/
theorem out_step (h : GkrStepPre a s0 g0 m0) {m m' : MachineData} {o n : Nat} (hf : SFr m0 m)
    (ho : o + n ≤ 1592) (hsp : m'.regs.SP = m.regs.SP) (hk : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem (InRange (dst m0 o) n)) :
    SFr m0 m' ∧ (∀ s, TStateAt m.dmem m0.regs.X0.toBitVec a s → TStateAt m'.dmem m0.regs.X0.toBitVec a s) := by
  refine ⟨hf.step hsp nofun hk hs (fun q hq ↦ .inr (.inr (dst_in h ho hq))) ?_,
    fun _ ht ↦ ht.frame hk (fun _ hq ↦ p_apart h (dst_in h ho hq)) hs⟩
  intro p hp j hj hq
  rw [NativeRustcVm.addr_add_add] at hq
  exact outs_not_frame h _ (.inr (dst_in h ho hq))
    (NativeRustcVm.inRange_add (by have := slots_le p hp; omega) (by native_decide))

/-- The modeled bytes in the frame are untouched by a GKR-state write. -/
theorem out_keep_loc (h : GkrStepPre a s0 g0 m0) {d d' : DataMem} {o n j : Nat} {bs : List UInt8}
    (ho : o + n ≤ 1592) (hj : j + bs.length ≤ 2096) (hb : NativeRustcVm.BytesAt d (loc m0 j) bs)
    (hs : SameOutside d d' (InRange (dst m0 o) n)) : NativeRustcVm.BytesAt d' (loc m0 j) bs := by
  refine NativeRustcVm.BytesAt.of_sameOutside hb hs fun i hi hq ↦ ?_
  rw [add_loc] at hq
  exact outs_not_frame h _ (.inr (dst_in h ho hq)) (NativeRustcVm.inRange_add (by omega) (by native_decide))

/-- The modeled bytes in another window of the GKR state are untouched. -/
theorem out_keep (h : GkrStepPre a s0 g0 m0) {d d' : DataMem} {o n j : Nat} {bs : List UInt8}
    (ho : o + n ≤ 1592) (hj : j + bs.length ≤ 1592) (hd : j + bs.length ≤ o ∨ o + n ≤ j)
    (hb : NativeRustcVm.BytesAt d (dst m0 j) bs) (hs : SameOutside d d' (InRange (dst m0 o) n)) :
    NativeRustcVm.BytesAt d' (dst m0 j) bs := by
  have hn : m0.regs.X2.toBitVec.toNat + 1592 ≤ 2 ^ 64 := (pre_gk h).2.1
  refine NativeRustcVm.BytesAt.of_sameOutside hb hs fun i hi hq ↦ ?_
  rw [add_dst] at hq
  by_cases hn' : n = 0
  · simp [hn', InRange] at hq
  have hnw : NoWrap (dst m0 o) n := NativeRustcVm.NoWrap.sub (pre_gk h).2.1 ho
  rw [Sym.inRange_iff hnw, NativeRustcVm.toNat_add_ofNat (by omega), NativeRustcVm.toNat_add_ofNat (by omega)] at hq
  omega

omit [Labels] in
/-- A three-limb load from a known extension word. -/
theorem load_ew {e : Env} {r o : Nat} {x : EW}
    (hx : EWAt e.mem0 (e.base r + BitVec.ofNat 64 o) x) :
    e.load r o 8 = x.c0.toBitVec ∧ e.load r (o+8) 8 = x.c1.toBitVec ∧ e.load r (o+16) 8 = x.c2.toBitVec := by
  obtain ⟨h0,h1,h2⟩ := NativeRustcVm.ewAt_iff.mp hx
  exact ⟨Field.load_word h0, Field.load_word (by rw [← NativeRustcVm.addr_add_add]; exact h1),
    Field.load_word (by rw [← NativeRustcVm.addr_add_add]; exact h2)⟩

/-- The three stores of an extension word, with their concrete symbolic values. -/
theorem write_ew {e : Env} {S : SState} {m : MachineData} {r o n : Nat} {b : BitVec 64}
    {v0 v1 v2 : Sym} (hm : Match e S m) (hr : e.regions[r]? = some (b, n)) (ho : o + 24 ≤ n)
    (h0 : ∀ i < 8, findWrite r (o+i) S.mem = some (v0, i))
    (h1 : ∀ i < 8, findWrite r (o+8+i) S.mem = some (v1, i))
    (h2 : ∀ i < 8, findWrite r (o+16+i) S.mem = some (v2, i)) :
    EWAt m.dmem (b + BitVec.ofNat 64 o)
      ⟨UInt64.ofBitVec (v0.eval e), UInt64.ofBitVec (v1.eval e), UInt64.ofBitVec (v2.eval e)⟩ := by
  rw [NativeRustcVm.ewAt_iff, NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add]
  exact ⟨Bus.wordAt_write hm hr (by omega) h0,
    Bus.wordAt_write hm hr (by omega) h1, Bus.wordAt_write hm hr (by omega) h2⟩

/-- The blocks with the state pointer and its point payload in X20 and X24. -/
theorem match_out (h : GkrStepPre a s0 g0 m0) {m : MachineData} (hf : SFr m0 m)
    {n : Nat} (args : Args m0 n m) : Match (envP m0 m) frP m := by
  refine match_ofMachine ⟨rfl, (fun _ ↦ Bus.base_aligned h.1 N_ge rfl), rfl, nofun, trivial⟩
    ?_ ⟨?_, ?_, trivial⟩ trivial trivial trivial
  · change m.regs.SP.toBitVec = base m0 2096 + 0#64
    rw [BitVec.add_zero]; exact hf.sp
  · change (m.regs.getXReg .X20).toBitVec = m0.regs.X2.toBitVec + 0#64
    rw [args.state, BitVec.add_zero]
  · exact args.point

theorem Args.outBlock {m m' : MachineData} {S : SState} {n : Nat}
    (args : Args m0 n m) (hm : Match (envP m0 m) frP m) (hm' : Match (envP m0 m) S m')
    (hc : [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25].all (fun r ↦ S.reg r == frP.reg r) = true) :
    Args m0 n m' := by
  refine args.keep fun r hr ↦ ?_
  have he := beq_iff_eq.mp (List.all_eq_true.mp hc r hr)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Match.reg_eq hm hm' rfl he

end

public section
variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {g0 : GkrStateW} {m0 : MachineData}

/-- Execute a certified output block, accounting for its exact write window. -/
theorem run_out (h : GkrStepPre a s0 g0 m0) {m : MachineData} (hf : SFr m0 m)
    {sz : Nat} (args : Args m0 sz m) {D : List Directive} {j o n : Nat} {S : SState} {x : Exit}
    {R : MachineState → Prop} (hp : D.IsInfixAt Host.prog j) (hr : exec D frP = some (S,x))
    (hsp : S.sp = .ptr 0 0) (ho : o + n ≤ 1592)
    (hw : ∀ w ∈ S.mem, w.r = 1 ∧ o ≤ w.off ∧ w.off+w.n ≤ o+n)
    (cont : ∀ st, SFr m0 st.data → Match (envP m0 m) S st.data →
      SameOutside m.dmem st.data.dmem (InRange (dst m0 o) n) →
      (∀ s, TStateAt m.dmem m0.regs.X0.toBitVec a s → TStateAt st.data.dmem m0.regs.X0.toBitVec a s) →
      PcOk (envP m0 m) x (Host.addrOf (j + D.length)) st → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf j⟩ := by
  have wf := wf_p h hf
  have hm := match_out h hf args
  refine exec_then hp hr wf hm fun st hm' pc ↦ ?_
  have hsp' : st.data.regs.SP = m.regs.SP := Match.sp_eq hm hm' hsp
  have hs : SameOutside m.dmem st.data.dmem (InRange (dst m0 o) n) := by
    refine NativeRustcVm.SameOutside.mono (hm'.sameOutside wf) fun q ⟨w, hw', b, l, hb, h₁, h₂⟩ ↦ ?_
    obtain ⟨hr, hlo, hhi⟩ := hw w hw'
    rw [hr] at hb
    cases hb
    have hn : m0.regs.X2.toBitVec.toNat + 1592 ≤ 2 ^ 64 := (pre_gk h).2.1
    have hnw : NoWrap (dst m0 o) n := NativeRustcVm.NoWrap.sub (pre_gk h).2.1 ho
    rw [Sym.inRange_iff hnw, NativeRustcVm.toNat_add_ofNat (by omega)]
    omega
  obtain ⟨hf', ht⟩ := out_step h hf ho hsp' (hm'.kept wf) hs
  exact cont st hf' hm' hs ht pc

/-- `multilinear_eval` with the shared sret word and the supplied child and point slices. -/
theorem mle_call (h : GkrStepPre a s0 g0 m0) (hmle : MleSpec)
    {st : MachineState} {next : Int64} {R : MachineState → Prop} {o : Nat} (ho : o + 96 ≤ 1832)
    (hf : SFr m0 st.data)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.MultilinearEvalByOfMultilinearEval.entryLabel ∧ retOf st.data = next)
    {ch y : Array EW} (hch : EWsAt st.data.dmem (loc m0 o) ch.toList)
    (hy : EWsAt st.data.dmem (loc m0 1904) y.toList)
    (hcs : ch.size = 2 ^ m0.regs.X1.toNat) (hyz : y.size = m0.regs.X1.toNat)
    (h0 : st.data.regs.X0.toBitVec = loc m0 1952) (h1 : st.data.regs.X1 = st.data.regs.X3)
    (h2 : st.data.regs.X2.toBitVec = loc m0 o) (h3 : st.data.regs.X3.toNat = 2 ^ m0.regs.X1.toNat)
    (h4 : st.data.regs.X4.toBitVec = loc m0 1904) (h5 : st.data.regs.X5 = m0.regs.X1)
    (cont : ∀ m', SFr m0 m' → EWAt m'.dmem (loc m0 1952) (multilinearEval ch y) →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = st.data.regs.getXReg r) →
      LocalKept m0 st.data m' 1952 24 →
      (∀ s, TStateAt st.data.dmem m0.regs.X0.toBitVec a s → TStateAt m'.dmem m0.regs.X0.toBitVec a s) →
      (∀ j bs, j + bs.length ≤ 1592 → NativeRustcVm.BytesAt st.data.dmem (dst m0 j) bs →
        NativeRustcVm.BytesAt m'.dmem (dst m0 j) bs) →
      Eventually (step1 Host.exe) R ⟨m', next⟩) : Eventually (step1 Host.exe) R st := by
  have hn := arity_le h
  have hs := pre_step h
  have hstep : 24 * m0.regs.X1.toNat ≤ 48 := by omega
  have hsz : st.data.regs.X5.toNat ≤ 5 := by rw [h5]; omega
  have ho' : o + 24 * 2 ^ m0.regs.X1.toNat ≤ 1832 := by omega
  have hk : Readable st.data (loc m0 1952) 24 ∧ OffStack st.data (loc m0 1952) 24 mleStack :=
    wk h hf le_mle (by native_decide)
  have hl := wk h hf le_mle (o := o) (n := 24 * 2 ^ m0.regs.X1.toNat) (by omega)
  have hy' := wk h hf le_mle (o := 1904) (n := 24 * m0.regs.X1.toNat) (by omega)
  refine local_call h le_mle (o := 1952) (n := 24) (by native_decide) hmle hf hpc ?_ ?_ ?_
  · refine ⟨hf.stackOk h.1 rfl le_mle, h1, hsz, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [SliceOk, h2, h3] using hl
    · simpa only [SliceOk, h4, h5] using hy'
    · rw [h0]; exact hk.1
    · rw [h0]; exact hk.2
    · rw [h0, h2, h3]; exact loc_apart h (by native_decide) (by omega) (Or.inr (by omega))
    · rw [h0, h4, h5]; exact loc_apart h (by native_decide) (by omega) (Or.inr (by omega))
  · intro m' hq
    simpa only [h0] using hq.2
  · intro m' hf' hq hr hkeep ht
    have hv := hq.1
    rw [h0, slice_loc hch h2 (h3.trans hcs.symm), slice_loc hy h4 (by rw [h5, hyz])] at hv
    refine cont m' hf' hv hr hkeep ht fun j bs hb hw ↦ ?_
    refine NativeRustcVm.BytesAt.of_sameOutside hw hq.2.1 fun i hi hq' ↦ ?_
    rw [add_dst] at hq'
    have hdst : InRange m0.regs.X2.toBitVec gkrStateBytes (dst m0 (j+i)) :=
      NativeRustcVm.inRange_add (show j+i < 1592 by omega) (by native_decide)
    rw [h0] at hq'
    rcases hq' with hq' | hq'
    · exact outs_not_frame h _ (.inr hdst) (loc_in h (by native_decide) hq')
    · have ha := at_ h hf
      have hok := (ctx h).outOk_sub ha le_mle (pre_gk h)
      exact Tables.not_callee (Tables.callee_noWrap (ctx h) ha le_mle) hok.2.1 hok.2.2.2.2.1 hq' hdst

end
end NativeRustcVmArm.Bus.GkrStep
