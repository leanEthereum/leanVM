module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.MleEval.Ret
public import ProverX64V3Clmul.Mle.FoldLadder.Proof

/-!
# `mle_eval` with no coordinate (x86-64)

`|point| = 0`, so the table has one word `t`: at `L43` (56, `wA`) `t` and two zero words are
stored at the result, the pops and `ret`. The value is `ofK t`, the multilinear of a one-word
table at the empty point (`mleValue_nil'`); the run writes the stack and the result only
(`post_plain`).

`Goal`: the end of a run of `mle_eval` from `m0`: back with `MleEvalParPost`, or at a stop.
-/

namespace ProverX64V3Clmul.Mle.MleEval

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime
  ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
  ProverX64V3Clmul.Field.MultilinearMleEval
open ProverAsm.Contract.Commit.MleEvalPar (MleEvalPre MleEvalParPost mleRegions mleValue)
open ProverX64V3Clmul.Mle.FoldLadder (pushedAt)
open ProverX64V3Clmul.Mle.FillTab (inTaskTlsIndex inTaskDtpoff)
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)

@[expose] public section

/-- The end of a run of `mle_eval` from `m0`: back with `MleEvalParPost`, or at a stop. -/
def Goal [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (table : List K) (point : List E) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    MleEvalParPost rt S σ T pool wp cell (addrOf inTaskDtpoff) sc table point m0 st.data) ∨ AtStop st

/-- The table zero-padded to `2^|point|` words. -/
def padA (table : List K) (n : Nat) : Array K := Array.ofFn (n := 2 ^ n) fun i ↦ table.getD i.val 0

end

public section

/-- **`mle_eval_par`'s value is `mle_eval`'s model** on the padded table. -/
theorem mleValue_eq (table : List K) (point : List E) :
    mleValue table point = ProverAsm.Mle.mleEval 0 (padA table point.length) point :=
  (ProverAsm.Mle.mleEval_eq 0 _ point (by simp)).symm

theorem padA_getD (table : List K) (n i : Nat) (hi : i < 2 ^ n) :
    (padA table n).getD i 0 = table.getD i 0 := by
  simp [padA, Array.getD, hi]

/-- With no coordinate, the value is the first word. -/
theorem mleValue_nil' (table : List K) : mleValue table [] = ofK (table.getD 0 0) := by
  rw [mleValue_eq]
  show ofK ((padA table 0).getD 0 0) = _
  rw [padA_getD _ _ _ (by decide)]

theorem ofE_ofK (t : K) : ProverAsm.Mle.F192.ofE (ofK t) = ⟨t.lane.toBitVec, 0, 0⟩ := rfl

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {table : List K} {point : List E} {m0 : MachineData}

/-- **No coordinate**: from `L43`, the value `table[0]` at the result and `ret`. -/
theorem pathA (hp : Placed code k) (hS : 160 ≤ S)
    (hpre : MleEvalPre rt S σ T pool wp cell (addrOf inTaskTlsIndex) (addrOf inTaskDtpoff) sc table point m0)
    {st : MachineState} (H : AtHead k m0 56 st) (hn0 : (reg m0 .r8).toNat = 0) :
    Eventually (step1 Host.exe) (Goal rt S σ T pool wp cell sc table point m0) st := by
  have hpre' := hpre
  obtain ⟨hdf0, -, hrt, -, htab, hlen, -, hpl, -, hmo, -, -, -, hrg, -, -, -, -, -, -, -, -⟩ := hpre'
  have hst : StackOk m0 S := hrt.1
  have hst160 : StackOk m0 160 := ⟨by have := hst.1; omega, hst.2.1, fun i hi ↦ by
    have := hst.2.2 (S - 160 + i) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 160 + i) =
      rspOf m0 - BitVec.ofNat 64 160 + BitVec.ofNat 64 i by bv_omega] at this⟩
  have hfnw : NoWrap (fb m0) 168 := ProverX64V3Clmul.Calib.frame_noWrap hst160
  have hfnw' : (fb m0).toNat + 168 ≤ 2 ^ 64 := hfnw
  have hfbN : (fb m0).toNat = (rspOf m0).toNat - 160 :=
    ProverX64V3Clmul.Calib.stackBelow_toNat hst160.1
  have hfbN' : (stackBelow m0 160).toNat = (rspOf m0).toNat - 160 := hfbN
  have hS0 : S ≤ (rspOf m0).toNat := hst.1
  have hR8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hst.2.1
  have hsb : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S :=
    ProverX64V3Clmul.Mle.EqTabSer.toNat_sub_of hS0
  -- The table has one word.
  have hl1 : table.length = 1 := by
    have := H.len
    rw [hn0, hlen] at this
    simpa using this
  set rs := mleRegions m0 table.length point.length ++ [(sc.tbs 0 + addrOf inTaskDtpoff, 1)] ++
    tlsIndexRegions [addrOf inTaskTlsIndex] ++
    (tableRegions oodTables ++ vtableRegions (dispatchVtables fillEqVtables)) with hrs
  have hrdi : (reg m0 .rdi, 24) ∈ rs := by simp [hrs, mleRegions]
  have htbl : (reg m0 .rsi, 8) ∈ rs := by simp [hrs, mleRegions, hl1]
  have hRg : Regions σ m0 S rs := hrg
  obtain ⟨⟨hrnw, hrap⟩, hrown, hrgot⟩ := hRg.1 _ hrdi
  obtain ⟨⟨htnw, htap⟩, -, -⟩ := hRg.1 _ htbl
  simp only at hrnw hrap hrown hrgot htnw htap
  have hP := hpre.parts
  have hrnw' : (reg m0 .rdi).toNat + 24 ≤ 2 ^ 64 := hrnw
  have htnw' : (reg m0 .rsi).toNat + 8 ≤ 2 ^ 64 := htnw
  -- The frame is apart from the result and the table (both off the stack).
  have hapF : ∀ {a : BitVec 64} {n : Nat}, Apart a n (rspOf m0 - BitVec.ofNat 64 S) (S + 8) →
      Apart (fb m0) 168 a n := fun {a n} h ↦ by
    unfold Apart at h ⊢; rw [hsb] at h; rw [hfbN]; omega
  have hapRT : Apart (reg m0 .rdi) 24 (reg m0 .rsi) 8 :=
    ProverX64V3Clmul.Field.Powers.apart_of_ne (by decide) (by decide) hrnw fun i hi j hj he ↦
      hP.region_apart hrdi htbl (fun e ↦ by cases congrArg Prod.snd e)
        (FillTab.inRange_add_of_lt hi) (he ▸ FillTab.inRange_add_of_lt hj)
  set d := st.data with hd
  -- The entry's memory on the table and the result.
  have hagT : ∀ i < 8, d.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 i) = m0.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 i) :=
    fun i hi ↦ H.same _ fun hin ↦ by
      have := hapF htap
      unfold Apart at this
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), ProverX64V3Clmul.Mle.EqTabSer.toNat_add (by omega)] at hin
      omega
  have hw0 : WordAt m0.dmem (reg m0 .rsi + BitVec.ofNat 64 (8 * 0)) 8 (table.getD 0 0).lane.toNat :=
    ksAt_word htab (by omega)
  rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hw0
  let env : Env := { Env.ofMachine d [(fb m0, 168), (reg m0 .rsi, 8), (reg m0 .rdi, 24)] (fun _ ↦ 0) 0 with
    roRegions := [1] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨fun i hi ↦ H.kept _ (hst160.2.2 i (by omega)), hfnw⟩,
      ⟨fun i hi ↦ by show (d.dmem.get? _).isSome; rw [hagT i hi]; exact hw0.1 i hi, htnw⟩,
      ⟨fun i hi ↦ H.kept _ (hmo i hi), hrnw⟩, trivial⟩ fun q q' b b' n n' hq hne h1 h2 ↦ ?_
    have hq2 := (List.getElem?_eq_some_iff.mp h1).1
    have hq2' := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at hq2 hq2'
    have hq' : q ≠ 1 := fun e ↦ hq (by simp [env, e])
    rcases (by omega : q = 0 ∨ q = 2) with rfl | rfl <;>
      rcases (by omega : q' = 0 ∨ q' = 1 ∨ q' = 2) with rfl | rfl | rfl <;>
      simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at h1 h2 <;>
      obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2
    · exact absurd rfl hne
    · exact hapF htap
    · exact hapF hrap
    · exact ProverX64V3Clmul.Mle.FoldLadder.Apart.symm' (hapF hrap)
    · exact hapRT
    · exact absurd rfl hne
  have hm : Match env aS d := by
    have h0 := match_ofMachine_ro (m := d) (regions := [(fb m0, 168), (reg m0 .rsi, 8), (reg m0 .rdi, 24)])
      (vars := fun _ ↦ 0) (ret := 0) (ro := [1]) (sregions := [168, 8, 24])
      (known := [(.rsp, .ptr 0 8), (.r12, .ptr 1 0), (.rdi, .ptr 2 0)]) (labels := []) (bounds := [])
      (aliases := []) ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ trivial trivial trivial
    · exact h0
    · show reg d .rsp = fb m0 + BitVec.ofInt 64 8
      rw [H.rsp]; rfl
    · show reg d .r12 = reg m0 .rsi + BitVec.ofInt 64 0
      rw [H.r12, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · show reg d .rdi = reg m0 .rdi + BitVec.ofInt 64 0
      rw [H.regs .rdi (by simp), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨hmem, hsp, hpop⟩ := a_out
  refine walk_then hp wA hwf (by simp [AllOf, Stop.RetOk]) H.pc hm ⟨fun st' h ↦ ?_, trivial⟩
  obtain ⟨hm', -, hpc'⟩ := h
  set m' := st'.data with hm'def
  have hreg : ∀ r v, wA.S0.reg r = some v → reg m' r = v.eval env := fun r v hv ↦ hm'.regs r v hv
  -- The walk writes only the result.
  have hs' : SameOutside d.dmem m'.dmem (InRange (reg m0 .rdi) 24) := fun q hq ↦
    hm'.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq (by
      rw [hmem] at hw
      obtain ⟨hr, hwn⟩ := aWrites_in w hw
      rw [hr] at hb
      simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
      omega)
  have hk' : Kept m0.dmem m'.dmem := fun q h ↦ hm'.kept_ro hwf q (H.kept q h)
  have hso : SameOutside m0.dmem m'.dmem (fun q ↦ scratch m0 S q ∨ InRange (reg m0 .rdi) 24 q) :=
    fun q hq ↦ (hs' q fun h ↦ hq (.inr h)).trans (H.same q fun h ↦ hq (.inl (by
      unfold scratch
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsb]; omega), hsb]
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hfbN] at h
      omega)))
  -- The callee-saved registers, popped.
  have hpush : ∀ j < 6, reg m' (pushedAt j) = reg m0 (pushedAt j) := fun j hj ↦ by
    rw [hreg _ _ (hpop j hj)]
    show env.load 0 (112 + 8 * j) 8 = _
    rw [EqEval.load_of_wordAt' (H.push j hj), EqEval.ofNat_toNat_eq]
  have hsv : Saved m0 m' := ⟨fun q hq ↦ by
    cases q <;> simp [calleeSaved] at hq
    · exact hpush 0 (by omega)
    · exact hpush 5 (by omega)
    · exact hpush 1 (by omega)
    · exact hpush 2 (by omega)
    · exact hpush 3 (by omega)
    · exact hpush 4 (by omega), hk'⟩
  have hret : ∀ j < 8, d.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) := fun j hj ↦ H.same _ fun hin ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hfbN,
      ProverX64V3Clmul.Mle.EqTabSer.toNat_add (by omega)] at hin
    omega
  -- The result's words.
  have hword : ∀ o (v : Sym), o + 8 ≤ 24 → (∀ t < 8, findWrite 2 (o + t) aWrites = some (v, t)) →
      WordAt m'.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 (v.eval env).toNat := fun o v ho hf ↦
    FillDbl.wordAt_of_find (q := 2) hm' rfl ho fun t ht ↦ by rw [hmem]; exact hf t ht
  have e0 := hword 0 _ (by omega) fun t ht ↦ (aWrites_find t ht).1
  have e1 := hword 8 _ (by omega) fun t ht ↦ (aWrites_find t ht).2.1
  have e2 := hword 16 _ (by omega) fun t ht ↦ (aWrites_find t ht).2.2
  have hv0 : (Sym.load 1 0 8).eval env = (table.getD 0 0).lane.toBitVec := by
    show env.load 1 0 8 = _
    have hw0' : WordAt env.mem0 (env.base 1 + BitVec.ofNat 64 0) 8 (table.getD 0 0).lane.toNat := by
      show WordAt d.dmem (reg m0 .rsi + BitVec.ofNat 64 0) 8 _
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hw0.of_agree fun i hi ↦ hagT i hi
    rw [EqEval.load_of_wordAt' hw0']
    simp
  have hE : EAt m'.dmem (reg m0 .rdi) (ofK (table.getD 0 0)) := by
    unfold EAt
    rw [ofE_ofK]
    refine ⟨?_, ?_, ?_⟩
    · have := e0
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hv0] at this
      exact this
    · exact e1
    · exact e2
  have hval : BytesAt m'.dmem (reg m0 .rdi) (mleValue table point).toBytes := by
    rw [List.eq_nil_of_length_eq_zero (show point.length = 0 by rw [← hpl, hn0]), mleValue_nil']
    exact bytes_of_eAt hrnw hE
  have hf : ProverX64V3Clmul.KeccakGkr.Frame rt σ σ (fun q ↦ scratch m0 S q ∨ InRange (reg m0 .rdi) 24 q)
      (fun _ ↦ False) m0 m' := by
    obtain ⟨-, hinv, hla, hsc, hgs, hgo⟩ := hrt
    refine EqTab.frame_of_rtAt ⟨hinv, hla, hgs⟩ hk' hso (fun q hq ↦ ?_) fun l hl i hi hq ↦ ?_
    · rcases hq with hq | hq
      · exact hsc q (FillTab.scratchRet_of_scratch hq)
      · obtain ⟨j, hj, rfl⟩ := EqTabSer.eq_add_of_inRange hq
        exact hrown j hj
    · rcases hq with hq | hq
      · exact hgo l hl i hi (FillTab.scratchRet_of_scratch hq)
      · exact hrgot l hl i hi hq
  refine .done _ (.inl ⟨?_, ?_, post_plain hpre hf rfl hsv (hm'.df.trans (H.df.trans hdf0)) hval⟩)
  · rw [hpc']
    exact ProverX64V3Clmul.Calib.load_ret (rest := [(reg m0 .rsi, 8), (reg m0 .rdi, 24)]) hst160 hret
  · show reg m' .rsp = _
    rw [hreg _ _ hsp]
    exact ProverX64V3Clmul.Calib.frame_rsp (m0 := m0) (m := d)
      (rest := [(reg m0 .rsi, 8), (reg m0 .rdi, 24)]) 160 8

end

end ProverX64V3Clmul.Mle.MleEval
