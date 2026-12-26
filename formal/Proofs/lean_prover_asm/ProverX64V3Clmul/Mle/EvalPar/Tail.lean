module

public import ProverX64V3Clmul.Mle.EvalPar.Comb
public import ProverX64V3Clmul.Mle.FillTab.Model
public import ProverX64V3Clmul.Mle.MleEval.Pre
public meta import ProverX64V3Clmul.Mle.EvalPar.Exec

/-!
# `mle_eval_par`'s tail (x86-64)

From the dispatch's end (directive 340, `AtDone`), whichever path ran the rows: `IN_TASK` cleared
and the slots combined (`comb_spec`), `free(slots)` with the value saved in the frame, the value
written to the result, `free(high)`, `free(low)`, the pops and `ret` (`tail_spec`), to `TailPost`:
the run's state (`Mid`) at the return, no block newly live but the scratches' lines, the
callee-saved registers and mapped memory kept, the value at the result.

`AtDone` holds the run's state of the memory `dz` that the machine's agrees with but at `IN_TASK`
(still set), the frame's words, the three blocks, and the slots' combine storing `mle_eval_par`'s
value (`val`).
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverX64V3Clmul.Runtime
open ProverAsm.Runtime hiding Disp
open ProverAsm.Contract.Commit.MleEvalPar (mleValue)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt Area Born Gf)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add eq_add_of_inRange)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)
open ProverX64V3Clmul.Field.MultilinearMleEvalPar (code)

@[expose] public section

/-- The frame's words the tail reads: the slots' count `T` and bytes `128 T`, `high`'s capacity and pointer, the
result, `low`'s capacity and pointer. -/
def doneWords (m0 : MachineData) (pt : List E) (p hi : BitVec 64) (T : Nat) : List (BitVec 64 × Nat) :=
  [(fb m0 + BitVec.ofNat 64 64, T), (fb m0 + BitVec.ofNat 64 96, 128 * T), (fb m0 + BitVec.ofNat 64 104, hOf pt),
    (fb m0 + BitVec.ofNat 64 112, hi.toNat), (fb m0 + BitVec.ofNat 64 152, (reg m0 .rdi).toNat),
    (fb m0 + BitVec.ofNat 64 160, w8Of pt), (fb m0 + BitVec.ofNat 64 168, p.toNat)]

/-- **At the dispatch's end** (directive 340): RSP `F`, R14 `IN_TASK`, RBX `T`, R13 the slots; the
machine's memory is `dz` but at `IN_TASK`; `dz` holds the run's state, the frame's words the tail reads, the three
blocks, and the slots' combine stores `mle_eval_par`'s value. -/
structure AtDone [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (m0 : MachineData) (σc : RtState)
    (linesc : Nat → BitVec 64 × Nat) (pt : List E) (table : List K) (p hi sl : BitVec 64) (dz : DataMem)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 340)
  rsp : rspOf st.data = fb m0 + 8#64
  df : st.data.df = false
  r14 : reg st.data .r14 = X.it
  rbx : reg st.data .rbx = BitVec.ofNat 64 X.T
  r13 : reg st.data .r13 = sl
  agree : ∀ q, q ≠ X.it → st.data.dmem.get? q = dz.get? q
  itMapped : (st.data.dmem.get? X.it).isSome
  T57 : X.T < 2 ^ 57
  mid : Mid rt S σ X lines m0 σc linesc { st.data with dmem := dz }
  words : ∀ w ∈ doneWords m0 pt p hi X.T, WordAt dz w.1 8 w.2
  low : Blk σ X lines m0 σc linesc p (192 * w8Of pt)
  high : Blk σ X lines m0 σc linesc hi (24 * hOf pt)
  slots : Blk σ X lines m0 σc linesc sl (128 * X.T)
  slLow : ∀ x, InRange p (192 * w8Of pt) x → ¬ InRange sl (128 * X.T) x
  slHigh : ∀ x, InRange hi (24 * hOf pt) x → ¬ InRange sl (128 * X.T) x
  lowHigh : ∀ x, InRange p (192 * w8Of pt) x → ¬ InRange hi (24 * hOf pt) x
  val : decE (accOf dz sl X.T) = mleValue table pt
  fresh : NewLiveIn σ σc X.T lines linesc [(p, 192 * w8Of pt), (hi, 24 * hOf pt), (sl, 128 * X.T)]

/-- **What the tail leaves**: the run's state at `m'`, no block newly live but the scratches'
lines, the callee-saved registers kept, the value at the result. -/
def TailPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (table : List K) (pt : List E) (m0 m' : MachineData) : Prop :=
  (∃ σ' lines', Mid rt S σ X lines m0 σ' lines' m' ∧ NewLiveIn σ σ' X.T lines lines' []) ∧
    (∀ r, calleeSaved r = true → m'.regs.get64 r = m0.regs.get64 r) ∧ m'.df = false ∧
    BytesAt m'.dmem (reg m0 .rdi) (mleValue table pt).toBytes

end

public section

/-- The tail's words are `goWords`'s, from offset `64` to `176`. -/
theorem doneWords_go {m0 : MachineData} {pt : List E} {p hi sl : BitVec 64} {T tl : Nat}
    {w : BitVec 64 × Nat} (hw : w ∈ doneWords m0 pt p hi T) :
    w ∈ goWords m0 pt p hi sl T tl ∧ ∃ o, 64 ≤ o ∧ o + 8 ≤ 176 ∧ w.1 = fb m0 + BitVec.ofNat 64 o := by
  simp only [doneWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp [goWords, tlsWords], _, by decide, by decide, rfl⟩

end

/-! ## Values -/

public section

/-- A limb of a 192-bit word stored at `a`, as an 8-byte word. -/
theorem limb_wordAt {d : DataMem} {a : BitVec 64} {v : BitVec 192} (hw : WordAt d a 24 v.toNat)
    {j : Nat} (hj : j < 3) :
    WordAt d (a + BitVec.ofNat 64 (8 * j)) 8 (v.extractLsb' (64 * j) 64).toNat := by
  have hl := ProverX64V3Clmul.Pool.MleEvalPar.lane_of_wordAt24 hw j hj
  refine ⟨fun i hi ↦ by rw [FillDbl.addr_ofNat_add]; exact hw.1 _ (by omega), ?_⟩
  rw [← hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := ProverX64V3Clmul.Pool.GPowers.wordOf_lt d (a + BitVec.ofNat 64 (8 * j)) 8
  norm_num at this ⊢
  omega

/-- **The value at the result**: a 192-bit word storing `x`, as bytes. -/
theorem bytes_of_word {d : DataMem} {a : BitVec 64} {v : BitVec 192} {x : E} (hnw : NoWrap a 24)
    (hw : WordAt d a 24 v.toNat) (hx : decE v = x) : BytesAt d a x.toBytes := by
  subst hx
  refine MleEval.bytes_of_eAt hnw ⟨?_, ?_, ?_⟩
  · have := limb_wordAt hw (j := 0) (by decide)
    rwa [show 8 * 0 = 0 from rfl, BitVec.add_zero] at this
  · exact limb_wordAt hw (j := 1) (by decide)
  · exact limb_wordAt hw (j := 2) (by decide)

end


/-! ## The frees' environment -/

public section

variable [Kraken.Labels] {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {m0 : MachineData}

omit [Kraken.Labels] in
theorem and15_toNat (x : BitVec 64) : (BinOp.apply .and .W64 x (BitVec.ofNat 64 15)).toNat = x.toNat % 16 := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 4

/-- **The frees' environment**: the frame, `free`'s GOT slot (read-only) and the result, which
`free1S` describes at a state of the run at the frame's base `F`. -/
theorem res_env (hb0 : Base rt S Sc σ X lines m0) (hrsp16 : (rspOf m0).toNat % 16 = 8) {σc : RtState}
    {linesc : Nat → BitVec 64 × Nat} {m : MachineData} (hmid : Mid rt S σ X lines m0 σc linesc m)
    (hrsp : rspOf m = fb m0 + 8#64)
    (h152 : WordAt m.dmem (fb m0 + BitVec.ofNat 64 152) 8 (reg m0 .rdi).toNat) (vars : Nat → BitVec 64)
    (ret : BitVec 64) :
    ({ Env.ofMachine m [(fb m0, 312), (gotAddr "free", 8), (reg m0 .rdi, 24)] vars ret with
        roRegions := [1] } : Env).WFRo ∧
      Match { Env.ofMachine m [(fb m0, 312), (gotAddr "free", 8), (reg m0 .rdi, 24)] vars ret with
        roRegions := [1] } free1S m := by
  obtain ⟨hS, h1, h2, h5, -⟩ := hb0.geo
  unfold stackNeed at hS
  have hFnw := hb0.fb_noWrap
  have hfm := hmid.fb_mapped hb0
  have hfree : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨hgw, hgnw, -⟩ := (hmid.frame.2.2.2.2.2.1).1 "free" hfree
  have hgstk : ∀ i < 8, ¬ scratchRet m0 S (gotAddr "free" + BitVec.ofNat 64 i) := hb0.rt.2.2.2.2.2 "free" hfree
  have hout := hb0.out
  have hom : Mapped m.dmem (reg m0 .rdi) 24 := hmid.area_mapped hout
  have A01 : Apart (fb m0) 312 (gotAddr "free") 8 := EqTabSer.apart_of_out (by decide) (by decide) hFnw
    fun j hj hin ↦ hgstk j hj (hb0.fb_scratch hin)
  have A02 : Apart (fb m0) 312 (reg m0 .rdi) 24 := EqTabSer.apart_of_out (by decide) (by decide) hFnw
    fun j hj hin ↦ hout.2.2.1 j hj (hb0.fb_scratch hin)
  have A12 : Apart (reg m0 .rdi) 24 (gotAddr "free") 8 := EqTabSer.apart_of_out (by decide) (by decide)
    hout.2.1 fun j hj hin ↦ hout.2.2.2.1 "free" hfree j hj hin
  set env : Env := { Env.ofMachine m [(fb m0, 312), (gotAddr "free", 8), (reg m0 .rdi, 24)] vars ret with
    roRegions := [1] } with henv
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hfm, hFnw⟩, ⟨hgw.1, hgnw⟩, ⟨hom, hout.2.1⟩, trivial⟩
      fun q q' b b' n n' hq hne h1 h2 ↦ ?_
    have hq3 := (List.getElem?_eq_some_iff.mp h1).1
    have hq3' := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at hq3 hq3'
    simp only [env, List.mem_singleton] at hq
    interval_cases q <;> interval_cases q' <;>
      simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at h1 h2 hne hq <;>
      obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2 <;>
      first | exact (hne rfl).elim | exact (hq trivial).elim | exact A01 | exact A02 |
        exact Trace.apart_symm A02 | exact A12
  refine ⟨hwf, ?_⟩
  have h0 := match_ofMachine_ro (m := m) (regions := [(fb m0, 312), (gotAddr "free", 8), (reg m0 .rdi, 24)])
    (vars := vars) (ret := ret) (ro := [1]) (sregions := [frameBytes, 8, 24]) (known := [(.rsp, .ptr 0 8)])
    (labels := []) (bounds := [alignFactAt 0 40 16])
    (aliases := [(.label "free@GOTPCREL", 1, 0), (.load 0 152 8, 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
    ⟨by show reg m .rsp = fb m0 + BitVec.ofInt 64 8; exact hrsp, trivial⟩ trivial
    ⟨by
      show (BinOp.apply .and .W64 (fb m0 + BitVec.ofInt 64 40) (BitVec.ofNat 64 15)).toNat < 1
      rw [and15_toNat, show BitVec.ofInt 64 40 = BitVec.ofNat 64 40 from rfl, toNat_add (by
        unfold NoWrap at hFnw; omega)]
      omega, trivial⟩
    ⟨(BitVec.add_zero _).symm, by
      show env.load 0 152 8 = reg m0 .rdi + BitVec.ofInt 64 0
      rw [Trace.eval_load h152, Trace.ofNat_toNat', Trace.add_ofInt_zero], trivial⟩
  refine h0.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "free") fun i hi ↦ ?_
  rw [show env.mem0 = m.dmem from rfl, show env.base 1 = gotAddr "free" from rfl,
    Nat.zero_add, hgw.byte hi]
  rw [Sym.eval, Sym.byteOf, Nat.pow_mul]

end

end ProverX64V3Clmul.Mle.EvalPar
