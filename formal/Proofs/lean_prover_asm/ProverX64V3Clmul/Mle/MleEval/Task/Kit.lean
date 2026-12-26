module

import ProverAsm.Heavy
public import ProverAsm.Contract.Commit.MleEvalTask
public import ProverX64V3Clmul.Mle.MleEval.CRows
public import ProverX64V3Clmul.Mle.PackedEq.Serial

/-!
# `mle_eval` on any thread: the state of a run (x86-64)

`mle_eval` without a dispatch (`MleEvalTaskPre`): the state of a run from the entry `m0` is
`SerialRun.Run`, and no thread pool is in it.

- `TGoal`: the end of a run, back with the value at the result, or at an allocation failure's entry.
- `areaOut`, `areaTable`, `areaPoint`, `areaConst`: the precondition's regions as `FoldLadder.Area`s,
  each of those only read apart from the result.
- `Geo`: the frame's addresses. `env_call`, `env_got`: the walks' environments on the frame, with a GOT
  slot or not.
- `alloc_at_frame`: a failed allocation's exit.
-/

namespace ProverX64V3Clmul.Mle.MleEval.Task

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime
  ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
  ProverX64V3Clmul.Field.MultilinearMleEval
open ProverAsm.Contract.Commit.MleEvalPar (MleEvalTaskPre mleEvalTables mem_mleEvalRo_of mleValue
  length_flatMap_E length_flatMap_K)
open ProverX64V3Clmul.KeccakGkr (Frame)
open ProverX64V3Clmul.Mle.SerialRun

@[expose] public section

/-- `mle_eval`'s return, but the hole: the run writes the stack and the result and gives nothing, the live
blocks are the entry's, and the value is at the result. -/
def TRet [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (table : List K) (point : List E)
    (m0 m : MachineData) : Prop :=
  ∃ σ', Frame rt σ σ' (fun q ↦ scratch m0 S q ∨ InRange (reg m0 .rdi) 24 q) (fun _ ↦ False) m0 m ∧
    σ'.live = σ.live ∧ SavedOff σ.own m0 m ∧ m.df = false ∧
    BytesAt m.dmem (reg m0 .rdi) (mleValue table point).toBytes

/-- **The end of a run of `mle_eval`** from `m0`: back (`TRet`), or at an allocation failure's entry. -/
def TGoal [Host] (rt : Runtime) (S : Nat) (σ : RtState) (table : List K) (point : List E) (m0 : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ TRet rt S σ table point m0 st.data) ∨
    AtAllocFailure st

/-- `mle_eval`'s stack on any thread: its frame's `160`, `packed_eq`'s `64` and, below them, the deepest of
`fill_eq_table`'s `240` and the allocator's `Sc`. -/
def taskStack (Sc : Nat) : Nat := 464 + Sc

/-- The addresses of the entry's stack and frame. -/
structure Geo [Kraken.Labels] (S : Nat) (m0 : MachineData) : Prop where
  st : StackOk m0 160
  hS : S ≤ (rspOf m0).toNat
  hR : (rspOf m0).toNat + 8 ≤ 2 ^ 64
  hF : 160 ≤ (rspOf m0).toNat
  fbN : (fb m0).toNat = (rspOf m0).toNat - 160
  fnw : NoWrap (fb m0) 168
  sr : ∀ {q : BitVec 64}, scratchRet m0 S q ↔ (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8
  s : ∀ {q : BitVec 64}, scratch m0 S q ↔ (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat
  fbo : ∀ o, o < 168 → (fb m0 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - 160 + o
  fsr : ∀ {q : BitVec 64}, InRange (fb m0) 168 q → scratchRet m0 S q

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σc σc' : RtState} {table : List K} {point : List E}
  {m0 m m' : MachineData}

/-! ## The precondition's regions -/

/-- The result's bytes. -/
theorem areaOut (h : MleEvalTaskPre rt S σ table point m0) : FoldLadder.Area S σ m0 (reg m0 .rdi) 24 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hmo, -, hrg⟩ := h
  exact areaOf (r := (reg m0 .rdi, 24)) hrg.1 (List.mem_singleton_self _) hmo

/-- The table's bytes, apart from the result. -/
theorem areaTable (h : MleEvalTaskPre rt S σ table point m0) :
    FoldLadder.Area S σ m0 (reg m0 .rsi) (8 * table.length) ∧
      Apart (reg m0 .rsi) (8 * table.length) (reg m0 .rdi) 24 := by
  obtain ⟨-, -, -, htab, -, hlen, -, -, -, -, -, hrg⟩ := h
  have hpos : 0 < 8 * table.length := by have := Nat.two_pow_pos point.length; omega
  have hr := mem_mleEvalRo_of (m := m0) (a := table.length) (b := point.length)
    (r := (reg m0 .rsi, 8 * table.length)) (.inl rfl) hpos
  refine ⟨areaOfRo (t := (reg m0 .rsi, 8 * table.length)) hrg hr fun i hi ↦ ?_,
    hrg.2.2 _ hr _ (List.mem_singleton_self _)⟩
  show (m0.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 i)).isSome
  rw [htab.2 i (by rw [length_flatMap_K]; exact hi)]
  rfl

/-- The point's bytes, apart from the result. -/
theorem areaPoint (h : MleEvalTaskPre rt S σ table point m0) (h0 : 0 < point.length) :
    FoldLadder.Area S σ m0 (reg m0 .rcx) (24 * point.length) ∧
      Apart (reg m0 .rcx) (24 * point.length) (reg m0 .rdi) 24 := by
  obtain ⟨-, -, -, -, -, -, hpt, -, -, -, -, hrg⟩ := h
  have hpos : 0 < 24 * point.length := by omega
  have hr := mem_mleEvalRo_of (m := m0) (a := table.length) (b := point.length)
    (r := (reg m0 .rcx, 24 * point.length)) (.inr (.inl rfl)) hpos
  refine ⟨areaOfRo (t := (reg m0 .rcx, 24 * point.length)) hrg hr fun i hi ↦ ?_,
    hrg.2.2 _ hr _ (List.mem_singleton_self _)⟩
  show (m0.dmem.get? (reg m0 .rcx + BitVec.ofNat 64 i)).isSome
  rw [hpt i (by rw [length_flatMap_E]; exact hi)]
  rfl

/-- A constant's bytes, apart from the result. -/
theorem areaConst (h : MleEvalTaskPre rt S σ table point m0) {l : Label} {bs : List UInt8}
    (hl : (l, bs) ∈ mleEvalTables) (hpos : 0 < bs.length) :
    FoldLadder.Area S σ m0 (addrOf l) bs.length ∧ Apart (addrOf l) bs.length (reg m0 .rdi) 24 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, htabs, hrg⟩ := h
  have hm : (addrOf l, bs.length) ∈ tableRegions mleEvalTables := List.mem_map.mpr ⟨(l, bs), hl, rfl⟩
  have hr := mem_mleEvalRo_of (m := m0) (a := table.length) (b := point.length) (r := (addrOf l, bs.length))
    (.inr (.inr hm)) hpos
  exact ⟨areaOfRo (t := (addrOf l, bs.length)) hrg hr (tableWord htabs hl).1.1,
    hrg.2.2 _ hr _ (List.mem_singleton_self _)⟩

/-! ## The frame -/

theorem geo (hst : StackOk m0 S) (hS : 160 ≤ S) : Geo S m0 := by
  have h160 : StackOk m0 160 := ⟨hS.trans hst.1, hst.2.1, fun i hi ↦ by
    have := hst.2.2 (S - 160 + i) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 160 + i) =
      rspOf m0 - BitVec.ofNat 64 160 + BitVec.ofNat 64 i by bv_omega] at this⟩
  have h1 := hst.1
  have h2 := hst.2.1
  have hfbN : (fb m0).toNat = (rspOf m0).toNat - 160 := ProverX64V3Clmul.Calib.stackBelow_toNat h160.1
  have hsr : ∀ {q : BitVec 64}, scratchRet m0 S q ↔
      (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8 := KeccakGkr.scratchRet_iff h1 h2
  exact {
    st := h160
    hS := h1
    hR := h2
    hF := hS.trans h1
    fbN := hfbN
    fnw := ProverX64V3Clmul.Calib.frame_noWrap h160
    sr := hsr
    s := KeccakGkr.scratch_iff h1
    fbo := fun o ho ↦ by rw [EqTabSer.toNat_add (by rw [hfbN]; omega), hfbN]
    fsr := fun {q} h ↦ by
      rw [Runtime.inRange_iff (by rw [hfbN]; omega), hfbN] at h
      exact hsr.mpr ⟨by omega, by omega⟩ }

/-- `n` bytes of the frame, from its offset `8` up to the return address, are an area of a callee's entry. -/
theorem frame_area (C : Run rt S σ m0 σc m) (hrt : RtPre rt S σ m0) (hS : 160 ≤ S) (hr : rspOf m = fb m0)
    {o n : Nat} (h8 : 8 ≤ o) (h : o + n ≤ 168) (hn : 0 < n) :
    FoldLadder.Area (S - 160) σc m (fb m0 + BitVec.ofNat 64 o) n := by
  have g := geo hrt.1 hS
  have h1 := g.hS
  have h2 := g.hR
  have h3 := g.hF
  have hfbN := g.fbN
  have ho := g.fbo o (by omega)
  have hin : ∀ i < n, scratchRet m0 S (fb m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [FillDbl.addr_ofNat_add]; exact g.fsr (FillTab.inRange_add_of_lt (by omega))
  refine ⟨fun i hi ↦ Run.stack_kept C hrt _ (hin i hi), ?_, ?_, fun l hl i hi hq ↦ ?_,
    fun i hi ↦ Run.stack_own C hrt (hin i hi)⟩
  · unfold NoWrap; rw [ho]; omega
  · unfold Apart
    rw [hr, EqTabSer.toNat_sub_of (by rw [hfbN]; omega), hfbN, ho]
    omega
  · obtain ⟨j, hj, he⟩ := EqTabSer.eq_add_of_inRange hq
    exact hrt.2.2.2.2.2 l hl i hi (by rw [he]; exact hin j hj)

/-- The frame's offset `56` is `16`-aligned. -/
theorem align_fact (g : Geo S m0) (hal : (rspOf m0).toNat % 16 = 8) :
    ((fb m0 + BitVec.ofInt 64 56) &&& BitVec.ofNat 64 15).toNat < 1 := by
  have h2 := g.hR
  have h3 := g.hF
  rw [show BitVec.ofInt 64 56 = BitVec.ofNat 64 56 from rfl, BitVec.toNat_and,
    show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    g.fbo 56 (by omega)]
  omega

/-- **The environment of a walk on the frame**, RSP its offset `8`. -/
theorem env_call (g : Geo S m0) (hal : (rspOf m0).toNat % 16 = 8)
    (hk : ∀ q, scratchRet m0 S q → (m.dmem.get? q).isSome)
    (hr : reg m .rsp = fb m0 + 8#64) (ret : BitVec 64) :
    (Env.ofMachine m [(fb m0, 168)] (fun _ ↦ 0) ret).WFRo ∧
      Match (Env.ofMachine m [(fb m0, 168)] (fun _ ↦ 0) ret) callS m := by
  refine ⟨Env.wf_of_ro ⟨⟨fun i hi ↦ hk _ (g.fsr (FillTab.inRange_add_of_lt hi)), g.fnw⟩, trivial⟩
    fun q q' _ _ _ _ _ hne h1 h2 ↦ ?_, ?_⟩
  · have := (List.getElem?_eq_some_iff.mp h1).1
    have := (List.getElem?_eq_some_iff.mp h2).1
    simp only [Env.ofMachine, List.length_cons, List.length_nil] at *
    omega
  · exact match_ofMachine (m := m) (regions := [(fb m0, 168)]) (vars := fun _ ↦ 0)
      (ret := ret) (sregions := [168]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := [alignFactAt 0 56 16]) (aliases := []) ⟨rfl, trivial⟩
      ⟨by show reg m .rsp = fb m0 + BitVec.ofInt 64 8; rw [hr]; rfl, trivial⟩ trivial
      ⟨by
        simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64]
        exact align_fact g hal, trivial⟩ trivial

/-- The environment of a walk on the frame that reads the GOT slot of `l`. -/
@[expose] def gotEnv (m0 m : MachineData) (l : Label) (ret : BitVec 64) : Env :=
  { Env.ofMachine m [(fb m0, 168), (gotAddr l, 8)] (fun _ ↦ 0) ret with roRegions := [1] }

/-- **A walk on the frame that reads the GOT slot of `l`**, RSP the frame's offset `8`. -/
theorem env_got (g : Geo S m0) (hal : (rspOf m0).toNat % 16 = 8) (hrt : RtPre rt S σ m0)
    (C : Run rt S σ m0 σc m) (hr : reg m .rsp = fb m0 + 8#64) (ret : BitVec 64) {l : Label}
    (hl : l ∈ runtimeSyms) : (gotEnv m0 m l ret).WFRo ∧ Match (gotEnv m0 m l ret) (gotS l) m := by
  obtain ⟨hGw, hGnw, -⟩ := C.2.2.2.2.2.1.1 l hl
  have hGoff : ∀ i < 8, ¬ scratchRet m0 S (gotAddr l + BitVec.ofNat 64 i) := hrt.2.2.2.2.2 l hl
  refine ⟨?_, ?_⟩
  · refine Env.wf_of_ro ⟨⟨fun i hi ↦ Run.stack_kept C hrt _ (g.fsr (FillTab.inRange_add_of_lt hi)), g.fnw⟩,
      ⟨hGw.1, hGnw⟩, trivial⟩
      fun q q' b b' n' n'' hq hne h1 h2 ↦ ?_
    have hq2 := (List.getElem?_eq_some_iff.mp h1).1
    have hq2' := (List.getElem?_eq_some_iff.mp h2).1
    simp only [gotEnv, Env.ofMachine, List.length_cons, List.length_nil] at hq2 hq2'
    have hq0 : q = 0 := by simp only [gotEnv, List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    subst hq0
    obtain rfl : q' = 1 := by omega
    simp only [gotEnv, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact EqTabSer.apart_of_out (by omega) (by omega) g.fnw fun j hj hin ↦ hGoff j hj (g.fsr hin)
  · have h0 := match_ofMachine_ro (m := m) (regions := [(fb m0, 168), (gotAddr l, 8)])
      (vars := fun _ ↦ 0) (ret := ret) (ro := [1])
      (sregions := [168, 8]) (known := [(.rsp, .ptr 0 8)]) (labels := [])
      (bounds := [alignFactAt 0 56 16]) (aliases := [(.label (l ++ "@GOTPCREL"), 1, 0)])
      ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial ⟨?_, trivial⟩ ⟨(BitVec.add_zero _).symm, trivial⟩
    · refine h0.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label l) fun i hi ↦ ?_
      show m.dmem.get? (gotAddr l + BitVec.ofNat 64 (0 + i)) = _
      rw [Nat.zero_add, hGw.byte hi]
      rw [Sym.eval, Sym.byteOf, Nat.pow_mul]
    · show reg m .rsp = fb m0 + BitVec.ofInt 64 8
      rw [hr]; rfl
    · simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64]
      exact align_fact g hal

omit [Kraken.Labels] in
/-- RSP after a walk that ends at the frame's base. -/
theorem fb_zero : fb m0 + BitVec.ofInt 64 0 = fb m0 := by
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

end

section
variable [Host] {k : Nat} {m0 : MachineData}

/-- **A failed allocation**, from a state of the frame with RSP its offset `8`: `handle_error`'s entry. -/
theorem alloc_at_frame (hp : Placed code k) (hst : StackOk m0 160) {i j : Nat} {l : Label} {S' : SState}
    (hw : run code (jumpTable code) [] i stopS = some [⟨[], S', .call l j⟩])
    (hl : l ∈ allocFailureEntries) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (hrsp : reg st.data .rsp = fb m0 + 8#64) (hk : Mapped st.data.dmem (fb m0) 168) {R : MachineState → Prop}
    (hR : ∀ st, AtAllocFailure st → R st) : Eventually (step1 Host.exe) R st := by
  have hfnw := ProverX64V3Clmul.Calib.frame_noWrap hst
  refine PackedEq.entry_of_walk hp hw hpc ?_ ?_ fun st h ↦ hR st ⟨l, hl, h⟩ <;>
    rw [hrsp, BitVec.add_sub_cancel]
  · exact fun t ht ↦ hk t (by omega)
  · exact ProverX64V3Clmul.Mle.FillDbl.noWrap_mono hfnw (by omega)

end

end

end ProverX64V3Clmul.Mle.MleEval.Task
