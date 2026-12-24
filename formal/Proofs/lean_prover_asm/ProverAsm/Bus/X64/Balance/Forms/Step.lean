module

public import ProverAsm.Bus.X64.Balance.Forms.Edges
public import ProverAsm.Bus.X64.Balance.Forms.State

/-!
# `prove_balance`'s forms: a step from a cut

What every edge of this part shares, from a cut `A` whose regions are `RegOk` (the frame, the entry's bytes, regions
within the blocks `L`) and whose state's facts are `StateOk`:

- `cov_blk`: the bytes `A` may have changed are `B`'s dirty ranges or the heap part `Hp`, when `covOk` holds;
- `gC_x`, `gOf_x`: the ghosts the part before reads are kept, when an edge sets only others;
- `spA_ok`: a cut's alias of the spans' region holds;
- `alloc_step`: a call of the allocator (`malloc`, `__rust_alloc`) that hands out `n` bytes or fails, to a cut `B`
  whose facts follow from `StateOk` with the result's block.
-/

namespace ProverAsm.Bus.X64.Balance.Forms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance

@[expose] public section

/-- A key none of a list's entries has. -/
theorem lookup_none {σ : List (Nat × Sym)} {j : Nat} (h : ∀ q ∈ σ, q.1 ≠ j) : σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    obtain ⟨a, b⟩ := q
    have hb : (j == a) = false := beq_false_of_ne fun he => h _ List.mem_cons_self he.symm
    simp only [List.lookup, hb]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- A ghost an edge's `σ` does not set keeps its value. -/
theorem sv_eval_of [Kraken.Labels] {σ : List (Nat × Sym)} {j : Nat} (h : ∀ q ∈ σ, q.1 ≠ j) (env : Env) :
    (sv σ j).eval env = env.vars j := by
  unfold sv
  rw [lookup_none h]
  rfl

/-- **The ghosts the part before reads, across a call** whose `σ` and results set only ghosts from 78 on. -/
theorem gC_x [Kraken.Labels] {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} (hσ : ∀ q ∈ σ, 78 ≤ q.1)
    (hres : ∀ q ∈ res, 78 ≤ q.2) (env : Env) (d : MachineData) :
    ∀ j, XGhost j → gC σ res [] env d j = env.vars j := fun j hj => by
  have hnone : res.find? (fun q => q.2 == j) = none :=
    List.find?_eq_none.mpr fun q hq he => by
      have := hres q hq
      have := hj.1
      simp only [beq_iff_eq] at he
      omega
  unfold gC
  rw [hnone]
  exact sv_eval_of (fun q hq he => by have := hσ q hq; have := hj.1; omega) env

/-- **The ghosts the part before reads, across an edge** whose `σ` sets only the claims' (34 to 36) or ghosts from
78 on. -/
theorem gOf_x [Kraken.Labels] {σ : List (Nat × Sym)}
    (hσ : ∀ q ∈ σ, 78 ≤ q.1 ∨ q.1 = 34 ∨ q.1 = 35 ∨ q.1 = 36) (env : Env) :
    ∀ j, XGhost j → gOf σ env j = env.vars j := fun j hj =>
  sv_eval_of (fun q hq he => by have := hσ q hq; have := hj; unfold XGhost at this; omega) env

/-- **The spans' alias** (`spA`) holds in any cut whose region 7 is the spans' (base ghost 29). -/
theorem spA_ok [Kraken.Labels] {B : Cut2} (h7 : B.rs[7]? = some (29, 96)) {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64} : ∀ q ∈ spA, q.1.eval (B.env g d ret) = (B.env g d ret).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [spA, List.mem_singleton] at hq
  subst hq
  have hb : (B.env g d ret).regions[7]? = some (g 29, 96) := by
    show (B.regions g)[7]? = _
    rw [Cut.regions_get, h7, Option.map_some]
  rw [Env.base_eq hb]
  show g 29 = g 29 + BitVec.ofInt 64 0
  rw [BitVec.ofInt_ofNat, BitVec.add_zero]

section
variable [Host] {k : Nat} {σ0 : RtState} {S : Nat} {m0 : MachineData}

/-- **The bytes a cut may have changed**: `A`'s ranges `l`, covered by `B`'s dirty ranges or within a block (`covOk`),
and the heap part, are `B`'s dirty ranges or the heap part. -/
theorem cov_blk {A B : Cut2} {g g' : Nat → BitVec 64} {d d' : MachineData} {σ : List (Nat × Sym)}
    {ex : List Nat} (hv : GOk σ ex (A.envAt k g d) g') {L : List (BitVec 64 × Nat)}
    (hreg : RegOk σ0 S m0 A entryRs g L) (hL : ∀ q, InBlk L q → σ0.own q ∨ Unm m0 q)
    {l : List (Nat × Nat × Nat)} (hc : covOk σ ex A B l = true) :
    ∀ x, InLim (A.envAt k g d) l x ∨ Hp σ0 m0 g x →
      InLim (B.envAt k g' d') B.dirty x ∨ Hp σ0 m0 g' x := by
  intro x hx
  rcases hx with ⟨q, hq, b, sz, hb, h1, h2⟩ | hx
  · have hq' := List.all_eq_true.mp hc q hq
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hq'
    rcases hq' with hcv | ⟨h8, hsz⟩
    · exact .inl (covered_spec hv hcv ⟨q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
    · have hb' : (A.regions g)[q.1]? = some (b, sz) := hb
      rw [sizeAt_of hb'] at hsz
      rcases hreg q.1 b sz hb' with ⟨h0, -⟩ | ⟨-, hE, -⟩ | ⟨-, -, y, hy, hy1, hy2⟩
      · omega
      · simp only [entryRs, List.mem_cons, List.not_mem_nil, or_false] at hE
        omega
      · exact .inr (hL x ⟨y, hy, by omega, by omega⟩)
  · exact .inr hx

variable {rt : Runtime} {Sr : Nat} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {a : BalanceArgs}
  {X : XFacts}

/-- **A call of the allocator** from `A` (RSP 8 into the frame, `RegOk`, `StateOk` with the blocks `L`), returning
at `B`: the callee's precondition from its runtime's (`hPc`), its result in RAX (ghost `j`) a block of `n` bytes or
null (`hQ`); at `B` its facts `P'` from `StateOk` with the result's block, the old blocks' bytes kept, the result's
alignment and the direction flag clear (`hP`). -/
theorem alloc_step (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S)
    {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A P g st) (h0 : A.rs[0]? = some (17, fsz + 72))
    (hdf : st.data.df = false) {L : List (BitVec 64 × Nat)} {σ : RtState} (hreg : RegOk σ0 S m0 A entryRs g L)
    (hs : StateOk rt S σ0 m0 a X σ L g st.data)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i))
    {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : Spec (Kraken.Labels.label! l) Pc Qc)
    (hPc : RtPre rt Sr σ st1.data → st1.data.df = false → Pc st1.data)
    {n : Nat} (hn : 0 < n) {al : BitVec 64 → Prop}
    (hQ : ∀ d2, Qc st1.data d2 →
      (∃ σ1, Allocated rt Sr σ σ1 st1.data d2 (reg d2 .rax) n al) ∧ d2.df = false)
    (hi : B.i = i) {σv : List (Nat × Sym)} {j p : Nat} {lim : List (Nat × Nat × Nat)} {args : List (Reg64 × Sym)}
    (hok : callChk σv [(.rax, j)] A B p Sy lim args = true) (hσv : ∀ q ∈ σv, 78 ≤ q.1) (hj : 78 ≤ j)
    (hfr : ∀ st2 : MachineState,
      Fresh2 m0 st2.data (Out σ0 S pool wp T sc a m0) B (gC σv [(.rax, j)] [] (A.envAt k g st.data) st2.data) p)
    (hal : ∀ st2 : MachineState, ∀ q ∈ B.aliases,
      q.1.eval (B.envAt k (gC σv [(.rax, j)] [] (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σv [(.rax, j)] [] (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2)
    (hbd : B.bounds = [])
    (hP : ∀ (st2 : MachineState) (σ1 : RtState),
      StateOk rt S σ0 m0 a X σ1 (got (reg st2.data .rax) n ++ L)
        (gC σv [(.rax, j)] [] (A.envAt k g st.data) st2.data) st2.data →
      (∀ x, XGhost x → gC σv [(.rax, j)] [] (A.envAt k g st.data) st2.data x = g x) →
      (∀ q, InBlk L q → st2.data.dmem.get? q = st1.data.dmem.get? q) →
      (reg st2.data .rax ≠ 0 → al (reg st2.data .rax)) → st2.data.df = false →
      P' (gC σv [(.rax, j)] [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) B P'
      (gC σv [(.rax, j)] [] (A.envAt k g st.data) st2.data) st2) st1 := by
  have hS : fsz ≤ S := by omega
  simp only [callChk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hc, hcov⟩, hl⟩, hrsp⟩, -⟩ := hok
  have hw : writesWithin Sy lim = true := by
    have hc' := hc
    unfold callOk2 at hc'
    simp only [Bool.and_eq_true] at hc'
    exact hc'.1.1.1.1.2
  have hs1 := StateOk.leaf h hS hA hreg hs hm hw hl (g' := g) fun _ _ => rfl
  have hrsp1 := call_rsp hA h0 hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  refine At2.call hA hm hpc hspec (hPc (callee_rtPre h hSr hrsp1 hs1.2.1 hs1.1) (hm.df.trans hdf)) hi
    (σ := σv) (res := [(.rax, j)]) (resM := []) (p := p) (lim := lim) (clim := []) (cp := [])
    (Rc := fun q => σ.own q ∨ scratch st1.data Sr q ∨ False ∨ (st1.data.dmem.get? q).isNone) hc ?_
  intro st2 hq
  obtain ⟨⟨σ1, hpost, hres, -⟩, hdf2⟩ := hQ _ hq
  have hv := gC_gok σv [(.rax, j)] [] (A.envAt k g st.data) st2.data
  have hX := gC_x (res := [(.rax, j)]) hσv (fun q hq => by rw [List.mem_singleton.mp hq]; exact hj)
    (A.envAt k g st.data) st2.data
  obtain ⟨hs2, hkeep⟩ := StateOk.alloc h hSr hrsp1 hs1 hpost hn
    (hres.imp id fun ⟨h1, h2, _, h4⟩ => ⟨h1, h2, h4⟩) hX
  refine ⟨rt_call_eff h hSr hA h0 hrsp1 hk1 hs1.1 hpost (fun _ h => h.elim) (fun _ _ _ _ _ _ h => h)
      (fun r b n hr i hi => RegOk.bytes h hS hreg hs1.1 hs1.2.2.2.1 hr hi),
    fun c hc => (by cases hc), hfr st2, hal st2, fun q hq => (by rw [hbd] at hq; cases hq), fun x hx => ?_,
    hP st2 σ1 hs2 hX hkeep (fun hne => (hres.resolve_left fun h => hne h.1).2.2.1) hdf2⟩
  rw [List.append_nil] at hx
  rcases cov_blk hv hreg (fun q hq => (blk_byte hs1.2.2.2.1 hq).1) hcov x hx with h | h
  · exact .inl h
  · exact .inr (.inl h)

end

end

end ProverAsm.Bus.X64.Balance.Forms
