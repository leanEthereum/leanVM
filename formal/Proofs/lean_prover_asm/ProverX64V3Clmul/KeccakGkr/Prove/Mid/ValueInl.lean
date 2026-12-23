module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueInlWalks
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueDisp
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.VTrampStep

/-!
# `AtInstance::value`'s dispatch: the inline path, its context and entry (x86-64)

The inline path (`ValueInlCuts`) from its head (`InlFrom`: the machine at `1558`, away from the
cuts since `c1394`, `IN_TASK` set by the publication) back on the cuts:

- `VI`, `VI.Ok`: the context (the call, `c1394`'s ghosts and state, the head's data `d0`, the
  run's lines and runtime state there, the inline path's head `s1`) and its facts;
- `PI x L`: a cut's facts: the ghosts below `150` `c1394`'s, `150` the worker `w0`, `152` its
  accumulator; memory kept from `s1` and changed only in the frame's first `96` bytes, the
  accumulator and `IN_TASK` (`VI.W`); the direction flag clear; the cut's own `L`;
- `regsI`: the regions of the inline path's cuts; `limI_W`: the inline path's writes are `VI.W`;
- `nextI`: a leaf at a loop cut (no new region);
- `at1558`: **the head on the cuts** (`At2.enter` from `c1394`); `fresh1559`: the accumulator,
  `IN_TASK` and `WORKER_ID`'s cell as regions; `to1830`: on to the accumulator ready
  (`.LBB220_313`), tag `1`, value zero, or a panic.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Mle.FillTab (Disp)

/-! ## A cut with more words -/

public section

variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **More words at a cut**: words that hold in memory join the cut's (an edge into a cut cannot
give words of the regions it adds). -/
theorem At2.addWords (hA : At2 k m0 fsz Out H A P g st) {ws : List Write}
    (hws : ∀ w ∈ ws, ∀ i < w.n,
      st.data.dmem.get? ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (A.envAt k g st.data)) i)) :
    At2 k m0 fsz Out H { A with toCut := { A.toCut with words := A.words ++ ws } } P g st :=
  { hA with
    m := { hA.m with
      known := fun w hw i hi ↦ (List.mem_append.mp hw).elim (fun h ↦ hA.m.known w h i hi)
        fun h ↦ hws w h i hi } }

end

/-! ## The context -/

@[expose] public section

/-- **The inline path's context**: the call, `c1394`'s ghosts `g` and state `st`, the head's data
`d0`, the run's lines and runtime state there, the inline path's head `s1`. -/
structure VI where
  c : Call
  g : Nat → BitVec 64
  st : MachineState
  d0 : MachineData
  lines : Nat → BitVec 64 × Nat
  σc : RtState
  s1 : MachineState

/-- `topoCut`'s regions. -/
abbrev topoR [Kraken.Labels] (c : Call) : List (BitVec 64 × Nat) :=
  entryC.regions (gE c) ++ [(addrOf topologyLabel, topoBytes), (gotAddr "posix_memalign", 8)]

/-- The aliases of the inline path's loop cuts. -/
def alI : List (Sym × Nat × Int) := [(slotI, 10, 0), (.var 112, 11, 0)]

namespace VI

variable [Kraken.Labels] (x : VI)

/-- The run's blocks from `c1394` on: the accumulators' buffer, `blk1239`'s. -/
abbrev bl : List Region := (x.g 131, 128 * x.c.X.T) :: blk1239 x.c x.g

/-- The worker's accumulator. -/
abbrev slot : BitVec 64 := slotA (x.g 131) x.c.X.w0

/-- **What the inline path writes**: the frame's first `96` bytes (code `16`–`32`, `72`), the
accumulator, `IN_TASK`. -/
def W (q : BitVec 64) : Prop := InRange x.c.base 96 q ∨ InRange x.slot 56 q ∨ q = x.c.X.it

/-- The ghosts at the head: `c1394`'s below `150`, then `w0`, `WORKER_ID`'s cell, the
accumulator. -/
def gI (j : Nat) : BitVec 64 :=
  if j < 150 then x.g j else if j = 150 then BitVec.ofNat 64 x.c.X.w0
  else if j = 151 then x.c.X.cell else if j = 152 then x.slot else 0

omit [Kraken.Labels] in
theorem gI_lt {j : Nat} (h : j < 150) : x.gI j = x.g j := by simp [gI, h]

end VI

/-- **The context's facts**: the entry, `c1394` at `st`, the head's (`HeadV`, `Away`), the inline
path's head `s1`, `WORKER_ID`'s cell (`WorkerIdCell`, not wrapping around) and `tls_index`. -/
structure VI.Ok [Host] (x : VI) (k : Nat) : Prop where
  he : Entry x.c
  hA : At2 k x.c.m0 2008 (Out x.c) NoH c1394 (P1394 x.c) x.g x.st
  hV : HeadV k x.c x.g x.st x.d0
  away : Away k x.c c1394 (P1394 x.c) x.g x.st (InLim (c1394.envAt k x.g x.st.data) lim0) x.lines
    x.bl x.σc x.d0
  inl : AtInl valueSite k x.c [] x.d0 x.s1
  cid : WorkerIdCell x.c.X
  cnw : NoWrap x.c.X.cell 8
  hwt : WorkerTls x.c.Rd x.c.m0.dmem x.c.X

/-- **A cut's facts on the inline path**: the ghosts below `150` `c1394`'s, `150` `w0`, `152` the
accumulator; memory kept from the head `s1`, changed only in `VI.W`; the direction flag clear;
`L`. -/
def PI [Kraken.Labels] (x : VI) (L : (Nat → BitVec 64) → Prop) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  (∀ j < 150, g j = x.g j) ∧ g 150 = BitVec.ofNat 64 x.c.X.w0 ∧ g 152 = x.slot ∧
    Kept x.s1.data.dmem d.dmem ∧ SameOutside x.s1.data.dmem d.dmem x.W ∧ d.df = false ∧ L g

end

/-! ## The context's facts -/

public section

variable [Host] {k : Nat} {x : VI}

namespace VI.Ok

variable (hx : x.Ok k)
include hx

theorem hB : PBuf x.c x.g x.d0 := hx.hV.p.1

theorem hr : RunAt x.c x.lines x.bl (sp1 x.c) x.σc x.d0 := hx.away.run

theorem hdisp : ProverX64V3Clmul.Mle.FillTab.DispAt x.c.X x.σc x.lines x.d0.dmem := hx.hr.disp

theorem hk0 : Kept x.c.m0.dmem x.d0.dmem := fun _ hq ↦ hx.away.kept _ (hx.away.at0.kept _ hq)

theorem hk1 : Kept x.d0.dmem x.s1.data.dmem := hx.inl.keep.kept

theorem w0T : x.c.X.w0 < x.c.X.T := hx.hdisp.pub.w0

theorem g112 : x.g 112 = x.c.X.it := hx.hB.tls.1

/-- The buffer does not wrap around. -/
theorem bufNw : NoWrap (x.g 131) (128 * x.c.X.T) := hx.hr.blockNw List.mem_cons_self

/-- The accumulator's address. -/
theorem slot_toNat : x.slot.toNat = (x.g 131).toNat + 128 * x.c.X.w0 := by
  have := hx.bufNw; have := hx.w0T
  unfold NoWrap at *
  exact toNat_add_ofNat _ _ (by omega)

/-- **The accumulator's bytes** are the buffer's. -/
theorem slot_in {i : Nat} (hi : i < 56) :
    InRange (x.g 131) (128 * x.c.X.T) (x.slot + BitVec.ofNat 64 i) := by
  have := hx.w0T
  rw [show x.slot = slotA (x.g 131) x.c.X.w0 from rfl, slotA, add_add]
  exact inRange_of_lt _ (by omega)

theorem slot_in' {q : BitVec 64} (hq : InRange x.slot 56 q) : InRange (x.g 131) (128 * x.c.X.T) q := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
  exact hx.slot_in hj

theorem slotNw : NoWrap x.slot 56 := by
  have := hx.bufNw; have := hx.w0T
  unfold NoWrap at *
  rw [hx.slot_toNat]; omega

/-- A byte of the accumulator: no shared byte, none of the stack, outer memory or unmapped at the
entry, data memory at the head. -/
theorem slot_facts {q : BitVec 64} (hq : InRange x.slot 56 q) :
    ¬x.c.X.Shared x.lines x.d0.dmem q ∧ ¬scratchRet x.c.m0 x.c.n q ∧ (Out x.c q ∨ Unm x.c.m0 q) ∧
      (x.d0.dmem.get? q).isSome :=
  ⟨(hx.hr.blOff _ List.mem_cons_self q (hx.slot_in' hq)).1,
    hx.he.block_not_stack hx.hr List.mem_cons_self (hx.slot_in' hq),
    hx.hr.block_out List.mem_cons_self (hx.slot_in' hq),
    (hx.hr.block_off List.mem_cons_self (hx.slot_in' hq)).2⟩

omit hx in
/-- `WORKER_ID`'s cell's bytes are shared bytes. -/
theorem cell_shared {lines : Nat → BitVec 64 × Nat} {d : DataMem} {i : Nat} (hi : i < 8) :
    x.c.X.Shared lines d (x.c.X.cell + BitVec.ofNat 64 i) :=
  .inr (.inl (.inr (.inr (inRange_of_lt _ hi))))

/-- `WORKER_ID`'s cell is no outer memory. -/
theorem cell_notOut {i : Nat} (hi : i < 8) : ¬Out x.c (x.c.X.cell + BitVec.ofNat 64 i) := by
  have hs := VI.Ok.cell_shared (x := x) (lines := x.c.lines) (d := x.c.m0.dmem) hi
  rintro (h | h | h)
  · exact (hx.he.disp.own _ hs).1 h
  · exact hx.he.stackX _ (hx.he.out_stack h).1 hs
  · exact (hx.he.disp.apart _ h).2.1 (inRange_of_lt _ hi)

omit hx in
/-- `IN_TASK` is outer memory. -/
theorem it_out : Out x.c x.c.X.it :=
  .inr (.inr (.inr (.inl (by unfold InRange; simp))))

/-- **The publication** writes only `DispW`. -/
theorem pub_same : SameOutside x.d0.dmem x.s1.data.dmem (DispW valueSite x.c x.d0) := fun q hq ↦ by
  by_cases hin : InRange x.c.base 2016 q
  · exact hx.inl.keep.frame q hq hin
  · refine hx.inl.keep.same q fun h ↦ ?_
    rcases h with h | h | h | h
    · exact hq (.inl h)
    · exact hin h
    · exact hq (.inr (.inr (.inr (.inl h))))
    · exact hq (.inr (.inr (.inr (.inr h))))

/-- A byte a dispatch writes is a byte of the frame's `2008`, outer memory or unmapped at the
entry. -/
theorem dispW_out {q : BitVec 64} (hq : DispW valueSite x.c x.d0 q) :
    InRange x.c.base 2008 q ∨ Out x.c q ∨ Unm x.c.m0 q := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := hx.he.rsp_toNat
  rcases hq with hq | hq | ⟨s, hs, hin⟩ | ⟨hT, hq⟩ | hq
  · exact .inr (.inl (hq ▸ VI.Ok.it_out (x := x)))
  · exact .inl (by unfold InRange at hq ⊢; omega)
  · simp only [valueSite, List.mem_cons, List.not_mem_nil, or_false] at hs
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
    refine .inl ?_
    rcases hs with rfl | rfl <;> dsimp only at hj ⊢ <;> rw [add_add_ofNat] <;>
      exact inRange_of_lt _ (by omega)
  · exact .inr (.inl (.inr (.inr (.inl ⟨hT,
      (ProverX64V3Clmul.Runtime.poolMem_congr (hx.hr.arr hT) q).mp hq⟩))))
  · exact .inr (.inl (.inr (.inl hq)))

/-- `WORKER_ID`'s cell holds `w0` at the inline path's head. -/
theorem cellW : WordAt x.s1.data.dmem x.c.X.cell 8 x.c.X.w0 :=
  hx.hdisp.pub.cellW.of_agree fun i hi ↦ by
    have hin : InRange x.c.X.cell 8 (x.c.X.cell + BitVec.ofNat 64 i) := inRange_of_lt _ hi
    exact hx.inl.keep.shared hx.he hx.hr (VI.Ok.cell_shared hi)
      (fun hm ↦ (hx.hdisp.pool hm.1).cellApart i hi hm.2) fun he' ↦ hx.hdisp.pub.itCell (he' ▸ hin)

/-- The accumulator's tag word is `0` at the inline path's head. -/
theorem tag0 : WordAt x.s1.data.dmem x.slot 8 0 :=
  (hx.hV.p.2 _ hx.w0T).of_agree fun i hi ↦ by
    exact block_same hx.he hx.hr hx.inl.keep List.mem_cons_self (by
      rw [add_add]; exact inRange_of_lt _ (by have := hx.w0T; omega))

/-- **The job's invariant** at the inline path's head. -/
theorem vinv : VInv x.c.X.dtp (vE x.c x.g) (vM x.c) x.s1.data.dmem :=
  vInv_at hx.he hx.hA hx.hV hx.hr hx.inl.keep hx.hk0 hx.hwt

end VI.Ok

/-! ## The regions -/

/-- **The regions of an inline cut**: `topoCut`'s, the accumulator, `IN_TASK`, then `ex`. -/
theorem regsI (hx : x.Ok k) {B : Cut2} {ex : List (Nat × Nat)}
    (hrs : B.rs = rs0 ++ topoRs ++ inlRs ++ ex) {g : Nat → BitVec 64}
    (hg : ∀ j < 150, g j = x.g j) :
    B.regions g = topoR x.c ++ [(g 152, 56), (x.c.X.it, 1)] ++ ex.map (fun p ↦ (g p.1, p.2)) := by
  have h1 := topoRegs hx.hA (ex := []) (List.append_nil _).symm rfl
  unfold Cut.regions
  rw [show B.toCut.rs = B.rs from rfl, hrs, List.map_append, List.map_append,
    topo_map_congr (fun i hi ↦ hg i (by omega)), h1]
  simp only [inlRs, List.map_cons, List.map_nil, hg 112 (by decide), hx.g112]

omit [Host] in
theorem topoR_length [Kraken.Labels] (c : Call) : (topoR c).length = 10 := rfl

/-- Regions `0`, `10` and `11` of an inline cut. -/
theorem regs0_10_11 (hx : x.Ok k) {B : Cut2} {ex : List (Nat × Nat)}
    (hrs : B.rs = rs0 ++ topoRs ++ inlRs ++ ex) {g : Nat → BitVec 64}
    (hg : ∀ j < 150, g j = x.g j) (h152 : g 152 = x.slot) {d : MachineData} :
    (B.envAt k g d).regions[0]? = some (x.c.base, 2016) ∧
      (B.envAt k g d).regions[10]? = some (x.slot, 56) ∧
      (B.envAt k g d).regions[11]? = some (x.c.X.it, 1) := by
  have hreg : (B.envAt k g d).regions = _ := regsI hx hrs hg
  have h0 : (topoR x.c)[0]? = some (x.c.base, 2016) := by
    have e : (c1394.envAt k x.g x.st.data).regions = topoR x.c :=
      topoRegs hx.hA (ex := []) (List.append_nil _).symm rfl
    have := region0 hx.hA rfl
    rwa [e] at this
  rw [hreg, List.append_assoc]
  refine ⟨by rw [List.getElem?_append_left (by simp only [topoR_length]; omega)]; exact h0, ?_, ?_⟩ <;>
  · rw [List.getElem?_append_right (by simp only [topoR_length]; omega), topoR_length, h152]
    simp


/-! ## The writes -/

/-- **The inline path's writes are `VI.W`.** -/
theorem limI_W {env : Env} (h0 : env.regions[0]? = some (x.c.base, 2016))
    (h10 : env.regions[10]? = some (x.slot, 56)) (h11 : env.regions[11]? = some (x.c.X.it, 1))
    {a : BitVec 64} (h : InLim env limI a) : x.W a := by
  obtain ⟨p, hp, h'⟩ := h
  simp only [limI, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact .inl (VTramp.inLim_one h0 (lim := [(0, 32, 48)]) (by decide)
      ⟨_, List.mem_singleton_self _, h'⟩)
  · exact .inl (VTramp.inLim_one h0 (lim := [(0, 88, 96)]) (by decide)
      ⟨_, List.mem_singleton_self _, h'⟩)
  · exact .inr (.inl (VTramp.inLim_one h10 (lim := [(10, 0, 56)]) (by decide)
      ⟨_, List.mem_singleton_self _, h'⟩))
  · exact .inr (.inr (ProverX64V3Clmul.Runtime.eq_of_inRange_one (VTramp.inLim_one h11
      (lim := [(11, 0, 1)]) (by decide) ⟨_, List.mem_singleton_self _, h'⟩)))

/-- A ghost an edge from `153` on keeps. -/
theorem gOf_low {σ : List (Nat × Sym)} (hσ : σ.all (fun q ↦ decide (153 ≤ q.1)) = true)
    {env : Env} {j : Nat} (hj : j < 153) : gOf σ env j = env.vars j :=
  VTramp.gOf_keep' fun q hq h ↦ by
    have := List.all_eq_true.mp hσ q hq
    simp only [decide_eq_true_eq] at this
    omega

/-- **`PI` across an edge** from `153` on whose writes are `limI`'s. -/
theorem PI.step {L : (Nat → BitVec 64) → Prop} {LB : (Nat → BitVec 64) → Prop}
    {g : Nat → BitVec 64} {d d' : MachineData} {env : Env} (henv : env.vars = g) (hP : PI x L g d)
    (h0 : env.regions[0]? = some (x.c.base, 2016)) (h10 : env.regions[10]? = some (x.slot, 56))
    (h11 : env.regions[11]? = some (x.c.X.it, 1)) (hk : Kept d.dmem d'.dmem)
    (hs : SameOutside d.dmem d'.dmem (InLim env limI)) (hdf : d'.df = d.df)
    {σ : List (Nat × Sym)} (hσ : σ.all (fun q ↦ decide (153 ≤ q.1)) = true)
    (hL : LB (gOf σ env)) : PI x LB (gOf σ env) d' := by
  obtain ⟨hg, h150, h152, hk1, hs1, hdf1, -⟩ := hP
  subst henv
  refine ⟨fun j hj ↦ (gOf_low hσ (j := j) (by omega)).trans (hg j hj),
    (gOf_low hσ (j := 150) (by omega)).trans h150, (gOf_low hσ (j := 152) (by omega)).trans h152, fun q hq ↦ hk q (hk1 q hq), fun q hq ↦ ?_,
    hdf.trans hdf1, hL⟩
  exact (hs q fun h ↦ hq (limI_W h0 h10 h11 h)).trans (hs1 q hq)

/-! ## A leaf at a loop cut -/

/-- The accumulator's address is region `10`'s. -/
theorem slotI_eval {env : Env} (h131 : env.vars 131 = x.g 131)
    (h150 : env.vars 150 = BitVec.ofNat 64 x.c.X.w0) (h10 : env.regions[10]? = some (x.slot, 56)) :
    slotI.eval env = env.base 10 + BitVec.ofInt 64 0 := by
  simp only [slotI, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 7) = 7 from rfl, h131, h150, VTramp.shl7,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, Env.base_eq h10]
  rfl

omit [Host] in
/-- `IN_TASK`'s address (ghost `112`) is region `11`'s. -/
theorem it_eval [Kraken.Labels] {env : Env} {b : BitVec 64} {n : Nat} (h11 : env.regions[11]? = some (b, n))
    (h112 : env.vars 112 = b) : (Sym.var 112).eval env = env.base 11 + BitVec.ofInt 64 0 := by
  rw [Env.base_eq h11, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact h112

/-- **A leaf at a loop cut** (`c1830`, `c1847`, `c1863`, `c1526`: no region added), the edge's
ghosts from `153` on, its writes `limI`'s. -/
theorem nextI (hx : x.Ok k) {A B : Cut2} {exA : List (Nat × Nat)}
    (hAr : A.rs = rs0 ++ topoRs ++ inlRs ++ exA) (hBr : B.rs = rs0 ++ topoRs ++ inlRs)
    (hBal : B.aliases = alI) (hBb : B.bounds = [alignFact 0 16])
    {L LB : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {S : SState} {σ : List (Nat × Sym)}
    (hA : At2 k x.c.m0 2008 (Out x.c) NoH A (PI x L) g st)
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOkF 18 σ A B 12 S limI = true)
    (hcov : (A.dirty ++ limI).all (covered σ [] A B) = true)
    (hσ : σ.all (fun q ↦ decide (153 ≤ q.1)) = true) (hL : LB (gOf σ (A.envAt k g st.data))) :
    At2 k x.c.m0 2008 (Out x.c) NoH B (PI x LB) (gOf σ (A.envAt k g st.data)) st' := by
  have hP := hA.p
  obtain ⟨hg, h150, h152, -⟩ := hP
  obtain ⟨h0, h10, h11⟩ := regs0_10_11 hx hAr hg h152 (k := k) (d := st.data)
  have hg' : ∀ j < 150, gOf σ (A.envAt k g st.data) j = x.g j := fun j hj ↦
    (gOf_low hσ (j := j) (by omega)).trans (hg j hj)
  have h150' : gOf σ (A.envAt k g st.data) 150 = BitVec.ofNat 64 x.c.X.w0 :=
    (gOf_low hσ (j := 150) (by omega)).trans h150
  have h152' : gOf σ (A.envAt k g st.data) 152 = x.slot := (gOf_low hσ (j := 152) (by omega)).trans h152
  obtain ⟨h0', h10', h11'⟩ := regs0_10_11 hx (ex := []) (by rw [hBr, List.append_nil]) hg' h152'
    (k := k) (d := st'.data)
  refine hA.nextF (H' := NoH) (P' := PI x LB) (B := B) hm hpc hok
    (fresh2_none (by rw [hBr]; exact le_refl _)) (fun q hq ↦ ?_)
    (fun q hq ↦ by rw [hBb, List.mem_singleton] at hq; subst hq; exact align0 hx.he h0')
    (fun a h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) hcov (h.elim id False.elim)))
    (PI.step rfl hA.p h0 h10 h11 (hm.kept_ro hA.wf)
      (hm.sameOutside_within hA.wf (VTramp.writes_of_edgeOkF hok)) hm.df hσ hL)
  rw [hBal] at hq
  simp only [alI, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact slotI_eval (hg' 131 (by decide)) h150' h10'
  · exact it_eval h11' ((hg' 112 (by decide)).trans hx.g112)

end

end ProverX64V3Clmul.KeccakGkr.Prove
