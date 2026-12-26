module

public import ProverX64V3Clmul.Shim.Start.Inv

/-!
# `start`'s walk: the kit every phase uses

The facts of `start`'s frame and of its calls into the runtime, over a call `SC` and its entry
`SHyp` (as `Shim/Calls.lean` and `Shim/Regions.lean` are for `leanvm_prover_prove`'s `Ctx`):

- the stack: `SHyp.rsp`, `SC.base_toNat`, `low_eq` (the callees' stack's base is the entry's
  stack's), `stack_byte`;
- `SC.Held`: bytes no callee claims (data memory at the entry, not the runtime's, not the callees'
  stack): the frame's (`held_frame`), `res`', the output's, the input's, `free`'s GOT slot's, the
  empty table's (`held_base`, every base region of a cut);
- `rtpre_of`: the runtime's precondition at a call, RSP the frame's base;
- `callerObjs_frame`: ranges of the frame as a callee's objects;
- `callEff_rt`: a call's `RtPost` as the `CallEff` the cut rule takes;
- `rtNow_post`, `todo_post`: the runtime's state and the blocks still owned after a call;
- `leaf_base`: a leaf writing the frame, `res` or the output's words keeps `SBase`;
- `frame_word`, `leaf_ptr0`: a cut's frame words and a leaf's frame pointers.
-/

namespace ProverX64V3Clmul.Shim.Start

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End
open ProverX64V3Clmul.Shim (RtNow TodoOk Rt Ctx inRange_exists inRange_of live_apart)

@[expose] public section

/-! ## The stack -/

namespace SC

/-- **Bytes no callee claims**: data memory at the entry, not the runtime's, not the callees'
stack, not the statics memory. -/
def Held (c : SC) (a : BitVec 64) : Prop :=
  (c.m0.dmem.get? a).isSome ∧ ¬ c.σ₀.own a ∧ ¬ c.Below a ∧ ¬ c.SM a

end SC

section
variable [Host] {c : SC}

/-! ## `StartPre`'s parts, by name -/

theorem SHyp.rtpre (h : SHyp c) : RtPre c.rt (c.S + fsz) c.σ₀ c.m0 := h.pre.1

theorem SHyp.objs (h : SHyp c) : CallerObjs c.σ₀ c.m0 (c.S + fsz) [(c.res, 296), (c.outp, 32)] :=
  h.pre.2.2.2.2.1

theorem SHyp.areas (h : SHyp c) : ∀ p, c.R p → ¬ c.σ₀.own p ∧ ¬ scratchRet c.m0 (c.S + fsz) p ∧
    ¬ InRange c.res 296 p ∧ ¬ InRange c.outp 32 p :=
  h.pre.2.2.2.2.2.2.2.2.1

theorem SHyp.got (h : SHyp c) : GotApart c.res 296 ∧ GotApart c.outp 32 :=
  ⟨h.pre.2.2.2.2.2.2.1, h.pre.2.2.2.2.2.2.2.1⟩

theorem SHyp.statics (h : SHyp c) : StartStatics c.σ₀ c.m0.dmem
    (ProverAsm.Statement.TranscriptTier.stackRegion c.m0 (c.S + fsz)) [(c.res, 296), (c.outp, 32)] :=
  h.pre.2.2.2.2.2.2.2.2.2.1

theorem SHyp.sm (h : SHyp c) : StartSMApart c.SM c.σ₀ c.m0 (c.S + fsz) c.res c.outp c.R :=
  h.pre.2.2.2.2.2.2.2.2.2.2

omit [Host] in
/-- The byte at offset `j < n` of `n` bytes is one of them. -/
theorem inRange_ofs (b : BitVec 64) {j n : Nat} (h : j < n) : InRange b n (b + BitVec.ofNat 64 j) := by
  show (b + BitVec.ofNat 64 j - b).toNat < n
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

omit [Host] in
theorem StaticsContent.emptyTable [Host] {σ : RtState} {d : DataMem} (h : StaticsContent σ d) :
    EmptyTableAt d :=
  h.2.2.2.2.2.2.2.2.2.2.2

theorem SHyp.rsp (h : SHyp c) :
    c.S + fsz ≤ (rspOf c.m0).toNat ∧ (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨h.rtpre.1.1, h.rtpre.1.2.1⟩

theorem SC.base_toNat (h : SHyp c) : c.base.toNat = (rspOf c.m0).toNat - fsz := by
  have := h.rsp
  unfold SC.base
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The callees' stack's base. -/
theorem low_toNat (h : SHyp c) :
    (c.base - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - fsz - c.S := by
  have := h.rsp
  have hb := SC.base_toNat h
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The callees' stack's base is the entry's stack's. -/
theorem low_eq (h : SHyp c) :
    c.base - BitVec.ofNat 64 c.S = rspOf c.m0 - BitVec.ofNat 64 (c.S + fsz) := by
  have := h.rsp
  apply BitVec.eq_of_toNat_eq
  rw [low_toNat h, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [Host] in
/-- Two offsets from two bases that do not wrap are the same address when their sums are. -/
theorem addr_eq {a b : BitVec 64} {i j : Nat} (ha : a.toNat + i < 2 ^ 64) (hb : b.toNat + j < 2 ^ 64)
    (h : a.toNat + i = b.toNat + j) : a + BitVec.ofNat 64 i = b + BitVec.ofNat 64 j :=
  BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ ha, toNat_add_ofNat _ _ hb]; exact h)

/-- The entry's stack, the callees' to the return address. -/
theorem stack_scratch (h : SHyp c) {a : BitVec 64} :
    InRange (c.base - BitVec.ofNat 64 c.S) (c.S + fsz + 8) a ↔ scratchRet c.m0 (c.S + fsz) a := by
  unfold scratchRet
  rw [low_eq h, show c.S + fsz + 8 = c.S + fsz + 8 from rfl]

/-- **A byte of the stack**, the callees' to the return address, is the entry's data memory and not
the runtime's. -/
theorem stack_byte (h : SHyp c) {j : Nat} (hj : j < c.S + fsz + 8) :
    (c.m0.dmem.get? (c.base - BitVec.ofNat 64 c.S + BitVec.ofNat 64 j)).isSome ∧
      ¬ c.σ₀.own (c.base - BitVec.ofNat 64 c.S + BitVec.ofNat 64 j) := by
  have := h.rsp
  have hl := low_toNat h
  rw [low_eq h]
  refine ⟨h.rtpre.1.2.2 j hj, h.rtpre.2.2.2.1 _ ?_⟩
  unfold scratchRet
  have hl' : (rspOf c.m0 - BitVec.ofNat 64 (c.S + fsz)).toNat = (rspOf c.m0).toNat - (c.S + fsz) := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [inRange_iff (by omega), hl', toNat_add_ofNat _ _ (by omega)]
  omega

theorem SC.Held.not_fresh {a : BitVec 64} (h : c.Held a) : ¬ c.rc.Fresh a :=
  Ctx.not_fresh h.1 h.2.1

/-- A byte of the entry's stack is not fresh. -/
theorem stack_not_fresh (h : SHyp c) {a : BitVec 64}
    (ha : InRange (c.base - BitVec.ofNat 64 c.S) (c.S + fsz + 8) a) : ¬ c.rc.Fresh a := by
  have := h.rsp
  have hl := low_toNat h
  obtain ⟨j, hj, rfl⟩ := inRange_exists (by unfold NoWrap; omega) ha
  obtain ⟨h1, h2⟩ := stack_byte h hj
  exact Ctx.not_fresh h1 h2

/-- A byte of the callees' stack is in the entry's stack. -/
theorem below_stack (h : SHyp c) {a : BitVec 64} (ha : c.Below a) :
    InRange (c.base - BitVec.ofNat 64 c.S) (c.S + fsz + 8) a := by
  have := h.rsp
  have hl := low_toNat h
  unfold SC.Below at ha
  rw [inRange_iff (by omega)] at ha ⊢
  omega

theorem below_not_fresh (h : SHyp c) {a : BitVec 64} (ha : c.Below a) : ¬ c.rc.Fresh a :=
  stack_not_fresh h (below_stack h ha)

/-- A frame byte is held. -/
theorem held_frame (h : SHyp c) {i : Nat} (hi : i < fsz + 8) : c.Held (c.base + BitVec.ofNat 64 i) := by
  have := h.rsp
  have hb := SC.base_toNat h
  have hl := low_toNat h
  have heq : c.base + BitVec.ofNat 64 i = c.base - BitVec.ofNat 64 c.S + BitVec.ofNat 64 (c.S + i) :=
    addr_eq (by omega) (by omega) (by omega)
  obtain ⟨h1, h2⟩ := stack_byte h (j := c.S + i) (by omega)
  have hs : scratchRet c.m0 (c.S + fsz) (c.base + BitVec.ofNat 64 i) := by
    rw [heq]
    exact (stack_scratch h).mp (inRange_ofs _ (by omega))
  rw [← heq] at h1 h2
  refine ⟨h1, h2, fun hB ↦ ?_, fun hsm ↦ (h.sm _ hsm).2.1 hs⟩
  unfold SC.Below at hB
  rw [inRange_iff (by omega), hl, toNat_add_ofNat _ _ (by omega), hb] at hB
  omega

/-- A byte off the entry's stack, data memory then and not the runtime's nor the statics memory,
is held. -/
theorem held_of (h : SHyp c) {a : BitVec 64} (hm : (c.m0.dmem.get? a).isSome) (ho : ¬ c.σ₀.own a)
    (hs : ¬ scratchRet c.m0 (c.S + fsz) a) (hsm : ¬ c.SM a) : c.Held a :=
  ⟨hm, ho, fun hB ↦ hs ((stack_scratch h).mp (below_stack h hB)), hsm⟩

/-- `res`' bytes are held. -/
theorem held_res (h : SHyp c) {i : Nat} (hi : i < 296) : c.Held (c.res + BitVec.ofNat 64 i) := by
  obtain ⟨hm, -, hn⟩ := h.objs (c.res, 296) (by simp [SC.res])
  exact held_of h (hm i hi) (hn i hi).1 (hn i hi).2 fun hsm ↦
    (h.sm _ hsm).2.2.1 (inRange_ofs _ hi)

/-- The output's bytes are held. -/
theorem held_outp (h : SHyp c) {i : Nat} (hi : i < 32) : c.Held (c.outp + BitVec.ofNat 64 i) := by
  obtain ⟨hm, -, hn⟩ := h.objs (c.outp, 32) (by simp [SC.outp])
  exact held_of h (hm i hi) (hn i hi).1 (hn i hi).2 fun hsm ↦
    (h.sm _ hsm).2.2.2.1 (inRange_ofs _ hi)

/-- The input's 192 bytes are the input's area `R` and held. -/
theorem inp_R (h : SHyp c) {i : Nat} (hi : i < 192) : c.R (c.inp + BitVec.ofNat 64 i) ∧
    (c.m0.dmem.get? (c.inp + BitVec.ofNat 64 i)).isSome := by
  have hw := h.input.2.1
  have hlen := hw.2 (i / 8) (by simp [publicInputWords, limbWords]; omega)
  have hR := hlen.2.2 (i % 8) (by simp [leBytes]; omega)
  have hb := hlen.2.1 (i % 8) (by simp [leBytes]; omega)
  rw [at', addr_add, show 8 * (i / 8) + i % 8 = i by omega] at hR hb
  exact ⟨hR, by rw [hb]; rfl⟩

theorem held_inp (h : SHyp c) {i : Nat} (hi : i < 192) : c.Held (c.inp + BitVec.ofNat 64 i) := by
  obtain ⟨hR, hm⟩ := inp_R h hi
  obtain ⟨ho, hs, -, -⟩ := h.areas _ hR
  exact held_of h hm ho hs fun hsm ↦ (h.sm _ hsm).2.2.2.2.1 hR

/-- `free`'s GOT slot's bytes are held. -/
theorem held_got (h : SHyp c) {i : Nat} (hi : i < 8) :
    c.Held (gotAddr "free" + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, ⟨hgs, -⟩, hoff⟩ := h.rtpre
  obtain ⟨⟨hm, -⟩, -, hno⟩ := hgs "free" (by decide)
  refine held_of h (hm i hi) (hno i hi) (hoff "free" (by decide) i hi) fun hsm ↦
    (h.sm _ hsm).2.2.2.2.2.1 "free" (by decide) i hi ?_
  show (_ - _ : BitVec 64).toNat < 1
  rw [BitVec.sub_self]
  decide

omit [Host] in
theorem inRange_mono {a p : BitVec 64} {n n' : Nat} (h : InRange a n p) (hn : n ≤ n') :
    InRange a n' p := by
  unfold InRange at h ⊢
  omega

/-- The empty table's 32 bytes are held. -/
theorem held_table (h : SHyp c) {i : Nat} (hi : i < 32) :
    c.Held ((Kraken.label! emptyTableLabel).toBitVec + BitVec.ofNat 64 i) := by
  obtain ⟨hc, gb, -, hr, hown⟩ := h.statics
  have hmem : ((Kraken.label! emptyTableLabel).toBitVec, 32) ∈ staticRegions := by
    simp [staticRegions, startRo]
  obtain ⟨⟨hw, -⟩, hz, -, -⟩ := StaticsContent.emptyTable hc
  refine held_of h ?_ (hown _ hmem i hi) ((hr _ (List.mem_append_left _ hmem)).2.2 i hi).1
    fun hsm ↦ (h.sm _ hsm).2.2.2.2.2.2 _
      (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
      (inRange_ofs _ hi)
  by_cases h8 : i < 8
  · exact hw i h8
  · have := hz (i - 8) (by simp; omega)
    rw [addr_add, show 8 + (i - 8) = i by omega] at this
    rw [this]
    rfl

/-- `.LJTI12_0` is one of `startRo`'s regions. -/
theorem rhintJt_ro : rhintJtRegion ∈ startRo :=
  List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _))))

theorem rhintJt_static : rhintJtRegion ∈ staticRegions :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ rhintJt_ro))

/-- **The bytes of `.LJTI12_0` are held**: `StartStatics` places the table (`startRo`) in data
memory, none of the runtime's, off the entry's stack; `StartSMApart` keeps it out of the statics
memory. -/
theorem held_rhintJt (h : SHyp c) {i : Nat} (hi : i < 64) :
    c.Held (rhintJtRegion.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hc, gb, -, hr, hown⟩ := h.statics
  have hro := rhintJt_ro
  have hmem := rhintJt_static
  refine held_of h ?_ (hown _ hmem i hi) ((hr _ (List.mem_append_left _ hmem)).2.2 i hi).1
    fun hsm ↦ (h.sm _ hsm).2.2.2.2.2.2 _ hro (inRange_ofs _ hi)
  exact hc.2.2.2.2.2.2.1.1 i (by rw [show rhintDropJt.length = 16 from rfl]; exact hi)

/-- **`.LJTI12_0` as a drop glue's second caller object** (`GlueSpecJt`) at a call from the frame
(RSP the frame's base), the runtime at `σ`: data memory, not wrapping around, none of the runtime's,
off the call's stack, apart from the GOT slots, and no byte of a fresh block (one `start`
allocated, as every block it frees) in it. From `StartStatics`' placement only: no other
assumption. -/
theorem rhintJt_obj (h : SHyp c) {σ : RtState} {d : MachineData} (hn : RtNow c.rc σ d.dmem)
    (hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem d.dmem) (hrsp : rspOf d = c.base) :
    CallerObjs σ d c.S [rhintJtRegion] ∧ GotApart rhintJtRegion.1 rhintJtRegion.2 ∧
      ∀ b, ProverX64V3Clmul.Shim.FreshB c.rc b → ∀ i < b.2,
        ¬ InRange rhintJtRegion.1 rhintJtRegion.2 (b.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, gb, -, hr, -⟩ := h.statics
  have hmem : rhintJtRegion ∈ staticRegions ++ gb := List.mem_append_left _ rhintJt_static
  obtain ⟨hnw, hgot, -⟩ := hr _ hmem
  have hlo : rspOf d - BitVec.ofNat 64 c.S = c.base - BitVec.ofNat 64 c.S := by rw [hrsp]
  refine ⟨fun q hq ↦ ?_, hgot, fun b hf i hi hin ↦ ?_⟩
  · simp only [List.mem_singleton] at hq
    subst hq
    refine ⟨fun i hi ↦ hk.getRt (held_rhintJt h hi).2.1 (held_rhintJt h hi).1, hnw, fun i hi ↦ ⟨fun ho ↦
      (held_rhintJt h hi).not_fresh (hn.2.2.2 _ ho), fun hs ↦ ?_⟩⟩
    unfold scratchRet at hs
    rw [hlo] at hs
    exact ((hr _ hmem).2.2 i hi).1 ((stack_scratch h).mp (inRange_mono hs (by omega)))
  · obtain ⟨j, hj, he⟩ := inRange_exists hnw hin
    exact (held_rhintJt h hj).not_fresh (he ▸ hf i hi)

/-- The regions of every cut past phase A. -/
theorem base_region {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64} {r : Nat}
    (hr : r < 6) : (A.regions g)[r]? = (baseRs[r]?).map fun p ↦ (g p.1, p.2) := by
  rw [Cut.regions_get, ← hrs, List.getElem?_take_of_lt hr]

/-- **The base regions of a cut hold held bytes**: the frame, `res`, the input, the output,
`free`'s GOT slot, the empty table. -/
theorem held_base (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs)
    (hlab : A.labels = labsIdx) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 c.k c.m0 fsz c.Out H A P g st (rtRel c.σ₀.own)) {r : Nat} (hr : r < 6) {b : BitVec 64} {n : Nat}
    (hb : (A.envAt c.k g st.data).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    c.Held (b + BitVec.ofNat 64 i) := by
  have hreg : (A.envAt c.k g st.data).regions[r]? = (baseRs[r]?).map fun p ↦ (g p.1, p.2) :=
    base_region hrs hr
  have hlb : ∀ l j, labsIdx.lookup l = some j →
      (A.envAt c.k g st.data).base j = (Kraken.label! l).toBitVec := fun l j hl ↦
    hA.m.labels l j (by show A.labels.lookup l = some j; rw [hlab]; exact hl)
  have hbase : (A.envAt c.k g st.data).base r = b := by
    show (((A.envAt c.k g st.data).regions[r]?).map (·.1)).getD 0 = b
    rw [hb]
    rfl
  rw [hreg] at hb
  match r, hr, hb, hbase with
  | 0, _, hb, _ =>
    simp only [baseRs, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hA.fixed.base_eq]
    exact held_frame h hi
  | 1, _, hb, _ =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hA.fixed.regs .rdi]
    exact held_res h hi
  | 2, _, hb, _ =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hA.fixed.regs .rsi]
    exact held_inp h hi
  | 3, _, hb, _ =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hA.fixed.regs .rdx]
    exact held_outp h hi
  | 4, _, hb, hbase =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨-, rfl⟩ := hb
    rw [← hbase, hlb "free@GOTPCREL" 4 rfl]
    exact held_got h hi
  | 5, _, hb, hbase =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨-, rfl⟩ := hb
    rw [← hbase, hlb emptyTableLabel 5 rfl]
    exact held_table h hi

/-! ## Calls into the runtime -/

/-- **The runtime's precondition at a call**: RSP the frame's base. -/
theorem rtpre_of (h : SHyp c) {σ : RtState} {d : MachineData} (hn : RtNow c.rc σ d.dmem)
    (hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem d.dmem) (hrsp : rspOf d = c.base) : RtPre c.rt c.S σ d := by
  have := h.rsp
  have hb := SC.base_toNat h
  have hl := low_toNat h
  have hlo : rspOf d - BitVec.ofNat 64 c.S = c.base - BitVec.ofNat 64 c.S := by rw [hrsp]
  have hin : ∀ p, scratchRet d c.S p → InRange (c.base - BitVec.ofNat 64 c.S) (c.S + fsz + 8) p :=
    fun p hp ↦ inRange_mono (by unfold scratchRet at hp; rwa [hlo] at hp) (by omega)
  refine ⟨⟨by rw [hrsp]; omega, by rw [hrsp]; omega, fun i hi ↦ ?_⟩, hn.1, hn.2.1,
    fun p hp ho ↦ stack_not_fresh h (hin p hp) (hn.2.2.2 _ ho), hn.2.2.1, fun l hl i hi hs ↦ ?_⟩
  · rw [hlo]
    exact hk.getRt (stack_byte h (by omega)).2 (stack_byte h (by omega)).1
  · exact h.rtpre.2.2.2.2.2 l hl i hi ((stack_scratch h).mp (hin _ hs))

/-- A callee's footprint: the runtime's memory at `σ`, the callees' stack, the blocks `G` it gives
back, memory that was not data memory in `d1`. -/
def Rc (c : SC) (σ : RtState) (G : BitVec 64 → Prop) (d1 : MachineData) (a : BitVec 64) : Prop :=
  σ.own a ∨ c.Below a ∨ G a ∨ (d1.dmem.get? a).isNone

/-- A byte the runtime owned at `σ`, or that was not data memory at `d`, is fresh. -/
theorem fresh_of_new {σ : RtState} {d : DataMem} (hn : RtNow c.rc σ d) (hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem d)
    {a : BitVec 64} (h : σ.own a ∨ (d.get? a).isNone) : c.rc.Fresh a := by
  rcases h with h | h
  · exact hn.2.2.2 a h
  · exact hk.isNoneRt h

/-- **A call into the runtime is a `CallEff`**: the runtime's `RtPost` writing `W`, RSP the frame's
base, the runtime's memory fresh, the cut's base regions those of every cut and its others (from
`6`) clear of the footprint. `W` is the call's ranges `clim` or the fresh blocks `G`. -/
theorem callEff_rt (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs)
    (hlab : A.labels = labsIdx) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 c.k c.m0 fsz c.Out H A P g st (rtRel c.σ₀.own)) {σ σ' : RtState} {W G : BitVec 64 → Prop}
    {d1 d2 : MachineData} (hpost : RtPost c.rt c.S σ σ' W d1 d2)
    (hown : ∀ a, σ.own a → c.rc.Fresh a) (hk0 : KeptRel (rtRel c.σ₀.own) c.m0.dmem d1.dmem) (hrsp : rspOf d1 = c.base)
    {clim : List (Nat × Nat × Nat)} (hW : ∀ a, W a → InLim (A.envAt c.k g st.data) clim a ∨ G a)
    (hG : ∀ a, G a → c.rc.Fresh a)
    (hborn : ∀ r b n, 6 ≤ r → (A.envAt c.k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      ¬ Rc c σ G d1 (b + BitVec.ofNat 64 i))
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt c.k g st.data) c.Out c.m0 B g' p clim (Rc c σ G d1) d1 d2 (rtRel c.σ₀.own) where
  frame := hpost.2.2.2.1.mono fun a ha ↦ by
    rcases ha with ha | ha | ha | ha
    · exact .inr (.inl (.inl ha))
    · refine .inr (.inl (.inr (.inl ?_)))
      unfold scratch at ha
      rwa [hrsp] at ha
    · rcases hW a ha with ha | ha
      · exact .inl ha
      · exact .inr (.inl (.inr (.inr (.inl ha))))
    · exact .inr (.inl (.inr (.inr (.inr ha))))
  rc a ha := by
    have hf : ∀ a, c.rc.Fresh a → c.Out a ∨ Unm c.m0 a := fun a h ↦ h.imp .inl id
    rcases ha with ha | ha | ha | ha
    · exact hf a (hown a ha)
    · exact .inl (.inr (.inl ha))
    · exact hf a (hG a ha)
    · exact hf a (hk0.isNoneRt ha)
  apart r b n hr i hi := by
    by_cases h6 : r < 6
    · have hh := held_base h hrs hlab hA h6 hr hi
      rintro (ha | ha | ha | ha)
      · exact hh.not_fresh (hown _ ha)
      · exact hh.2.2.1 ha
      · exact hh.not_fresh (hG _ ha)
      · have := hk0.getRt hh.2.1 hh.1
        rw [Option.isNone_iff_eq_none.mp ha] at this
        cases this
    · exact hborn r b n (by omega) hr i hi
  kept := hpost.keep.map_rt (f := fun R a ↦ Rc c σ G d1 a ∧ (R a ∨ Unm c.m0 a))
    fun a h ↦ ⟨.inl h, hown a h⟩
  saved := hpost.1.1

/-- **The runtime after a call** that gives back fresh blocks and writes the call's held ranges `W`,
its memory fresh before. -/
theorem rtNow_post {σ σ' : RtState} {W : BitVec 64 → Prop} {d1 d2 : MachineData}
    (hpost : RtPost c.rt c.S σ σ' W d1 d2) (hown : ∀ a, σ.own a → c.rc.Fresh a)
    (hk0 : KeptRel (rtRel c.σ₀.own) c.m0.dmem d1.dmem)
    (hW : ∀ a, σ'.own a → W a → ¬ σ.own a → (d1.dmem.get? a).isSome → c.rc.Fresh a) :
    RtNow c.rc σ' d2.dmem := by
  obtain ⟨-, hinv, hla, -, hown', hgot, -⟩ := hpost
  refine ⟨hinv, hla, hgot, fun a ha ↦ ?_⟩
  by_cases hs : σ.own a
  · exact hown a hs
  by_cases hm : (d1.dmem.get? a).isNone
  · exact hk0.isNoneRt hm
  · rcases hown' a ha with h | h | h
    · exact absurd h hs
    · exact absurd h hm
    · exact hW a ha h hs (by simpa using hm)

/-- **The blocks still owned after a call**: live at `σ'` (`hlive`), their bytes none of the
footprint (live at `σ`, so not the runtime's; fresh, so not the callees' stack; apart from the
call's writes `W`; data memory). -/
theorem todo_post (h : SHyp c) {σ σ' : RtState} {todo : List HeapBlock} {dh : DataMem}
    {d1 d2 : MachineData} (hn : RtNow c.rc σ d1.dmem) (ht : TodoOk c.rc σ todo dh d1.dmem)
    {W : BitVec 64 → Prop} (hso : SameOutside d1.dmem d2.dmem (fun a ↦ σ.own a ∨ c.Below a ∨ W a ∨
      (d1.dmem.get? a).isNone))
    (hlive : ∀ b ∈ todo, b ∈ σ'.live)
    (hW : ∀ b ∈ todo, ∀ i < b.2, ¬ W (b.1 + BitVec.ofNat 64 i)) :
    TodoOk c.rc σ' todo dh d2.dmem := by
  refine ⟨ht.1, fun b hb ↦ ?_⟩
  obtain ⟨hl, hf, hd, hpos⟩ := ht.2 b hb
  refine ⟨hlive b hb, hf, fun i hi ↦ ?_, hpos⟩
  rw [← hd i hi]
  refine hso _ fun ha ↦ ?_
  rcases ha with ha | ha | ha | ha
  · exact hn.2.1.1 b hl i hi ha
  · exact below_not_fresh h ha (hf i hi)
  · exact hW b hb i hi ha
  · have := (hn.2.1.2.2 b hl).1 i hi
    rw [Option.isNone_iff_eq_none.mp ha] at this
    cases this

/-- **The frame's bytes from offset `o`** as a callee's object: data memory, not wrapping, none of
the runtime's, off the call's stack (past the return address). -/
theorem callerObj_frame (h : SHyp c) {σ : RtState} {d : MachineData}
    (hn : RtNow c.rc σ d.dmem) (hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem d.dmem) (hrsp : rspOf d = c.base) {o n : Nat}
    (ho : 8 ≤ o) (hn0 : 0 < n) (hn' : o + n ≤ fsz + 8) :
    CallerObjs σ d c.S [(c.base + BitVec.ofNat 64 o, n)] := by
  intro q hq
  simp only [List.mem_singleton] at hq
  subst hq
  have := h.rsp
  have hb := SC.base_toNat h
  refine ⟨fun i hi ↦ ?_, by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega,
    fun i hi ↦ ⟨fun ho' ↦ ?_, fun hs ↦ ?_⟩⟩
  · rw [addr_add]
    exact hk.getRt (held_frame h (by omega)).2.1 (held_frame h (by omega)).1
  · rw [addr_add] at ho'
    exact (held_frame h (by omega)).not_fresh (hn.2.2.2 _ ho')
  · unfold scratchRet at hs
    rw [hrsp, addr_add, inRange_iff (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
      BitVec.toNat_sub, BitVec.toNat_ofNat, toNat_add_ofNat _ _ (by omega)] at hs
    omega

/-- **A list of the frame's ranges** as a callee's objects. -/
theorem callerObjs_frame (h : SHyp c) {σ : RtState} {d : MachineData}
    (hn : RtNow c.rc σ d.dmem) (hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem d.dmem) (hrsp : rspOf d = c.base)
    {L : List (BitVec 64 × Nat)}
    (hL : ∀ q ∈ L, ∃ o n, q = (c.base + BitVec.ofNat 64 o, n) ∧ 8 ≤ o ∧ 0 < n ∧ o + n ≤ fsz + 8) :
    CallerObjs σ d c.S L := fun q hq ↦ by
  obtain ⟨o, n, rfl, h1, h2, h3⟩ := hL q hq
  exact callerObj_frame h hn hk hrsp h1 h2 h3 _ (List.mem_singleton_self _)

/-! ## The frame's words and pointers -/

omit [Host] in
/-- The frame's region (0) of a cut past phase A is at the frame's base. -/
theorem base0 {A : Cut2} (hA0 : A.rs[0]? = some (17, fsz + 8)) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) (d : MachineData) (ret : BitVec 64) :
    (A.env g d ret).regions[0]? = some (c.base, fsz + 8) := by
  show (A.regions g)[0]? = _
  rw [Cut.regions_get, hA0]
  simp only [Option.map_some]
  rw [hfx.base_eq]
  rfl

/-- **A frame word of a cut**: the word `slotW X (.var j)` of the cut holds ghost `j`. -/
theorem frame_word {A : Cut2} (hA0 : A.rs[0]? = some (17, fsz + 8))
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : At2 c.k c.m0 fsz c.Out H A P g s (rtRel c.σ₀.own)) {X j : Nat}
    (hw : slotW X (.var j) ∈ A.words) :
    ProverAsm.Runtime.wordOf s.data.dmem (c.base + BitVec.ofNat 64 (slot X)) 8 = (g j).toNat := by
  have hb : (A.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 hA0 hA.fixed s.data _)
  have hk : ∀ i < 8, s.data.dmem.get? (c.base + BitVec.ofNat 64 (slot X) + BitVec.ofNat 64 i) =
      some (byteOf (g j) i) := fun i hi ↦ by
    have := hA.m.known _ hw i hi
    simp only [slotW] at this
    rw [hb] at this
    rw [addr_add]
    exact this
  exact (LibcWitness.wordAt_of_byteOf (d := s.data.dmem)
    (a := c.base + BitVec.ofNat 64 (slot X)) (x := g j) fun i hi ↦ by
      simp only [List.length_map, List.length_range] at hi
      rw [hk i hi]
      simp).2

/-- A leaf's register holding a frame pointer. -/
theorem leaf_ptr0 {A : Cut2} (hA0 : A.rs[0]? = some (17, fsz + 8))
    {g : Nat → BitVec 64} (hfx : Fixed c.m0 fsz g) {d : MachineData} {S : SState}
    {d1 : MachineData} (hm : Match (A.envAt c.k g d) S d1) {r : Reg64} {o : Nat}
    (h : S.reg r = some (.ptr 0 (o : Int))) : d1.regs.get64 r = c.base + BitVec.ofNat 64 o := by
  rw [hm.regs r _ h]
  exact eval_ptr (base0 hA0 hfx d _) o


/-! ## Leaves -/

/-- The ranges a leaf writes: in the frame (region `0`), `res` (`1`) or the output's words (`3`,
from byte `16`), within them. -/
def limOk (A : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q ↦ (q.1 == 0 || q.1 == 1 || (q.1 == 3 && decide (16 ≤ q.2.1))) &&
    decide (q.2.2 ≤ sizeAt A.toCut q.1)

omit [Host] in
theorem sizeAt_base {A : Cut2} (hrs : A.rs.take 6 = baseRs) {r : Nat} (hr : r < 6) :
    sizeAt A.toCut r = ((baseRs[r]?).map (·.2)).getD 0 := by
  unfold sizeAt
  show ((A.rs[r]?).map (·.2)).getD 0 = _
  rw [← hrs, List.getElem?_take_of_lt hr]

/-- **A byte a leaf writes** (`limOk`) is the frame's, `res`' or the output's words'. -/
theorem lim_cases (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs)
    {g : Nat → BitVec 64} (hfx : Fixed c.m0 fsz g) {d : MachineData} {ret : BitVec 64}
    {lim : List (Nat × Nat × Nat)} (hlim : limOk A lim = true) {a : BitVec 64}
    (ha : InLim (A.env g d ret) lim a) :
    (∃ i < fsz + 8, a = c.base + BitVec.ofNat 64 i) ∨ (∃ i < 296, a = c.res + BitVec.ofNat 64 i) ∨
      ∃ i < 16, a = c.outp + BitVec.ofNat 64 (16 + i) := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have hql := List.all_eq_true.mp hlim q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hql
  obtain ⟨hr, hsz⟩ := hql
  have := h.rsp
  have hbt := SC.base_toNat h
  have hreg : ∀ r < 6, (A.env g d ret).regions[r]? = (baseRs[r]?).map fun p ↦ (g p.1, p.2) :=
    fun r hr ↦ base_region hrs hr
  rcases hr with (hr | hr) | ⟨hr, h16⟩
  · rw [hr, hreg 0 (by decide)] at hb
    simp only [baseRs, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hfx.base_eq] at h1 h2
    change c.base.toNat + q.2.1 ≤ a.toNat at h1
    change a.toNat < c.base.toNat + q.2.2 at h2
    rw [hr, sizeAt_base hrs (by decide)] at hsz
    simp only [baseRs, List.getElem?_cons_zero, Option.map_some, Option.getD_some] at hsz
    refine .inl ⟨a.toNat - c.base.toNat, by omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [hr, hreg 1 (by decide)] at hb
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hfx.regs .rdi] at h1 h2
    change c.res.toNat + q.2.1 ≤ a.toNat at h1
    change a.toNat < c.res.toNat + q.2.2 at h2
    rw [hr, sizeAt_base hrs (by decide)] at hsz
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some] at hsz
    obtain ⟨-, hnw, -⟩ := h.objs (c.res, 296) (by simp [SC.res])
    have hnw' : c.res.toNat + 296 ≤ 2 ^ 64 := hnw
    refine .inr (.inl ⟨a.toNat - c.res.toNat, by omega, ?_⟩)
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [hr, hreg 3 (by decide)] at hb
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hfx.regs .rdx] at h1 h2
    change c.outp.toNat + q.2.1 ≤ a.toNat at h1
    change a.toNat < c.outp.toNat + q.2.2 at h2
    rw [hr, sizeAt_base hrs (by decide)] at hsz
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some] at hsz
    obtain ⟨-, hnw, -⟩ := h.objs (c.outp, 32) (by simp [SC.outp])
    have hnw' : c.outp.toNat + 32 ≤ 2 ^ 64 := hnw
    refine .inr (.inr ⟨a.toNat - c.outp.toNat - 16, by omega, ?_⟩)
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega

/-- **The bytes a leaf may write**: the frame's, `res`', the output's words: held, no GOT slot's,
none of the input's areas. -/
def SC.Writable (c : SC) (a : BitVec 64) : Prop :=
  c.Held a ∧ (∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i) ∧ ¬ c.R a

/-- A frame byte may be written. -/
theorem writable_frame (h : SHyp c) {i : Nat} (hi : i < fsz + 8) :
    c.Writable (c.base + BitVec.ofNat 64 i) := by
  have := h.rsp
  have hb := SC.base_toNat h
  have hl := low_toNat h
  have hs : scratchRet c.m0 (c.S + fsz) (c.base + BitVec.ofNat 64 i) := by
    rw [← stack_scratch h, inRange_iff (by omega), hl, toNat_add_ofNat _ _ (by omega), hb]
    omega
  refine ⟨held_frame h hi, fun l hl' j hj he ↦ h.rtpre.2.2.2.2.2 l hl' j hj (he ▸ hs),
    fun hR ↦ (h.areas _ hR).2.1 hs⟩

/-- A byte of `res` may be written, `res` apart from the GOT slots. -/
theorem writable_res (h : SHyp c) (hgot : GotApart c.res 296) {i : Nat} (hi : i < 296) :
    c.Writable (c.res + BitVec.ofNat 64 i) := by
  obtain ⟨-, hnw, -⟩ := h.objs (c.res, 296) (by simp [SC.res])
  have hin : InRange c.res 296 (c.res + BitVec.ofNat 64 i) := inRange_of hnw hi
  refine ⟨held_res h hi, fun l hl j hj he ↦ hgot l hl j hj (he ▸ hin),
    fun hR ↦ (h.areas _ hR).2.2.1 hin⟩

/-- A byte of the output's struct may be written, the struct apart from the GOT slots. -/
theorem writable_outp (h : SHyp c) (hgot : GotApart c.outp 32) {i : Nat} (hi : i < 32) :
    c.Writable (c.outp + BitVec.ofNat 64 i) := by
  obtain ⟨-, hnw, -⟩ := h.objs (c.outp, 32) (by simp [SC.outp])
  have hin : InRange c.outp 32 (c.outp + BitVec.ofNat 64 i) := inRange_of hnw hi
  refine ⟨held_outp h hi, fun l hl j hj he ↦ hgot l hl j hj (he ▸ hin),
    fun hR ↦ (h.areas _ hR).2.2.2 hin⟩

/-- **A byte a leaf writes** (`limOk`) may be written. -/
theorem writable_lim (h : SHyp c) (hgot : GotApart c.res 296 ∧ GotApart c.outp 32) {A : Cut2}
    (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64} (hfx : Fixed c.m0 fsz g) {d : MachineData}
    {ret : BitVec 64} {lim : List (Nat × Nat × Nat)} (hlim : limOk A lim = true) {a : BitVec 64}
    (ha : InLim (A.env g d ret) lim a) : c.Writable a := by
  rcases lim_cases h hrs hfx hlim ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact writable_frame h hi
  · exact writable_res h hgot.1 hi
  · exact writable_outp h hgot.2 (by omega)

/-- The blocks owned, read in the memory they are in. -/
theorem TodoOk.self {σ : RtState} {todo : List HeapBlock} {dh d : DataMem}
    (ht : TodoOk c.rc σ todo dh d) : TodoOk c.rc σ todo d d :=
  ⟨ht.1, fun b hb ↦ let ⟨hl, hf, _, hp⟩ := ht.2 b hb; ⟨hl, hf, fun _ _ ↦ rfl, hp⟩⟩

/-- **A leaf keeps `SBase`**: writing only bytes that may be written (`limOk`), it keeps the
runtime, the blocks owned, the input's areas and the entry's data memory; memory outside its
ranges is as it was. -/
theorem leaf_base (h : SHyp c) (hgot : GotApart c.res 296 ∧ GotApart c.outp 32) {A : Cut2}
    (hrs : A.rs.take 6 = baseRs) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 c.k c.m0 fsz c.Out H A P g st (rtRel c.σ₀.own)) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt c.k g st.data) S st1.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hlim : limOk A lim = true) {todo : List HeapBlock}
    (hb : SBase c todo st.data) :
    SBase c todo st1.data ∧ KeptRel (rtRel c.σ₀.own) c.m0.dmem st1.data.dmem ∧
      ∀ a, ¬ InLim (A.envAt c.k g st.data) lim a → st1.data.dmem.get? a = st.data.dmem.get? a := by
  have hk := hm.kept_ro hA.wf
  have hso := hm.sameOutside_within hA.wf hw
  have hsame : ∀ a, ¬ InLim (A.envAt c.k g st.data) lim a →
      st1.data.dmem.get? a = st.data.dmem.get? a := fun a ha ↦ hso a ha
  have hwr : ∀ a, st1.data.dmem.get? a ≠ st.data.dmem.get? a → c.Writable a := fun a hne ↦
    writable_lim h hgot hrs hA.fixed hlim (Classical.byContradiction fun hn ↦ hne (hsame a hn))
  have hcalm : ProverX64V3Clmul.Shim.CalmDiff c.rc st.data.dmem st1.data.dmem := fun a hne ↦
    ⟨(hwr a hne).1.not_fresh, (hwr a hne).2.1⟩
  obtain ⟨hdf, ⟨σ, hn, ht, hlv⟩, hin⟩ := hb
  refine ⟨⟨hm.df.trans hdf, ⟨σ, hn.frame hk hcalm, TodoOk.self (ht.frame hcalm), hlv⟩,
    fun p hp hm0 ↦ ?_⟩,
    hA.kept.trans hk, hsame⟩
  rw [← hin p hp hm0]
  exact Classical.byContradiction fun hne ↦ (hwr p hne).2.2 hp

end

end

end ProverX64V3Clmul.Shim.Start
