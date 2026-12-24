module

public import ProverAsm.Layout.FillJob.Keccak.BlockFacts
public import ProverAsm.Layout.FillJob.Keccak.BlockWalks
public import ProverAsm.Layout.FillJob.Block.Next
public import ProverAsm.Layout.FillJob.Block.Tables
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import Bridge.ProverAsm.Statement.Runtime.Libc
public import Bridge.ProverAsm.Statement.Keccak.Contracts

/-!
# `KECCAK`'s block closure: what its steps share

`Start J`, the job's start (`FillBlockPre`, at least 8 bytes of stack); `FactOk fact`, a fact table that is
`preFact` before the rows. What the steps share:

- `common_leaf`: `Common` after a leaf that writes only the frame; `common_call`: after a callee that writes only its
  stack;
- `got_word`: a GOT slot's word, the function's address, at every cut;
- `dirty_same`: a cut's dirty bytes are the next cut's, regions 0 and 4 the same.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks)
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Contract.Layout.FillJobKeccak (code frameSize bufOff keep regs FrameAt)

@[expose] public section

/-- The start's facts a step uses: `FillBlockPre` with some `d0`, at least 8 bytes of stack. -/
structure Start [Kraken.Labels] (J : Job) : Prop where
  pre : ∃ Fresh d0, FillBlockPre J.rt J.S frameSize bufOff .keccak FrameAt J.T J.tbs J.off J.y J.a Fresh d0 J.σ0 J.lines J.t J.m0
  s8 : 8 ≤ J.S

/-- A fact table that is `preFact` before the rows (`preCuts`, `cK`, `cKr`). -/
def FactOk [Kraken.Labels] (fact : Job → Nat → (Nat → BitVec 64) → MachineData → Prop) : Prop :=
  ∀ J n, n < 102 → fact J n = preFact J n

/-- The ghosts an edge keeps: ghost 17 (the frame's base) and the start's (`keepG`). -/
def keepOk (σ : List (Nat × Sym)) : Bool := svKeep σ (17 :: keepG)

/-- An edge's ghost of `l` is the ghost before. -/
theorem gOf_svKeep [Kraken.Labels] {σ : List (Nat × Sym)} {l : List Nat} (h : svKeep σ l = true) {env : Env} {x : Nat}
    (hx : x ∈ l) : gOf σ env x = env.vars x :=
  gOf_of_sv (beq_iff_eq.mp (List.all_eq_true.mp h x hx))

/-- A leaf's writes within `[lo, hi)` of region `r` are within any wider range of it. -/
theorem writesWithin_widen {S : SState} {r lo hi lo' hi' : Nat} (h : writesWithin S [(r, lo, hi)] = true)
    (hl : lo' ≤ lo) (hh : hi ≤ hi') : writesWithin S [(r, lo', hi')] = true := by
  simp only [writesWithin, List.all_eq_true, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h ⊢
  exact fun w hw => ⟨⟨(h w hw).1.1, by have := (h w hw).1.2; omega⟩, by have := (h w hw).2; omega⟩

/-- A leaf that writes nothing. -/
theorem writesWithin_nil {S : SState} (h : S.mem = []) (l : List (Nat × Nat × Nat)) : writesWithin S l = true := by
  simp [writesWithin, h]

/-- **The start's guard**, `RCX ≤ R15` (unsigned). -/
theorem c0Cond_eval [Kraken.Labels] {E : Env} {a b : Nat} (ha : (E.vars 101).toNat = a) (hb : (E.vars 115).toNat = b) :
    (SBool.or (.cmp .ult .W64 (.var 101) (.var 115)) (.cmp .eq .W64 (.var 101) (.var 115))).eval E = decide (a ≤ b) := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, BitVec.ult, ha, hb]
  rcases Nat.lt_or_ge a b with h | h
  · simp [h, Nat.le_of_lt h]
  · rcases Nat.eq_or_lt_of_le h with h' | h'
    · have e : E.vars 101 = E.vars 115 := BitVec.eq_of_toNat_eq (by rw [ha, hb, h'])
      simp [e, h']
    · have e : E.vars 101 ≠ E.vars 115 := fun e => by rw [e, hb] at ha; omega
      simp [e, Nat.not_lt.mpr h, Nat.not_le.mpr h']

/-- **The block's rows** as the start computes them: `min (RCX - R15) R14`, `R15 < RCX`. -/
theorem nS_eval [Kraken.Labels] {E : Env} {a b c : Nat} (ha : (E.vars 101).toNat = a) (hb : (E.vars 115).toNat = b)
    (hc : (E.vars 114).toNat = c) (hba : b < a) : nS.eval E = BitVec.ofNat 64 (min (a - b) c) := by
  have hle : E.vars 115 ≤ E.vars 101 := by rw [BitVec.le_def, ha, hb]; exact Nat.le_of_lt hba
  have hs : (E.vars 101 - E.vars 115).toNat = a - b := by rw [BitVec.toNat_sub_of_le hle, ha, hb]
  have hlt : min (a - b) c < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (hc ▸ (E.vars 114).isLt)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  simp only [nS, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.ult, hs, hc]
  split
  · rename_i h
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h
    rw [hc]
    omega
  · rename_i h
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, Decidable.not_not] at h
    rw [hs]
    omega

/-- A 64-bit value is the `BitVec.ofNat` of its `toNat`. -/
theorem eq_ofNat_of_toNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A byte in `[o, o + n)` of a range from `rsp + o` (no wrap): the address is `rsp + (o + i)`. -/
theorem add_off (b : BitVec 64) (o i : Nat) : b + BitVec.ofNat 64 o + BitVec.ofNat 64 i = b + BitVec.ofNat 64 (o + i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A byte of `[lo, hi)` of region 0, `hi` within the frame region, is a byte of `dirtyAll`. -/
theorem inLim_dirty0 [Kraken.Labels] {E : Env} {l : List (Nat × Nat × Nat)} {lo hi : Nat} (hhi : hi ≤ frameSize + 8)
    {a : BitVec 64} (h : InLim E (l ++ dirtyAll ++ [(0, lo, hi)]) a) (hl : ∀ q ∈ l, q ∈ dirtyAll) : InLim E dirtyAll a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [List.mem_append, List.mem_singleton] at hq
  rcases hq with (hq | hq) | rfl
  · exact ⟨q, hl q hq, b, sz, hb, h1, h2⟩
  · exact ⟨q, hq, b, sz, hb, h1, h2⟩
  · refine ⟨(0, 0, frameSize + 8), List.mem_cons_self .., b, sz, hb, by simp only; omega, by simp only at h2 ⊢; omega⟩

section
variable [Host] {k : Nat} {J : Job}

theorem Start.frame_noWrap (hJ : Start J) : NoWrap (Fragment.fragBase J.m0) (frameSize + 8) := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  exact Block.frame_noWrap hpre.2.2.2.2.1 hJ.s8 hpre.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem Start.t56_noWrap (hJ : Start J) : NoWrap (addrOf gPowTablesLabel) 56 := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  exact hpre.2.1.2.2.2.2.2.2.2.2.1.1.2.1

/-- **An edge keeps the start's ghosts.** -/
theorem gOf_keep {σ : List (Nat × Sym)} (h : keepOk σ = true) {c : Cut2} {kk : Nat}
    {g : Nat → BitVec 64} {d : MachineData} {x : Nat} (hx : x ∈ 17 :: keepG) :
    gOf σ (c.envAt kk g d) x = g x :=
  gOf_of_sv (beq_iff_eq.mp (List.all_eq_true.mp h x hx))

/-- **`Common` after a leaf that writes only the frame**, the ghosts `keepG` kept. -/
theorem common_leaf (hJ : Start J) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st)
    (h0 : A.rs[0]? = some (17, frameSize + 8)) (hc : Common J g st.data) {Sy : SState} {d : MachineData}
    (hm : Match (A.envAt k g st.data) Sy d) (hw : writesWithin Sy [(0, 0, frameSize + 8)] = true)
    {g' : Nat → BitVec 64} (hg : ∀ x ∈ keepG, g' x = g x) : Common J g' d := by
  obtain ⟨Fresh, d0, hJ'⟩ := hJ.pre
  obtain ⟨⟨σ, hrt⟩, hdf, hkg⟩ := hc
  have hr0 := Fragment.region0 hA h0 st.data
  have hfnw := hJ.frame_noWrap
  obtain ⟨-, -, hfr⟩ := offs_of_pre hJ' hJ.s8
  refine ⟨⟨σ, hrt.frame (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hw) fun p hp => ?_⟩, hm.df.trans hdf,
    fun x hx => (hg x hx).trans (hkg x hx)⟩
  have hF : InFrameB J.m0 frameSize p := Fragment.inFrag_of_inLim hr0 hfnw (by decide) hp
  obtain ⟨hoff, hsome⟩ := hfr p hF
  refine ⟨hrt.offRt hoff hsome, fun hT => not_fillJ_of_frame hJ' hJ.s8 hF (fillJ_of_reads (.inr (.inr hT))),
    hrt.not_blocks hoff hsome ?_, hsome⟩
  rintro ⟨b, hb, hin⟩
  obtain ⟨-, -, -, -, hstk, -, -, -, ⟨-, hheap⟩, -, -, -, hnw, -, hblk⟩ := hJ'
  rcases inFrameB_cases hJ.s8 hstk hnw hF with h | h
  · exact hheap b hb p hin (scratchRet_of_scratch h)
  · exact hblk b hb p hin h

/-- **`Common` after a call** entered at the frame's base with `Sc + 8 ≤ S` bytes of stack, writing only its stack
and the frame, keeping the direction flag, the ghosts `keepG` kept. -/
theorem common_call (hJ : Start J) {Sc : Nat} (hSc : Sc + 8 ≤ J.S) {d1 d2 : MachineData}
    (hrsp1 : rspOf d1 = Fragment.fragBase J.m0) {g : Nat → BitVec 64} (hC : Common J g d1) (hk : Kept d1.dmem d2.dmem)
    {W : BitVec 64 → Prop} (hW : ∀ p, W p → InFrameB J.m0 frameSize p)
    (hso : SameOutside d1.dmem d2.dmem (fun p => W p ∨ scratch d1 Sc p)) (hdf : d2.df = d1.df)
    {g' : Nat → BitVec 64} (hg : ∀ x ∈ keepG, g' x = g x) : Common J g' d2 := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  have hS := hpre.2.2.2.2.1
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, hfr⟩ := offs_of_pre hpre hJ.s8
  obtain ⟨⟨σ1, hrt⟩, hdf1, hkg⟩ := hC
  refine ⟨⟨σ1, hrt.frame hk hso fun p hp => ?_⟩, hdf.trans hdf1, fun x hx => (hg x hx).trans (hkg x hx)⟩
  rcases hp with hp | hp
  · have hF : InFrameB J.m0 frameSize p := hW p hp
    obtain ⟨hoff, hsome⟩ := hfr p hF
    refine ⟨hrt.offRt hoff hsome, fun hT => not_fillJ_of_frame hpre hJ.s8 hF (fillJ_of_reads (.inr (.inr hT))),
      hrt.not_blocks hoff hsome ?_, hsome⟩
    rintro ⟨b, hb, hin⟩
    obtain ⟨-, -, -, -, -, -, -, -, ⟨-, hheap⟩, -, -, -, -, -, hblk⟩ := hpre
    rcases inFrameB_cases hJ.s8 hS hnw hF with h | h
    · exact hheap b hb p hin (scratchRet_of_scratch h)
    · exact hblk b hb p hin h
  · obtain ⟨hoff, hsome, hT, hbl⟩ := stack_byte hpre hJ.s8 (scratch_below hrsp1 hSc hS.1 hnw hp).1
    exact ⟨hrt.offRt hoff hsome, hT, hrt.not_blocks hoff hsome hbl, hsome⟩

/-- **A GOT slot's word** (`memset`'s or `memcpy`'s, region `r`, base ghost `v`) is the function's address at
every cut whose dirty bytes are the frame's or `TABLES`'. -/
theorem got_load (hJ : Start J) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st) {r v : Nat} {l : Label}
    (hl : l = "memset" ∨ l = "memcpy") (hr : c.rs[r]? = some (v, 8)) (hv : g v = gotAddr l)
    (hd : ∀ a, InLim (c.envAt k g st.data) c.dirty a → InFrameB J.m0 frameSize a ∨ T56 a) :
    Int64.ofBitVec ((c.envAt k g st.data).load r 0 8) = Kraken.Labels.label! l := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  have hl' : l ∈ runtimeSyms := by rcases hl with rfl | rfl <;> simp [runtimeSyms]
  have hgs : GotSlots J.σ0 J.m0.dmem := hpre.2.2.2.2.2.2.1.2.2
  obtain ⟨-, hT56, hfr⟩ := offs_of_pre hpre hJ.s8
  have hb : (c.envAt k g st.data).regions[r]? = some (gotAddr l, 8) := by
    show (c.regions g)[r]? = _
    rw [Cut.regions_get, hr, Option.map_some, hv]
  have hx : (c.envAt k g st.data).load r 0 8 = (Kraken.Labels.label! l).toBitVec := by
    refine ProverAsm.Bus.X64.LayoutTables.load_of_bytes fun i hi => ?_
    rw [Env.base_eq hb, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    show st.data.dmem.get? _ = _
    rw [hA.frame _ fun h => ?_, ProverAsm.Bus.X64.LayoutTables.GotSlots.byte hgs hl' hi]
    rcases h with h | h | h | h
    · rcases hd _ h with h | h
      · exact ne_got_of_offRt (hfr _ h).1 hl' hi rfl
      · exact ne_got_of_offRt (hT56 _ h) hl' hi rfl
    · exact h
    · exact not_outB_of_got hpre hl' hi h
    · have := (hgs.1 l hl').1.1 i hi
      unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  rw [hx]
  rfl

/-- A cut past the start: the frame region 0, `TABLES` region 4 (base ghost 21), the GOT slots of `memset` and
`memcpy` regions 5 and 6 (ghosts 22 and 23), the dirty ranges `dirtyAll`. -/
structure KCut (c : Cut2) : Prop where
  r0 : c.rs[0]? = some (17, frameSize + 8)
  r4 : c.rs[4]? = some (21, 56)
  r5 : c.rs[5]? = some (22, 8)
  r6 : c.rs[6]? = some (23, 8)
  dirty : c.dirty = dirtyAll

omit [Host] in
theorem frameCut_kcut (i : Nat) (rg : List (Reg64 × Sym)) (ws : List Write) : KCut (frameCut i rg ws) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **A dirty byte of a cut past the start** is a frame byte or one of `TABLES`'. -/
theorem KCut.dirty_cases (hJ : Start J) {c : Cut2} (hc : KCut c) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st)
    (h21 : g 21 = addrOf gPowTablesLabel) {a : BitVec 64} (h : InLim (c.envAt k g st.data) c.dirty a) :
    InFrameB J.m0 frameSize a ∨ T56 a :=
  Block.dirty_cases hA hc.r0 hc.r4 hc.dirty h21 hJ.frame_noWrap hJ.t56_noWrap h

/-- **A byte of `dirtyAll` under `A`'s regions is one under `B`'s**, regions 0 and 4 the same. -/
theorem inLim_keep {A B : Cut2} (hA0 : A.rs[0]? = some (17, frameSize + 8)) (hA4 : A.rs[4]? = some (21, 56))
    (hB0 : B.rs[0]? = some (17, frameSize + 8)) (hB4 : B.rs[4]? = some (21, 56)) {kk kk' : Nat}
    {g g' : Nat → BitVec 64} {d d' : MachineData} (h17 : g' 17 = g 17) (h21 : g' 21 = g 21) {a : BitVec 64}
    (h : InLim (A.envAt kk g d) dirtyAll a) : InLim (B.envAt kk' g' d') dirtyAll a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  refine ⟨q, hq, b, sz, ?_, h1, h2⟩
  simp only [dirtyAll, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show (B.regions g')[0]? = _
    rw [Cut.regions_get, hB0, Option.map_some, h17]
    rw [show (A.envAt kk g d).regions[0]? = (A.regions g)[0]? from rfl, Cut.regions_get, hA0, Option.map_some] at hb
    exact hb
  · show (B.regions g')[4]? = _
    rw [Cut.regions_get, hB4, Option.map_some, h21]
    rw [show (A.envAt kk g d).regions[4]? = (A.regions g)[4]? from rfl, Cut.regions_get, hA4, Option.map_some] at hb
    exact hb

/-- The frame's byte at offset `o < frameSize` from RSP. -/
theorem frame_off_toNat (hJ : Start J) {o : Nat} (ho : o < frameSize) :
    (rspOf J.m0 + BitVec.ofNat 64 o).toNat = (rspOf J.m0).toNat + o := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold NoWrap at hnw
  exact Sym.toNat_add_ofNat _ _ (by simp only [frameSize] at hnw ho ⊢; omega)

omit [Host] in
/-- `fragBase + (o + 8)` is `rsp + o`. -/
theorem frag_off (m : MachineData) (o : Nat) :
    Fragment.fragBase m + BitVec.ofNat 64 (o + 8) = rspOf m + BitVec.ofNat 64 o := by
  unfold Fragment.fragBase
  rw [show o + 8 = 8 + o by omega, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- A byte of the frame from RSP is no byte of a callee's stack entered at the frame's base. -/
theorem frame_not_scratch (hJ : Start J) {Sc : Nat} (hSc : Sc + 8 ≤ J.S) {d1 : MachineData}
    (hrsp1 : rspOf d1 = Fragment.fragBase J.m0) {o : Nat} (ho : o < frameSize) :
    ¬ scratch d1 Sc (rspOf J.m0 + BitVec.ofNat 64 o) := fun h => by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  have hS := hpre.2.2.2.2.1
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine (scratch_below hrsp1 hSc hS.1 hnw h).2 ?_
  have hfnw := hJ.frame_noWrap
  unfold NoWrap at hfnw
  unfold InFrameB
  rw [ProverX64V3Clmul.Runtime.inRange_iff hfnw, frame_off_toNat hJ ho,
    Fragment.fragBase_toNat (by have := hS.1; have := hJ.s8; omega)]
  have := hS.1
  have := hJ.s8
  omega

/-- **A call of `memset` through its GOT slot** (region 5, base ghost 22) from cut `A` (region 0 the frame) to the cut
`B` after it, with `Sm + 8 ≤ S` bytes of stack: the `n` bytes from `rsp + o` zero, the rest of memory as at the call but
for `memset`'s stack, given what `B` asks of that. -/
theorem memset_call {Sm : Nat} (hms : MemsetSpec Sm) (hSm : Sm + 8 ≤ J.S) (hJ : Start J) {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 A P g st) (h0 : A.rs[0]? = some (17, frameSize + 8)) (h5 : A.rs[5]? = some (22, 8))
    (h22 : g 22 = gotAddr "memset") (hborn : A.born = [])
    (hdA : ∀ a, InLim (A.envAt k g st.data) A.dirty a → InFrameB J.m0 frameSize a ∨ T56 a)
    (hdf : st.data.df = false) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.callAt (.load 5 0 8) B.i)) {o n : Nat}
    (hrdi : S.reg .rdi = some (.ptr 0 ((o + 8 : Nat) : Int))) (hrsi : S.reg .rsi = some (.lit 0))
    (hrdx : S.reg .rdx = some (.lit n)) (hrsp : S.reg .rsp = some (.ptr 0 0)) (hn : 0 < n)
    (hon : o + n ≤ frameSize) {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {p : Nat}
    (hok : callOk2 σ res [] A B p S dirtyAll [(0, o + 8, o + 8 + n)] [] = true) (hp : B.rs.length ≤ p)
    (hcov : ∀ (d : MachineData) a, InLim (A.envAt k g st.data) (A.dirty ++ dirtyAll ++ [(0, o + 8, o + 8 + n)]) a →
      InLim (B.envAt k (gC σ res [] (A.envAt k g st.data) d) d) B.dirty a)
    (hal : ∀ (d : MachineData), ∀ q ∈ B.aliases,
      q.1.eval (B.envAt k (gC σ res [] (A.envAt k g st.data) d) d) =
        (B.envAt k (gC σ res [] (A.envAt k g st.data) d) d).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ (d : MachineData), ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC σ res [] (A.envAt k g st.data) d) d)).toNat < q.2)
    (hP : ∀ st2 : MachineState, Kept st1.data.dmem st2.data.dmem → st2.data.df = false →
      BytesAt st2.data.dmem (rspOf J.m0 + BitVec.ofNat 64 o) (List.replicate n 0) →
      SameOutside st1.data.dmem st2.data.dmem
        (fun q => InRange (rspOf J.m0 + BitVec.ofNat 64 o) n q ∨ scratch st1.data Sm q) →
      P' (gC σ res [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 ↦
      At2 k J.m0 8 J.Out H0 B P' (gC σ res [] (A.envAt k g st.data) st2.data) st2) st1 := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  have hstk := hpre.2.2.2.2.1
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmap : Mapped J.m0.dmem (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.1
  have hr0 := Fragment.region0 hA h0 st.data
  have hE0 : (A.envAt k g st.data).base 0 = Fragment.fragBase J.m0 := Env.base_eq hr0
  have h8 : 8 ≤ (rspOf J.m0).toNat := by have := hstk.1; have := hJ.s8; omega
  have hfb := Fragment.fragBase_toNat h8
  have hrsp1 : rspOf st1.data = Fragment.fragBase J.m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hE0]
    exact BitVec.add_zero _
  have hk1 : Kept J.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hdi : reg st1.data .rdi = rspOf J.m0 + BitVec.ofNat 64 o := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 ((o + 8 : Nat) : Int) = _
    rw [hE0, BitVec.ofInt_natCast, frag_off]
  have hn64 : n < 2 ^ 64 := by simp only [frameSize] at hon; omega
  have hdx : (reg st1.data .rdx).toNat = n := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx]
    show (BitVec.ofNat 64 n).toNat = n
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hsi : (reg st1.data .rsi).toNat = 0 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]
    rfl
  have hdN := frame_off_toNat hJ (o := o) (by omega)
  -- the bytes `memset` writes, from `rsp + o`
  have hin : ∀ q, InRange (rspOf J.m0 + BitVec.ofNat 64 o) n q →
      (rspOf J.m0).toNat + o ≤ q.toNat ∧ q.toNat < (rspOf J.m0).toNat + o + n := fun q h => by
    unfold NoWrap at hnw
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hdN]; simp only [frameSize] at hnw hon; omega), hdN] at h
    exact h
  have hPc : MemsetPre st1.data ∧ StackOk st1.data Sm ∧ st1.data.df = false := by
    refine ⟨⟨stackOk_call hstk (by omega) hrsp1 hk1, ?_, ?_, ?_⟩, stackOk_call hstk hSm hrsp1 hk1,
      hm.df.trans hdf⟩
    · show Mapped _ (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hdi, hdx]
      intro i hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hk1 _ (hmap (o + i) (by omega))
    · show NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hdi, hdx]
      unfold NoWrap at hnw ⊢
      rw [hdN]
      simp only [frameSize] at hnw hon ⊢
      omega
    · show Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
      rw [hdi, hdx, hrsp1]
      unfold Apart
      rw [hdN, hfb]
      omega
  have ht := got_load hJ hA (l := "memset") (.inl rfl) h5 h22 hdA
  refine At2.callAt hA hm hpc ht hms hPc rfl hok (Rc := scratch st1.data Sm) fun st2 hq => ?_
  obtain ⟨⟨⟨dm, ⟨-, hbytes, hso, hsaved⟩, hscr⟩, hkept⟩, hdf2⟩ := hq
  have hnsc : ∀ q, InRange (rspOf J.m0 + BitVec.ofNat 64 o) n q → ¬ scratch st1.data Sm q := fun q h hs => by
    obtain ⟨h1, h2⟩ := hin q h
    have hq : q = rspOf J.m0 + BitVec.ofNat 64 (q.toNat - (rspOf J.m0).toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [Sym.toNat_add_ofNat _ _ (by have := q.isLt; omega)]
      omega
    rw [hq] at hs
    exact frame_not_scratch hJ hSm hrsp1 (o := q.toNat - (rspOf J.m0).toNat) (by omega) hs
  have hso2 : SameOutside st1.data.dmem st2.data.dmem
      (fun q => InRange (rspOf J.m0 + BitVec.ofNat 64 o) n q ∨ scratch st1.data Sm q) := fun q h => by
    rw [hscr q fun h' => h (.inr h'), hso q fun h' => h (.inl (by rwa [hdi, hdx] at h'))]
  refine ⟨⟨hso2.mono fun q h => ?_, fun a h => .inl (scratch_outB hrsp1 hSm hstk.1 hnw h),
      fun r b n' hr j hj h => ?_, hkept, hsaved.1⟩,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none hp, hal st2.data, hbd st2.data,
    fun a h => .inl (hcov st2.data a (h.resolve_right id)), ?_⟩
  · rcases h with h | h
    · refine .inl ⟨(0, o + 8, o + 8 + n), List.mem_singleton_self _, _, _, hr0, ?_⟩
      obtain ⟨h1, h2⟩ := hin q h
      simp only
      rw [hfb]
      omega
    · exact .inr (.inl h)
  · refine hA.outer r b n' hr (by rw [hborn]; exact List.not_mem_nil) j hj ?_
    exact scratch_outB hrsp1 hSm hstk.1 hnw h
  · refine hP st2 hkept hdf2 (fun i hi => ?_) hso2
    simp only [List.length_replicate] at hi
    have hb := hbytes i (by simp only [List.length_replicate, hdx]; exact hi)
    simp only [List.getElem_replicate, hsi, hdi] at hb
    simp only [List.getElem_replicate]
    rw [hscr _ (hnsc _ ?_)]
    · exact hb
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have := inRange_off (rspOf J.m0 + BitVec.ofNat 64 o) hi
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this

/-- **A call of `memcpy` through its GOT slot** (region 6, base ghost 23) from cut `A` (region 0 the frame) to the cut
`B` after it, with `Sm + 8 ≤ S` bytes of stack: the `n` bytes from `rsp + o` those from `rsp + os` (apart), the rest
of memory as at the call but for `memcpy`'s stack, given what `B` asks of that. -/
theorem memcpy_call {Sm : Nat} (hmc : MemcpySpec Sm) (hSm : Sm + 8 ≤ J.S) (hJ : Start J) {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 A P g st) (h0 : A.rs[0]? = some (17, frameSize + 8)) (h6 : A.rs[6]? = some (23, 8))
    (h23 : g 23 = gotAddr "memcpy") (hborn : A.born = [])
    (hdA : ∀ a, InLim (A.envAt k g st.data) A.dirty a → InFrameB J.m0 frameSize a ∨ T56 a)
    (hdf : st.data.df = false) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.callAt (.load 6 0 8) B.i)) {o os n : Nat}
    (hrdi : S.reg .rdi = some (.ptr 0 ((o + 8 : Nat) : Int))) (hrsi : S.reg .rsi = some (.ptr 0 ((os + 8 : Nat) : Int)))
    (hrdx : S.reg .rdx = some (.lit n)) (hrsp : S.reg .rsp = some (.ptr 0 0)) (hn : 0 < n)
    (hon : o + n ≤ frameSize) (hosn : os + n ≤ frameSize) (hap : os + n ≤ o ∨ o + n ≤ os)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {p : Nat}
    (hok : callOk2 σ res [] A B p S dirtyAll [(0, o + 8, o + 8 + n)] [] = true) (hp : B.rs.length ≤ p)
    (hcov : ∀ (d : MachineData) a, InLim (A.envAt k g st.data) (A.dirty ++ dirtyAll ++ [(0, o + 8, o + 8 + n)]) a →
      InLim (B.envAt k (gC σ res [] (A.envAt k g st.data) d) d) B.dirty a)
    (hal : ∀ (d : MachineData), ∀ q ∈ B.aliases,
      q.1.eval (B.envAt k (gC σ res [] (A.envAt k g st.data) d) d) =
        (B.envAt k (gC σ res [] (A.envAt k g st.data) d) d).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ (d : MachineData), ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC σ res [] (A.envAt k g st.data) d) d)).toNat < q.2)
    (hP : ∀ st2 : MachineState, Kept st1.data.dmem st2.data.dmem → st2.data.df = false →
      (∀ i < n, st2.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 (o + i)) =
        st1.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 (os + i))) →
      SameOutside st1.data.dmem st2.data.dmem
        (fun q => InRange (rspOf J.m0 + BitVec.ofNat 64 o) n q ∨ scratch st1.data Sm q) →
      P' (gC σ res [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 ↦
      At2 k J.m0 8 J.Out H0 B P' (gC σ res [] (A.envAt k g st.data) st2.data) st2) st1 := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  have hstk := hpre.2.2.2.2.1
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmap : Mapped J.m0.dmem (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.1
  have hr0 := Fragment.region0 hA h0 st.data
  have hE0 : (A.envAt k g st.data).base 0 = Fragment.fragBase J.m0 := Env.base_eq hr0
  have h8 : 8 ≤ (rspOf J.m0).toNat := by have := hstk.1; have := hJ.s8; omega
  have hfb := Fragment.fragBase_toNat h8
  have hrsp1 : rspOf st1.data = Fragment.fragBase J.m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hE0]
    exact BitVec.add_zero _
  have hk1 : Kept J.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hdi : reg st1.data .rdi = rspOf J.m0 + BitVec.ofNat 64 o := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 ((o + 8 : Nat) : Int) = _
    rw [hE0, BitVec.ofInt_natCast, frag_off]
  have hsi : reg st1.data .rsi = rspOf J.m0 + BitVec.ofNat 64 os := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 ((os + 8 : Nat) : Int) = _
    rw [hE0, BitVec.ofInt_natCast, frag_off]
  have hn64 : n < 2 ^ 64 := by simp only [frameSize] at hon; omega
  have hdx : (reg st1.data .rdx).toNat = n := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx]
    show (BitVec.ofNat 64 n).toNat = n
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hdN := frame_off_toNat hJ (o := o) (by omega)
  have hsN := frame_off_toNat hJ (o := os) (by omega)
  have hin : ∀ q, InRange (rspOf J.m0 + BitVec.ofNat 64 o) n q →
      (rspOf J.m0).toNat + o ≤ q.toNat ∧ q.toNat < (rspOf J.m0).toNat + o + n := fun q h => by
    unfold NoWrap at hnw
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hdN]; simp only [frameSize] at hnw hon; omega), hdN] at h
    exact h
  have hPc : MemcpyPre st1.data ∧ StackOk st1.data Sm ∧ st1.data.df = false := by
    refine ⟨⟨stackOk_call hstk (by omega) hrsp1 hk1, ?_, ?_, ?_, ?_, ?_, ?_⟩, stackOk_call hstk hSm hrsp1 hk1,
      hm.df.trans hdf⟩
    · show Mapped _ (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hdi, hdx]
      intro i hi
      rw [add_off]
      exact hk1 _ (hmap (o + i) (by omega))
    · show Mapped _ (reg st1.data .rsi) (reg st1.data .rdx).toNat
      rw [hsi, hdx]
      intro i hi
      rw [add_off]
      exact hk1 _ (hmap (os + i) (by omega))
    · show NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hdi, hdx]
      unfold NoWrap at hnw ⊢
      rw [hdN]
      simp only [frameSize] at hnw hon ⊢
      omega
    · show NoWrap (reg st1.data .rsi) (reg st1.data .rdx).toNat
      rw [hsi, hdx]
      unfold NoWrap at hnw ⊢
      rw [hsN]
      simp only [frameSize] at hnw hosn ⊢
      omega
    · show Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (reg st1.data .rsi) (reg st1.data .rdx).toNat
      rw [hdi, hsi, hdx]
      unfold Apart
      rw [hdN, hsN]
      omega
    · show Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
      rw [hdi, hdx, hrsp1]
      unfold Apart
      rw [hdN, hfb]
      omega
  have ht := got_load hJ hA (l := "memcpy") (.inr rfl) h6 h23 hdA
  refine At2.callAt hA hm hpc ht hmc hPc rfl hok (Rc := scratch st1.data Sm) fun st2 hq => ?_
  obtain ⟨⟨⟨dm, ⟨-, hbytes, hso, hsaved⟩, hscr⟩, hkept⟩, hdf2⟩ := hq
  have hnsc : ∀ q, InRange (rspOf J.m0 + BitVec.ofNat 64 o) n q → ¬ scratch st1.data Sm q := fun q h hs => by
    obtain ⟨h1, h2⟩ := hin q h
    have hq : q = rspOf J.m0 + BitVec.ofNat 64 (q.toNat - (rspOf J.m0).toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [Sym.toNat_add_ofNat _ _ (by have := q.isLt; omega)]
      omega
    rw [hq] at hs
    exact frame_not_scratch hJ hSm hrsp1 (o := q.toNat - (rspOf J.m0).toNat) (by omega) hs
  have hso2 : SameOutside st1.data.dmem st2.data.dmem
      (fun q => InRange (rspOf J.m0 + BitVec.ofNat 64 o) n q ∨ scratch st1.data Sm q) := fun q h => by
    rw [hscr q fun h' => h (.inr h'), hso q fun h' => h (.inl (by rwa [hdi, hdx] at h'))]
  refine ⟨⟨hso2.mono fun q h => ?_, fun a h => .inl (scratch_outB hrsp1 hSm hstk.1 hnw h),
      fun r b n' hr j hj h => ?_, hkept, hsaved.1⟩,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none hp, hal st2.data, hbd st2.data,
    fun a h => .inl (hcov st2.data a (h.resolve_right id)), ?_⟩
  · rcases h with h | h
    · refine .inl ⟨(0, o + 8, o + 8 + n), List.mem_singleton_self _, _, _, hr0, ?_⟩
      obtain ⟨h1, h2⟩ := hin q h
      simp only
      rw [hfb]
      omega
    · exact .inr (.inl h)
  · refine hA.outer r b n' hr (by rw [hborn]; exact List.not_mem_nil) j hj ?_
    exact scratch_outB hrsp1 hSm hstk.1 hnw h
  · refine hP st2 hkept hdf2 (fun i hi => ?_) hso2
    have hb := hbytes i (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range, hdx]; exact hi)
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, hdi, hsi, hdx] at hb
    have hq : InRange (rspOf J.m0 + BitVec.ofNat 64 o) n (rspOf J.m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
      inRange_off _ hi
    rw [← add_off, hscr _ (hnsc _ hq), hb, add_off]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hk1 _ (hmap (os + i) (by omega)))
    rw [hv]
    rfl

/-- **A byte the claims read, none of `TABLES`', is the start's** at a cut past the start. -/
theorem reads_same (hJ : Start J) {c : Cut2} (hc : KCut c) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st)
    (h21 : g 21 = addrOf gPowTablesLabel) {p : BitVec 64} (hp : FillReads .keccak J.y J.a p) (hT : ¬ T56 p) :
    st.data.dmem.get? p = J.m0.dmem.get? p := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  refine hA.frame p fun h => ?_
  rcases h with h | h | h | h
  · rcases hc.dirty_cases hJ hA h21 h with h | h
    · exact not_fillJ_of_frame hpre hJ.s8 h (fillJ_of_reads hp)
    · exact hT h
  · exact h
  · exact not_outB_of_fillReads hpre hp h
  · have := FillInv.isSome hpre.2.1 hp
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- **A byte of a read-only table** of the fills' (`tableFillTables`, `keccakFTables`, …): one the claims read, none of
`TABLES`'. -/
theorem table_reads (hJ : Start J) {t : Label × List UInt8}
    (ht : t ∈ ProverAsm.Statement.Build.X64.tableFillTables ++ ProverAsm.Statement.Build.X64.unwrittenCellTables ++
      ProverAsm.Statement.Keccak.keccakFTables) {i : Nat} (hi : i < t.2.length) :
    FillReads .keccak J.y J.a ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) ∧
      ¬ T56 ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  have hreg : InRegions (fillEnvRegions .keccak J.y ++ fillRodata) ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) :=
    ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)), inRange_off _ hi⟩
  exact ⟨.inl hreg, hpre.2.1.2.2.2.2.2.2.2.2.2.2.2.1 _ (.inl hreg)⟩

/-- **A call of `keccak_f`** from cut `A` (region 0 the frame) to the cut `B` after it, with `keccakFStack + 8 ≤ S`
bytes of stack, on the 200 bytes from `rsp + o` in the frame: they permuted, the rest of memory as at the call but for
`keccak_f`'s stack, given what `B` asks of that. -/
theorem keccakF_call (hkf : ProverAsm.Statement.Keccak.KeccakFSpec)
    (hSk : ProverAsm.Statement.Keccak.keccakFStack + 8 ≤ J.S) (hJ : Start J) {A B : Cut2} (hcA : KCut A)
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 A P g st) (h21 : g 21 = addrOf gPowTablesLabel) (hborn : A.born = [])
    (hdf : st.data.df = false) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hw : writesWithin S [(0, 0, frameSize + 8)] = true)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call ProverAsm.Statement.Keccak.keccakFSym B.i)) {o : Nat}
    (hdi : reg st1.data .rdi = rspOf J.m0 + BitVec.ofNat 64 o) (hrsp : S.reg .rsp = some (.ptr 0 0))
    (ho : o + 200 ≤ frameSize)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {p : Nat}
    (hok : callOk2 σ res [] A B p S [(0, 0, frameSize + 8)] [(0, o + 8, o + 208)] [] = true) (hp : B.rs.length ≤ p)
    (hcov : ∀ (d : MachineData) a,
      InLim (A.envAt k g st.data) (A.dirty ++ [(0, 0, frameSize + 8)] ++ [(0, o + 8, o + 208)]) a →
      InLim (B.envAt k (gC σ res [] (A.envAt k g st.data) d) d) B.dirty a)
    (hal : ∀ (d : MachineData), ∀ q ∈ B.aliases,
      q.1.eval (B.envAt k (gC σ res [] (A.envAt k g st.data) d) d) =
        (B.envAt k (gC σ res [] (A.envAt k g st.data) d) d).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ (d : MachineData), ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC σ res [] (A.envAt k g st.data) d) d)).toNat < q.2)
    (hP : ∀ st2 : MachineState, Kept st1.data.dmem st2.data.dmem → st2.data.df = false →
      BytesAt st2.data.dmem (rspOf J.m0 + BitVec.ofNat 64 o) (ProverAsm.Statement.Transcript.lanesBytes
        (LeanVM.Semantics.keccakF1600 (ProverAsm.Statement.Keccak.lanesOf
          (bytesOf st1.data.dmem (rspOf J.m0 + BitVec.ofNat 64 o) 200)))) →
      SameOutside st1.data.dmem st2.data.dmem
        (fun q => InRange (rspOf J.m0 + BitVec.ofNat 64 o) 200 q ∨
          scratch st1.data ProverAsm.Statement.Keccak.keccakFStack q) →
      P' (gC σ res [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 ↦
      At2 k J.m0 8 J.Out H0 B P' (gC σ res [] (A.envAt k g st.data) st2.data) st2) st1 := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  have hstk := hpre.2.2.2.2.1
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmap : Mapped J.m0.dmem (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.1
  have hr0 := Fragment.region0 hA hcA.r0 st.data
  have hE0 : (A.envAt k g st.data).base 0 = Fragment.fragBase J.m0 := Env.base_eq hr0
  have h8 : 8 ≤ (rspOf J.m0).toNat := by have := hstk.1; have := hJ.s8; omega
  have hfb := Fragment.fragBase_toNat h8
  have hrsp1 : rspOf st1.data = Fragment.fragBase J.m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hE0]
    exact BitVec.add_zero _
  have hk1 : Kept J.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hdN := frame_off_toNat hJ (o := o) (by omega)
  have hkS : ProverAsm.Statement.Keccak.keccakFStack = 280 := rfl
  have hin : ∀ q, InRange (rspOf J.m0 + BitVec.ofNat 64 o) 200 q →
      (rspOf J.m0).toNat + o ≤ q.toNat ∧ q.toNat < (rspOf J.m0).toNat + o + 200 := fun q h => by
    unfold NoWrap at hnw
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hdN]; simp only [frameSize] at hnw ho; omega), hdN] at h
    exact h
  have hts : ∀ t ∈ ProverAsm.Statement.Keccak.keccakFTables, t ∈ ProverAsm.Statement.Build.X64.tableFillTables ++
      ProverAsm.Statement.Build.X64.unwrittenCellTables ++ ProverAsm.Statement.Keccak.keccakFTables :=
    fun t ht => List.mem_append_right _ ht
  have hrd : ∀ t ∈ ProverAsm.Statement.Keccak.keccakFTables, ∀ i < t.2.length,
      st1.data.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) =
        J.m0.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) := fun t ht i hi => by
    obtain ⟨hr, hT⟩ := table_reads hJ (hts t ht) hi
    rw [hm.sameOutside_within hA.wf hw _ fun h => not_fillJ_of_frame hpre hJ.s8
      (Fragment.inFrag_of_inLim hr0 hJ.frame_noWrap (by decide) h) (fillJ_of_reads hr)]
    exact reads_same hJ hcA hA h21 hr hT
  have hPc : ProverAsm.Statement.Keccak.KeccakFPre st1.data := by
    refine ⟨hm.df.trans hdf, stackOk_call hstk hSk hrsp1 hk1,
      ProverAsm.Bus.X64.LayoutTables.tablesAt_below (tablesAt_of_pre hpre hts (by decide)) hstk.1 hSk
        (by rw [hrsp1]) hrd, ⟨?_, ?_, ?_⟩, fun t ht => ?_⟩
    · rw [hdi]
      intro i hi
      rw [add_off]
      exact hk1 _ (hmap (o + i) (by omega))
    · rw [hdi]
      unfold NoWrap at hnw ⊢
      rw [hdN]
      simp only [frameSize] at hnw ho ⊢
      omega
    · have hst : (ProverAsm.Statement.stackOf st1.data ProverAsm.Statement.Keccak.keccakFStack).toNat =
          (rspOf J.m0).toNat - 288 := by
        unfold ProverAsm.Statement.stackOf
        rw [hrsp1, Fragment.sub_toNat (by rw [hfb, hkS]; have := hstk.1; omega), hfb, hkS]
        omega
      rw [hdi]
      show _ + 200 ≤ _ ∨ _ + (ProverAsm.Statement.Keccak.keccakFStack + 8) ≤ _
      rw [hst, hdN, hkS]
      have := hstk.1
      omega
    · have hap := frame_apart_reads hpre hJ.s8 (List.length_pos_iff.mpr (by
        simp only [ProverAsm.Statement.Keccak.keccakFTables, List.mem_singleton] at ht; subst ht; decide))
        (tablesAt_of_pre hpre hts (by decide) t ht).2.2.1 fun i hi => (table_reads hJ (hts t ht) hi).1
      rw [hdi]
      unfold Apart at hap ⊢
      rw [hdN]
      rw [hfb] at hap
      omega
  refine At2.call hA hm hpc hkf hPc rfl hok (Rc := scratch st1.data ProverAsm.Statement.Keccak.keccakFStack)
    fun st2 hq => ?_
  obtain ⟨hbytes, ⟨hso, hsaved⟩, hdf2⟩ := hq
  rw [hdi] at hbytes hso
  have hso2 : SameOutside st1.data.dmem st2.data.dmem
      (fun q => InRange (rspOf J.m0 + BitVec.ofNat 64 o) 200 q ∨
        scratch st1.data ProverAsm.Statement.Keccak.keccakFStack q) := hso
  refine ⟨⟨hso2.mono fun q h => ?_, fun a h => .inl (scratch_outB hrsp1 hSk hstk.1 hnw h),
      fun r b n' hr j hj h => ?_, hsaved.2, hsaved.1⟩,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none hp, hal st2.data, hbd st2.data,
    fun a h => .inl (hcov st2.data a (h.resolve_right id)), hP st2 hsaved.2 hdf2 hbytes hso2⟩
  · rcases h with h | h
    · refine .inl ⟨(0, o + 8, o + 208), List.mem_singleton_self _, _, _, hr0, ?_⟩
      obtain ⟨h1, h2⟩ := hin q h
      simp only
      rw [hfb]
      omega
    · exact .inr (.inl h)
  · refine hA.outer r b n' hr (by rw [hborn]; exact List.not_mem_nil) j hj ?_
    exact scratch_outB hrsp1 hSk hstk.1 hnw h

end

end

end ProverAsm.Layout.FillJob.Keccak
