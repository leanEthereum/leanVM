module

public import ProverAsm.Layout.FillJob.Jump.Facts
public import ProverAsm.Layout.FillJob.Jump.Walks
public import ProverAsm.Layout.FillJob.Block.ClmulCall
public import ProverAsm.Contract.Layout.F64Inv
public import ProverAsm.Layout.FillJob.Block.Mul
public import ProverAsm.FieldE.F64
public meta import ProverAsm.Commit.X64.StandardMul
public meta import ProverAsm.Layout.FillJob.Jump.Walks

/-!
# `JUMP`'s block closure: a cut's step, and what the steps share

`StepOk k J n`, cut `n`'s step: from `node n` with its facts the machine reaches the piece's end (`Q`), a stop entry,
or a cut of smaller measure. `Pre J`, the job's start. What the steps share:

- `frame_word`, `dirty_cases`: a kept frame word's bytes, a dirty byte a frame byte or one of `TABLES`';
- `common_leaf_pre`: `Common` after a leaf that writes only the frame; `reads_same_pre`: a byte the claims read,
  none of `TABLES`', holds the start's;
- `stop_leaf`, `stop897`: a leaf at a panic block (`931`, `943`: `panic_bounds_check`; `897`: `panic_fmt`) reaches a
  stop entry;
- `invCall_step`: a call of `F64::inv` (`InvTablesSpec`) from a cut to the cut after it.
-/

namespace ProverAsm.Layout.FillJob.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks)
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Contract.Layout.FillJobJump (code frameSize bufOff keep regs FrameAt)
open ProverAsm.Contract.Layout.F64Inv (InvTablesSpec InvTablesPre InvTablesPost invTables)
open LeanVM.Parameters (K)

set_option Elab.async false

@[expose] public section

section
variable [Host]

/-- The heap part of the cuts: none. -/
abbrev H0 : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- The piece's end: at `FillPieces.jumpTl` with `FillBlockPost`, or a stop entry. -/
def Q (k : Nat) (J : Job) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + FillPieces.jumpTl) ∧
    FillBlockPost J.rt J.S frameSize bufOff keep regs .jump J.T J.tbs J.off J.a J.σ0 J.lines J.t J.m0 st.data) ∨
    AtStop st

/-- **Cut `n`'s step**: to the end, a stop entry, or a cut of smaller measure. -/
def StepOk (k : Nat) (J : Job) (n : Nat) : Prop :=
  ∀ g st, At2 k J.m0 8 J.Out H0 (node n) (fact J n) g st →
    Eventually (step1 Host.exe) (fun st' ↦ Q k J st' ∨ ∃ n' g',
      At2 k J.m0 8 J.Out H0 (node n') (fact J n') g' st' ∧ μ J n' g' st'.data < μ J n g st.data) st

/-- The job of a start's state. -/
def job (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (y : FillEnv) (a : FillArgs)
    (σ : RtState) (lines : Nat → BitVec 64 × Nat) (t : Nat) (m0 : MachineData) : Job :=
  ⟨rt, S, T, tbs, off, y, a, σ, lines, t, m0⟩

/-- A job's start: `FillBlockPre` with some `d0`. -/
def Pre (J : Job) : Prop :=
  ∃ d0, FillBlockPre J.rt J.S frameSize bufOff .jump FrameAt J.T J.tbs J.off J.y J.a d0 J.σ0 J.lines J.t J.m0

/-- A frame word `o(%rsp)` (`o + 8 ≤ frameSize`) whose cut word holds the start's keeps its bytes. -/
theorem frame_word {k : Nat} {J : Job} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st)
    (h0 : c.rs[0]? = some (17, frameSize + 8)) (hmap : Mapped J.m0.dmem (rspOf J.m0) frameSize) {o : Nat}
    (ho : o + 8 ≤ frameSize) {v : Sym} (hw : (⟨0, o + 8, 8, v⟩ : Write) ∈ c.words)
    (hv : v.eval (c.envAt k g st.data) = BitVec.ofNat 64 (wordOf J.m0.dmem (rspOf J.m0 + BitVec.ofNat 64 o) 8))
    {i : Nat} (hi : i < 8) :
    st.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 (o + i)) =
      J.m0.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 (o + i)) := by
  have hr0 := Fragment.region0 hA h0 st.data
  have hk := hA.m.known _ hw i hi
  have hb : (c.envAt k g st.data).base 0 = Fragment.fragBase J.m0 := Env.base_eq hr0
  have ha : Fragment.fragBase J.m0 + BitVec.ofNat 64 (o + 8 + i) = rspOf J.m0 + BitVec.ofNat 64 (o + i) := by
    unfold Fragment.fragBase
    rw [show o + 8 + i = 8 + (o + i) by omega, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have hm0 := slot_byte_w (slotAt_self hmap ho) hi
  rw [ha] at hm0
  show (c.envAt k g st.data).mem0.get? _ = _
  rw [← ha, ← hb, hk, hv, hb, ha, hm0]

/-- A dirty byte of a cut whose dirty ranges are `dirtyAll`, region 5 `TABLES`: a frame byte or one of `TABLES`'. -/
theorem dirty_cases {k : Nat} {J : Job} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st)
    (h0 : c.rs[0]? = some (17, frameSize + 8)) (h5 : c.rs[5]? = some (22, 56)) (hd : c.dirty = dirtyAll)
    (h22 : g 22 = addrOf gPowTablesLabel) (hfnw : NoWrap (Fragment.fragBase J.m0) (frameSize + 8))
    (htnw : NoWrap (addrOf gPowTablesLabel) 56) {a : BitVec 64}
    (h : InLim (c.envAt k g st.data) c.dirty a) : InFrameB J.m0 frameSize a ∨ T56 a := by
  have hr0 := Fragment.region0 hA h0 st.data
  have hr5 : (c.envAt k g st.data).regions[5]? = some (addrOf gPowTablesLabel, 56) := by
    show (c.regions g)[5]? = _
    rw [Cut.regions_get, h5, Option.map_some, h22]
  rw [hd] at h
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [dirtyAll, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [hr0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    left
    unfold InFrameB
    unfold NoWrap at hfnw
    rw [inRange_iff hfnw]
    simp only [frameSize] at h1 h2 ⊢
    omega
  · rw [hr5, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    right
    unfold T56
    unfold NoWrap at htnw
    rw [inRange_iff htnw]
    simp only at h1 h2
    omega

omit [Host] in
/-- A start ghost of a frame word `o(%rsp)` is the word the start holds there. -/
theorem startG_word [Kraken.Labels] (y : FillEnv) (m0 : MachineData) {x : Nat} (hx : 200 ≤ x) :
    startG y m0 x = BitVec.ofNat 64 (wordOf m0.dmem (rspOf m0 + BitVec.ofNat 64 (8 * (x - 200))) 8) := by
  simp only [startG, show ¬ x < 18 by omega, hx, ↓reduceIte]

/-- The ghosts an edge keeps: ghost 17 (the frame's base) and the start's (`keepG`). -/
def keepOk (σ : List (Nat × Sym)) : Bool := svKeep σ (17 :: keepG)

omit [Host] in
theorem sv_of_svIs {σ : List (Nat × Sym)} {l : List (Nat × Sym)} (h : svIs σ l = true) {x : Nat} {e : Sym}
    (hx : (x, e) ∈ l) : sv σ x = e :=
  beq_iff_eq.mp (List.all_eq_true.mp h _ hx)

omit [Host] in
theorem gOf_of_sv [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {x : Nat} {e : Sym} (h : sv σ x = e) :
    gOf σ env x = e.eval env := by
  unfold gOf
  rw [h]

omit [Host] in
theorem gOf_svIs [Kraken.Labels] {σ : List (Nat × Sym)} {l : List (Nat × Sym)} (h : svIs σ l = true) {env : Env}
    {x : Nat} {e : Sym} (hx : (x, e) ∈ l) : gOf σ env x = e.eval env :=
  gOf_of_sv (beq_iff_eq.mp (List.all_eq_true.mp h _ hx))

/-- **An edge keeps the start's ghosts.** -/
theorem gOf_keep {σ : List (Nat × Sym)} (h : keepOk σ = true) {c : Cut2} {kk : Nat}
    {g : Nat → BitVec 64} {d : MachineData} {x : Nat} (hx : x ∈ 17 :: keepG) :
    gOf σ (c.envAt kk g d) x = g x :=
  gOf_of_sv (beq_iff_eq.mp (List.all_eq_true.mp h x hx))

/-- **`Common` after a leaf that writes only the frame**, the ghosts `keepG` kept. -/
theorem common_leaf_pre {k : Nat} {J : Job} {d0 : DataMem}
    (hJ : FillBlockPre J.rt J.S frameSize bufOff .jump FrameAt J.T J.tbs J.off J.y J.a d0 J.σ0 J.lines J.t J.m0)
    (hS8 : 8 ≤ J.S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) (h0 : A.rs[0]? = some (17, frameSize + 8))
    (hc : Common J g st.data) {Sy : SState} {d : MachineData} (hm : Match (A.envAt k g st.data) Sy d)
    (hw : writesWithin Sy [(0, 0, frameSize + 8)] = true) {g' : Nat → BitVec 64}
    (hg : ∀ x ∈ keepG, g' x = g x) : Common J g' d := by
  obtain ⟨⟨σ, hrt⟩, hdf, hkg⟩ := hc
  have hr0 := Fragment.region0 hA h0 st.data
  have hfnw := frame_noWrap hJ.2.2.2.2.1 hS8 hJ.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, hfr⟩ := offs_of_pre hJ hS8
  refine ⟨⟨σ, hrt.frame (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hw) fun p hp => ?_⟩, hm.df.trans hdf,
    fun x hx => (hg x hx).trans (hkg x hx)⟩
  have hF : InFrameB J.m0 frameSize p := Fragment.inFrag_of_inLim hr0 hfnw (by decide) hp
  obtain ⟨hoff, hsome⟩ := hfr p hF
  refine ⟨hrt.offRt hoff hsome, fun hT => not_fillJ_of_frame hJ hS8 hF (fillJ_of_reads (.inr (.inr hT))),
    hrt.not_blocks hoff hsome ?_⟩
  rintro ⟨b, hb, hin⟩
  obtain ⟨-, -, -, -, hstk, -, -, -, ⟨-, hheap⟩, -, -, -, hnw, -, hblk⟩ := hJ
  rcases inFrameB_cases hS8 hstk hnw hF with h | h
  · exact hheap b hb p hin (scratchRet_of_scratch h)
  · exact hblk b hb p hin h

/-- **A byte the claims read, none of `TABLES`', is the start's** at a cut with `dirtyAll` and `TABLES` region 5. -/
theorem reads_same_pre {k : Nat} {J : Job} {d0 : DataMem}
    (hJ : FillBlockPre J.rt J.S frameSize bufOff .jump FrameAt J.T J.tbs J.off J.y J.a d0 J.σ0 J.lines J.t J.m0)
    (hS8 : 8 ≤ J.S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) (h0 : A.rs[0]? = some (17, frameSize + 8))
    (h5 : A.rs[5]? = some (22, 56)) (hd : A.dirty = dirtyAll) (h22 : g 22 = addrOf gPowTablesLabel)
    {p : BitVec 64} (hp : FillReads .jump J.y J.a p) (hT : ¬ T56 p) :
    st.data.dmem.get? p = J.m0.dmem.get? p := by
  have hfnw := frame_noWrap hJ.2.2.2.2.1 hS8 hJ.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htnw : NoWrap (addrOf gPowTablesLabel) 56 := hJ.2.1.2.2.2.2.2.2.2.2.1.1.2.1
  refine hA.frame p fun h => ?_
  rcases h with h | h | h | h
  · rcases dirty_cases hA h0 h5 hd h22 hfnw htnw h with h | h
    · exact not_fillJ_of_frame hJ hS8 h (fillJ_of_reads hp)
    · exact hT h
  · exact h
  · exact not_outB_of_fillReads hJ hp h
  · have := FillInv.isSome hJ.2.1 hp
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

omit [Host] in
/-- `.LCPI426_0` is one of the fills' tables. -/
theorem lut_mem : (".LCPI426_0", ProverAsm.Statement.Commit.X64.nibbleReduceBytes) ∈
    ProverAsm.Statement.Build.X64.tableFillTables := by
  unfold ProverAsm.Statement.Build.X64.tableFillTables
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))

omit [Host] in
/-- The lookup's bytes are its two words'. -/
theorem lut_bytes :
    (∀ u < 8, ProverAsm.Statement.Commit.X64.nibbleReduceBytes[0 + u]? =
      some (Sym.byteOf (BitVec.ofNat 64 ProverAsm.Commit.X64.Standard.lutLo) u)) ∧
    (∀ u < 8, ProverAsm.Statement.Commit.X64.nibbleReduceBytes[8 + u]? =
      some (Sym.byteOf (BitVec.ofNat 64 ProverAsm.Commit.X64.Standard.lutHi) u)) := by decide +kernel

/-- **The product's lookup** (`.LCPI426_0`, region 9) at a cut with `dirtyAll` and `TABLES` region 5: its two
words, as `eval_mulR` asks. -/
theorem lut_loads {k : Nat} {J : Job} {d0 : DataMem}
    (hJ : FillBlockPre J.rt J.S frameSize bufOff .jump FrameAt J.T J.tbs J.off J.y J.a d0 J.σ0 J.lines J.t J.m0)
    (hS8 : 8 ≤ J.S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) (h0 : A.rs[0]? = some (17, frameSize + 8))
    (h5 : A.rs[5]? = some (22, 56)) (h9 : A.rs[9]? = some (26, 16)) (hd : A.dirty = dirtyAll)
    (h22 : g 22 = addrOf gPowTablesLabel) (h26 : g 26 = addrOf ".LCPI426_0") :
    (Sym.load 9 0 8).eval (A.envAt k g st.data) = BitVec.ofNat 64 ProverAsm.Commit.X64.Standard.lutLo ∧
      (Sym.load 9 8 8).eval (A.envAt k g st.data) = BitVec.ofNat 64 ProverAsm.Commit.X64.Standard.lutHi := by
  have hinv := hJ.2.1
  have mt := lut_mem
  have ml : (addrOf ".LCPI426_0", 16) ∈ fillEnvRegions .jump J.y ++ fillRodata :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨(".LCPI426_0", ProverAsm.Statement.Commit.X64.nibbleReduceBytes),
        List.mem_append_left _ (List.mem_append_left _ mt), rfl⟩))
  have hnw : NoWrap (addrOf ".LCPI426_0") 16 := hinv.2.2.2.2.2.2.2.2.2.1 _ ml
  have htnw : NoWrap (addrOf gPowTablesLabel) 56 := hinv.2.2.2.2.2.2.2.2.1.1.2.1
  have hap := t56_apart hinv (by decide) hnw fun i hi => .inl ⟨_, ml, inRange_off _ hi⟩
  have hby : BytesAt J.m0.dmem (addrOf ".LCPI426_0") ProverAsm.Statement.Commit.X64.nibbleReduceBytes :=
    (hinv.2.2.2.2.2.1 _ (List.mem_append_left _ (List.mem_append_left _ mt))).1
  have hsame : ∀ i < 16, st.data.dmem.get? (addrOf ".LCPI426_0" + BitVec.ofNat 64 i) =
      J.m0.dmem.get? (addrOf ".LCPI426_0" + BitVec.ofNat 64 i) := fun i hi =>
    reads_same_pre hJ hS8 hA h0 h5 hd h22 (.inl ⟨_, ml, inRange_off _ hi⟩)
      fun hT => not_both_of_apart hap htnw hnw hT (inRange_off _ hi)
  have hb9 : (A.envAt k g st.data).base 9 = addrOf ".LCPI426_0" := by
    have hr9 : (A.envAt k g st.data).regions[9]? = some (addrOf ".LCPI426_0", 16) := by
      show (A.regions g)[9]? = _
      rw [Cut.regions_get, h9, Option.map_some, h26]
    exact Env.base_eq hr9
  have hld : ∀ o, o ≤ 8 → ∀ w : BitVec 64,
      (∀ u < 8, ProverAsm.Statement.Commit.X64.nibbleReduceBytes[o + u]? = some (Sym.byteOf w u)) →
      (A.envAt k g st.data).load 9 o 8 = w := fun o ho w hw => load8_of_bytes fun u hu => by
    show st.data.dmem.get? _ = _
    rw [hb9, hsame _ (by omega), hby (o + u) (by
      rw [show ProverAsm.Statement.Commit.X64.nibbleReduceBytes.length = 16 from rfl]; omega)]
    have := hw u hu
    rw [List.getElem?_eq_getElem (by
      rw [show ProverAsm.Statement.Commit.X64.nibbleReduceBytes.length = 16 from rfl]; omega)] at this
    exact this
  exact ⟨hld 0 (by omega) _ lut_bytes.1, hld 8 (by omega) _ lut_bytes.2⟩

omit [Host] in
/-- `x86_64::mul` of two words of `K` is their product's word. -/
theorem mul64_kWord (a b : K) :
    ProverAsm.FieldE.mul64 (kWord a) (kWord b) = kWord (a * b) := by
  have h := ProverAsm.FieldE.kOf_mul64 (kWord a) (kWord b)
  rw [show ProverAsm.FieldE.kOf (kWord a) = a from ProverAsm.FieldE.kOf_lane a,
    show ProverAsm.FieldE.kOf (kWord b) = b from ProverAsm.FieldE.kOf_lane b] at h
  rw [← h]
  rfl

omit [Host] in
/-- `kWord` is injective. -/
theorem kWord_inj {a b : K} (h : kWord a = kWord b) : a = b := by
  have := congrArg ProverAsm.FieldE.kOf h
  rwa [show ProverAsm.FieldE.kOf (kWord a) = a from ProverAsm.FieldE.kOf_lane a,
    show ProverAsm.FieldE.kOf (kWord b) = b from ProverAsm.FieldE.kOf_lane b] at this

end

/-! ## The panic blocks -/

section
variable [Host] {k : Nat}

/-- **The `panic_bounds_check` blocks** (`931`, `943`): from a state whose 8 bytes below RSP are data memory, the
run is at a stop. -/
theorem stop_site (hp : Placed code k) {d : Nat} (hd : d = 931 ∨ d = 943) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) : Eventually (step1 Host.exe) AtStop st := by
  rcases hd with rfl | rfl
  · exact stop_call hp wS931 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wS943 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap

/-- **A leaf at a `panic_bounds_check` block** (`931`, `943`), RSP 8 into the frame region: a stop. -/
theorem stop_leaf (hp : Placed code k) {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k m0 8 Out H A P g st)
    (h0 : A.rs[0]? = some (17, frameSize + 8)) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {d : Nat} (hd : d = 931 ∨ d = 943)
    (hpc : st'.pc = Host.addrOf (k + d)) : Eventually (step1 Host.exe) AtStop st' :=
  hA.stop_leaf (Fragment.region0 hA h0 st.data) (by decide) hm hrsp
    (fun _ hpc h8 hmap => stop_site hp hd hpc h8 hmap) hpc

/-- **The `Op`'s load's leaf at `panic_fmt`'s block** (`897`, an `Op` that is no `JUMP`): a stop. -/
theorem stop897 (hp : Placed code k) {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k m0 fsz Out H cO P g st)
    (hm : Match (cO.envAt k g st.data) wO.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + 897)) :
    Eventually (step1 Host.exe) AtStop st' :=
  (panic_walk hp hA.wf wO0_free wP897 hpc hm).mono fun _ h => ⟨_, by simp [stopEntries], h⟩

end

/-! ## `F64::inv` -/

section
variable [Host] {rt : Runtime} {S Sc : Nat} {T : Nat} {σ0 : RtState} {lines0 : Nat → BitVec 64 × Nat}
  {m0 : MachineData} {k : Nat}

omit [Host] in
/-- **The stack of a callee entered at the frame's base** with `Sc + 8 ≤ S` bytes: the block's, kept mapped. -/
theorem stackOk_call {d1 : MachineData} (hstk : StackOk m0 S) (hSc : Sc + 8 ≤ S)
    (hrsp : rspOf d1 = Fragment.fragBase m0) (hk : Kept m0.dmem d1.dmem) : StackOk d1 Sc := by
  have hstk0 := hstk
  obtain ⟨hS0, hS1, hmapS⟩ := hstk
  have hfb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hsub := Fragment.sub_toNat (x := rspOf m0) hS0
  have hsub1 : (rspOf d1 - BitVec.ofNat 64 Sc).toNat = (rspOf m0).toNat - 8 - Sc := by
    rw [Fragment.sub_toNat (by rw [hrsp, hfb]; omega), hrsp, hfb]
  refine ⟨by rw [hrsp, hfb]; omega, by rw [hrsp, hfb]; omega, fun i hi ↦ ?_⟩
  have hin : scratchRet d1 Sc (rspOf d1 - BitVec.ofNat 64 Sc + BitVec.ofNat 64 i) := by
    unfold scratchRet
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsub1]; omega), hsub1,
      toNat_add_ofNat _ _ (by rw [hsub1]; omega), hsub1]
    omega
  obtain ⟨j, hj, he⟩ := Fragment.off_of_inRange (by unfold NoWrap; rw [hsub]; omega)
    (scratchRet_below hrsp hSc hstk0 hin)
  rw [he]
  exact hk _ (hmapS j hj)

variable {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A call of `F64::inv`** from cut `A` (region 0 the frame) to the cut `B` after it, with `Sc + 8 ≤ S` bytes of
stack (`invStack ≤ Sc`), RSP `0` modulo `16` at the start: the leaf's state `st1` at the call (RSP the frame's base),
`invTables` as at the start, every region of `A` apart from `F64::inv`'s stack; `B`'s new regions, aliases, bounds,
dirty ranges and facts from `F64::inv`'s contract. -/
theorem invCall_step (hc : InvTablesSpec Sc) (hSc : Sc + 8 ≤ S)
    (hiS : ProverX64V3Clmul.Field.Inv.invStack ≤ Sc) (hstk : StackOk m0 S) (h16 : (rspOf m0).toNat % 16 = 0)
    (hnw : NoWrap (rspOf m0) frameSize) (htab : ProverAsm.Statement.TablesAt m0 S invTables)
    (hA : At2 k m0 8 (OutB S frameSize σ0 T lines0 m0) H A P g st)
    (h0 : A.rs[0]? = some (17, frameSize + 8)) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call ProverX64V3Clmul.Field.F64Inv.entryLabel i))
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hi : B.i = i) {σ : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ res [] A B p Sy lim [] [] = true)
    (hb : ∀ t ∈ invTables, ∀ j < t.2.length,
      st1.data.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 j) =
        m0.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 j))
    (hap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ j < n, ¬ scratch st1.data Sc (b + BitVec.ofNat 64 j))
    (hfr : ∀ st2 : MachineState, Saved st1.data st2.data →
      Fresh2 m0 st2.data (OutB S frameSize σ0 T lines0 m0) B (gC σ res [] (A.envAt k g st.data) st2.data) p)
    (hal : ∀ st2 : MachineState, InvTablesPost Sc st1.data st2.data → ∀ q ∈ B.aliases,
      q.1.eval (B.envAt k (gC σ res [] (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res [] (A.envAt k g st.data) st2.data) st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ st2 : MachineState, InvTablesPost Sc st1.data st2.data → ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC σ res [] (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2)
    (hcov : ∀ (d : MachineData) a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ []) a ∨ H g a →
      InLim (B.envAt k (gC σ res [] (A.envAt k g st.data) d) d) B.dirty a ∨
        H' (gC σ res [] (A.envAt k g st.data) d) a ∨ OutB S frameSize σ0 T lines0 m0 a ∨ Unm m0 a)
    (hP : ∀ st2 : MachineState, InvTablesPost Sc st1.data st2.data →
      P' (gC σ res [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 ↦
      At2 k m0 8 (OutB S frameSize σ0 T lines0 m0) H' B P' (gC σ res [] (A.envAt k g st.data) st2.data) st2)
      st1 := by
  have hr0 := Fragment.region0 hA h0 st.data
  have hrsp1 : rspOf st1.data = Fragment.fragBase m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hr0]
    exact BitVec.add_zero _
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hS0 := hstk.1
  have hPc : InvTablesPre Sc st1.data := by
    refine ⟨stackOk_call hstk hSc hrsp1 hk1, hiS, ?_,
      ProverAsm.Bus.X64.LayoutTables.tablesAt_below htab hS0 hSc hrsp1 hb⟩
    rw [hrsp1, Fragment.fragBase_toNat (by omega)]
    omega
  refine At2.call hA hm hpc hc hPc hi hok (Rc := scratch st1.data Sc) fun st2 hq ↦ ?_
  refine ⟨⟨hq.2.2.1.mono fun a h ↦ .inr (.inl h),
      fun a h ↦ .inl (scratch_outB hrsp1 hSc hS0 hnw h),
      fun r b n hr j hj h ↦ hap r b n hr j hj h, hq.1.2, hq.1.1⟩,
    fun c hc ↦ absurd hc List.not_mem_nil, hfr st2 hq.1, hal st2 hq, hbd st2 hq, hcov st2.data, hP st2 hq⟩

end

end

end ProverAsm.Layout.FillJob.Jump
