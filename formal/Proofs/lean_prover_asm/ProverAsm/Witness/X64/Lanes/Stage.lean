module

public import ProverAsm.Witness.X64.BitNF
public import ProverAsm.Witness.X64.Lanes.Template
public import Elf.X64.Sym.Walk
public import Elf.X64.Sym.Cfg.Frame

/-!
# A stage of the `lanes` closure's transpose, between two cuts

The transpose of the `lanes` closure (`ProverAsm.Witness.X64.Lanes.Template`) keeps its 16 YMM
registers spilled in the frame (offsets `704` to `1216`) between its stages: the swap loops for
`j = 8, 4, 2, 1` (their heads `stageAt`), then the `vpshufb` fix and `transpose4`, which store the
transposed rows at offset `96`. A stage is a walk between two of these points, on the template
`stageS rc`: region 0 the frame from the aligned RSP, regions 1 to 4 the constants at their labels,
RCX at frame offset `rc`, RDI `0` (the swap loop's counter) and YMM9 the `j = 8` mask.

- `StageOk m rc`: the machine state `m` is what `stageS rc` describes, the constants in memory;
- `srcOf S o c`: the source of bit `c` of the frame word at `o` in a walk's leaf `S`, a bit of a
  frame word at the stage's start, when the leaf's form (`ProverAsm.Witness.X64.BitNF`) says so;
- `stage_step`: a stage run, from a machine state with `StageOk`: the machine reaches the walk's
  end, where each frame word bit whose source `srcOf` gives is that source bit of the start, the
  memory outside the written range of the frame is the start's, and `StageOk` holds again for the
  next stage.
-/

namespace ProverAsm.Witness.X64.Lanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure1Closure1

@[expose] public section

/-- The frame's size from the aligned RSP. -/
def frameSize : Nat := 1248

/-- The constants' labels, each with its region. -/
def constLabels : List (Label × Nat) :=
  [(".LCPI214_4", 1), (".LCPI214_1", 2), (".LCPI214_2", 3), (".LCPI214_3", 4)]

/-- The constants' words, each a known word of its region. -/
def constWords : List Write :=
  [⟨1, 0, 8, .lit (shufMask.getD 0 0)⟩, ⟨1, 8, 8, .lit (shufMask.getD 1 0)⟩,
    ⟨1, 16, 8, .lit (shufMask.getD 2 0)⟩, ⟨1, 24, 8, .lit (shufMask.getD 3 0)⟩,
    ⟨2, 0, 8, .lit (swapMasks.getD 0 0)⟩, ⟨3, 0, 8, .lit (swapMasks.getD 1 0)⟩,
    ⟨4, 0, 8, .lit (swapMasks.getD 2 0)⟩]

/-- YMM9's lanes: the `j = 8` mask. -/
def mask8Lanes : List Sym := [.lit mask8, .lit mask8, .lit mask8, .lit mask8]

/-- **A stage's template**: the frame, the constants, RCX at frame offset `rc`, RDI `di`, YMM9. -/
def stageS (rc : Int) (di : Nat := 0) : SState :=
  { initRo [1, 2, 3, 4] [frameSize, 32, 8, 8, 8] [(.rsp, .ptr 0 0), (.rcx, .ptr 0 rc), (.rdi, .lit di)]
      constLabels [alignFact 0 16, alignFact 0 32, alignFact 1 32] with
    known := constWords, vregs := [(.mm9, mask8Lanes)] }

section
variable [Kraken.Labels]

/-- A label's address. -/
def lbl (l : Label) : BitVec 64 := (Kraken.Labels.label! l).toBitVec

/-- The constants' regions. -/
def constRegions : List (BitVec 64 × Nat) :=
  [(lbl ".LCPI214_4", 32), (lbl ".LCPI214_1", 8), (lbl ".LCPI214_2", 8), (lbl ".LCPI214_3", 8)]

/-- The template's regions at a machine state. -/
def stageRegions (m : MachineData) : List (BitVec 64 × Nat) := (rspOf m, frameSize) :: constRegions

/-- The template's environment at a machine state. -/
def stageEnv (m : MachineData) : Env :=
  { Env.ofMachine m (stageRegions m) with roRegions := [1, 2, 3, 4] }

/-- The base of constant region `r`. -/
def constBase (r : Nat) : BitVec 64 := ((constRegions[r - 1]?).map (·.1)).getD 0

/-- A literal's value. -/
def litVal : Sym → Nat
  | .lit n => n
  | _ => 0

/-- **The constants in memory `d`**: each mapped and not wrapping, apart from the frame at `f`,
holding its words. -/
structure ConstsIn (d : DataMem) (f : BitVec 64) : Prop where
  mapped : ∀ p ∈ constRegions, Mapped d p.1 p.2
  noWrap : ∀ p ∈ constRegions, p.1.toNat + p.2 ≤ 2 ^ 64
  apart : ∀ p ∈ constRegions, f.toNat + frameSize ≤ p.1.toNat ∨ p.1.toNat + p.2 ≤ f.toNat
  align : (lbl ".LCPI214_4").toNat % 32 = 0
  words : ∀ w ∈ constWords, ∀ i < w.n,
    d.get? (constBase w.r + BitVec.ofNat 64 (w.off + i)) = some (byteOf (BitVec.ofNat 64 (litVal w.v)) i)

/-- **A stage's start**: the machine state `m` is what `stageS rc` describes. -/
structure StageOk (m : MachineData) (rc : Int) (di : Nat := 0) : Prop where
  align : (rspOf m).toNat % 32 = 0
  frame : Mapped m.dmem (rspOf m) frameSize
  noWrap : (rspOf m).toNat + frameSize ≤ 2 ^ 64
  consts : ConstsIn m.dmem (rspOf m)
  rcx : m.regs.get64 .rcx = rspOf m + BitVec.ofInt 64 rc
  rdi : m.regs.get64 .rdi = BitVec.ofNat 64 di
  ymm9 : ∀ j, 64 * j < 512 → lane64 (m.zmms.get512 .mm9) j =
    if j < 4 then BitVec.ofNat 64 mask8 else 0

/-- The source of bit `c` of the frame word at `o` in the leaf `S`: bit `c'` of the word at `o'` of
region `r` at the stage's start, when the leaf's form is that one bit. -/
def srcOf (S : SState) (o c : Nat) : Option (Nat × Nat × Nat) :=
  match (bitsOf (loadSym S.mem 0 o 8)).at c with
  | [(.load r o' n, c')] => if n = 8 then some (r, o', c') else none
  | _ => none

end

end

public section

variable [Kraken.Labels]

theorem base_stage (m : MachineData) (r : Nat) (hr : 1 ≤ r) :
    (stageEnv m).base r = constBase r := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp [Env.base, stageEnv, Env.ofMachine, stageRegions, constBase]

theorem regions_stage_zero (m : MachineData) :
    (stageEnv m).regions[0]? = some (rspOf m, frameSize) := rfl

theorem regions_stage_succ (m : MachineData) (r : Nat) :
    (stageEnv m).regions[r + 1]? = constRegions[r]? := rfl

/-- An alignment fact from the base's alignment. -/
theorem align_bound {env : Env} {r k : Nat} (hk : k ≤ 64) (h : (env.base r).toNat % 2 ^ k = 0) :
    ((alignFact r (2 ^ k)).1.eval env).toNat < (alignFact r (2 ^ k)).2 := by
  simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.ofInt_ofNat,
    BitVec.toNat_and, BitVec.toNat_ofNat]
  have hp : 2 ^ k - 1 < 2 ^ 64 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hk; omega
  rw [Nat.mod_eq_of_lt hp, Nat.and_two_pow_sub_one_eq_mod]
  simpa [BitVec.ofInt, Int.toNat] using h

/-- **The template's environment is well formed.** -/
theorem stage_wf {m : MachineData} {rc : Int} {di : Nat} (h : StageOk m rc di) : (stageEnv m).WFRo where
  noWrap r b n hb := by
    cases r with
    | zero =>
      rw [regions_stage_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact h.noWrap
    | succ r =>
      rw [regions_stage_succ] at hb
      exact h.consts.noWrap (b, n) (List.mem_of_getElem? hb)
  mapped r b n hb i hi := by
    cases r with
    | zero =>
      rw [regions_stage_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact h.frame i hi
    | succ r =>
      rw [regions_stage_succ] at hb
      exact h.consts.mapped (b, n) (List.mem_of_getElem? hb) i hi
  disjointOf r r' b b' n n' hro hne hb hb' := by
    have hlt : r < 5 := by
      have := (List.getElem?_eq_some_iff.mp hb).1
      simpa [stageEnv, stageRegions, constRegions, Env.ofMachine] using this
    have hr0 : r = 0 := by
      refine Classical.byContradiction fun h0 ↦ hro ?_
      show r ∈ [1, 2, 3, 4]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    subst hr0
    rw [regions_stage_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    cases r' with
    | zero => exact absurd rfl hne
    | succ r' =>
      rw [regions_stage_succ] at hb'
      exact h.consts.apart (b', n') (List.mem_of_getElem? hb')

/-- **The template describes the stage's start.** -/
theorem stage_match {m : MachineData} {rc : Int} {di : Nat} (h : StageOk m rc di) :
    Match (stageEnv m) (stageS rc di) m := by
  have h0 : Match (stageEnv m) (initRo [1, 2, 3, 4] [frameSize, 32, 8, 8, 8]
      [(.rsp, .ptr 0 0), (.rcx, .ptr 0 rc), (.rdi, .lit di)] constLabels
      [alignFact 0 16, alignFact 0 32, alignFact 1 32]) m := by
    refine match_ofMachine_ro (by simp [RegionsOk, stageRegions, constRegions, frameSize])
      ⟨?_, ?_, ?_, trivial⟩ ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ trivial
    · show m.regs.get64 .rsp = (Sym.ptr 0 0).eval (stageEnv m)
      simp [Sym.eval, Env.base, stageEnv, stageRegions, Env.ofMachine, rspOf]
    · show m.regs.get64 .rcx = (Sym.ptr 0 rc).eval (stageEnv m)
      rw [h.rcx]; simp [Sym.eval, Env.base, stageEnv, stageRegions, Env.ofMachine]
    · show m.regs.get64 .rdi = (Sym.lit di).eval (stageEnv m)
      rw [h.rdi]; rfl
    · refine align_bound (r := 0) (k := 4) (by decide) ?_
      show (rspOf m).toNat % 16 = 0
      have := h.align
      omega
    · refine align_bound (r := 0) (k := 5) (by decide) ?_
      show (rspOf m).toNat % 32 = 0
      exact h.align
    · refine align_bound (r := 1) (k := 5) (by decide) ?_
      exact h.consts.align
  refine { h0 with known := ?_, vregs := ?_ }
  · intro w hw i hi
    have hr : 1 ≤ w.r := by
      simp only [stageS, constWords, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [base_stage m w.r hr]
    have hw' : w ∈ constWords := hw
    have := h.consts.words w hw' i hi
    have hv : w.v.eval (stageEnv m) = BitVec.ofNat 64 (litVal w.v) := by
      simp only [constWords, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hv]
    exact this
  · intro r ls hl
    simp only [stageS, SState.vreg, vlookup] at hl
    split at hl
    · rename_i hr
      subst hr
      cases hl
      intro j hj
      rw [h.ymm9 j hj]
      rcases j with _ | _ | _ | _ | j
      all_goals first
        | (simp [mask8Lanes, vlaneAt, Sym.eval]; done)
        | (rw [ite_eq_right (by omega)]; rfl)
    · cases hl

omit [Kraken.Labels] in
/-- A word of a symbolic load, as `Frame`'s `word`. -/
theorem word_of_loadInt {d : DataMem} {a x : BitVec 64}
    (h : Mem.loadInt d a 8 = some (x.toNat : Int)) : word d a = x := by
  rw [word, h, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A frame word at the stage's start** is the environment's load. -/
theorem word_start {m : MachineData} {rc : Int} {di : Nat} (h : StageOk m rc di) {o : Nat}
    (ho : o + 8 ≤ frameSize) :
    word m.dmem (rspOf m + BitVec.ofNat 64 o) = (stageEnv m).load 0 o 8 :=
  word_of_loadInt ((stage_match h).load_mem0_ro (stage_wf h) (regions_stage_zero m) ho (by decide)
    (fun _ _ _ ↦ rfl)).1

/-- **A frame word at a leaf** is the leaf's symbolic load. -/
theorem word_leaf {m : MachineData} {S : SState} {d : MachineData} (hwf : (stageEnv m).WFRo)
    (hm : Match (stageEnv m) S d) {o : Nat} (ho : o + 8 ≤ frameSize) :
    word d.dmem (rspOf m + BitVec.ofNat 64 o) = (loadSym S.mem 0 o 8).eval (stageEnv m) :=
  word_of_loadInt (hm.loadSym_ro hwf (regions_stage_zero m) ho (by decide)).1

/-- **A bit with a source** is the source's bit at the start. -/
theorem bit_of_srcOf {m : MachineData} {rc : Int} {di : Nat} (h : StageOk m rc di) {S : SState} {d : MachineData}
    (hm : Match (stageEnv m) S d) {o c o' c' : Nat} (ho : o + 8 ≤ frameSize) (hc : c < 64)
    (hs : srcOf S o c = some (0, o', c')) (ho' : o' + 8 ≤ frameSize) :
    (word d.dmem (rspOf m + BitVec.ofNat 64 o)).getLsbD c =
      (word m.dmem (rspOf m + BitVec.ofNat 64 o')).getLsbD c' := by
  rw [word_leaf (stage_wf h) hm ho, word_start h ho']
  unfold srcOf at hs
  split at hs
  · rename_i r o'' n c'' he
    split at hs
    · rename_i hrn
      subst hrn
      cases hs
      have hb : bitIs (loadSym S.mem 0 o 8) c (.load 0 o' 8, c') = true := by
        unfold bitIs; rw [he]; exact beq_self_eq_true _
      rw [getLsbD_of_bitIs _ hc hb]
      rfl
    · cases hs
  · cases hs

/-- The frame's bytes `[lo, hi)` from `f`. -/
@[expose] def FrameRange (f : BitVec 64) (lo hi : Nat) (a : BitVec 64) : Prop :=
  f.toNat + lo ≤ a.toNat ∧ a.toNat < f.toNat + hi

theorem constWord_in {w : Write} (hw : w ∈ constWords) {i : Nat} (hi : i < w.n) :
    ∃ p ∈ constRegions, constBase w.r = p.1 ∧ w.off + i < p.2 := by
  simp only [constWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, by simp [constRegions], rfl, by simp only at hi ⊢; omega⟩

/-- **The constants stay**: memory kept mapped and the same outside the frame keeps them. -/
theorem ConstsIn.of_frame {d d' : DataMem} {f : BitVec 64} (h : ConstsIn d f) (hk : Kept d d')
    {lo hi : Nat} (hhi : hi ≤ frameSize) (hs : SameOutside d d' (FrameRange f lo hi)) :
    ConstsIn d' f where
  mapped p hp i hi' := hk _ (h.mapped p hp i hi')
  noWrap := h.noWrap
  apart := h.apart
  align := h.align
  words w hw i hi' := by
    obtain ⟨p, hp, hb, ho⟩ := constWord_in hw hi'
    rw [hs _ ?_, h.words w hw i hi']
    rw [hb]
    have hnw := h.noWrap p hp
    have hap := h.apart p hp
    intro ⟨h1, h2⟩
    rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)] at h1 h2
    omega

end

public section

/-- What a stage's end must say: RSP the frame's base, the writes in the frame's bytes `[lo, hi)`. -/
@[expose] def EndOk (S : SState) (lo hi : Nat) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && writesWithin S [(0, lo, hi)] && decide (hi ≤ frameSize)

/-- What a stage's end must say for the next stage: `EndOk`, RCX at frame offset `rc'`, RDI `di'`,
YMM9 the mask. -/
@[expose] def NextOk (S : SState) (rc' : Int) (di' lo hi : Nat) : Bool :=
  EndOk S lo hi && S.reg .rcx == some (.ptr 0 rc') && S.reg .rdi == some (.lit di') &&
    S.vreg .mm9 == some mask8Lanes

/-- **A stage**: from a stage's start, the machine runs the walk to its single leaf at `j`, where the
leaf describes the machine, RSP is the start's, the registers the leaf keeps are the start's, and
memory outside the frame's bytes `[lo, hi)` is the start's. -/
theorem stage_last [Host] {k i j : Nat} {rc : Int} {di : Nat} {S' : SState} {lo hi : Nat}
    (hp : Placed code k) (hw : run code (jumpTable code) [j] i (stageS rc di) = some [⟨[], S', .at j⟩])
    (hn : EndOk S' lo hi = true) {m : MachineData} (h : StageOk m rc di) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + j) ∧
      Match (stageEnv m) S' st.data ∧ rspOf st.data = rspOf m ∧
      (∀ r, S'.reg r = some (.reg r) → st.data.regs.get64 r = m.regs.get64 r) ∧
      SameOutside m.dmem st.data.dmem (FrameRange (rspOf m) lo hi)) ⟨m, Host.addrOf (k + i)⟩ := by
  simp only [EndOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hn
  obtain ⟨⟨hrsp, hlim⟩, hhi⟩ := hn
  have hwf := stage_wf h
  refine walk_then hp hw hwf ⟨trivial, trivial⟩ rfl (stage_match h) ⟨fun st hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hs : rspOf st.data = rspOf m := by
    rw [rspOf, hm.regs .rsp _ hrsp]
    simp [Sym.eval, Env.base, stageEnv, stageRegions, Env.ofMachine]
  refine .done _ ⟨hpc, hm, hs, fun r hr ↦ hm.regs r _ hr, ?_⟩
  refine (hm.sameOutside_within hwf hlim).mono fun a ⟨p, hp', b, sz, hb, h1, h2⟩ ↦ ?_
  simp only [List.mem_singleton] at hp'
  subst hp'
  rw [regions_stage_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  exact ⟨h1, h2⟩

/-- **A stage before another**: `stage_last`, and the next stage may start. -/
theorem stage_step [Host] {k i j : Nat} {rc rc' : Int} {di di' : Nat} {S' : SState} {lo hi : Nat}
    (hp : Placed code k) (hw : run code (jumpTable code) [j] i (stageS rc di) = some [⟨[], S', .at j⟩])
    (hn : NextOk S' rc' di' lo hi = true) {m : MachineData} (h : StageOk m rc di) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + j) ∧
      Match (stageEnv m) S' st.data ∧ StageOk st.data rc' di' ∧ rspOf st.data = rspOf m ∧
      (∀ r, S'.reg r = some (.reg r) → st.data.regs.get64 r = m.regs.get64 r) ∧
      SameOutside m.dmem st.data.dmem (FrameRange (rspOf m) lo hi)) ⟨m, Host.addrOf (k + i)⟩ := by
  simp only [NextOk, Bool.and_eq_true, beq_iff_eq] at hn
  obtain ⟨⟨⟨he, hrcx⟩, hrdi⟩, hv⟩ := hn
  have he' := he
  simp only [EndOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he'
  obtain ⟨-, hhi⟩ := he'
  refine (stage_last hp hw he h).mono fun st ⟨hpc, hm, hs, hr, hso⟩ ↦ ?_
  have hwf := stage_wf h
  have hk : Kept m.dmem st.data.dmem := hm.kept_ro hwf
  refine ⟨hpc, hm, ⟨?_, fun i hi' ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩, hs, hr, hso⟩
  · rw [hs]; exact h.align
  · rw [hs]; exact hk _ (h.frame i hi')
  · rw [hs]; exact h.noWrap
  · rw [hs]; exact h.consts.of_frame hk hhi hso
  · rw [hm.regs .rcx _ hrcx, hs]
    simp [Sym.eval, Env.base, stageEnv, stageRegions, Env.ofMachine]
  · rw [hm.regs .rdi _ hrdi]; rfl
  · intro j' hj
    rw [hm.vregs .mm9 _ hv j' hj]
    rcases j' with _ | _ | _ | _ | j'
    all_goals first
      | (simp [mask8Lanes, vlaneAt, Sym.eval]; done)
      | (rw [ite_eq_right (by omega)]; rfl)

end

end ProverAsm.Witness.X64.Lanes
