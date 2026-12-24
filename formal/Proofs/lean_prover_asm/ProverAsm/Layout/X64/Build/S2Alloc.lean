module

public import ProverAsm.Layout.X64.Build.S2Kit
public import ProverAsm.Layout.X64.Build.S2AWalks

/-!
# `split_stack` (S2): the allocations' facts

From `c574` (`q` allocated, `QAt`) to `c829` the allocations hand out the output words' `Vec` buffer (ghost 98,
`864` bytes), the `36` output blocks (ghosts 101 to 136), the input words' `Vec` buffer (ghost 99, `648` bytes)
and the `27` input blocks (ghosts 137 to 163), `8 · 2^steps` bytes each, `steps` the `Layout`'s `taus[KECCAK]`
(ghost 49, `start_taus`). The facts carry the blocks handed out so far, each with some byte a block handed out along
the fragment, none of `TABLES`' buffers, pairwise apart (`Blks`), and `steps`' ghosts (`StepsG`).

A walk's leaves, besides `walkOkS`'s check, pass `leafA`: a stop call, or the one way on, its ghosts kept (`σId`) or
the expected ones, the failed null check of the last block and `malloc`'s size (RDI).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution
open LeanVM.Protocol.Verifier (opKeccak)

set_option Elab.async false

@[expose] public section

/-! ## The leaves' ghosts and conditions -/

/-- The null check of ghost `j`'s block: `j & j == 0`. -/
def nullC (j : Nat) : SBool := .cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)

/-- An edge's ghosts keep their values: each entry is the ghost itself. -/
def σId (σ : List (Nat × Sym)) : Bool := σ.all fun q => q.2 == .var q.1

/-- **A leaf of the allocations**: a stop call, or the one way on (`stop`) to `B`, its ghosts (but `ex`), its
conditions and state passing `chk`. -/
def leafA (stop : Stop) (B : Cut2) (ex : List Nat)
    (chk : List (Nat × Sym) → List (SBool × Bool) → SState → Bool) (lf : Leaf) : Bool :=
  (match lf.stop with | .at i => stopSites.contains i | _ => false) ||
    (lf.stop == stop && chk (σOfX ex B lf.S) lf.conds lf.S)

/-- `malloc`'s call of `n` bytes (RDI), RSP the callees' return slot. -/
def mallocA (rdi : Sym) (S : SState) : Bool := S.reg .rdi == some rdi && S.reg .rsp == some (.ptr 0 0)

/-- Every leaf of the walk from `A` passes `f`. -/
def walkA (A : Cut2) (f : Leaf → Bool) : Bool :=
  match run code jt cutsS2 A.i A.S with
  | some lv => lv.all f
  | none => false

/-- `taus[KECCAK]` masked by `63` (ghost 93), as `w580` computes it. -/
def s49 : Sym := .bin .and .W32 (.var 49) (.lit 63)

/-- `w580`'s ghosts into `cL 0`: `2^steps` (96), `8 · 2^steps` (97), `log2` of the memory's length (100), `steps`
(93). -/
def σ580 : List (Nat × Sym) :=
  [(96, .bin .shl .W64 (.lit 1) s49), (97, .bin .shl .W64 (.lit 8) s49), (100, .un .ctz .W64 (.var 24)), (93, s49)]

/-- `w580`'s condition into `cL 0`: `8 · 2^steps` overflows nothing and `steps < 61`. -/
def cond580 : SBool :=
  .cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.reg .rcx) (.ite ((SBool.cmp .ult .W64 (.bin .shl .W64 (.lit 8) s49)
    (.lit 9223372036854775800)).not.and (SBool.cmp .eq .W64 (.bin .shl .W64 (.lit 8) s49)
    (.lit 9223372036854775800)).not) (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.lit 8) (.ite (SBool.cmp .ult .W64 s49 (.lit 61)).not (.lit 1) (.lit 0)))) (.lit 0)

/-! ## The leaves' checks -/

theorem gx574 : walkA c574 (leafA (.call "malloc" 578) c578 [98] fun σ _ S => σ.isEmpty && mallocA (.lit 864) S) =
    true := by
  decide +kernel

theorem gx578 : walkA c578 (leafA (.at 580) c580 [] fun σ c _ => σId σ && c.contains (nullC 98, false)) = true := by
  decide +kernel

theorem gx580 : walkA c580 (leafA (.at 607) (cL 0) [] fun σ c _ => σ == σ580 && c.contains (cond580, true)) =
    true := by
  decide +kernel

theorem gx622 : walkA c622 (leafA (.at 625) c625 [] fun σ c _ => σId σ && c.contains (nullC 99, false)) = true := by
  decide +kernel

theorem gx625 : walkA c625 (leafA (.call "malloc" 640) (cU 0) [137] fun σ _ S => σ.isEmpty && mallocA (.var 97) S) =
    true := by
  decide +kernel

/-! ## Reading the checks -/

/-- A walk whose leaves pass `walkOkS` and `f`. -/
theorem walkA_and {A : Cut2} {tgt : Nat → Option Cut2} {res : Nat} (h1 : walkOkS A tgt res = true)
    {f : Leaf → Bool} (h2 : walkA A f = true) :
    (match run code jt cutsS2 A.i A.S with
      | some lv => lv.all fun lf => leafOkS A tgt res (limS2 A) lf && f lf
      | none => false) = true := by
  unfold walkOkS at h1
  unfold walkA at h2
  split at h1
  · rename_i lv hlv
    rw [hlv] at h2 ⊢
    simp only [List.all_eq_true, Bool.and_eq_true] at h1 h2 ⊢
    exact fun lf hl => ⟨h1 lf hl, h2 lf hl⟩
  · cases h1

/-- **A leaf `leafA` accepts** is a stop call or the way on. -/
theorem leafA_cases {stop : Stop} {B : Cut2} {ex : List Nat}
    {chk : List (Nat × Sym) → List (SBool × Bool) → SState → Bool} {lf : Leaf}
    (h : leafA stop B ex chk lf = true) :
    (∃ i, lf.stop = .at i ∧ stopSites.contains i = true) ∨
      (lf.stop = stop ∧ chk (σOfX ex B lf.S) lf.conds lf.S = true) := by
  unfold leafA at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · left
    rcases hs : lf.stop with i | _ | _ | _ | _ | _ | _ | _ <;> rw [hs] at h <;> try cases h
    exact ⟨i, rfl, h⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact .inr h

theorem allOf_mem {α : Type} {P : α → Prop} {l : List α} (h : AllOf P l) {x : α} (hx : x ∈ l) : P x := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 hx

section
variable [Kraken.Labels] {env : Env}

/-- **A failed null check**: the block's ghost is not `0`. -/
theorem null_ne {cs : List (SBool × Bool)} (hc : CondsOk env cs) {j : Nat}
    (h : cs.contains (nullC j, false) = true) : env.vars j ≠ 0 := by
  have := allOf_mem hc (List.contains_iff_mem.mp h)
  exact ne_zero_of (show (!(nullC j).eval env) = true by rw [this]; rfl)

/-- **Ghosts kept**: `σ`'s entries the ghosts themselves. -/
theorem gOf_id {σ : List (Nat × Sym)} (h : σId σ = true) (j : Nat) : gOf σ env j = env.vars j := by
  have hl : ∀ s, σ.lookup j = some s → s = .var j := by
    intro s hs
    induction σ with
    | nil => cases hs
    | cons q σ ih =>
      simp only [σId, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      simp only [List.lookup] at hs
      split at hs
      · rename_i he
        cases hs
        rw [h.1, show j = q.1 from (beq_iff_eq.mp he)]
      · exact ih h.2 hs
  unfold gOf sv
  cases hj : σ.lookup j with
  | none => rfl
  | some s => rw [Option.getD_some, hl s hj]; rfl

/-- **A call's ghosts with none from its leaf**: its result, else the source's. -/
theorem gC_nil (r : Reg64) (res : Nat) (d2 : MachineData) (j : Nat) :
    gC [] [(r, res)] [] env d2 j = if j = res then reg d2 r else env.vars j := by
  unfold gC
  by_cases hj : j = res
  · subst hj
    simp
  · have : ([(r, res)].find? fun q => q.2 == j) = none := by simp [Ne.symm hj]
    rw [this]
    simp only [List.find?_nil, hj, ↓reduceIte, sv, List.lookup_nil, Option.getD_none]
    rfl

end

/-! ## The `Layout`'s `taus[KECCAK]` -/

/-- `taus[KECCAK]`, the log of `build`'s steps. -/
abbrev stepsLog (a : BuildArgs) : Nat := a.layout.taus.toList.getD opKeccak 0

theorem stepsOf_eq (a : BuildArgs) : stepsOf a = 2 ^ stepsLog a := rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **The `Layout`'s `taus[KECCAK]`** (ghost 49), the start's word. -/
theorem start_taus (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    {g : Nat → BitVec 64} {d : MachineData} (hB : PB k it m0 g d) :
    g 49 = BitVec.ofNat 64 (stepsLog a) := by
  obtain ⟨-, -, -, -, hσ, -⟩ := hB
  have hb : (c0.envAt k (startG it m0) m0).base 0 = rspOf m0 - BitVec.ofNat 64 8 := by
    show ((c0.regions (startG it m0))[0]?.map (·.1)).getD 0 = _
    rw [c0_regions]
    rfl
  have ha : ∀ o, (c0.envAt k (startG it m0) m0).base 0 + BitVec.ofNat 64 (2440 + o) =
      off (proveBuildLoc.layout m0) o := fun o => by
    rw [hb, Fragment.fragBase_add m0 (by omega), show 2440 + o - 8 = 2432 + o by omega, BitVec.ofNat_add,
      ← BitVec.add_assoc]
    rfl
  have h152 : off (off (proveBuildLoc.layout m0) 112) (8 * 5) = off (proveBuildLoc.layout m0) 152 := by
    unfold off
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, htau, -⟩ := h.args
  rw [hσ 49 (by omega) (by omega), show sv σ0 49 = .load 0 2592 8 from rfl]
  refine (NativeRustcProverX64.Transcript.load_word (w := (a.layout.taus[5]).toUInt64) ?_).trans ?_
  · rw [show (2592 : Nat) = 2440 + 152 from rfl, ha, ← h152]
    exact (htau 5 (by omega)).2
  · simp [stepsLog, opKeccak, Vector.getElem_toList]
    rfl

end

/-! ## The arithmetic of `steps` -/

theorem and63 : ∀ s < 64, BinOp.apply .and .W32 (BitVec.ofNat 64 s) (BitVec.ofNat 64 63) = BitVec.ofNat 64 s := by
  decide +kernel

theorem shl1 : ∀ s < 64, BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 s) = BitVec.ofNat 64 (2 ^ s) := by
  decide +kernel

theorem shl8 : ∀ s < 61, BinOp.apply .shl .W64 (BitVec.ofNat 64 8) (BitVec.ofNat 64 s) =
    BitVec.ofNat 64 (8 * 2 ^ s) := by
  decide +kernel

/-- A byte written over a register's low byte is its low byte. -/
theorem low8_replaceLow (x : BitVec 64) (v : BitVec 8) : low .W8 (x.replaceLow v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e : ∀ n (y : BitVec n) (z : BitVec 8), y.append z = y ++ z := fun _ _ _ => rfl
  have hi' : i < 8 := hi
  simp only [low, Width.bits, BitVec.getLsbD_setWidth, BitVec.replaceLow, BitVec.drop, e, BitVec.getLsbD_append]
  simp [show i < 64 by omega, hi']

/-- `or` of bytes reads the low byte a `merge` wrote. -/
theorem or_merge (x y z : BitVec 64) :
    BinOp.apply .or .W8 (BinOp.apply .merge .W8 x y) z = BinOp.apply .or .W8 y z := by
  simp only [BinOp.apply, low8_replaceLow]

section
variable [Kraken.Labels] {env : Env}

theorem s49_eval {s : Nat} (hs : s < 64) (h49 : env.vars 49 = BitVec.ofNat 64 s) :
    s49.eval env = BitVec.ofNat 64 s := by
  show BinOp.apply .and .W32 (env.vars 49) (BitVec.ofNat 64 63) = _
  rw [h49, and63 s hs]

/-- **`w580`'s condition**: `steps < 61`. -/
theorem cond580_lt {s : Nat} (hs : s < 64) (h49 : env.vars 49 = BitVec.ofNat 64 s)
    (h : cond580.eval env = true) : s < 61 := by
  simp only [cond580, SBool.eval, Sym.eval, s49_eval hs h49, or_merge] at h
  revert h
  clear h49
  revert hs
  revert s
  decide +kernel

end

/-! ## The facts -/

section
variable [Kraken.Labels]

/-- The stack `q`'s block: ghost 95, `8 · qLen` bytes. -/
def qB (g : Nat → BitVec 64) : BitVec 64 × Nat := (g 95, 8 * (g 94).toNat)

/-- `q`'s length (`QLen`), the dangling `8` with no slot. -/
def XQ (g : Nat → BitVec 64) : Prop := QLen g ∧ (g 94 = 0 → g 95 = 8)

/-- `build`'s steps' ghosts: `steps` (93), `2^steps` (96), `8 · 2^steps` (97), `steps < 61`. -/
def StepsG (a : BuildArgs) (g : Nat → BitVec 64) : Prop :=
  g 93 = BitVec.ofNat 64 (stepsLog a) ∧ g 96 = BitVec.ofNat 64 (stepsOf a) ∧
    g 97 = BitVec.ofNat 64 (8 * stepsOf a) ∧ stepsLog a < 61

/-- The output blocks `0` to `k - 1` (ghosts from 101), `8 · 2^steps` bytes each. -/
def outs (a : BuildArgs) (g : Nat → BitVec 64) (k : Nat) : List (BitVec 64 × Nat) :=
  (List.range k).map fun w => (g (101 + w), 8 * stepsOf a)

/-- The input blocks `0` to `j - 1` (ghosts from 137). -/
def ins (a : BuildArgs) (g : Nat → BitVec 64) (j : Nat) : List (BitVec 64 × Nat) :=
  (List.range j).map fun v => (g (137 + v), 8 * stepsOf a)

/-- **A block `malloc` returned**, null or handed out along the fragment, none of `TABLES`' buffers, none of `L`. -/
def NewB (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (x : BitVec 64 × Nat)
    (L : List (BitVec 64 × Nat)) (σ : RtState) (d : MachineData) : Prop :=
  x.1 = 0 ∨ Blk σs T sc m0 x σ d ∧ ∀ y ∈ L, 0 < y.2 → y ≠ x

/-- **At `c574`**: `q` allocated. -/
def X574 (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (g : Nat → BitVec 64) (σ : RtState)
    (d : MachineData) : Prop :=
  XQ g ∧ Blks σs T sc m0 [qB g] σ d

/-- **At `c578`**: the output words' `Vec` buffer's `malloc` returned. -/
def X578 (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (g : Nat → BitVec 64) (σ : RtState)
    (d : MachineData) : Prop :=
  XQ g ∧ Blks σs T sc m0 [qB g] σ d ∧ NewB σs T sc m0 (g 98, 864) [qB g] σ d ∧ LiveApart σ d.dmem

/-- `q` and the output words' `Vec` buffer. -/
def L1 (g : Nat → BitVec 64) : List (BitVec 64 × Nat) := [qB g, (g 98, 864)]

/-- **At `c580`**: the output words' `Vec` buffer not null. -/
def X580 (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (g : Nat → BitVec 64) (σ : RtState)
    (d : MachineData) : Prop :=
  XQ g ∧ Blks σs T sc m0 (L1 g) σ d

variable {σs : RtState} {T : Nat} {sc : Scratches} {m0 : MachineData}

/-- `QAt` is `c574`'s facts. -/
theorem X574.of_qAt {g : Nat → BitVec 64} {σ : RtState} {d : MachineData} (h : QAt σs T sc m0 g σ d) :
    X574 σs T sc m0 g σ d := by
  obtain ⟨hq, h0 | ⟨hpos, hf, hng⟩⟩ := h
  · refine ⟨⟨hq, fun _ => h0.2⟩, fun x hx hp => ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.mp hx] at hp
    simp [qB, h0.1] at hp
  · refine ⟨⟨hq, fun h0 => by rw [h0] at hpos; exact absurd hpos (by decide)⟩, fun x hx _ => ?_,
      List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.mp hx]
    exact ⟨hf, hng⟩

/-- **`malloc`'s result** is `NewB` of the blocks before it. -/
theorem NewB.of_malloc {L : List (BitVec 64 × Nat)} {σ σ' : RtState} {d d' : MachineData}
    (hL : Blks σs T sc m0 L σ d) {x : BitVec 64 × Nat}
    (h : x.1 = 0 ∨ (Blk σs T sc m0 x σ' d' ∧ x ∉ σ.live)) : NewB σs T sc m0 x L σ' d' :=
  h.imp id fun ⟨hb, hn⟩ => ⟨hb, fun y hy hp hxy => hn (hxy ▸ (hL.1 y hy hp).1.1.1)⟩

/-- `NewB` across a step that keeps the live blocks, the blocks handed out and `TABLES`' buffers. -/
theorem NewB.keep {x : BitVec 64 × Nat} {L : List (BitVec 64 × Nat)} {σ σ' : RtState} {d d' : MachineData}
    (h : NewB σs T sc m0 x L σ d) (hkb : KeepsB σs T sc m0 σ σ' d d') (hl : ∀ y ∈ σ.live, y ∈ σ'.live)
    (hg : gPowBlocks d'.dmem = gPowBlocks d.dmem) : NewB σs T sc m0 x L σ' d' :=
  h.imp id fun ⟨hb, hn⟩ => ⟨hb.keep hkb (hl _ hb.1.1.1) hg, hn⟩

/-- **A block not null** joins the blocks before it. -/
theorem NewB.add {x : BitVec 64 × Nat} {L : List (BitVec 64 × Nat)} {σ : RtState} {d : MachineData}
    (h : NewB σs T sc m0 x L σ d) (hL : Blks σs T sc m0 L σ d) (hx : x.1 ≠ 0) (hla : LiveApart σ d.dmem) :
    Blks σs T sc m0 (L ++ [x]) σ d := by
  rcases h with h | ⟨hb, hn⟩
  · exact absurd h hx
  · exact hL.snoc hla hb hn

omit [Kraken.Labels] in
/-- `LiveApart` across a step that keeps data memory. -/
theorem LiveApart.keep {σ : RtState} {d d' : DataMem} (h : LiveApart σ d) (hk : Kept d d') : LiveApart σ d' :=
  ⟨h.1, h.2.1, fun b hb => ⟨fun i hi => hk _ ((h.2.2 b hb).1 i hi), (h.2.2 b hb).2⟩⟩

end

/-! ## Ghosts that agree -/

theorem XQ.congr {g g' : Nat → BitVec 64} (h : XQ g) (he : ∀ j < 96, g' j = g j) : XQ g' := by
  unfold XQ QLen qLenV at *
  rw [he 94 (by omega), he 95 (by omega), he 42 (by omega), he 43 (by omega)]
  exact h

theorem qB_congr {g g' : Nat → BitVec 64} (he : ∀ j < 96, g' j = g j) : qB g' = qB g := by
  unfold qB
  rw [he 94 (by omega), he 95 (by omega)]

theorem StepsG.congr {a : BuildArgs} {g g' : Nat → BitVec 64} (h : StepsG a g) (he : ∀ j < 98, g' j = g j) :
    StepsG a g' := by
  unfold StepsG at *
  rw [he 93 (by omega), he 96 (by omega), he 97 (by omega)]
  exact h

theorem outs_congr {a : BuildArgs} {g g' : Nat → BitVec 64} {k : Nat} (he : ∀ j < 101 + k, g' j = g j) :
    outs a g' k = outs a g k :=
  List.map_congr_left fun w hw => by rw [he (101 + w) (by have := List.mem_range.mp hw; omega)]

theorem ins_congr {a : BuildArgs} {g g' : Nat → BitVec 64} {j : Nat} (he : ∀ i < 137 + j, g' i = g i) :
    ins a g' j = ins a g j :=
  List.map_congr_left fun v hv => by rw [he (137 + v) (by have := List.mem_range.mp hv; omega)]

/-! ## The steps -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R : RtState → MachineData → Prop}

/-- **A walk of the allocations** whose leaves pass `walkOkS` and `f`. -/
theorem walkS2 (hp : Placed code k) {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 Out H A P g st) {tgt : Nat → Option Cut2} {res : Nat} (h1 : walkOkS A tgt res = true)
    {f : Leaf → Bool} (h2 : walkA A f = true) {Q : MachineState → Prop}
    (cont : ∀ lf, leafOkS A tgt res (limS2 A) lf = true → f lf = true → ∀ st',
      lf.Holds (A.envAt k g st.data) k st' → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st :=
  At2.walkOk hp hA (walkA_and h1 h2) (fun _ hl => leafOkS_ret (Bool.and_eq_true _ _ |>.mp hl).1)
    fun lf hl => cont lf (Bool.and_eq_true _ _ |>.mp hl).1 (Bool.and_eq_true _ _ |>.mp hl).2

/-- The register a `malloc` leaf names, its value. -/
theorem mallocA_regs {env : Env} {S' : SState} {d : MachineData} (hm : Match env S' d) {rdi : Sym}
    (h : mallocA rdi S' = true) : reg d .rdi = rdi.eval env ∧ S'.reg .rsp = some (.ptr 0 0) := by
  simp only [mallocA, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨hm.regs _ _ h.1, h.2⟩

/-- **From `q` allocated** (`c574`): `malloc` of the output words' `Vec` buffer's 864 bytes, to `c578`. -/
theorem c574_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c574
      (PA R (X574 σs T sc m0) σs T pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c578
        (PA R (X578 σs T sc m0) σs T pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st2) ∨ AtStop st2) st := by
  refine walkS2 hp hA w574_ok gx574 fun lf hl hf st1 ⟨hm, hc, hpc⟩ => ?_
  rcases leafOkS_cases hl with ⟨i, hs, hi, hrsp⟩ | ⟨i, B, hs, hi, -, -⟩ | ⟨B, hs, hB, hok, hcov⟩
  · rw [hs] at hpc
    exact (stop_leaf hp hA rfl hm hrsp (List.contains_iff_mem.mp hi) hpc).mono fun _ h => .inr h
  · rcases leafA_cases hf with ⟨j, hj, hj'⟩ | ⟨hj, -⟩ <;> rw [hs] at hj <;> cases hj
    rw [hi] at hj'
    cases hj'
  · cases hB
    rcases leafA_cases hf with ⟨j, hj, -⟩ | ⟨-, hchk⟩
    · rw [hs] at hj
      cases hj
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hchk
    obtain ⟨hσ, hma⟩ := hchk
    obtain ⟨hrdi, hrsp⟩ := mallocA_regs hm hma
    rw [hs] at hpc
    refine (mallocS2 h hS8 hSr hmal hRO (A := c574) (B := c578) (o := false) (i := false) (o' := false) (i' := false)
      rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (res := 98) (by decide) hA
      (fun _ _ => ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩) hm hpc hrsp (n := 864) (by rw [hrdi]; rfl) (by decide)
      hok hcov fun σ σ' st2 ⟨hq, hb⟩ hR' hkb hgp hla hkl hnew => ?_).mono fun _ h => .inl h
    rw [hσ]
    have he : ∀ j < 96, gC [] [(.rax, 98)] [] (c574.envAt k g st.data) st2.data j = g j := fun j hj => by
      rw [gC_nil, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      rfl
    have e98 : gC [] [(.rax, 98)] [] (c574.envAt k g st.data) st2.data 98 = reg st2.data .rax := by
      rw [gC_nil, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    refine ⟨hq.congr he, ?_, ?_, hla⟩
    · rw [qB_congr he]
      exact hb.keep hkb hkl hgp
    · rw [qB_congr he, e98]
      exact NewB.of_malloc hb hnew

end

end

end ProverAsm.Layout.X64.Build
