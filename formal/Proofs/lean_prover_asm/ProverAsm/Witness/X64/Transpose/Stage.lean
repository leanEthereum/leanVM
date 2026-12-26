module

public import ProverAsm.Witness.X64.BitNF
public import ProverAsm.Witness.X64.Lanes.Tpl
public import ProverAsm.Witness.X64.Lanes.Contract
public import Elf.X64.Sym.Walk
public import Elf.X64.Sym.Cfg.Frame

/-!
# A stage of an inlined `transpose64`, between two cuts

`witness::avx2::transpose64` (`witness.rs:168`) is inlined into several of the Keccak GKR witness's
functions. Each keeps its 16 YMM registers spilled in an aligned frame between the transpose's
stages (the swap loops for `j = 8, 4, 2, 1`, the `vpshufb` fix and `transpose4`), and reads its
masks RIP-relative from constants (`Table`s). A stage is a walk between two cuts; what changes
from one function to the next is a `Setting`: the code, the frame's size and the constants.

The stage's template `stageS T regs vregs`: region 0 the frame from the aligned RSP, region `r + 1`
the constant `T.tables[r]` at its label, read only, its bytes known in words of at most 8 bytes
(`tableWords`); the registers `regs` and the vector registers `vregs` literals or frame pointers
(`FormsOk`).

- `StageOk T m regs vregs`: the machine state `m` is what `stageS T regs vregs` describes, the
  constants in memory (`ConstsIn`: `TablesIn` and apart from the frame);
- `srcOf S o c`: the source of bit `c` of the frame word at `o` in a walk's leaf `S`, a bit of a
  word of a region at the stage's start, when the leaf's form (`ProverAsm.Witness.X64.BitNF`) says
  so; `bit_of_srcOf` proves it;
- `stage_last`, `stage_step`: a stage run from a machine state with `StageOk`: the machine reaches
  the walk's end, the registers the leaf keeps kept, memory outside the written range of the frame
  the start's, and (`stage_step`) `StageOk` again for the next stage.
- `SrcAll`, `srcW`, `stage_bits`: every bit of 64 frame words of a leaf has a source in a window
  of 64 frame words at the start, checked once per stage;
- `MapOk`, `map_ok`, `srcAll_of_map`: the same check, which also says that the stage only permutes
  the 12 bits of the index `64 * z + c` of bit `c` of word `z` (`permW`). A check that composes
  stages reads these maps (`map_at`), not the leaves: each leaf is evaluated by one check.
-/

namespace ProverAsm.Witness.X64.Transpose

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Witness.X64.Lanes (Tpl Table TablesIn tableAddr align_bound)

@[expose] public section

/-- **A transpose's setting**: the function's code, its frame's size from the aligned RSP, its
constants. -/
structure Setting where
  code : List Directive
  frameSize : Nat
  tables : List Table

/-- The `k`-th chunk of at most 8 bytes of `bs`. -/
def chunk (bs : List UInt8) (k : Nat) : List UInt8 := (bs.drop (8 * k)).take 8

/-- A table's bytes as known words of region `r`, 8 bytes each but the last. -/
def tableWords (r : Nat) (bs : List UInt8) : List Write :=
  (List.range ((bs.length + 7) / 8)).map fun k ↦
    ⟨r, 8 * k, (chunk bs k).length, .lit (Nat.ofBytes (chunk bs k))⟩

namespace Setting

variable (T : Setting)

/-- The constants' labels, table `r` region `r + 1`. -/
def labels : List (Label × Nat) := (T.tables.zipIdx 1).map fun p ↦ (p.1.1, p.2)

/-- The constants' known words. -/
def words : List Write := (T.tables.zipIdx 1).flatMap fun p ↦ tableWords p.2 p.1.2.1

/-- The alignment facts: the frame's, and each 32-aligned constant's. -/
def bounds : List (Sym × Nat) :=
  [alignFact 0 16, alignFact 0 32] ++
    (T.tables.zipIdx 1).filterMap fun p ↦ if p.1.2.2 = 32 then some (alignFact p.2 32) else none

/-- **A template over the setting**: the frame, the constants, then read-only regions of sizes `xs`;
the registers `regs`, the vector registers `vregs`, the aliases `aliases` and the known words
`known` besides the constants'. -/
def tpl (regs : List (Reg64 × Sym)) (vregs : List (RegMm × List Sym)) (xs : List Nat := [])
    (aliases : List (Sym × Nat × Int) := []) (known : List Write := []) : Tpl where
  sizes := T.frameSize :: (T.tables.map (·.2.1.length) ++ xs)
  ro := List.range' 1 (T.tables.length + xs.length)
  regs := (.rsp, .ptr 0 0) :: regs
  labels := T.labels
  bounds := T.bounds
  aliases := aliases
  known := known ++ T.words
  vregs := vregs

end Setting

/-- **A stage's start state.** -/
def stageS (T : Setting) (regs : List (Reg64 × Sym) := []) (vregs : List (RegMm × List Sym) := []) :
    SState :=
  (T.tpl regs vregs).S

/-- A literal or a frame pointer. -/
def SymOk : Sym → Bool
  | .ptr 0 _ => true
  | .lit _ => true
  | _ => false

/-- The registers and vector registers are literals or frame pointers. -/
def FormsOk (regs : List (Reg64 × Sym)) (vregs : List (RegMm × List Sym)) : Bool :=
  regs.all (fun p ↦ SymOk p.2) && vregs.all fun p ↦ p.2.all SymOk

/-- A literal's or a frame pointer's value, the frame at `f`. -/
def symVal (f : BitVec 64) : Sym → BitVec 64
  | .ptr 0 o => f + BitVec.ofInt 64 o
  | .lit n => BitVec.ofNat 64 n
  | _ => 0

section
variable [Kraken.Labels]

/-- The constants' regions. -/
def Setting.constRegions (T : Setting) : List (BitVec 64 × Nat) :=
  T.tables.map fun t ↦ (tableAddr t, t.2.1.length)

/-- The template's regions at a machine state. -/
def Setting.regions (T : Setting) (m : MachineData) : List (BitVec 64 × Nat) :=
  (rspOf m, T.frameSize) :: T.constRegions

/-- **The template's environment** at a machine state, with the read-only regions `xs` after the
constants and the ghosts `vars`. -/
def Setting.env (T : Setting) (m : MachineData) (xs : List (BitVec 64 × Nat) := [])
    (vars : Nat → BitVec 64 := fun _ ↦ 0) : Env :=
  (T.tpl [] [] (xs.map Prod.snd)).env m (T.regions m ++ xs) vars

/-- **The constants in memory `d`**, apart from the frame at `f`. -/
structure ConstsIn (T : Setting) (d : DataMem) (f : BitVec 64) : Prop where
  tables : TablesIn d T.tables
  apart : ∀ t ∈ T.tables, Apart f T.frameSize (tableAddr t) t.2.1.length

/-- **The frame and the constants**: RSP `32`-aligned, the frame data memory, not wrapping, the
constants in memory apart from it. -/
structure FrameOk (T : Setting) (m : MachineData) : Prop where
  align : (rspOf m).toNat % 32 = 0
  frame : Mapped m.dmem (rspOf m) T.frameSize
  noWrap : (rspOf m).toNat + T.frameSize ≤ 2 ^ 64
  consts : ConstsIn T m.dmem (rspOf m)

/-- **A stage's start**: the machine state `m` is what `stageS T regs vregs` describes. -/
structure StageOk (T : Setting) (m : MachineData) (regs : List (Reg64 × Sym) := [])
    (vregs : List (RegMm × List Sym) := []) : Prop extends FrameOk T m where
  regs : ∀ p ∈ regs, m.regs.get64 p.1 = symVal (rspOf m) p.2
  vregs : ∀ p ∈ vregs, ∀ j, 64 * j < 512 → lane64 (m.zmms.get512 p.1) j = symVal (rspOf m) (vlaneAt p.2 j)

/-- The source of bit `c` of the frame word at `o` in the leaf `S`: bit `c'` of the word at `o'` of
region `r` at the stage's start, when the leaf's form is that one bit. -/
def srcOf (S : SState) (o c : Nat) : Option (Nat × Nat × Nat) :=
  match (bitsOf (loadSym S.mem 0 o 8)).at c with
  | [(.load r o' n, c')] => if n = 8 then some (r, o', c') else none
  | _ => none

end

/-- The frame's bytes `[lo, hi)` from `f`. -/
def FrameRange (f : BitVec 64) (lo hi : Nat) (a : BitVec 64) : Prop :=
  f.toNat + lo ≤ a.toNat ∧ a.toNat < f.toNat + hi

/-- **A frame word outside the written range** is unchanged. -/
theorem word_out {d d' : DataMem} {f : BitVec 64} {lo hi o : Nat}
    (hs : SameOutside d d' (FrameRange f lo hi)) (hnw : f.toNat + o + 8 ≤ 2 ^ 64)
    (ho : o + 8 ≤ lo ∨ hi ≤ o) : word d' (f + BitVec.ofNat 64 o) = word d (f + BitVec.ofNat 64 o) := by
  have hc : ∀ i < 8, d'.get? (f + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (f + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ hs _ fun ⟨h1, h2⟩ ↦ by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := o) (by omega), Nat.mod_eq_of_lt (a := i) (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1 h2
    omega
  unfold word
  rw [loadInt_congr hc]

/-- What a stage's end must say: RSP the frame's base, the writes in the frame's bytes `[lo, hi)`. -/
def EndOk (T : Setting) (S : SState) (lo hi : Nat) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && writesWithin S [(0, lo, hi)] && decide (hi ≤ T.frameSize)

/-- What a stage's end must say for the next stage: `EndOk`, the next stage's registers and vector
registers. -/
def NextOk (T : Setting) (S : SState) (regs : List (Reg64 × Sym)) (vregs : List (RegMm × List Sym))
    (lo hi : Nat) : Bool :=
  EndOk T S lo hi && regs.all (fun p ↦ S.reg p.1 == some p.2) &&
    vregs.all fun p ↦ S.vreg p.1 == some p.2

/-- Every bit of the 64 frame words from `base` in the leaf `S` has a source, a bit of one of the
64 frame words from `lo` at the start. -/
def SrcAll (S : SState) (base lo : Nat) : Bool :=
  (List.range 64).all fun z ↦ (List.range 64).all fun c ↦
    match srcOf S (base + 8 * z) c with
    | some (r, o', c') => r == 0 && decide (lo ≤ o') && decide (o' < lo + 512) &&
        (o' - lo) % 8 == 0 && decide (c' < 64)
    | none => false

/-- A stage's source of bit `c` of word `z` from `base`, as a word from `lo` and a bit. -/
def srcW (S : SState) (base lo z c : Nat) : Nat × Nat :=
  match srcOf S (base + 8 * z) c with
  | some (_, o', c') => ((o' - lo) / 8, c')
  | none => (0, 0)

/-- `SrcAll`'s test of bit `c` of word `z`. -/
def srcOk (S : SState) (base lo z c : Nat) : Bool :=
  match srcOf S (base + 8 * z) c with
  | some (r, o', c') => r == 0 && decide (lo ≤ o') && decide (o' < lo + 512) &&
      (o' - lo) % 8 == 0 && decide (c' < 64)
  | none => false

/-- `f x`, the match making the kernel evaluate `x` to a literal before `f` copies it. -/
def atLit {α : Type} (x : Nat) (f : Nat → α) : α :=
  match x with
  | 0 => f 0
  | n + 1 => f (n + 1)

/-- The sum of the `bs[k]` over the bits `k` of `i` that are `1`. -/
def permBits : List Nat → Nat → Nat
  | [], _ => 0
  | b :: bs, i => atLit i fun i ↦ i % 2 * b + permBits bs (i / 2)

/-- **A map of the bits of 64 words**, on the index `64 * z + c` of bit `c` of word `z`: bit `k` of
the index goes to `bs[k]`. -/
def permW (bs : List Nat) (z c : Nat) : Nat × Nat :=
  atLit (permBits bs (64 * z + c)) fun i ↦ (i / 64 % 64, i % 64)

/-- Every bit of 64 words passes `ok`, and its source `f` is the map `bs`'s. -/
def MapOk (ok : Nat → Nat → Bool) (f : Nat → Nat → Nat × Nat) (bs : List Nat) : Bool :=
  (List.range 64).all fun z ↦ (List.range 64).all fun c ↦ ok z c && f z c == permW bs z c

end

public section

theorem atLit_eq {α : Type} (x : Nat) (f : Nat → α) : atLit x f = f x := by cases x <;> rfl

theorem permW_lt (bs : List Nat) (z c : Nat) : (permW bs z c).1 < 64 ∧ (permW bs z c).2 < 64 := by
  unfold permW
  rw [atLit_eq]
  exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

theorem map_ok {ok : Nat → Nat → Bool} {f : Nat → Nat → Nat × Nat} {bs : List Nat}
    (h : MapOk ok f bs = true) {z c : Nat} (hz : z < 64) (hc : c < 64) :
    ok z c = true ∧ f z c = permW bs z c := by
  have hb := List.all_eq_true.mp (List.all_eq_true.mp h z (List.mem_range.mpr hz)) c
    (List.mem_range.mpr hc)
  simpa only [Bool.and_eq_true, beq_iff_eq] using hb

/-- A stage's source, read from its map. -/
theorem map_at {ok : Nat → Nat → Bool} {f : Nat → Nat → Nat × Nat} {bs : List Nat}
    (h : MapOk ok f bs = true) {p : Nat × Nat} (hp : p.1 < 64 ∧ p.2 < 64) :
    f p.1 p.2 = permW bs p.1 p.2 := (map_ok h hp.1 hp.2).2

theorem srcAll_of_map {S : SState} {base lo : Nat} {bs : List Nat}
    (h : MapOk (srcOk S base lo) (srcW S base lo) bs = true) : SrcAll S base lo = true :=
  List.all_eq_true.mpr fun _ hz ↦ List.all_eq_true.mpr fun _ hc ↦
    (map_ok h (List.mem_range.mp hz) (List.mem_range.mp hc)).1

end

/-! ## Bytes of the constants -/

public section

theorem ofBytes_lt : ∀ bs : List UInt8, Nat.ofBytes bs < 256 ^ bs.length
  | [] => by decide
  | b :: bs => by
    have := ofBytes_lt bs
    have := b.toNat_lt
    show Nat.ofBytes bs * 256 + b.toNat < 256 ^ (bs.length + 1)
    rw [Nat.pow_succ]
    omega

/-- Byte `i` of a word of at most 8 bytes is the `i`-th byte. -/
theorem byteOf_ofBytes {bs : List UInt8} (hl : bs.length ≤ 8) {i : Nat} (hi : i < bs.length) :
    byteOf (BitVec.ofNat 64 (Nat.ofBytes bs)) i = bs[i] := by
  have hlt : Nat.ofBytes bs < 2 ^ 64 := by
    have := ofBytes_lt bs
    have : 256 ^ bs.length ≤ 2 ^ 64 :=
      (show (256 : Nat) ^ bs.length = 2 ^ (8 * bs.length) by rw [Nat.pow_mul]) ▸
        Nat.pow_le_pow_right (by decide) (by omega)
    omega
  simp only [byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  apply UInt8.toNat.inj
  rw [UInt8.toNat_ofNat', natOfBytes_div bs i hi]

theorem chunk_getElem {bs : List UInt8} {k i : Nat} (hi : i < (chunk bs k).length) :
    (chunk bs k)[i] = bs[8 * k + i]'(by simp [chunk] at hi; omega) := by
  simp [chunk, List.getElem_take, List.getElem_drop]

theorem chunk_length_le (bs : List UInt8) (k : Nat) : (chunk bs k).length ≤ 8 := by
  simp only [chunk, List.length_take, List.length_drop]
  omega

theorem mem_tableWords {r : Nat} {bs : List UInt8} {w : Write} (hw : w ∈ tableWords r bs) :
    ∃ k, w = ⟨r, 8 * k, (chunk bs k).length, .lit (Nat.ofBytes (chunk bs k))⟩ := by
  simp only [tableWords, List.mem_map, List.mem_range] at hw
  obtain ⟨k, -, rfl⟩ := hw
  exact ⟨k, rfl⟩

theorem mem_zipIdx_one {α : Type} {l : List α} {a : α} {r : Nat} (h : (a, r) ∈ l.zipIdx 1) :
    1 ≤ r ∧ l[r - 1]? = some a := by
  obtain ⟨h1, h2, h3⟩ := List.mem_zipIdx h
  exact ⟨h1, List.getElem?_eq_some_iff.mpr ⟨by omega, h3.symm⟩⟩

end

/-! ## The template's environment and match -/

public section

variable [Kraken.Labels] {T : Setting}

variable {xs : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}

theorem regions_zero (T : Setting) (m : MachineData) (xs : List (BitVec 64 × Nat) := [])
    (vars : Nat → BitVec 64 := fun _ ↦ 0) :
    (T.env m xs vars).regions[0]? = some (rspOf m, T.frameSize) := rfl

theorem env_base_zero (T : Setting) (m : MachineData) (xs : List (BitVec 64 × Nat) := [])
    (vars : Nat → BitVec 64 := fun _ ↦ 0) : (T.env m xs vars).base 0 = rspOf m := rfl

theorem constRegions_get (T : Setting) {r : Nat} {t : Table} (h : T.tables[r]? = some t) :
    T.constRegions[r]? = some (tableAddr t, t.2.1.length) := by
  simp [Setting.constRegions, h]

theorem constRegions_length (T : Setting) : T.constRegions.length = T.tables.length := by
  simp [Setting.constRegions]

theorem env_regions_succ (T : Setting) (m : MachineData) {r : Nat} {t : Table}
    (h : T.tables[r]? = some t) :
    (T.env m xs vars).regions[r + 1]? = some (tableAddr t, t.2.1.length) := by
  have hr : r < T.constRegions.length := by
    rw [constRegions_length]; exact (List.getElem?_eq_some_iff.mp h).1
  show (T.constRegions ++ xs)[r]? = _
  rw [List.getElem?_append_left hr, constRegions_get T h]

/-- Region `1 + n + i` of the environment, `n` the constants' count, is the `i`-th of `xs`. -/
theorem env_regions_xs (T : Setting) (m : MachineData) (i : Nat) :
    (T.env m xs vars).regions[T.tables.length + i + 1]? = xs[i]? := by
  show (T.constRegions ++ xs)[T.tables.length + i]? = _
  rw [List.getElem?_append_right (by rw [constRegions_length]; omega), constRegions_length,
    Nat.add_sub_cancel_left]

theorem env_base_succ (T : Setting) (m : MachineData) {r : Nat} {t : Table}
    (h : T.tables[r]? = some t) : (T.env m xs vars).base (r + 1) = tableAddr t :=
  Env.base_eq (env_regions_succ T m h)

theorem eval_symVal {m : MachineData} {s : Sym} (h : SymOk s = true) :
    s.eval (T.env m xs vars) = symVal (rspOf m) s := by
  unfold SymOk at h
  split at h
  · simp [Sym.eval, symVal, env_base_zero]
  · rfl
  · cases h

theorem ConstsIn.mapped {d : DataMem} {f : BitVec 64} (h : ConstsIn T d f) {t : Table}
    (ht : t ∈ T.tables) : Mapped d (tableAddr t) t.2.1.length := fun i hi ↦ by
  rw [(h.tables t ht).1 i hi]; rfl

omit [Kraken.Labels] in
theorem regionsOk_self : ∀ l : List (BitVec 64 × Nat), RegionsOk (l.map (·.2)) l
  | [] => trivial
  | _ :: l => ⟨rfl, regionsOk_self l⟩

theorem regionsOk (T : Setting) (m : MachineData) (xs : List (BitVec 64 × Nat)) :
    RegionsOk (T.frameSize :: (T.tables.map (·.2.1.length) ++ xs.map Prod.snd)) (T.regions m ++ xs) := by
  have := regionsOk_self (T.regions m ++ xs)
  simp only [Setting.regions, Setting.constRegions, List.cons_append, List.map_cons, List.map_append,
    List.map_map] at this
  exact this

/-- **The environment is well formed**, the regions `xs` data memory, not wrapping, apart from the
frame. -/
theorem env_wf {m : MachineData} (h : FrameOk T m)
    (hx : ∀ e ∈ xs, Mapped m.dmem e.1 e.2 ∧ NoWrap e.1 e.2 ∧ Apart (rspOf m) T.frameSize e.1 e.2) :
    (T.env m xs vars).WFRo := by
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hro hne hb hb' ↦ ?_)
  · simp only [Setting.regions, Setting.constRegions, List.cons_append, List.mem_cons,
      List.mem_append, List.mem_map] at he
    rcases he with rfl | ⟨t, ht, rfl⟩ | he
    · exact ⟨h.frame, h.noWrap⟩
    · exact ⟨h.consts.mapped ht, (h.consts.tables t ht).2.1⟩
    · exact ⟨(hx e he).1, (hx e he).2.1⟩
  · have hr0 : r = 0 := by
      refine Classical.byContradiction fun h0 ↦ hro ?_
      have hlt := (List.getElem?_eq_some_iff.mp hb).1
      simp only [Setting.regions, Setting.constRegions, List.cons_append, List.length_cons,
        List.length_append, List.length_map] at hlt
      show r ∈ List.range' 1 (T.tables.length + (xs.map Prod.snd).length)
      simp only [List.mem_range'_1, List.length_map]
      omega
    subst hr0
    cases hb
    cases r' with
    | zero => exact absurd rfl hne
    | succ r' =>
      have hb'' : (T.constRegions ++ xs)[r']? = some (b', n') := hb'
      by_cases hr' : r' < T.constRegions.length
      · rw [List.getElem?_append_left hr'] at hb''
        simp only [Setting.constRegions, List.getElem?_map, Option.map_eq_some_iff] at hb''
        obtain ⟨t, ht, he⟩ := hb''
        cases he
        exact h.consts.apart t (List.mem_of_getElem? ht)
      · rw [List.getElem?_append_right (by omega)] at hb''
        exact (hx _ (List.mem_of_getElem? hb'')).2.2

/-- **A template over the setting describes the machine**: its frame and constants, and the
registers, aliases, known words and vector registers it gives besides. -/
theorem tpl_match {m : MachineData} (h : FrameOk T m) {xs : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {regs : List (Reg64 × Sym)}
    {vregs : List (RegMm × List Sym)} {aliases : List (Sym × Nat × Int)} {known : List Write}
    (hregs : ∀ p ∈ regs, m.regs.get64 p.1 = p.2.eval (T.env m xs vars))
    (haliases : ∀ p ∈ aliases, p.1.eval (T.env m xs vars) =
      (T.env m xs vars).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hknown : ∀ w ∈ known, ∀ i < w.n,
      m.dmem.get? ((T.env m xs vars).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (T.env m xs vars)) i))
    (hv : ∀ p ∈ vregs, VecOk (T.env m xs vars) p.2 (m.zmms.get512 p.1)) :
    Match (T.env m xs vars) (T.tpl regs vregs (xs.map Prod.snd) aliases known).S m := by
  refine Tpl.match_of (t := T.tpl regs vregs (xs.map Prod.snd) aliases known) (vars := vars) (ret := 0)
    (regionsOk T m xs) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_) haliases (fun w hw i hi ↦ ?_)
    hv
  · simp only [Setting.tpl, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp [Sym.eval, Tpl.env, Env.base, Env.ofMachine, Setting.regions, rspOf]
    · exact hregs p hp
  · simp only [Setting.tpl, Setting.labels, List.mem_map] at hp
    obtain ⟨⟨t, r⟩, hm, rfl⟩ := hp
    obtain ⟨hr, ht⟩ := mem_zipIdx_one hm
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    exact env_base_succ T m (by simpa using ht)
  · simp only [Setting.tpl, Setting.bounds, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_filterMap] at hp
    rcases hp with (rfl | rfl) | ⟨⟨t, r⟩, hm, he⟩
    · refine align_bound (r := 0) (k := 4) (by decide) ?_
      show (rspOf m).toNat % 16 = 0
      have := h.align; omega
    · exact align_bound (r := 0) (k := 5) (by decide) h.align
    · split at he
      · rename_i h32
        cases he
        obtain ⟨hr, ht⟩ := mem_zipIdx_one hm
        obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at ht
        refine align_bound (r := r + 1) (k := 5) (by decide) ?_
        show ((T.env m xs vars).base (r + 1)).toNat % 32 = 0
        rw [env_base_succ T m ht]
        have := (h.consts.tables t (List.mem_of_getElem? ht)).2.2
        rwa [h32] at this
      · cases he
  · simp only [Setting.tpl, List.mem_append] at hw
    rcases hw with hw | hw
    · exact hknown w hw i hi
    simp only [Setting.words, List.mem_flatMap] at hw
    obtain ⟨⟨t, r⟩, hm, hw⟩ := hw
    obtain ⟨hr, ht⟩ := mem_zipIdx_one hm
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at ht
    obtain ⟨k, rfl⟩ := mem_tableWords hw
    show m.dmem.get? ((T.env m xs vars).base (r + 1) + BitVec.ofNat 64 (8 * k + i)) =
      some (byteOf (BitVec.ofNat 64 (Nat.ofBytes (chunk t.2.1 k))) i)
    rw [env_base_succ T m ht, byteOf_ofBytes (chunk_length_le _ _) hi, chunk_getElem hi]
    exact (h.consts.tables t (List.mem_of_getElem? ht)).1 _ _

/-- **The template's environment is well formed.** -/
theorem stage_wf {m : MachineData} {regs : List (Reg64 × Sym)} {vregs : List (RegMm × List Sym)}
    (h : StageOk T m regs vregs) : (T.env m).WFRo :=
  env_wf h.toFrameOk fun _ h ↦ by cases h

/-- **The template describes the stage's start.** -/
theorem stage_match {m : MachineData} {regs : List (Reg64 × Sym)} {vregs : List (RegMm × List Sym)}
    (h : StageOk T m regs vregs) (hf : FormsOk regs vregs = true) :
    Match (T.env m) (stageS T regs vregs) m := by
  simp only [FormsOk, Bool.and_eq_true, List.all_eq_true] at hf
  obtain ⟨hfr, hfv⟩ := hf
  refine tpl_match (xs := []) h.toFrameOk (fun p hp ↦ ?_) (fun p hp ↦ by cases hp)
    (fun w hw ↦ by cases hw) (fun p hp ↦ ?_)
  · rw [h.regs p hp]; exact (eval_symVal (hfr p hp)).symm
  · intro j hj
    rw [h.vregs p hp j hj]
    refine (eval_symVal ?_).symm
    unfold vlaneAt
    rw [List.getD_eq_getElem?_getD]
    cases hl : p.2[j]? with
    | none => rfl
    | some s => exact hfv p hp s (List.mem_of_getElem? hl)

omit [Kraken.Labels] in
/-- A word of a symbolic load, as `Frame`'s `word`. -/
theorem word_of_loadInt {d : DataMem} {a x : BitVec 64}
    (h : Mem.loadInt d a 8 = some (x.toNat : Int)) : word d a = x := by
  rw [word, h, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A frame word at the stage's start** is the environment's load. -/
theorem word_start {m : MachineData} {regs : List (Reg64 × Sym)} {vregs : List (RegMm × List Sym)}
    (h : StageOk T m regs vregs) (hf : FormsOk regs vregs = true) {o : Nat}
    (ho : o + 8 ≤ T.frameSize) :
    word m.dmem (rspOf m + BitVec.ofNat 64 o) = (T.env m).load 0 o 8 :=
  word_of_loadInt ((stage_match h hf).load_mem0_ro (stage_wf h) (regions_zero T m) ho (by decide)
    (fun _ _ _ ↦ rfl)).1

/-- **A frame word at a leaf** is the leaf's symbolic load. -/
theorem word_leaf {m : MachineData} {S : SState} {d : MachineData} (hwf : (T.env m xs vars).WFRo)
    (hm : Match (T.env m xs vars) S d) {o : Nat} (ho : o + 8 ≤ T.frameSize) :
    word d.dmem (rspOf m + BitVec.ofNat 64 o) = (loadSym S.mem 0 o 8).eval (T.env m xs vars) :=
  word_of_loadInt (hm.loadSym_ro hwf (regions_zero T m xs vars) ho (by decide)).1

/-- **A bit with a source** is the source's bit at the start. -/
theorem bit_of_srcOf {m : MachineData} {regs : List (Reg64 × Sym)}
    {vregs : List (RegMm × List Sym)} (h : StageOk T m regs vregs) (hf : FormsOk regs vregs = true)
    {S : SState} {d : MachineData} (hm : Match (T.env m) S d) {o c o' c' : Nat}
    (ho : o + 8 ≤ T.frameSize) (hc : c < 64) (hs : srcOf S o c = some (0, o', c'))
    (ho' : o' + 8 ≤ T.frameSize) :
    (word d.dmem (rspOf m + BitVec.ofNat 64 o)).getLsbD c =
      (word m.dmem (rspOf m + BitVec.ofNat 64 o')).getLsbD c' := by
  rw [word_leaf (stage_wf h) hm ho, word_start h hf ho']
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

/-- **The constants stay**: memory kept mapped and the same outside the frame keeps them. -/
theorem ConstsIn.of_frame {d d' : DataMem} {f : BitVec 64} (h : ConstsIn T d f) {lo hi : Nat}
    (hhi : hi ≤ T.frameSize) (hs : SameOutside d d' (FrameRange f lo hi)) :
    ConstsIn T d' f where
  tables t ht := by
    obtain ⟨hb, hnw, hal⟩ := h.tables t ht
    refine ⟨fun i hi' ↦ ?_, hnw, hal⟩
    have hap := h.apart t ht
    rw [hs _ ?_, hb i hi']
    intro ⟨h1, h2⟩
    simp only [NoWrap, Apart] at hnw hap
    rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)] at h1 h2
    omega
  apart := h.apart

end

/-! ## A stage on the machine -/

public section

variable [Kraken.Labels] {T : Setting}

/-- **A leaf's end**: a leaf of a walk from a template over the setting with `EndOk` has RSP the
start's and memory the start's outside the frame's bytes `[lo, hi)`. -/
theorem end_of_leaf {xs : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {m d : MachineData}
    {S : SState} (hwf : (T.env m xs vars).WFRo) (hm : Match (T.env m xs vars) S d) {lo hi : Nat}
    (hn : EndOk T S lo hi = true) :
    rspOf d = rspOf m ∧ SameOutside m.dmem d.dmem (FrameRange (rspOf m) lo hi) := by
  simp only [EndOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hn
  obtain ⟨⟨hrsp, hlim⟩, -⟩ := hn
  refine ⟨?_, (hm.sameOutside_within hwf hlim).mono fun a ⟨p, hp', b, sz, hb, h1, h2⟩ ↦ ?_⟩
  · rw [rspOf, hm.regs .rsp _ hrsp]
    simp [Sym.eval, env_base_zero]
  · simp only [List.mem_singleton] at hp'
    subst hp'
    change (T.env m xs vars).regions[0]? = some (b, sz) at hb
    rw [regions_zero T m xs vars, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨h1, h2⟩

/-- **A leaf is the next stage's start**: a leaf of a walk from a template over the setting with
`NextOk` is `StageOk` for the next stage. -/
theorem stageOk_of_leaf {xs : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {m d : MachineData}
    {S : SState} (h : FrameOk T m) (hwf : (T.env m xs vars).WFRo) (hm : Match (T.env m xs vars) S d)
    {regs' : List (Reg64 × Sym)} {vregs' : List (RegMm × List Sym)} {lo hi : Nat}
    (hn : NextOk T S regs' vregs' lo hi = true) (hf' : FormsOk regs' vregs' = true) :
    StageOk T d regs' vregs' := by
  simp only [NextOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hn
  obtain ⟨⟨he, hr'⟩, hv'⟩ := hn
  obtain ⟨hs, hso⟩ := end_of_leaf hwf hm he
  have hhi : hi ≤ T.frameSize := by
    simp only [EndOk, Bool.and_eq_true, decide_eq_true_eq] at he; exact he.2
  simp only [FormsOk, Bool.and_eq_true, List.all_eq_true] at hf'
  obtain ⟨hfr, hfv⟩ := hf'
  have hk : Kept m.dmem d.dmem := hm.kept_ro hwf
  have hev : ∀ s, SymOk s = true → s.eval (T.env m xs vars) = symVal (rspOf d) s := by
    intro s hs'
    rw [eval_symVal hs', hs]
  refine ⟨⟨?_, fun i hi' ↦ ?_, ?_, ?_⟩, fun p hp' ↦ ?_, fun p hp' j' hj ↦ ?_⟩
  · rw [hs]; exact h.align
  · rw [hs]; exact hk _ (h.frame i hi')
  · rw [hs]; exact h.noWrap
  · rw [hs]; exact h.consts.of_frame hhi hso
  · rw [hm.regs p.1 _ (hr' p hp'), hev _ (hfr p hp')]
  · rw [hm.vregs p.1 _ (hv' p hp') j' hj]
    refine hev _ ?_
    unfold vlaneAt
    rw [List.getD_eq_getElem?_getD]
    cases hl : p.2[j']? with
    | none => rfl
    | some s => exact hfv p hp' s (List.mem_of_getElem? hl)

end

public section

variable [Host] {T : Setting}

/-- **A stage**: from a stage's start, the machine runs the walk to its single leaf at `j`, where the
leaf describes the machine, RSP is the start's, the registers the leaf keeps are the start's, and
memory outside the frame's bytes `[lo, hi)` is the start's. -/
theorem stage_last {k i j : Nat} {regs : List (Reg64 × Sym)} {vregs : List (RegMm × List Sym)}
    {S' : SState} {lo hi : Nat} (hp : Placed T.code k)
    (hw : run T.code (jumpTable T.code) [j] i (stageS T regs vregs) = some [⟨[], S', .at j⟩])
    (hn : EndOk T S' lo hi = true) (hf : FormsOk regs vregs = true) {m : MachineData}
    (h : StageOk T m regs vregs) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + j) ∧
      Match (T.env m) S' st.data ∧ rspOf st.data = rspOf m ∧
      (∀ r, S'.reg r = some (.reg r) → st.data.regs.get64 r = m.regs.get64 r) ∧
      SameOutside m.dmem st.data.dmem (FrameRange (rspOf m) lo hi)) ⟨m, Host.addrOf (k + i)⟩ := by
  have hwf := stage_wf h
  refine walk_then hp hw hwf ⟨trivial, trivial⟩ rfl (stage_match h hf) ⟨fun st hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  obtain ⟨hs, hso⟩ := end_of_leaf hwf hm hn
  exact .done _ ⟨hpc, hm, hs, fun r hr ↦ hm.regs r _ hr, hso⟩

/-- **A stage before another**: `stage_last`, and the next stage may start with the registers
`regs'` and vector registers `vregs'`. -/
theorem stage_step {k i j : Nat} {regs regs' : List (Reg64 × Sym)}
    {vregs vregs' : List (RegMm × List Sym)} {S' : SState} {lo hi : Nat} (hp : Placed T.code k)
    (hw : run T.code (jumpTable T.code) [j] i (stageS T regs vregs) = some [⟨[], S', .at j⟩])
    (hn : NextOk T S' regs' vregs' lo hi = true) (hf : FormsOk regs vregs = true)
    (hf' : FormsOk regs' vregs' = true) {m : MachineData} (h : StageOk T m regs vregs) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + j) ∧
      Match (T.env m) S' st.data ∧ StageOk T st.data regs' vregs' ∧ rspOf st.data = rspOf m ∧
      (∀ r, S'.reg r = some (.reg r) → st.data.regs.get64 r = m.regs.get64 r) ∧
      SameOutside m.dmem st.data.dmem (FrameRange (rspOf m) lo hi)) ⟨m, Host.addrOf (k + i)⟩ := by
  have he : EndOk T S' lo hi = true := by
    simp only [NextOk, Bool.and_eq_true] at hn; exact hn.1.1
  refine (stage_last hp hw he hf h).mono fun st ⟨hpc, hm, hs, hr, hso⟩ ↦ ?_
  exact ⟨hpc, hm, stageOk_of_leaf h.toFrameOk (stage_wf h) hm hn hf', hs, hr, hso⟩

end

/-- The leaf `S` keeps the registers `rs`. -/
@[expose] public def Keeps (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ S.reg r == some (.reg r)

/-- A leaf that keeps the registers `rs` keeps each of them. -/
public theorem keeps_get {S : SState} {rs : List Reg64} (h : Keeps S rs = true) {r : Reg64}
    (hr : r ∈ rs) : S.reg r = some (.reg r) :=
  beq_iff_eq.mp (List.all_eq_true.mp h r hr)

/-! ## Every bit of a stage has a source -/

public section

theorem srcAll_get {S : SState} {base lo : Nat} (h : SrcAll S base lo = true) {z c : Nat}
    (hz : z < 64) (hc : c < 64) :
    srcOf S (base + 8 * z) c = some (0, lo + 8 * (srcW S base lo z c).1, (srcW S base lo z c).2) ∧
      (srcW S base lo z c).1 < 64 ∧ (srcW S base lo z c).2 < 64 := by
  have := List.all_eq_true.mp (List.all_eq_true.mp h z (List.mem_range.mpr hz)) c
    (List.mem_range.mpr hc)
  unfold srcW
  revert this
  cases hs : srcOf S (base + 8 * z) c with
  | none => simp
  | some t =>
    obtain ⟨r, o', c'⟩ := t
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    rintro ⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩
    exact ⟨by rw [show lo + 8 * ((o' - lo) / 8) = o' by omega], by omega, h4⟩

variable [Kraken.Labels] {T : Setting}

/-- **A stage's bits**: bit `c` of word `z` from `base` at a leaf with every source is its source's
bit at the start. -/
theorem stage_bits {m d : MachineData} {S : SState} {regs : List (Reg64 × Sym)}
    {vregs : List (RegMm × List Sym)} (h : StageOk T m regs vregs) (hf : FormsOk regs vregs = true)
    (hm : Match (T.env m) S d) {base lo : Nat} (hs : SrcAll S base lo = true)
    (hb : base + 512 ≤ T.frameSize) (hlo : lo + 512 ≤ T.frameSize) {z c : Nat} (hz : z < 64)
    (hc : c < 64) :
    (word d.dmem (rspOf m + BitVec.ofNat 64 (base + 8 * z))).getLsbD c =
      (word m.dmem (rspOf m + BitVec.ofNat 64 (lo + 8 * (srcW S base lo z c).1))).getLsbD
        (srcW S base lo z c).2 := by
  obtain ⟨h1, h2, -⟩ := srcAll_get hs hz hc
  exact bit_of_srcOf h hf hm (by omega) hc h1 (by omega)

end

end ProverAsm.Witness.X64.Transpose
