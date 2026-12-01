module

public import X86.Pilot.FoldReduceWalks
public import X86.Pilot.GrindTask
public import X86.Pilot.DispatchView
public import X86.Pilot.RustAllocKit
public import X86.Cfg.Tac2Kit
public import X86.Pilot.TransposeProgPre
public import X86.Pilot.Amb

/-!
# `fold_reduce` for `find_first` (`Stable_parallel_fold_reduce`): the model and the contract

`find_first(n, pred)` (`crates/stable_prover/parallel/src/lib.rs`) is `fold_reduce(n, || None, fold, Option::or)`:
`blocks = min(n, 128)` slots of `Option<usize>` from `__rust_alloc(16 blocks, 8)`, block `b` folded by the pool task
`New_call_29` (`GrindTask`: `block(b, n, blocks)` to its first hit) through `dispatch`, the slots combined in block
order with `Option::or` from `None`, the buffer freed. The predicate is `grind_from`'s, `batch(w + i).is_some()`, its
captures at RSI. The result is `blocksFirst` over the blocks `blockAt n blocks b`, the shape of `X86Bridge`'s
`TranscriptSearch.blocksFirst` (`findFirst_eq` turns it into the range's first hit).
-/

namespace X86.Pilot.FoldReduce

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldReduceWalks
open X86.Model.Keccak (KeccakState)
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.TransposeProg (mapped_in fresh_none inN ofNatT)

@[expose] public section

/-! ## The model -/

/-- The first `i` of `lo..hi` with `p i`. -/
def firstIn (p : Nat → Bool) (lo hi : Nat) : Option Nat := (List.range' lo (hi - lo)).find? p

theorem firstIn_cons (p : Nat → Bool) {lo hi : Nat} (h : lo < hi) :
    firstIn p lo hi = if p lo then some lo else firstIn p (lo + 1) hi := by
  unfold firstIn
  rw [show hi - lo = (hi - (lo + 1)) + 1 by omega, List.range'_succ, List.find?_cons]
  cases p lo <;> rfl

theorem firstIn_empty (p : Nat → Bool) {lo hi : Nat} (h : hi ≤ lo) : firstIn p lo hi = none := by
  unfold firstIn
  rw [Nat.sub_eq_zero_of_le h]
  rfl

/-- What a first hit is. -/
theorem firstIn_some_spec (p : Nat → Bool) {n : Nat} :
    ∀ k lo hi, hi - lo = k → firstIn p lo hi = some n →
      lo ≤ n ∧ n < hi ∧ p n = true ∧ ∀ j, lo ≤ j → j < n → p j = false
  | 0, _, _, hk, h => by rw [firstIn_empty p (by omega)] at h; cases h
  | k + 1, lo, hi, hk, h => by
    rw [firstIn_cons p (by omega)] at h
    cases hp : p lo
    · rw [hp, ite_eq_right (by decide)] at h
      obtain ⟨h1, h2, h3, h4⟩ := firstIn_some_spec p k (lo + 1) hi (by omega) h
      refine ⟨by omega, h2, h3, fun j hj1 hj2 => ?_⟩
      by_cases hj : j = lo
      · subst hj; exact hp
      · exact h4 j (by omega) hj2
    · rw [hp, ite_eq_left rfl] at h
      cases h
      exact ⟨Nat.le_refl _, by omega, hp, fun j hj1 hj2 => absurd hj2 (by omega)⟩

/-- What no hit is. -/
theorem firstIn_none_spec (p : Nat → Bool) :
    ∀ k lo hi, hi - lo = k → firstIn p lo hi = none → ∀ j, lo ≤ j → j < hi → p j = false
  | 0, _, _, hk, _, _, h1, h2 => absurd h2 (by omega)
  | k + 1, lo, hi, hk, h, j, h1, h2 => by
    rw [firstIn_cons p (by omega)] at h
    cases hp : p lo
    · rw [hp, ite_eq_right (by decide)] at h
      by_cases hj : j = lo
      · subst hj; exact hp
      · exact firstIn_none_spec p k (lo + 1) hi (by omega) h j (by omega) h2
    · rw [hp, ite_eq_left rfl] at h
      cases h

/-- The blocks `c b..c (b + 1)`, `b < k`: each block's first hit, combined in block order with `Option::or` from
`None`. -/
def blocksFirst (f : Nat → Bool) (c : Nat → Nat) (k : Nat) : Option Nat :=
  (List.range k).foldl (fun acc b => acc.or (firstIn f (c b) (c (b + 1)))) none

theorem blocksFirst_succ (f : Nat → Bool) (c : Nat → Nat) (k : Nat) :
    blocksFirst f c (k + 1) = (blocksFirst f c k).or (firstIn f (c k) (c (k + 1))) := by
  unfold blocksFirst
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- `block(b, n, blocks)`'s start, `b * n / blocks`. -/
def blockAt (n nb b : Nat) : Nat := b * n / nb

/-- An `Option<usize>` in two words: the tag, the index when the tag is set. -/
def Enc (o : Option Nat) (tag idx : BitVec 64) : Prop :=
  tag = (if o.isSome then 1 else 0) ∧ ∀ i, o = some i → idx = BitVec.ofNat 64 i

/-- `Option::or` on the words: the tags OR'd, the index kept when the left tag's bit is set. -/
theorem enc_or {a b : Option Nat} {t i t' i' : BitVec 64} (ha : Enc a t i) (hb : Enc b t' i') :
    Enc (a.or b) (t ||| t') (if t &&& 1 = 0 then i' else i) := by
  obtain ⟨ht, hi⟩ := ha
  obtain ⟨ht', hi'⟩ := hb
  cases a with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at ht
    subst ht
    refine ⟨by rw [ht']; cases b <;> simp, fun j hj => ?_⟩
    rw [show (0 : BitVec 64) &&& 1 = 0 from rfl, ite_eq_left rfl]
    exact hi' j hj
  | some x =>
    simp only [Option.isSome_some, ↓reduceIte] at ht
    subst ht
    refine ⟨by rw [ht']; cases b <;> simp, fun j hj => ?_⟩
    rw [show (1 : BitVec 64) &&& 1 = 1 from rfl, ite_eq_right (by decide)]
    exact hi j hj

/-- A slot from a block's facts: the tag whether an index of `lo..hi` passes, the index the first that does. -/
theorem enc_of (P : Nat → Prop) [DecidablePred P] {lo hi : Nat} {t i : BitVec 64}
    (h1 : (∃ j, lo ≤ j ∧ j < hi ∧ P j) → t = 1) (h0 : (¬∃ j, lo ≤ j ∧ j < hi ∧ P j) → t = 0)
    (hx : ∀ j, (lo ≤ j ∧ j < hi ∧ P j) ∧ (∀ j', lo ≤ j' → j' < j → ¬P j') → i = BitVec.ofNat 64 j) :
    Enc (firstIn (fun j => decide (P j)) lo hi) t i := by
  cases hf : firstIn (fun j => decide (P j)) lo hi with
  | none =>
    have hn := firstIn_none_spec _ _ _ _ rfl hf
    refine ⟨h0 fun ⟨j, a, b, c⟩ => ?_, fun j hj => by cases hj⟩
    have := hn j a b
    simp only [decide_eq_false_iff_not] at this
    exact this c
  | some j =>
    obtain ⟨a, b, c, d⟩ := firstIn_some_spec _ _ _ _ rfl hf
    simp only [decide_eq_true_eq] at c
    refine ⟨h1 ⟨j, a, b, c⟩, fun j' hj => ?_⟩
    cases hj
    exact hx j ⟨⟨a, b, c⟩, fun j' h1 h2 => by have := d j' h1 h2; simpa using this⟩

/-! ## The predicate over values -/

/-- Batch `w + i`'s nonces: `max(64 (w + i), from)..(64 (w + i)).saturating_add(64)` (`GrindTask`'s). -/
def bbV (w : BitVec 64) (i : Nat) : BitVec 64 := (BitVec.ofNat 64 i + w) <<< 6
def stV (w frm : BitVec 64) (i : Nat) : BitVec 64 := if frm.toNat < (bbV w i).toNat then bbV w i else frm
def enV (w : BitVec 64) (i : Nat) : BitVec 64 :=
  if (bbV w i).toNat + 64 < 2 ^ 64 then bbV w i + 64 else BitVec.allOnes 64
/-- `batch(w + i).is_some()`: a nonce of the batch passes for the template `L`, lane `lane`, `bits`. -/
def predV (L : KeccakState) (lane : Nat) (w frm : BitVec 64) (bits i : Nat) : Prop :=
  ∃ g, (stV w frm i).toNat ≤ g ∧ g < (enV w i).toNat ∧ FirstNonce.good L lane ((1 : BitVec 64) <<< bits - 1) g

theorem predOf_eq [XHostV] (m : MachineData) (i : Nat) :
    GrindTask.predOf m i = predV (lanesAt m.dmem (GrindTask.tplOf m)) (GrindTask.laneOf m).toNat (GrindTask.wOf m)
      (GrindTask.fromOf m) (GrindTask.bitsOf m) i := rfl

/-! ## The arguments -/

/-- `n` (RDI), the predicate's captures (RSI), `blocks`. -/
def nE (m : MachineData) : Nat := (reg m .rdi).toNat
def pE (m : MachineData) : BitVec 64 := reg m .rsi
def nb (m : MachineData) : Nat := min (nE m) 128
/-- The predicate's captures: `batch`'s captures and `&w`; `batch`'s: `&base` (the template), `&lane`, `&from`,
`&bits`. -/
def bcE (m : MachineData) : BitVec 64 := word m.dmem (pE m)
def wPE (m : MachineData) : BitVec 64 := word m.dmem (pE m + BitVec.ofNat 64 8)
def wE (m : MachineData) : BitVec 64 := word m.dmem (wPE m)
def tplE (m : MachineData) : BitVec 64 := word m.dmem (bcE m)
def lanePE (m : MachineData) : BitVec 64 := word m.dmem (bcE m + BitVec.ofNat 64 8)
def laneE (m : MachineData) : BitVec 64 := word m.dmem (lanePE m)
def fromPE (m : MachineData) : BitVec 64 := word m.dmem (bcE m + BitVec.ofNat 64 16)
def fromE (m : MachineData) : BitVec 64 := word m.dmem (fromPE m)
def bitsPE (m : MachineData) : BitVec 64 := word m.dmem (bcE m + BitVec.ofNat 64 24)
def bitsE (m : MachineData) : Nat := (wordN m.dmem (bitsPE m) 1).toNat

/-- The predicate at the entry. -/
def predE (m : MachineData) (i : Nat) : Prop :=
  predV (lanesAt m.dmem (tplE m)) (laneE m).toNat (wE m) (fromE m) (bitsE m) i

open Classical in
/-- The predicate as a `bool`. -/
noncomputable def predB (m : MachineData) (i : Nat) : Bool := decide (predE m i)

/-- **`find_first`'s result**: each block's first hit, in block order. -/
noncomputable def resE (m : MachineData) : Option Nat := blocksFirst (predB m) (blockAt (nE m) (nb m)) (nb m)

/-! ## The frame -/

/-- Region 0, 112 below RSP (the calls' RSP is `B0 + 8`). -/
def B0 (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 112

/-- The pushes and the return address. -/
def wsS (m : MachineData) : List (Nat × BitVec 64) :=
  [(80, reg m .rbx), (88, reg m .r12), (96, reg m .r14), (104, reg m .r15), (112, word m.dmem (rspOf m))]
/-- With `n`, the captures' pointer and `blocks`, the slots the task reads. -/
def wsA (m : MachineData) : List (Nat × BitVec 64) :=
  (16, reg m .rdi) :: (24, pE m) :: (32, BitVec.ofNat 64 (nb m)) :: wsS m

/-- The captures the task reads, and with them the template and `first_nonce`'s tables. -/
def capsE (m : MachineData) : List (BitVec 64 × Nat) :=
  [(pE m, 16), (bcE m, 32), (wPE m, 8), (lanePE m, 8), (fromPE m, 8), (bitsPE m, 1)]
def insE [XHostV] (m : MachineData) : List (BitVec 64 × Nat) :=
  capsE m ++ [(tplE m, 200), (tbl rcL, 192), (tbl m0L, 32), (tbl m1L, 32)]

section
variable [AllocModel] [XHostV]

/-- The stack: `Z D` bytes below RSP, `dispatch`'s `D + 2928` under the frame (`__rust_alloc`'s and `free`'s fit). -/
def Z (D : Nat) : Nat := stack + D + 3072
def K (D : Nat) (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (Z D)

/-- The precondition: the stack data memory, not wrapping, apart from the registry, aligned as at a call; `n`
nonzero and `n * blocks < 2 ^ 64` (the blocks tile `0..n`); `bits < 64` and `lane < 25` (`GrindTask`'s); the
captures, the template and the tables data memory, not wrapping, apart from the stack and the registry, the captures
pairwise apart; the tables' bytes and alignments, the tables apart; the task's label below `2 ^ 32` (`movl`); DF
clear; the single-thread ambient state over the stack (`Amb`: `dispatch` runs inline); `IN_TASK` apart from the
captures and the template, which lie outside that window (`map_collect`'s tasks read them). -/
structure Pre (D : Nat) (m : MachineData) : Prop where
  sp : Z D ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (K D m) (Z D + 8)
  wNw : NoWrap (K D m) (Z D + 8)
  wG : Apart (K D m) (Z D + 8) base size
  n1 : 1 ≤ nE m
  nw : nE m * nb m < 2 ^ 64
  bits64 : bitsE m < 64
  at25 : (laneE m).toNat < 25
  ins : ∀ x ∈ insE m, Mapped m.dmem x.1 x.2 ∧ NoWrap x.1 x.2 ∧ Apart x.1 x.2 (K D m) (Z D + 8) ∧
    Apart x.1 x.2 base size
  caps : (capsE m).Pairwise fun x y => Apart x.1 x.2 y.1 y.2
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  m0At : BytesAt m.dmem (tbl m0L) (maskBytes 1)
  m0Al : (tbl m0L).toNat % 2 ^ 5 = 0
  m1At : BytesAt m.dmem (tbl m1L) (maskBytes 7)
  m1Al : (tbl m1L).toNat % 2 ^ 5 = 0
  rcM0 : Apart (tbl rcL) 192 (tbl m0L) 32
  rcM1 : Apart (tbl rcL) 192 (tbl m1L) 32
  m0M1 : Apart (tbl m0L) 32 (tbl m1L) 32
  df : m.df = false
  z32 : (Labels.label taskL).toBitVec.toNat < 2 ^ 32
  amb : Amb (Z D) m
  it : ∀ x ∈ capsE m ++ [(tplE m, 200)], ¬ InRange x.1 x.2 (End.inTaskAddr m)

/-- The postcondition: `(RAX, RDX)` the `Option<usize>` `resE`; every registry entry kept or gone (the buffer's);
every byte outside the stack, the registry and what was not data memory as it was; the callee-saved registers and the
data memory kept. -/
def Post (D : Nat) (m m' : MachineData) : Prop :=
  Enc (resE m) (reg m' .rax) (reg m' .rdx) ∧ (∀ q, live m'.dmem q = live m.dmem q ∨ live m'.dmem q = none) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (K D m) (Z D) q ∨ InRange base size q ∨ m.dmem.get? q = none) ∧
    Saved m m'

def Ret (D : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post D m st.data

/-- What a step keeps: every byte outside the stack, the registry and what was not data memory. -/
def Fr (D : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (K D m) (Z D) q ∨ InRange base size q ∨ m.dmem.get? q = none

/-! ## Numbers -/

structure Nums (D : Nat) (m : MachineData) : Prop where
  zR : Z D ≤ (rspOf m).toNat
  r8 : (rspOf m).toNat + 8 ≤ 2 ^ 64
  kN : (K D m).toNat = (rspOf m).toNat - Z D
  bN : (B0 m).toNat = (rspOf m).toNat - 112
  nb1 : 1 ≤ nb m
  nb128 : nb m ≤ 128
  nbn : nb m ≤ nE m
  nw : nE m * nb m < 2 ^ 64
  n64 : nE m < 2 ^ 64

theorem nums {D : Nat} {m : MachineData} (h : Pre D m) : Nums D m := by
  have hz := h.sp
  have hw := h.wNw
  have hn := h.n1
  have hnw := h.nw
  unfold NoWrap at hw
  have kN : (K D m).toNat = (rspOf m).toNat - Z D := toNat_below hz
  have bN : (B0 m).toNat = (rspOf m).toNat - 112 := toNat_below (by unfold Z at hz; omega)
  have n64 : nE m < 2 ^ 64 := (reg m .rdi).isLt
  refine ⟨hz, by rw [kN] at hw; omega, kN, bN, by unfold nb; omega, by unfold nb; omega, by unfold nb; omega,
    hnw, n64⟩

omit [AllocModel] [XHostV] in
theorem b112 (m : MachineData) : B0 m + BitVec.ofNat 64 112 = rspOf m := below_add _ _

/-- A range within the stack: data memory, not wrapping, apart from the registry and the inputs. -/
theorem sub {D : Nat} {m : MachineData} (h : Pre D m) {b : BitVec 64} {n : Nat} (h1 : (K D m).toNat ≤ b.toNat)
    (h2 : b.toNat + n ≤ (K D m).toNat + (Z D + 8)) :
    Mapped m.dmem b n ∧ NoWrap b n ∧ Apart b n base size ∧ ∀ x ∈ insE m, Apart b n x.1 x.2 := by
  have hw := h.wNw
  have hg := h.wG
  unfold NoWrap at hw ⊢
  unfold Apart at hg ⊢
  refine ⟨mapped_sub h.wMap h.wNw h1 h2, by omega, by omega, fun x hx => ?_⟩
  have := (h.ins x hx).2.2.1
  unfold Apart at this
  omega

/-- Region 0, the frame from `B0`, and the return address. -/
theorem reg0 {D : Nat} {m : MachineData} (h : Pre D m) :
    Mapped m.dmem (B0 m) 120 ∧ NoWrap (B0 m) 120 ∧ Apart (B0 m) 120 base size ∧
      ∀ x ∈ insE m, Apart (B0 m) 120 x.1 x.2 := by
  have hN := nums h
  have := hN.zR
  have := hN.r8
  have := hN.kN
  have := hN.bN
  exact sub h (by unfold Z at *; omega) (by unfold Z at *; omega)

/-- `__rust_alloc`'s stack, called with RSP `B0`. -/
theorem stk {D : Nat} {m : MachineData} (h : Pre D m) : RStk 112 m := by
  have hN := nums h
  have hz := hN.zR
  have kN := hN.kN
  have r8 := hN.r8
  have hW : (WR 112 m).toNat = (rspOf m).toNat - (stack + 32 + 112) := toNat_below (by unfold Z at hz; omega)
  obtain ⟨m1, n1, g1, -⟩ := sub h (b := WR 112 m) (n := stack + 40 + 112) (by rw [hW, kN]; unfold Z; omega)
    (by rw [hW, kN]; unfold Z at hz ⊢; omega)
  exact ⟨by unfold Z at hz; omega, m1, n1, g1, h.df⟩

omit [AllocModel] [XHostV] in
theorem r112 (m : MachineData) : R 112 m = B0 m := rfl

/-- A range of the inputs, as at the entry outside the stack, the registry and what was not data memory. -/
theorem keepIn {D : Nat} {m : MachineData} (h : Pre D m) {d : DataMem} (hf : SameOutside m.dmem d (Fr D m))
    {x : BitVec 64 × Nat} (hx : x ∈ insE m) : ∀ p, InRange x.1 x.2 p → d.get? p = m.dmem.get? p := by
  obtain ⟨hm, hn, hk, hg⟩ := h.ins x hx
  intro p hp
  refine hf p fun hr => ?_
  have hn' := hn
  have hw := h.wNw
  have bg := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hn' hw bg
  unfold Apart at hk hg
  have := (inRange_iff hn').mp hp
  rcases hr with hr | hr | hr
  · have := (inRange_iff (x := K D m) (n := Z D) (by omega)).mp hr
    omega
  · have := (inRange_iff bg).mp hr
    omega
  · have := mapped_in hm hp
    rw [hr] at this
    exact absurd this (by decide)

end

end

end X86.Pilot.FoldReduce
