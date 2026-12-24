module

public import ProverAsm.FieldLanes64.SeqX4Mul
public meta import Lean.Elab.Tactic
import all Kraken.Mem
import all Kraken.Separation

open Kraken.X64 (Operation)

/-!
# One tactic for every variant of an inlined field product

The sites of `SITES.md` of one shape differ in registers, in the order of their instructions and of
their `xor`s, in which operand of a commutative product comes first, and in where they keep their
operands; their meaning does not. The tactics here prove each from the site's program and its
mapping (which register or stack slot holds which coefficient) alone:

- `field_x4 prog hpost hmem hal [h, …]`, `F192x4 * F192x4` (`F192x4.mul`), and
  `field_e prog hpost [h, …]`, `F192 * F192` (`FieldE.mul`, through `toE_mul`), run Kraken's
  semantics over the program one instruction at a time (`field_loop`), the mapping's hypotheses
  rewriting the reads; discharge the stores to the result slots (`Owned3`, in the order of the
  stores); apply the continuation `hpost`; and close its frame goals and its value goal;
- `field_x4s` and `field_es` prove a site that also stores vector registers to the stack (spills, or an `E`
  result): `hmem` owns the stored slots (`OwnedL`) and the table (`Holds`), and a load after a store reads the
  table through `hmem` (`loadInt_ownedL`) and another slot past the stores (`loadInt_storeInt_apart`);
- the value goal: the model is unfolded and `canonicalize` brings both sides to one form, each
  product's operands' `xor` summands sorted (a summand twice cancelled, `cancelProof`) and a
  commutative product's operands ordered, each
  product replaced by a variable, then the arguments of the lane operations of the reductions
  sorted the same way (`vpaddq x, x` as `x << 1`); `ac_rfl` closes the two `xor` sums.
-/

namespace ProverAsm.FieldLanes64.Tactic

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldLanes
  ProverAsm.FieldE ProverAsm.FieldLanes64.Seq ProverAsm.FieldLanes64.SeqE
  ProverAsm.FieldLanes64.SeqX4 ProverAsm.FieldLanes64.SeqEBase ProverAsm.FieldLanes64.SeqX4Mul
  Kraken.Stack

@[expose] public section

/-! ## Memory -/

/-- Three owned 32-byte slots, apart from the rest of the memory `R`. -/
def Owned3 (p0 p1 p2 : BitVec 64) (R : Mem 64 → Prop) (m : DataMem) : Prop :=
  m =⋆ Owned 32 p0 ⋆ (Owned 32 p1 ⋆ (Owned 32 p2 ⋆ R))

/-- Owned slots, (size, address) in the order of the stores that fill them, apart from the rest of the memory
`R`. -/
def OwnedL : List (Nat × BitVec 64) → (Mem 64 → Prop) → Mem 64 → Prop
  | [], R => R
  | (w, p) :: ps, R => Owned w p ⋆ OwnedL ps R

/-- The first slot moves to the end. -/
theorem OwnedL_rotate (w : Nat) (p : BitVec 64) (ps : List (Nat × BitVec 64)) (R : Mem 64 → Prop) :
    OwnedL ((w, p) :: ps) R = OwnedL (ps ++ [(w, p)]) R := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨wq, pq⟩ := q
    show Owned w p ⋆ (Owned wq pq ⋆ OwnedL qs R) = Owned wq pq ⋆ OwnedL (qs ++ [(w, p)]) R
    rw [Std.ExtHashMap.sep_comm_l, ← ih]
    rfl

/-- `n` bytes at `q` that read as `v`: a table the program loads, apart from the slots it stores to. -/
def Holds (n : Nat) (q : BitVec 64) (v : Int) : Mem 64 → Prop :=
  fun m => ∃ bs : List UInt8, bs.length = n ∧ Int.ofBytes bs = v ∧ Eq (bs.At q) m

/-- A part of the frame moves before the owned slots. -/
theorem OwnedL_sep (ps : List (Nat × BitVec 64)) (A R : Mem 64 → Prop) :
    OwnedL ps (A ⋆ R) = A ⋆ OwnedL ps R := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨w, p⟩ := q
    show Owned w p ⋆ OwnedL qs (A ⋆ R) = A ⋆ (Owned w p ⋆ OwnedL qs R)
    rw [ih, Std.ExtHashMap.sep_comm_l]

/-- A load of a table the frame holds, whatever the program stored to the owned slots. -/
theorem loadInt_ownedL {ps : List (Nat × BitVec 64)} {n : Nat} {q : BitVec 64} {v : Int}
    {R : Mem 64 → Prop} {m : Mem 64} (h : OwnedL ps (Holds n q v ⋆ R) m)
    (hn : n ≤ 2 ^ 64 := by decide) :
    Mem.loadInt m q n = some v := by
  rw [OwnedL_sep] at h
  obtain ⟨m1, m2, hu, hd, ⟨bs, hl, rfl, h1⟩, h2⟩ := h
  exact Mem.loadInt_sep bs q n _ m ⟨m1, m2, hu, hd, h1, h2⟩ hl hn

/-- A load of `k` bytes at `q` past a store of `n` bytes at `p`, the two ranges apart modulo `2 ^ 64`: the side
condition, on stack addresses of literal offsets, simp computes (`add_sub_add`, ...). -/
theorem loadInt_storeInt_apart (m : Mem 64) (p q : BitVec 64) (k n : Nat) (v : Int)
    (h : n ≤ (q - p).toNat ∧ (q - p).toNat + k ≤ 2 ^ 64) :
    Mem.loadInt (Mem.storeInt m p n v) q k = Mem.loadInt m q k := by
  simp only [Mem.loadInt, Mem.storeInt, Mem.storeBytes, Mem.loadBytes]
  congr 2
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have hn : q + BitVec.ofNat 64 i ∉ (Int.toBytes n v).At p := by
    rw [mem_At_iff, Int.toBytes_length]
    rintro ⟨j, hj, he⟩
    obtain ⟨h1, h2⟩ := h
    -- `q + i = p + j` modulo `2 ^ 64`, so `q - p` is `j - i`: below `n`, or at least `2 ^ 64 - k`.
    have he' := congrArg BitVec.toNat he
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at he'
    simp only [BitVec.toNat_sub, Nat.reducePow] at h1 h2
    have := p.isLt
    have := q.isLt
    simp only [Nat.reducePow] at *
    omega
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
    Std.ExtHashMap.getElem?_eq_none hn, Option.none_or]

/-! The differences of two stack addresses, `rsp + a` or `rsp - a`, for `loadInt_storeInt_apart`'s side
condition. -/
theorem add_sub_add (x a b : BitVec 64) : x + a - (x + b) = a - b := by bv_omega
theorem add_sub_sub (x a b : BitVec 64) : x + a - (x - b) = a + b := by bv_omega
theorem sub_sub_add (x a b : BitVec 64) : x - a - (x + b) = -(a + b) := by bv_omega
theorem sub_sub_sub (x a b : BitVec 64) : x - a - (x - b) = b - a := by bv_omega

/-- A negative displacement as a subtraction, the form the hypotheses of a site use: a literal of `2 ^ 63` or
more in an address that a lemma's conclusion unifies with exhausts the unifier. -/
theorem add_neg_toBitVec (x : BitVec 64) (k : Int64) : x + (-k).toBitVec = x - k.toBitVec := by
  rw [Int64.toBitVec_neg, ← BitVec.sub_eq_add_neg]

/-- A store of a vector register (`n` bytes, aligned) to the first of the owned slots. -/
theorem All_storeAvx_ownedL {w : AvxWidth} {n : Nat} {s : MachineData} {p : BitVec 64}
    {ps : List (Nat × BitVec 64)} {R : Mem 64 → Prop} {v : w.type} {ret : MachineData → Effects}
    {post : MachineState → Prop} {ca : Bool}
    (h : OwnedL ((n, p) :: ps) R s.dmem) (ha : isAligned n p = true)
    (hk : OwnedL (ps ++ [(n, p)]) R (Mem.storeInt s.dmem p n v.toInt) →
      (ret { s with dmem := Mem.storeInt s.dmem p n v.toInt }).All post)
    (hw : w.bytes = n := by rfl) :
    (s.storeAvx p v ret ca).All post := by
  subst hw
  have h' : (Owned w.bytes p ⋆ OwnedL ps R) s.dmem := h
  obtain ⟨bs, hl, hs⟩ := Owned.elim h'
  refine Effects.All_storeAvx (fun _ ↦ ha) (Mem.loadInt_sep bs p _ _ _ hs hl (by cases w <;> decide))
    (hk ?_)
  rw [← OwnedL_rotate]
  exact Owned.intro (Mem.storeInt_sep p _ bs _ _ ⟨hs, hl⟩ _) (Int.toBytes_length _ _)

/-- A slot of the list, wherever it is, apart from the others. -/
theorem OwnedL_pick {n : Nat} {p : BitVec 64} :
    ∀ {ps : List (Nat × BitVec 64)}, (n, p) ∈ ps →
      ∃ rest, ∀ R : Mem 64 → Prop, OwnedL ps R = Owned n p ⋆ OwnedL rest R
  | [], h => absurd h List.not_mem_nil
  | (w, q) :: qs, h => by
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨qs, fun _ ↦ rfl⟩
    · obtain ⟨rest, hr⟩ := OwnedL_pick h
      refine ⟨(w, q) :: rest, fun R ↦ ?_⟩
      show Owned w q ⋆ OwnedL qs R = Owned n p ⋆ (Owned w q ⋆ OwnedL rest R)
      rw [hr, Std.ExtHashMap.sep_comm_l]

/-- A store of a `ymm` register to an owned 32-byte slot, wherever it is in the list; the list stays as it
is. The memory `m` is the state's (`hm`), so that `h` names it without naming the state, and the stored value
is a `BitVec 256`, so that the memory `hk` names is the one the next steps' rewriting leaves. -/
theorem All_storeAvx_ownedL_mem {s : MachineData} {m : Mem 64} {p : BitVec 64}
    {ps : List (Nat × BitVec 64)} {R : Mem 64 → Prop} {v : BitVec 256} {ret : MachineData → Effects}
    {post : MachineState → Prop} {ca : Bool}
    (h : OwnedL ps R m) (hp : (32, p) ∈ ps) (ha : ca = true → isAligned 32 p = true)
    (hk : OwnedL ps R (Mem.storeInt m p 32 v.toInt) →
      (ret { s with dmem := Mem.storeInt m p 32 v.toInt }).All post)
    (hm : s.dmem = m := by rfl) :
    (s.storeAvx (w := .W256) p v ret ca).All post := by
  subst hm
  obtain ⟨rest, hr⟩ := OwnedL_pick hp
  rw [hr] at h hk
  obtain ⟨bs, hl, hs⟩ := Owned.elim h
  refine Effects.All_storeAvx ha (Mem.loadInt_sep bs p _ _ _ hs hl (by decide)) (hk ?_)
  exact Owned.intro (Mem.storeInt_sep p _ bs _ _ ⟨hs, hl⟩ _) (Int.toBytes_length _ _)

/-- A load of the bytes a store just wrote. -/
theorem loadInt_storeInt_self (m : Mem 64) (p : BitVec 64) (n : Nat) (v : Int) (hn : n ≤ 2 ^ 64 := by decide) :
    Mem.loadInt (Mem.storeInt m p n v) p n = some (Int.ofBytes (Int.toBytes n v)) := by
  have hl := Int.toBytes_length n v
  have hat : Mem.loadInt ((Int.toBytes n v).At p) p n = some (Int.ofBytes (Int.toBytes n v)) :=
    Mem.loadInt_sep _ p n Std.ExtHashMap.emp _ (by rw [Std.ExtHashMap.sep_emp]) hl hn
  rw [← hat]
  simp only [Mem.loadInt, Mem.loadBytes]
  congr 2
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have hs := get?_At_idx (Int.toBytes n v) p i (by omega) (by omega)
  rw [List.getElem?_eq_getElem (by omega)] at hs
  simp only [Mem.storeInt, Mem.storeBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.getElem?_union] at hs ⊢
  rw [hs, Option.some_or]

/-- The form of a site's memory hypotheses, `Mem.loadInt m q n = some x.toNat`, holds of the memory a store of any
value leaves, its top bit set or not: `Mem.loadInt` reads bytes unsigned, so a signed `x.toInt` would hold of no
value with its top bit set. -/
theorem loadInt_storeInt_toNat (m : Mem 64) (p : BitVec 64) (n : Nat) (x : BitVec (8 * n))
    (hn : n ≤ 2 ^ 64) : Mem.loadInt (Mem.storeInt m p n x.toInt) p n = some (x.toNat : Int) := by
  rw [loadInt_storeInt_self m p n _ hn, ofBytes_toBytes, Int.take, BitVec.toInt_emod_two_pow]

/-- A witness: the hypothesis of a qword with its top bit set holds. -/
example (m : Mem 64) (p : BitVec 64) :
    Mem.loadInt (Mem.storeInt m p 8 (0x8000000000000000#64).toInt) p 8 = some ((0x8000000000000000#64).toNat : Int) :=
  loadInt_storeInt_toNat m p 8 _ (by decide)

/-- Regions that hold known values `(n, q, v)`, apart from each other and from the rest of the memory `R`: the
loads of a site that stores, other than of the stack. -/
def HoldsL : List (Nat × BitVec 64 × Int) → (Mem 64 → Prop) → Mem 64 → Prop
  | [], R => R
  | (n, q, v) :: hs, R => Holds n q v ⋆ HoldsL hs R

/-- A region of the list, wherever it is, apart from the others. -/
theorem HoldsL_pick {n : Nat} {q : BitVec 64} {v : Int} :
    ∀ {hs : List (Nat × BitVec 64 × Int)}, (n, q, v) ∈ hs →
      ∃ rest, ∀ R : Mem 64 → Prop, HoldsL hs R = Holds n q v ⋆ HoldsL rest R
  | [], h => absurd h List.not_mem_nil
  | (n', q', v') :: hs, h => by
    rcases List.mem_cons.mp h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hs, fun _ ↦ rfl⟩
    · obtain ⟨rest, hr⟩ := HoldsL_pick h
      refine ⟨(n', q', v') :: rest, fun R ↦ ?_⟩
      show Holds n' q' v' ⋆ HoldsL hs R = Holds n q v ⋆ (Holds n' q' v' ⋆ HoldsL rest R)
      rw [hr, Std.ExtHashMap.sep_comm_l]

/-- What the regions of the list hold, one conjunct each, for simp to read the loads by. -/
def HoldsAll (m : Mem 64) : List (Nat × BitVec 64 × Int) → Prop
  | [] => True
  | (n, q, v) :: hs => (n ≤ 2 ^ 64 → Mem.loadInt m q n = some v) ∧ HoldsAll m hs

theorem holdsAll_of_mem (m : Mem 64) :
    ∀ hs : List (Nat × BitVec 64 × Int),
      (∀ e ∈ hs, e.1 ≤ 2 ^ 64 → Mem.loadInt m e.2.1 e.1 = some e.2.2) → HoldsAll m hs
  | [], _ => trivial
  | (_, _, _) :: es, key =>
    ⟨key _ List.mem_cons_self, holdsAll_of_mem m es fun e he ↦ key e (List.mem_cons_of_mem _ he)⟩

/-- The loads of the regions the frame holds, whatever the program stored to the owned slots, at every memory
with the same ownership. -/
theorem holdsAll_of {ps : List (Nat × BitVec 64)} {hs : List (Nat × BitVec 64 × Int)} {R : Mem 64 → Prop}
    {m₀ : Mem 64} (_ : OwnedL ps (HoldsL hs R) m₀) :
    ∀ m, OwnedL ps (HoldsL hs R) m → HoldsAll m hs := by
  intro m h
  refine holdsAll_of_mem m hs ?_
  rintro ⟨n, q, v⟩ he hn
  obtain ⟨rest, hr⟩ := HoldsL_pick he
  rw [hr] at h
  exact loadInt_ownedL h hn

/-- `vmovdqa` of a `ymm` register to the first of the three owned slots, 32-byte aligned; the slot
moves last, so that the stores of a site, in the order of its slots, each find theirs first. -/
theorem All_storeAvx_owned3 {s : MachineData} {p0 p1 p2 : BitVec 64} {R : Mem 64 → Prop}
    {v : BitVec 256} {ret : MachineData → Effects} {post : MachineState → Prop}
    (h : Owned3 p0 p1 p2 R s.dmem) (ha : isAligned 32 p0 = true)
    (hk : Owned3 p1 p2 p0 R (Mem.storeInt s.dmem p0 32 v.toInt) →
      (ret { s with dmem := Mem.storeInt s.dmem p0 32 v.toInt }).All post) :
    (s.storeAvx (w := .W256) p0 v ret true).All post := by
  refine All_storeAvx' ha (isSome_loadInt_of_owned h) (hk ?_)
  unfold Owned3
  rw [Std.ExtHashMap.sep_comm_l (Owned 32 p2) (Owned 32 p0),
    Std.ExtHashMap.sep_comm_l (Owned 32 p1) (Owned 32 p0)]
  exact owned_storeInt h _

/-- An offset from a 32-byte aligned address is aligned as the offset is. -/
theorem isAligned_add_of {x : BitVec 64} (hx : x.toNat % 32 = 0) (y : BitVec 64) :
    isAligned 32 (x + y) = isAligned 32 y := by
  simp only [isAligned, BitVec.toNat_add]
  congr 1
  omega

theorem isAligned_zero32 : isAligned 32 (0 : BitVec 64) = true := by decide

theorem isAligned_zero16 : isAligned 16 (0 : BitVec 64) = true := by decide

/-- An offset from a 16-byte aligned address is aligned as the offset is. -/
theorem isAligned_add_of16 {x : BitVec 64} (hx : x.toNat % 16 = 0) (y : BitVec 64) :
    isAligned 16 (x + y) = isAligned 16 y := by
  simp only [isAligned, BitVec.toNat_add]
  congr 1
  omega

/-- A literal address offset's 16-byte alignment, computed. -/
theorem isAligned_lit16 (k : Nat) [k.AtLeastTwo] :
    isAligned 16 (no_index (OfNat.ofNat k : BitVec 64)) = (k % 2 ^ 64 % 16 == 0) := rfl

/-- A literal address offset's alignment, computed. -/
theorem isAligned_lit (k : Nat) [k.AtLeastTwo] :
    isAligned 32 (no_index (OfNat.ofNat k : BitVec 64)) = (k % 2 ^ 64 % 32 == 0) := rfl

/-! ## Addresses -/

/-- The address `d(%x, %y, c)` of a load, as Kraken computes it: the hypotheses of a site name it so, and the
tactics unfold it to the form the semantics leaves. -/
def addrIdx (x y : BitVec 64) (c : Int) (d : Int64) : BitVec 64 :=
  BitVec.ofInt 64 (x.toInt + y.toInt * c + d.toInt)

/-- `lea (, %r, 2), %d`: `r · 2`, read as `r << 1`. -/
theorem lea_times2' (x : BitVec 64) : BitVec.ofInt 64 (x.toInt * 2) = x <<< 1 := by
  rw [BitVec.ofInt_mul, BitVec.ofInt_toInt]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofInt]
  rfl

theorem lea_times2 (x : BitVec 64) : BitVec.ofInt 64 (x.toInt * 2 + (0 : Int64).toInt) = x <<< 1 := by
  rw [Int64.toInt_zero, Int.add_zero, lea_times2']

/-! ## Lanes -/

/-- `vpaddq x, x` is `x << 1` per qword, on `ymm` registers. -/
theorem packedBinOp_add_self256 (x : BitVec AvxWidth.W256.bits) (h) :
    BitVec.packedBinOp (simdW := .W256) .W64 (fun x1 x2 ↦ x1 + x2) x x h =
      BitVec.mapLanes (simdW := .W256) .W64 (· <<< 1) x h :=
  packedBinOp_add_self x h

/-- `vpclmulqdq` with immediate `0x00` or `0x11` is commutative, on `ymm` registers. -/
theorem clmulQwords_comm256 (a b : BitVec AvxWidth.W256.bits) (imm : BitVec 8)
    (h : imm = 0x00#8 ∨ imm = 0x11#8) :
    BitVec.clmulQwords (w := .W256) a b imm = BitVec.clmulQwords (w := .W256) b a imm := by
  apply eq_of_lane_eq 128 2
  intro j hj
  rcases h with rfl | rfl
  · rw [clmulQwords_lane_00 (w := .W256) a b j hj, clmulQwords_lane_00 (w := .W256) b a j hj]
    exact ProverAsm.Field.clmul_comm _ _
  · rw [clmulQwords_lane_11 (w := .W256) a b j hj, clmulQwords_lane_11 (w := .W256) b a j hj]
    exact ProverAsm.Field.clmul_comm _ _

/-- `vpclmulqdq` with immediate `0x00` or `0x11` is commutative, on `xmm` registers. -/
theorem clmulQwords_comm128 (a b : BitVec AvxWidth.W128.bits) (imm : BitVec 8)
    (h : imm = 0x00#8 ∨ imm = 0x11#8) :
    BitVec.clmulQwords (w := .W128) a b imm = BitVec.clmulQwords (w := .W128) b a imm := by
  apply eq_of_lane_eq 128 1
  intro j hj
  rcases h with rfl | rfl
  · rw [clmulQwords_lane_00 (w := .W128) a b j hj, clmulQwords_lane_00 (w := .W128) b a j hj]
    exact ProverAsm.Field.clmul_comm _ _
  · rw [clmulQwords_lane_11 (w := .W128) a b j hj, clmulQwords_lane_11 (w := .W128) b a j hj]
    exact ProverAsm.Field.clmul_comm _ _

/-- `spill_high` read through `lane 64 0`, as the reduction of a coefficient that is not a pair leaves it. -/
theorem lane_spill_high (d : BitVec 128) :
    (BitVec.shuffleBytes (w := .W128) FieldE.gSpill
      (BitVec.shuffleDwords (w := .W128)
        (BitVec.mapLanes (simdW := .W128) .W64 (fun x ↦ x >>> 60) d) 238#8)).lane 64 0 =
      gSpillOf (d.lane 64 1 >>> 60) := by
  rw [← take_64_eq_lane, spill_high]

/-- A summand twice cancels: the step of `cancelProof`. -/
theorem xor_cancel_left' {w : Nat} (x y : BitVec w) : x ^^^ (x ^^^ y) = y := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-! ## Canonical `xor` arguments, products to variables -/

open Lean Meta Elab Tactic

/-- The summands of an `xor` tree. -/
meta partial def xorLeaves (e : Expr) : Array Expr :=
  if e.isAppOfArity ``HXor.hXor 6 then xorLeaves e.appFn!.appArg! ++ xorLeaves e.appArg!
  else #[e]

/-- The `xor` tree of `e`, its summands sorted and summed from the right. -/
meta def sortXor (e : Expr) : Expr :=
  if e.isAppOfArity ``HXor.hXor 6 then
    -- `HXor.hXor` at its types and instance, as `e` has it.
    let f := e.appFn!.appFn!
    let ls := (xorLeaves e).qsort (fun a b => a.lt b)
    ls.pop.foldr (fun x acc => mkApp2 f x acc) ls.back!
  else e

/-- `sortXor e` with each pair of equal summands removed (an input a site's hypotheses add to two of its reads,
`(c 0 ^^^ e0) ^^^ e0`); `sortXor e` itself when every summand cancels. -/
meta def canonXor (e : Expr) : Expr :=
  if e.isAppOfArity ``HXor.hXor 6 then
    let f := e.appFn!.appFn!
    let ls := (xorLeaves e).qsort (fun a b => a.lt b)
    let odd := ls.foldl (fun (acc : Array Expr) x => if acc.back? == some x then acc.pop else acc.push x) #[]
    if odd.isEmpty || odd.size == ls.size then sortXor e
    else odd.pop.foldr (fun x acc => mkApp2 f x acc) odd.back!
  else e

/-- The functions whose arguments are put in canonical form: the products, and the lane operations
of the reductions. -/
meta def opaqueHeads : List Name :=
  [``BitVec.clmulQwords, ``BitVec.clmul, ``BitVec.unpack, ``BitVec.mapLanes,
    ``BitVec.shuffleBytes, ``BitVec.packedBinOp]

/-- The applications of `opaqueHeads` in `e`, innermost first. -/
meta partial def collectOpaque (e : Expr) (acc : Array Expr) : Array Expr :=
  let acc := match e with
    | .app f a => collectOpaque a (collectOpaque f acc)
    | .lam _ d b _ => collectOpaque b (collectOpaque d acc)
    | .forallE _ d b _ => collectOpaque b (collectOpaque d acc)
    | .letE _ t v b _ => collectOpaque b (collectOpaque v (collectOpaque t acc))
    | .mdata _ e => collectOpaque e acc
    | _ => acc
  if opaqueHeads.any e.isAppOf && !acc.any (· == e) then acc.push e else acc

/-- A proof of `e = rhs` by the lemma `name`, its conclusion's left side unified with `e` and its other
hypotheses, decidable propositions, closed by `decide`; `none` when the left side does not unify. -/
meta def lemmaProof (name : Name) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let lem ← mkConstWithFreshMVarLevels name
  let (xs, _, ty) ← forallMetaTelescopeReducing (← inferType lem)
  let some (_, lhs, rhs) := ty.eq? | return none
  unless ← isDefEq lhs e do return none
  for x in xs do
    unless ← x.mvarId!.isAssigned do
      let p ← inferType x
      if ← isProp p then
        x.mvarId!.assign (← mkDecideProof (← instantiateMVars p))
  return some (← instantiateMVars (mkAppN lem xs), ← instantiateMVars rhs)

/-- A proof that the sorted `xor` tree `e` (summed from the right) is its summands of odd multiplicity summed from
the right, and that sum; `true` when it is zero. -/
meta partial def cancelProof (e : Expr) : MetaM (Expr × Expr × Bool) := do
  unless e.isAppOfArity ``HXor.hXor 6 do return (e, ← mkEqRefl e, false)
  let fx := e.appFn!
  let x := fx.appArg!
  let (r, pr, zero) ← cancelProof e.appArg!
  let motive ← withLocalDeclD `z (← inferType r) fun z => mkLambdaFVars #[z] (mkApp fx z)
  let p1 ← mkCongrArg motive pr
  let e1 := mkApp fx r
  let step (lem : Name) (z : Bool) : MetaM (Expr × Expr × Bool) := do
    let some (p2, rhs) ← lemmaProof lem e1 | throwError "cancelProof: {lem} does not apply to {e1}"
    return (rhs, ← mkEqTrans p1 p2, z)
  if zero then step ``BitVec.xor_zero false
  else if r == x then step ``BitVec.xor_self true
  else if r.isAppOfArity ``HXor.hXor 6 && r.appFn!.appArg! == x then step ``xor_cancel_left' false
  else return (e1, p1, false)

/-- `e` with its `xor`-tree arguments sorted, equal summands cancelled, and a product's two operands ordered. -/
meta def canonical (e : Expr) : MetaM Expr := do
  let args := e.getAppArgs.map canonXor
  let n := args.size
  if e.isAppOfArity ``BitVec.clmulQwords 4 then
    let imm := args[n - 1]!
    let symm := (← isDefEq imm (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit 0))) ||
      (← isDefEq imm (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit 17)))
    if symm && args[n - 2]!.lt args[n - 3]! then
      return mkAppN e.getAppFn ((args.set! (n - 3) args[n - 2]!).set! (n - 2) args[n - 3]!)
  if e.isAppOfArity ``BitVec.clmul 3 && args[2]!.lt args[1]! then
    return mkAppN e.getAppFn ((args.set! 1 args[2]!).set! 2 args[1]!)
  return mkAppN e.getAppFn args

/-- A proof of `a = b`, two `xor` trees equal up to order, by `ac_rfl`'s normalization. -/
meta def acProof (a b : Expr) : MetaM Expr := do
  let pf ← mkFreshExprMVar (← mkEq a b)
  Lean.Meta.AC.rewriteUnnormalizedRefl pf.mvarId!
  instantiateMVars pf

/-- A proof of `a = canonXor a`: `ac_rfl`'s normalization to the sorted tree, then the cancellations. -/
meta def xorProof (a b : Expr) : MetaM Expr := do
  let s := sortXor a
  if s == b then return ← acProof a b
  let (r, q, _) ← cancelProof s
  unless r == b do throwError "xorProof: {s} cancels to {r}, not {b}"
  mkEqTrans (← acProof a s) q

/-- A proof of `e = c`, `e` and `c` applications of one function whose differing arguments are
`xor` trees equal up to order and cancellation, argument by argument. -/
meta def argsProof (e c : Expr) : MetaM Expr := do
  let f := e.getAppFn
  let mut cur := e.getAppArgs
  let mut pf ← mkEqRefl e
  for i in [0:cur.size] do
    let a := cur[i]!
    let b := c.getArg! i
    if a == b then continue
    let p ← xorProof a b
    let motive ← withLocalDeclD `z (← inferType a) fun z =>
      mkLambdaFVars #[z] (mkAppN f (cur.set! i z))
    pf ← mkEqTrans pf (← mkCongrArg motive p)
    cur := cur.set! i b
  return pf

/-- Rewrite the main goal with the proof `pf : lhs = rhs`. -/
meta def rewriteProof (pf : Expr) : TacticM Unit := do
  let g ← getMainGoal
  let r ← g.rewrite (← g.getType) pf
  let g' ← g.replaceTargetEq r.eNew r.eqProof
  replaceMainGoal (g' :: r.mvarIds)

/-- One pass of `canonicalize` over the applications of `heads`: put the first non-canonical one in
canonical form; `false` when all are. -/
meta def canonicalizeStep (heads : List Name) : TacticM Bool := withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  for e in collectOpaque t #[] do
    unless heads.any e.isAppOf do continue
    if e.isAppOf ``BitVec.packedBinOp then
      if e.getAppNumArgs == 6 && e.getArg! 3 == e.getArg! 4 then
        let some (pf, _) ← lemmaProof ``packedBinOp_add_self256 e |
          throwError "canonicalize: could not rewrite {e}"
        rewriteProof pf
        return true
      continue
    let c ← canonical e
    unless c == e do
      -- The arguments up to the order of their `xor` summands, or the product's two operands swapped
      -- first (`clmulQwords_comm256`, `clmulQwords_comm128`, `Field.clmul_comm`).
      let pf ← try argsProof e c catch _ => do
        let comms := [``clmulQwords_comm256, ``clmulQwords_comm128, ``ProverAsm.Field.clmul_comm]
        let some (p, swapped) ← comms.findSomeM? (lemmaProof · e) |
          throwError "canonicalize: could not prove {e} = {c}"
        mkEqTrans p (← argsProof swapped c)
      rewriteProof pf
      return true
  return false

/-- Put the arguments of every product of the goal in canonical form (sorted `xor` summands, a
commutative product's operands ordered) and replace each product by a variable; then put the
arguments of the lane operations in canonical form too (`vpaddq x, x` as `x << 1`). Equal values
become equal terms. -/
elab "canonicalize" : tactic => do
  let products := [``BitVec.clmulQwords, ``BitVec.clmul]
  while ← canonicalizeStep products do pure ()
  withMainContext do
    let t ← instantiateMVars (← (← getMainGoal).getType)
    let ps := (collectOpaque t #[]).filter fun e =>
      e.isAppOfArity ``BitVec.clmulQwords 4 || e.isAppOfArity ``BitVec.clmul 3
    let (_, g) ← (← getMainGoal).generalize (ps.map fun e => ({ expr := e } : GeneralizeArg))
    replaceMainGoal [g]
  while ← canonicalizeStep [``BitVec.unpack, ``BitVec.mapLanes, ``BitVec.shuffleBytes,
    ``BitVec.packedBinOp] do pure ()

/-! ## The tactics -/

/-- The main goal, its annotations removed. -/
meta def fieldTarget : TacticM Expr := do
  return (← instantiateMVars (← getMainTarget)).cleanupAnnotations

/-- Fail unless the main goal is a `∀` or an implication. -/
elab "field_guard_forall" : tactic => withMainContext do
  unless (← fieldTarget).isForall do throwError "field_guard_forall: not a ∀"

/-- Fail unless the main goal is `Effects.All` of a store of a vector register. -/
elab "field_guard_store" : tactic => withMainContext do
  let t ← fieldTarget
  unless t.isAppOf ``Kraken.Effects.All && t.getAppArgs.back!.isAppOf ``MachineData.storeAvx do
    throwError "field_guard_store: not a store"

/-- Fail unless the main goal is `Effects.All` of a nonempty list of instructions. -/
elab "field_guard_step" : tactic => withMainContext do
  let t ← fieldTarget
  let eff := t.getAppArgs.back!
  unless t.isAppOf ``Kraken.Effects.All && eff.isAppOf ``Directives.interp &&
      !(eff.getArg! 1).isAppOf ``List.nil do
    throwError "field_guard_step: not an instruction"

/-- Run Kraken's semantics to the end of the program: `store` on a `vmovdqa` to memory, `step` on
an instruction. -/
syntax "field_loop" "(" tactic ")" "(" tactic ")" : tactic
macro_rules
  | `(tactic| field_loop ($store) ($step)) => `(tactic|
    repeat (first
      | (field_guard_forall; intros)
      | (field_guard_store; $store)
      | (field_guard_step; $step)))

/-- Close `regs = (F192x4.mul ⟨a⟩ ⟨b⟩).regs` (or one coefficient of it) by the normal form. -/
macro "field_close_x4" : tactic => `(tactic| (
  simp only [RegZmms.get, RegZmms.get512, AvxReg.base, AvxWidth.bits, take_zeroExtend_256, F192x4.mul,
    Mixed4.reduce, F192x4.mulUnreduced, FieldLanes.karatsuba, FieldLanes.fold, FieldLanes.clmul,
    reduceHalves, reduceLanes]
  (first | (funext k; fin_cases k) | skip) <;>
  simp -failIfUnchanged only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
  canonicalize <;>
  ac_rfl))

/-- A frame goal: every register but the written ones is unchanged. -/
macro "field_frame" : tactic => `(tactic| (
  intro r
  intros
  cases r <;> first | exact absurd rfl ‹_› | (simp only [RegZmms.get512]; exact rfl)))

/-- One instruction of Kraken's semantics, the reads rewritten by the hypotheses `hs`. -/
syntax "field_step" "[" term,* "]" : tactic
macro_rules
  | `(tactic| field_step [$hs,*]) => do
    let ls ← hs.getElems.mapM fun h => `(Lean.Parser.Tactic.simpLemma| $h:term)
    `(tactic| (
    rw [Directives.interp]
    simp only [Directive.interp, Instr.interp, Kraken.Effects.All, AvxOperation.interp,
      AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg, MachineData.loadAvx,
      Kraken.Effects.All_require_read_access, AvxShiftCount.interp, RegZmms.get, RegZmms.set, add_neg_toBitVec,
      RegZmms.get512, RegZmms.set512, AvxReg.base, ConstExpr.interp!, AvxWidth.bits,
      AvxWidth.bytes, Width.bits, AddrExpr.interp, Reg64s.get64, BitVec.toAddressSize,
      BitVec.signed, take_64_self, addr_disp', addr_rip, zeroExtend_64_self,
      Int64.toBitVec_ofNat, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false,
      BitVec.ofInt_toInt, ofInt_toNat, take_zeroExtend_256, imm_0_take, imm_17_take, take_3_8, take_60_8,
      show 60 < 64 from by decide, show 3 < 64 from by decide, ite_true, Width.toLaneWidth,
      $ls,*]))

/-- A site of shape `F192x4 mul`, on Kraken's semantics: `prog` the site's program, `hpost` its
continuation, `hmem` its result slots (`Owned3`), `hal` the alignment of `rsp`, and `hs` the
hypotheses of the site's mapping (registers, memory, the table and its alignment). -/
syntax "field_x4" ident ident ident ident "[" ident,* "]" : tactic
macro_rules
  | `(tactic| field_x4 $prog $hpost $hmem $hal [$hs,*]) => do
    let all : Array Term := hs.getElems.map (⟨·.raw⟩) ++ #[← `(isAligned_add_of $hal),
      ← `(isAligned_lit), ← `(isAligned_zero32), ← `(Nat.reducePow), ← `(Nat.reduceMod), ← `(beq_self_eq_true)]
    `(tactic| set_option maxRecDepth 8000 in (
    simp -failIfUnchanged only [RegZmms.get, RegZmms.get512, AvxReg.base, AvxWidth.bits, addrIdx] at $[$hs:ident]*
    simp only [$prog:ident, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons,
      List.zipWith_nil_left]
    simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil] at $hpost:ident
    field_loop
      (refine All_storeAvx_owned3 $hmem (by rw [isAligned_add_of $hal]; decide)
        (fun $hmem ↦ ?_))
      (field_step [$all,*])
    rw [Directives.interp]
    refine $hpost _ ![_, _, _] ?_ ?_
    · field_close_x4
    · field_frame))

/-- `field_x4` for a site that also spills: `hmem` owns the slots of all its stores, in order, and the table
(`Holds`) in its frame; `hpost` takes the `k` spilled values after the result. A load after a store reads the
table through `hmem`, and a stack slot past the stores to other slots. -/
syntax "field_x4s" ident ident ident ident num "[" ident,* "]" : tactic
macro_rules
  | `(tactic| field_x4s $prog $hpost $hmem $hal $k [$hs,*]) => do
    let all : Array Term := hs.getElems.map (⟨·.raw⟩) ++ #[← `(isAligned_add_of $hal),
      ← `(isAligned_lit), ← `(isAligned_zero32), ← `(Nat.reducePow), ← `(Nat.reduceMod),
      ← `(beq_self_eq_true), ← `(loadInt_storeInt_apart), ← `(add_sub_add), ← `(add_sub_sub), ← `(sub_sub_add), ← `(sub_sub_sub), ← `(BitVec.reduceAdd), ← `(BitVec.toNat_neg), ← `(Nat.reduceSub),
      ← `(BitVec.reduceSub), ← `(BitVec.reduceToNat), ← `(and_self), ← `(Nat.reduceAdd),
      ← `(Nat.reduceLeDiff), ← `(Nat.reduceLT), ← `(or_true), ← `(true_or)]
    let holes : Array Term ← (Array.range k.getNat).mapM fun _ => `(_)
    `(tactic| set_option maxRecDepth 8000 in (
    simp -failIfUnchanged only [RegZmms.get, RegZmms.get512, AvxReg.base, AvxWidth.bits, addrIdx]
      at $[$hs:ident]*
    simp only [$prog:ident, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons,
      List.zipWith_nil_left]
    simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil] at $hpost:ident
    field_loop
      (refine All_storeAvx_ownedL $hmem (by rw [isAligned_add_of $hal]; decide)
        (fun $hmem ↦ ?_))
      (first | field_step [$all,*, loadInt_ownedL $hmem] | field_step [$all,*])
    rw [Directives.interp]
    refine $hpost _ ![_, _, _] ![$holes,*] ?_ ?_
    · field_close_x4
    · field_frame))

/-- `F192x4` products whose programs interleave, proved as one program: `hmem` owns the stack slots the program
stores to, each once, whatever their order (`OwnedL`, a slot found where it is), with the loads other than of
the stack (`HoldsL`) in its frame; `hal`, if given, is the alignment of `rsp`, for aligned stack accesses. `hpost`
takes the `r` stored coefficients of the products, then the `k` other stored values, and has `q` facts on the
products' coefficients (a stored one's variable, or a register's value, equal to it). A load reads a slot the program stored
(`loadInt_storeInt_self`), a stack slot past the stores to other slots (`loadInt_storeInt_apart`), or a held region
(`holdsAll_of`). -/
syntax "field_x4p" ident ident ident (ident)? num num num "[" ident,* "]" : tactic
macro_rules
  | `(tactic| field_x4p $prog $hpost $hmem $[$hal]? $r $k $q [$hs,*]) => do
    let hH := mkIdent `hHolds
    let al : Array Term ← match hal with
      | some h => pure #[← `(isAligned_add_of $h)]
      | none => pure #[]
    let all : Array Term := hs.getElems.map (⟨·.raw⟩) ++ al ++ #[← `(isAligned_lit),
      ← `(isAligned_zero32), ← `(Nat.reducePow), ← `(Nat.reduceMod), ← `(beq_self_eq_true),
      ← `(loadInt_storeInt_self), ← `(BitVec.ofInt_ofBytes_toBytes 256 32 rfl), ← `(loadInt_storeInt_apart), ← `(add_sub_add), ← `(add_sub_sub), ← `(sub_sub_add), ← `(sub_sub_sub), ← `(BitVec.reduceAdd),
      ← `(BitVec.reduceSub), ← `(BitVec.reduceToNat), ← `(and_self), ← `(Nat.reduceAdd), ← `(Nat.reduceLeDiff),
      ← `(Nat.reduceLT), ← `(BitVec.toNat_neg), ← `(Nat.reduceSub), ← `(Width.bytes), ← `(Nat.cast_one),
      ← `(Nat.cast_ofNat)]
    let align ← match hal with
      | some h => `(tactic| first | exact absurd h' (by decide) | (rw [isAligned_add_of $h]; decide) | assumption)
      | none => `(tactic| first | exact absurd h' (by decide) | assumption)
    let holes : Array Term ← (Array.range k.getNat).mapM fun _ => `(_)
    let args : Array Term ← (Array.range r.getNat).mapM fun _ => `(_)
    let w ← `(![$holes,*])
    let args := if holes.isEmpty then args else args.push w
    let goals : Array Term ← (Array.range (q.getNat + 1)).mapM fun _ => `(?_)
    `(tactic| set_option maxRecDepth 8000 in (
    simp -failIfUnchanged only [RegZmms.get, RegZmms.get512, AvxReg.base, AvxWidth.bits, addrIdx]
      at $[$hs:ident]*
    simp -failIfUnchanged only [addrIdx] at $hmem:ident
    have $hH:ident := holdsAll_of $hmem
    simp +decide only [HoldsAll, Nat.reducePow, true_implies] at $hH:ident
    simp only [$prog:ident, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons,
      List.zipWith_nil_left]
    simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil, addrIdx] at $hpost:ident
    field_loop
      (refine All_storeAvx_ownedL_mem $hmem (by simp) (fun h' ↦ by $align:tactic) (fun $hmem ↦ ?_))
      (first | field_step [$all,*, $hH:ident _ $hmem] | field_step [$all,*])
    rw [Directives.interp]
    refine $hpost _ $args* $goals*
    all_goals first | field_frame | field_close_x4))

/-- One instruction of Kraken's semantics on `xmm` and general registers, the `xmm` values as
`pair`s of qwords, the reads rewritten by the hypotheses `hs`. -/
syntax "field_step_e" "[" term,* "]" : tactic
macro_rules
  | `(tactic| field_step_e [$hs,*]) => do
    let ls ← hs.getElems.mapM fun h => `(Lean.Parser.Tactic.simpLemma| $h:term)
    `(tactic| (
    rw [Directives.interp]
    simp only [Directive.interp, Instr.interp, Kraken.Effects.All, AvxOperation.interp,
      AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg, AvxShiftCount.interp,
      Operation.interp, RegOrMem.interp, Operand.interp, MachineData.set, MachineData.setReg,
      MachineData.load, MachineData.loadAvx, Kraken.Effects.All_require_read_access,
      AvxRegOrMem.interpLow, RegZmms.get, RegZmms.set, RegZmms.get512, RegZmms.set512,
      AvxReg.base, ConstExpr.interp!, AvxWidth.bits, AvxWidth.bytes, Width.bits, Width.bytes,
      AddrExpr.interp, Reg64s.get, Reg64s.set, Reg64s.get64, Reg64s.set64, Reg.base, Reg.offset,
      BitVec.toAddressSize, BitVec.signed, take_64_self, addr_disp', addr_rip, add_neg_toBitVec,
      Int64.toBitVec_ofNat, Bool.false_and, Bool.false_eq_true, ite_false, Bool.not_true,
      Bool.and_false, BitVec.ofInt_toInt, ofInt_toNat, take_zeroExtend_128, setWidth_eq_pair, take_64_pair,
      take_64_zeroExtend, ofLanes_W64, BitVec.cast_eq, xor_pair, imm_0, imm_17, imm_3, imm_60,
      imm_238, imm_1_toNat, imm_0_take, imm_17_take, clmulQwords_pair, getLsbD_0_0, getLsbD_0_4,
      getLsbD_17_0,
      getLsbD_17_4, getLsbD_1_0, getLsbD_1_4, ite_true, unpack_lo_pair, unpack_hi_pair,
      show 60 < 64 from by decide, show 3 < 64 from by decide, mapLanes_pair, packedBinOp_pair,
      shuffleBytes_gSpill_60, lane_pair_zero, lane_pair_one, Width.toLaneWidth,
      UInt64.toBitVec_ofBitVec, BitVec.setWidth_eq, lea_double, lea_times8, lea_times2, lea_times2', Nat.reduceDiv,
      Nat.reduceMod, Nat.cast_one, Nat.cast_ofNat, Int.zero_add, drop_zero_64, spill_high,
      toNat_0_8, beq_self_eq_true, Nat.zero_mod, take_0_8, take_1_8, take_238_8, take_3_8,
      take_60_8, toNat_1_8, Nat.one_mod, $ls,*]))

/-- Close `F192.toE ⟨c0, c1, c2⟩ = a.toE * b.toE`, or `= c.toE + a.toE * b.toE` for a site that accumulates,
for a site's limbs by the normal form. -/
macro "field_close_e" : tactic => `(tactic| (
  simp only [Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, Width.bits, UInt64.toBitVec_ofBitVec,
    drop_zero_64, take_64_self, RegZmms.get, RegZmms.get512, AvxReg.base, AvxWidth.bits,
    take_zeroExtend_128, lane_pair_zero, lane_pair_one]
  rw [← toE_mul]
  try rw [← toE_add]
  congr 1
  simp only [F192.add, FieldE.mul, F192Unreduced.reduce_eq, mulUnreduced_eq, reduce_eq_lanes, F192.mk.injEq,
    take_64_eq_lane, add_self_eq_shiftLeft_one, reduce_body', lane_spill_high, spill_high]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [lane_xor, lane_spill_high] <;> canonicalize <;>
  first | ac_rfl |
    (simp only [← reduce_body', BitVec.shiftLeft_xor_distrib, ← BitVec.shiftLeft_add,
      Nat.reduceAdd, BitVec.xor_assoc] <;> ac_rfl)))

/-- A site of shape `E mul`, on Kraken's semantics: `prog` the site's program, `hpost` its
continuation, `hs` the hypotheses of the site's mapping (`xmm` registers as `pair`s, general
registers, the table). -/
syntax "field_e" ident ident (ident)? "[" ident,* "]" : tactic
macro_rules
  | `(tactic| field_e $prog $hpost $[$hal]? [$hs,*]) => do
    let extra : Array Term ← match hal with
      | some h => pure #[← `(isAligned_add_of16 $h), ← `(isAligned_lit16), ← `(isAligned_zero16), ← `(Nat.reducePow),
          ← `(Nat.reduceMod), ← `(beq_self_eq_true)]
      | none => pure #[]
    let all : Array Term := hs.getElems.map (⟨·.raw⟩) ++ extra
    `(tactic| set_option maxRecDepth 8000 in (
    simp -failIfUnchanged only [RegZmms.get, RegZmms.get512, AvxReg.base, AvxWidth.bits,
      Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, Width.bits, take_drop_zero, addrIdx] at $[$hs:ident]*
    simp only [$prog:ident, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons,
      List.zipWith_nil_left]
    simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil] at $hpost:ident
    field_loop (fail) (field_step_e [$all,*])
    rw [Directives.interp]
    refine $hpost _ _ _ ?_ ?_ ?_
    · intro r
      intros
      cases r <;> first | exact absurd rfl ‹_› | rfl
    · field_frame
    · field_close_e))

/-- `field_e` for a site that also stores `xmm` registers to the stack: `hmem` owns the slots of all its stores,
in order, and the table (`Holds`) in its frame; `hal` is the alignment of `rsp`. `hpost` takes `r` values stored
as the result's low two coefficients (`0` or `1`) and then the `k` other stored values. A load after a store reads
the table through `hmem`, and a stack slot past the stores to other slots. -/
syntax "field_es" ident ident ident ident num num "[" ident,* "]" : tactic
macro_rules
  | `(tactic| field_es $prog $hpost $hmem $hal $r $k [$hs,*]) => do
    let all : Array Term := hs.getElems.map (⟨·.raw⟩) ++ #[← `(isAligned_add_of16 $hal),
      ← `(isAligned_lit16), ← `(isAligned_zero16), ← `(Nat.reducePow), ← `(Nat.reduceMod),
      ← `(beq_self_eq_true), ← `(zeroExtend_64_self), ← `(loadInt_storeInt_apart), ← `(add_sub_add), ← `(add_sub_sub), ← `(sub_sub_add), ← `(sub_sub_sub), ← `(BitVec.reduceAdd), ← `(BitVec.toNat_neg), ← `(Nat.reduceSub),
      ← `(BitVec.reduceSub), ← `(BitVec.reduceToNat), ← `(and_self),
      ← `(Nat.reduceAdd), ← `(Nat.reduceLeDiff), ← `(Nat.reduceLT),
      ← `(or_true), ← `(true_or)]
    let holes : Array Term ← (Array.range k.getNat).mapM fun _ => `(_)
    let args : Array Term ← (Array.range r.getNat).mapM fun _ => `(_)
    let w ← `(![$holes,*])
    let args := if holes.isEmpty then args else args.push w
    `(tactic| set_option maxRecDepth 8000 in (
    simp -failIfUnchanged only [RegZmms.get, RegZmms.get512, AvxReg.base, AvxWidth.bits,
      Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, Width.bits, take_drop_zero, addrIdx] at $[$hs:ident]*
    simp only [$prog:ident, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons,
      List.zipWith_nil_left]
    simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil] at $hpost:ident
    field_loop
      (refine All_storeAvx_ownedL $hmem (by rw [isAligned_add_of16 $hal]; decide) (fun $hmem ↦ ?_))
      (first | field_step_e [$all,*, loadInt_ownedL $hmem] | field_step_e [$all,*])
    rw [Directives.interp]
    refine $hpost _ _ _ $args* ?_ ?_ ?_
    · intro r
      intros
      cases r <;> first | exact absurd rfl ‹_› | rfl
    · field_frame
    · field_close_e))

end

end ProverAsm.FieldLanes64.Tactic
