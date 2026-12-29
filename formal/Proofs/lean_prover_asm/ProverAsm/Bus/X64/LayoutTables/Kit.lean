module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.RtKeep
public import NativeRustcX64.Hasher.Bytes
public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.Tables
public import ProverAsm.Runtime.LibcWitness.Common
public import ProverAsm.Runtime.Hole
public import Bridge.ProverAsm.Statement.Bus.Layout
import Elf.X64.Sym.Cfg.RtPost

/-!
# Lemmas the cut proofs of `tables`' callees share

Words and `usize`s from bytes, a leaf's written word, regions' well-formedness from a list, the
bytes of a word (`WordAt.byte`) and of the runtime's GOT slots (`GotSlots.byte`), tables a callee's
frame leaves alone (`tablesAt_below`), an `E`'s limbs in memory (`esAt_limb`, `esAt_of_limbs`), a limb
a walk loads (`load_limb`) or stores (`limb_at`), and the runtime's state along a function that
allocates (`RtAt`, `NewBlk`), on the runtime
statement whose live blocks are mapped and whose GOT slots are the runtime's (`GotSlots`). The
generic lemmas are those of `ProverAsm.Bus.X64.Coarsen.Kit`, which is on the earlier runtime
statement; both should move to one shared module, with lane B's `WordAt.byte`
(`Witness/X64/Tramp/Glue.lean`).
-/

namespace ProverAsm.Bus.X64.LayoutTables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open LeanVM.Parameters

@[expose] public section

theorem rsp_sub {x : BitVec 64} {n : Nat} (h : n ≤ x.toNat) :
    (x - BitVec.ofNat 64 n).toNat = x.toNat - n := by
  have : n < 2 ^ 64 := by have := x.isLt; omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
  omega

/-- **Tables a callee's frame leaves alone**: at `m'`, `n` bytes further down the stack, with the tables' bytes as
at `m`, the tables are apart from `S'` bytes of stack when `S' + n ≤ S`. -/
theorem tablesAt_below [Kraken.Labels] {m m' : MachineData} {S S' n : Nat} {ts : List (Label × List UInt8)}
    (h : Statement.TablesAt m S ts) (hS : S ≤ (rspOf m).toNat) (hn : S' + n ≤ S)
    (hrsp : rspOf m' = rspOf m - BitVec.ofNat 64 n)
    (hb : ∀ t ∈ ts, ∀ i < t.2.length, m'.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) =
      m.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i)) :
    Statement.TablesAt m' S' ts := by
  intro t ht
  obtain ⟨⟨hby, hal⟩, hmap, hnw, hap⟩ := h t ht
  refine ⟨⟨fun i hi => (hb t ht i hi).trans (hby i hi), hal⟩, fun i hi => ?_, hnw, ?_⟩
  · rw [hb t ht i hi]
    exact hmap i hi
  · have h1 : (rspOf m - BitVec.ofNat 64 n).toNat = (rspOf m).toNat - n := rsp_sub (by omega)
    unfold Apart Statement.stackOf at hap ⊢
    rw [rsp_sub hS] at hap
    rw [hrsp, rsp_sub (by omega), h1]
    omega

theorem add_ofNat_sub (b : BitVec 64) (i : Nat) :
    (b + BitVec.ofNat 64 i - b).toNat = i % 2 ^ 64 := by
  rw [show b + BitVec.ofNat 64 i - b = BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat]

/-- The low four bits of a word. -/
theorem and15_toNat (x : BitVec 64) :
    (BinOp.apply .and .W64 x (BitVec.ofNat 64 15)).toNat = x.toNat % 16 := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 4

/-- Regions that do not wrap, are data memory and are pairwise apart are well formed. -/
theorem wfro_of {env : Env} (hn : ∀ x ∈ env.regions, NoWrap x.1 x.2)
    (hm : ∀ x ∈ env.regions, Mapped env.mem0 x.1 x.2)
    (hp : env.regions.Pairwise fun x y => Apart x.1 x.2 y.1 y.2) : env.WFRo where
  noWrap r b n h := hn _ (List.mem_of_getElem? h)
  mapped r b n h := hm _ (List.mem_of_getElem? h)
  disjointOf r r' b b' n n' _ hne h h' := by
    obtain ⟨hr, hx⟩ := List.getElem?_eq_some_iff.mp h
    obtain ⟨hr', hx'⟩ := List.getElem?_eq_some_iff.mp h'
    rw [List.pairwise_iff_getElem] at hp
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := hp r r' hr hr' hlt
      rw [hx, hx'] at this
      exact this
    · have := hp r' r hr' hr hlt
      rw [hx, hx'] at this
      unfold Apart at this
      simp only at this
      omega

theorem inRegions_right {xs ys : List (BitVec 64 × Nat)} {p : BitVec 64} (h : InRegions ys p) :
    InRegions (xs ++ ys) p := by
  obtain ⟨b, hb, hr⟩ := h
  exact ⟨b, List.mem_append_right _ hb, hr⟩

theorem inRegions_left {xs ys : List (BitVec 64 × Nat)} {p : BitVec 64} (h : InRegions xs p) :
    InRegions (xs ++ ys) p := by
  obtain ⟨b, hb, hr⟩ := h
  exact ⟨b, List.mem_append_left _ hb, hr⟩

/-- A byte in two ranges that do not wrap: they are not apart. -/
theorem not_apart_of {a b p : BitVec 64} {n m : Nat} (ha : InRange a n p) (hb : InRange b m p)
    (hna : NoWrap a n) (hnb : NoWrap b m) : ¬Apart a n b m := by
  unfold InRange at ha hb
  unfold NoWrap at hna hnb
  unfold Apart
  rw [BitVec.toNat_sub] at ha hb
  omega

/-- What is not data memory after the entry was not then. -/
theorem unm_of_kept {m0 : MachineData} {d : DataMem} (hk : Kept m0.dmem d) {a : BitVec 64}
    (h : (d.get? a).isNone) : Unm m0 a := by
  unfold Unm
  cases h0 : m0.dmem.get? a with
  | none => rfl
  | some _ =>
    have := hk a (by rw [h0]; rfl)
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- A byte that was data memory at the entry. -/
theorem isSome_of_not_unm {m0 : MachineData} {a : BitVec 64} (h : ¬Unm m0 a) : (m0.dmem.get? a).isSome := by
  unfold Unm at h
  cases h0 : m0.dmem.get? a with
  | none => rw [h0] at h; exact (h rfl).elim
  | some _ => rfl

/-- The word whose bytes are `x`'s is `x`. -/
theorem word_of_bytes {d : DataMem} {a x : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf x i)) : word d a = x := by
  unfold word
  rw [loadInt_of_get? d a 8 (byteOf x) h]
  have := ofBytes_byteOf x 0 8
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at this
  simp only [Option.getD_some, this]
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt x.isLt]

/-- A word of two bytes from its bytes. -/
theorem word16_of_bytes {d : DataMem} {a : BitVec 64} {v : Nat} (hv : v < 2 ^ 16)
    (h : ∀ t < 2, d.get? (a + BitVec.ofNat 64 t) = some (byteOf (BitVec.ofNat 64 v) t)) :
    WordAt d a 2 v := by
  refine ⟨fun t ht => by rw [h t ht]; rfl, ?_⟩
  unfold wordOf
  rw [show List.range 2 = [0, 1] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h 0 (by decide),
    h 1 (by decide), Option.getD_some, byteOf, BitVec.toNat_ofNat, UInt8.toNat_ofNat']
  omega

theorem toUInt64_eq (n : Nat) : n.toUInt64 = UInt64.ofBitVec (BitVec.ofNat 64 n) := rfl

/-- A `usize` from its bytes. -/
theorem usizeAt_of_bytes {d : DataMem} {a x : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf x i)) : UsizeAt d a x.toNat := by
  refine ⟨x.isLt, fun i hi => ?_⟩
  simp only [toUInt64_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    NativeRustcX64.Hasher.wordBytes_ofBitVec, List.length_map, List.length_range] at hi ⊢
  rw [List.getElem_map, List.getElem_range]
  exact h i hi

/-- A `usize`'s bytes. -/
theorem bytes_of_usizeAt {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) :
    ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf (BitVec.ofNat 64 n) i) := by
  intro i hi
  have h2 := h.2
  simp only [toUInt64_eq, NativeRustcX64.Hasher.wordBytes_ofBitVec, BytesAt, List.length_map,
    List.length_range, List.getElem_map, List.getElem_range] at h2
  exact h2 i hi

/-- A `usize` is its word. -/
theorem word_of_usizeAt {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) :
    word d a = BitVec.ofNat 64 n :=
  word_of_bytes (bytes_of_usizeAt h)

/-- A `usize` in memory that agrees on its bytes. -/
theorem UsizeAt.of_eq {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n)
    (he : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    UsizeAt d' a n :=
  ⟨h.1, fun i hi => by
    have hl : i < 8 := by
      simp only [toUInt64_eq, NativeRustcX64.Hasher.wordBytes_ofBitVec, List.length_map,
        List.length_range] at hi
      exact hi
    rw [he i hl]
    exact h.2 i hi⟩

/-- A word of a region the leaf's writes give. -/
theorem word_at [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r : Nat} {b : BitVec 64} {n off : Nat} {v : Sym} (hb : env.regions[r]? = some (b, n))
    (hoff : off + 8 ≤ n) (hw : ∀ t < 8, findWrite r (off + t) S.mem = some (v, t)) :
    ∀ t < 8, m.dmem.get? (b + BitVec.ofNat 64 off + BitVec.ofNat 64 t) =
      some (byteOf (v.eval env) t) := by
  intro t ht
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem r b n hb (off + t) (by omega)]
  unfold memByte
  rw [hw t ht]

/-- Digit `i` of a little-endian sum of digits below `256`. -/
theorem digit_sum (f : Nat → Nat) (hf : ∀ j, f j < 256) : ∀ n, ∀ i < n,
    ((List.range n).map fun j ↦ f j * 256 ^ j).sum / 256 ^ i % 256 = f i
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi => by
    have hlt : ∀ n, ((List.range n).map fun j ↦ f j * 256 ^ j).sum < 256 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, Nat.pow_succ]
        have h1 : f n * 256 ^ n ≤ 255 * 256 ^ n := Nat.mul_le_mul_right _ (by have := hf n; omega)
        generalize 256 ^ n = X at *
        generalize f n * X = Y at *
        omega
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases hin : i = n
    · subst hin
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (n := i) (by decide : 0 < 256)),
        Nat.div_eq_of_lt (hlt i), Nat.zero_add, Nat.mod_eq_of_lt (hf i)]
    · have hi' : i < n := by omega
      have hp : 256 ^ n = 256 ^ i * 256 ^ (n - i) := by
        rw [← Nat.pow_add]; congr 1; omega
      obtain ⟨e, he⟩ : ∃ e, n - i = e + 1 := ⟨n - i - 1, by omega⟩
      have hq : f n * 256 ^ n = 256 ^ i * (256 * (256 ^ e * f n)) := by
        rw [hp, he, Nat.pow_succ, Nat.mul_comm (256 ^ e) 256, Nat.mul_comm (f n), Nat.mul_assoc, Nat.mul_assoc 256]
      rw [hq, Nat.add_mul_div_left _ _ (Nat.pow_pos (n := i) (by decide : 0 < 256)), Nat.add_mul_mod_self_left]
      exact digit_sum f hf n i hi'

/-- **A byte of a word**: byte `i` of a word `v` at `a` is digit `i` of `v`. -/
theorem WordAt.byte {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) {i : Nat}
    (hi : i < n) : d.get? (a + BitVec.ofNat 64 i) = some (UInt8.ofNat (v / 256 ^ i)) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h.1 i hi)
  rw [hb]
  have hsum := h.2
  unfold wordOf at hsum
  have hf : ∀ j, ((d.get? (a + BitVec.ofNat 64 j)).getD 0).toNat < 256 := fun j ↦ UInt8.toNat_lt _
  have hd := digit_sum (fun j ↦ ((d.get? (a + BitVec.ofNat 64 j)).getD 0).toNat) hf n i hi
  rw [hsum, hb] at hd
  simp only [Option.getD_some] at hd
  congr 1
  apply UInt8.toNat_inj.mp
  rw [← hd]
  simp

/-- **A GOT slot's bytes**: the runtime's slot of `l` holds `l`'s address. -/
theorem GotSlots.byte [Kraken.Labels] {σ : RtState} {d : DataMem} (h : GotSlots σ d) {l : Label}
    (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    d.get? (gotAddr l + BitVec.ofNat 64 i) = some (byteOf (Kraken.Labels.label! l).toBitVec i) := by
  rw [WordAt.byte (h.1 l hl).1 hi, byteOf, show 256 ^ i = 2 ^ (8 * i) by rw [Nat.pow_mul]]

/-- Two ranges that do not wrap and share no byte are apart. -/
theorem apart_of_pt {b c : BitVec 64} {n l : Nat} (hn : 0 < n) (hl : 0 < l)
    (h : ∀ i < n, ∀ j < l, b + BitVec.ofNat 64 i ≠ c + BitVec.ofNat 64 j) : Apart b n c l := by
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hl hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  exact h i hi j hj hj'

/-! ## An `E` in memory -/

theorem E_toBytes_length (x : E) : x.toBytes.length = 24 := by
  simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]

/-- An `E` in memory is data memory. -/
theorem esAt_mapped {d : DataMem} {a : BitVec 64} {x : E} (h : EsAt d a [x]) : Mapped d a 24 :=
  fun i hi => by
    rw [h.2 i (by simp [E_toBytes_length]; omega)]
    rfl

theorem E_limb_bytes (x : E) (j : Fin 3) (i : Nat) (hi : i < 8) :
    x.toBytes[8 * j.val + i]'(by rw [E_toBytes_length]; omega) =
      (LeanVM.Protocol.KeccakHash.wordBytes (x.limb j).lane)[i]'(by
        simp [LeanVM.Protocol.KeccakHash.wordBytes]; omega) := by
  match j with
  | 0 => simp [E.toBytes, K.toBytes, List.getElem_append_left, LeanVM.Protocol.KeccakHash.wordBytes, hi]
  | 1 =>
    simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.getElem_append_left,
      List.getElem_append_right, hi]
  | 2 =>
    simp only [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.append_assoc]
    rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
    simp [show 16 + i - 8 - 8 = i by omega]

theorem flatMap_one (x : E) : [x].flatMap E.toBytes = x.toBytes := by simp

/-- **An `E` from its limbs' words.** -/
theorem esAt_of_limbs {d : DataMem} {a : BitVec 64} {x : E} (hnw : NoWrap a 24)
    (h : ∀ j : Fin 3, UsizeAt d (a + BitVec.ofNat 64 (8 * j.val)) (x.limb j).lane.toNat) :
    EsAt d a [x] := by
  refine ⟨by simpa using hnw, ?_⟩
  rw [flatMap_one]
  intro i hi
  have hi' : i < 24 := by rwa [E_toBytes_length] at hi
  have hb := (h ⟨i / 8, by omega⟩).2 (i % 8) (by simp [LeanVM.Protocol.KeccakHash.wordBytes]; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at hb
  have he := E_limb_bytes x ⟨i / 8, by omega⟩ (i % 8) (by omega)
  simp only [show 8 * (i / 8) + i % 8 = i by omega] at he
  rw [hb, he]
  simp

/-- **An `E`'s limbs** as words at their offsets. -/
theorem esAt_limb {d : DataMem} {a : BitVec 64} {x : E} (h : EsAt d a [x]) (j : Fin 3) :
    UsizeAt d (a + BitVec.ofNat 64 (8 * j.val)) (x.limb j).lane.toNat := by
  have hb := h.2
  rw [flatMap_one] at hb
  refine ⟨(x.limb j).lane.toNat_lt, fun i hi => ?_⟩
  have hi8 : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
  have := hb (8 * j.val + i) (by rw [E_toBytes_length]; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, this, E_limb_bytes x j i hi8]
  simp

/-! ## Words through the symbolic executor -/

/-- A word's value from its eight bytes. -/
theorem ofNat_toNat (u : UInt64) : BitVec.ofNat 64 u.toNat = u.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp

/-- **The environment's load of a word's bytes** is the word. -/
theorem load_of_bytes [Kraken.Labels] {env : Env} {r off : Nat} {x : BitVec 64}
    (h : ∀ i < 8, env.mem0.get? (env.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i) = some (byteOf x i)) :
    env.load r off 8 = x := by
  unfold Env.load
  have hl : ((List.range 8).map fun i => (env.mem0.get? (env.base r + BitVec.ofNat 64 (off + i))).getD 0) =
      (List.range 8).map (byteOf x) := by
    apply List.map_congr_left
    intro i hi
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, h i (List.mem_range.mp hi)]
    rfl
  rw [hl]
  have := ofBytes_byteOf x 0 8
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at this
  rw [this]
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt x.isLt]

/-- **A limb's load**: limb `j` of the `E` at region `r`'s base. -/
theorem load_limb [Kraken.Labels] {env : Env} {r : Nat} {a : BitVec 64} {x : E} (hb : env.base r = a)
    (hx : EsAt env.mem0 a [x]) (j : Fin 3) : env.load r (8 * j.val) 8 = (x.limb j).lane.toBitVec := by
  rw [← ofNat_toNat]
  refine load_of_bytes fun i hi => ?_
  rw [hb]
  exact bytes_of_usizeAt (esAt_limb hx j) i hi

/-- A stored limb: its eight bytes at offset `8j` of region `r`, at `a`. -/
theorem limb_at [Kraken.Labels] {env : Env} {a : BitVec 64} {Sy : SState} {d : MachineData}
    (hm : Match env Sy d) {r : Nat} (hr1 : env.regions[r]? = some (a, 24)) {j : Fin 3} {v : Sym}
    {w : BitVec 64} (hw : ∀ t < 8, findWrite r (8 * j.val + t) Sy.mem = some (v, t)) (hv : v.eval env = w) :
    UsizeAt d.dmem (a + BitVec.ofNat 64 (8 * j.val)) w.toNat := by
  refine usizeAt_of_bytes fun t ht => ?_
  rw [word_at hm hr1 (by omega) hw t ht, hv]

/-! ## The runtime along a function -/

/-- The runtime at `σ` in `d`: its state (`RtAt`), its memory what it owned at the entry or was not
data memory then, the hole left alone since the entry (`HoleKept`: every runtime call the code
made left it alone), and the threads those of the entry. A structure, so that `.1`, `.2` and a pattern of the first two
fields read the first two facts. -/
structure RtOk [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (σ : RtState)
    (d : MachineData) : Prop where
  rtAt : RtAt rt σ d.dmem
  own : ∀ a, σ.own a → σ0.own a ∨ Unm m0 a
  hole : HoleKept m0 d
  threads : SameThreads σ0 σ

/-- A block the runtime handed out during the call: data memory, not wrapping, each byte the
runtime's at the entry or not data memory then, and not the runtime's now. -/
def NewBlk (σ0 : RtState) (m0 : MachineData) (σ : RtState) (d : MachineData) (b : BitVec 64)
    (n : Nat) : Prop :=
  Mapped d.dmem b n ∧ NoWrap b n ∧
    ∀ i < n, (σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i)) ∧
      ¬σ.own (b + BitVec.ofNat 64 i)

/-- Two ranges, the bytes of one all `Q` and of the other none, are apart. -/
theorem apart_of_sep {Q : BitVec 64 → Prop} {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n) (hn2 : 0 < n2)
    (h1 : ∀ i < n, Q (b + BitVec.ofNat 64 i)) (h2 : ∀ i < n2, ¬Q (b2 + BitVec.ofNat 64 i)) :
    Apart b n b2 n2 :=
  Classical.byContradiction fun hap => by
    obtain ⟨a, ⟨h3, h4⟩, h5, h6⟩ := common_of_not_apart hn hn2 hap
    obtain ⟨i, hi, rfl⟩ := addr_of_range h3 h4
    obtain ⟨j, hj, hj'⟩ := addr_of_range h5 h6
    exact h2 j hj (hj' ▸ h1 i hi)

/-- A block of bytes each the runtime's at the entry or not data memory then is apart from a range
of data memory at the entry none the runtime's. -/
theorem apart_of_new {σ0 : RtState} {m0 : MachineData} {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n)
    (hb : ∀ i < n, σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i))
    (hn2 : 0 < n2) (he : ∀ i < n2, (m0.dmem.get? (b2 + BitVec.ofNat 64 i)).isSome ∧
      ¬σ0.own (b2 + BitVec.ofNat 64 i)) :
    Apart b n b2 n2 := by
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  have hE := he j hj
  rw [← hj'] at hE
  rcases hb i hi with h | h
  · exact hE.2 h
  · have := hE.1
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-! ## A cut's words -/

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)}

/-- **A leaf's byte of a word the cut knows** that the leaf did not write. -/
theorem known_byte (hA : At2 k m0 fsz Out H c P g st rel) {Sy : SState} {d' : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d') {w : Write} (hw : w ∈ c.words) {b : BitVec 64} {n : Nat}
    (hb : (c.envAt k g st.data).regions[w.r]? = some (b, n)) (hn : w.off + w.n ≤ n)
    (hnone : ∀ i < w.n, findWrite w.r (w.off + i) Sy.mem = none) :
    ∀ i < w.n, d'.dmem.get? (b + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (c.envAt k g st.data)) i) := by
  intro i hi
  rw [hm.mem w.r b n hb (w.off + i) (by omega)]
  unfold memByte
  rw [hnone i hi]
  have := hA.m.known w hw i hi
  rwa [Env.base_eq hb] at this

/-- **A `usize` the cut knows** at offset `o` of region `r`, which the leaf did not write. -/
theorem known_usize (hA : At2 k m0 fsz Out H c P g st rel) {Sy : SState} {d' : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d') {r o : Nat} {v : Sym} (hw : (⟨r, o, 8, v⟩ : Write) ∈ c.words)
    {b : BitVec 64} {n : Nat} (hb : (c.envAt k g st.data).regions[r]? = some (b, n)) (hn : o + 8 ≤ n)
    (hnone : ∀ i < 8, findWrite r (o + i) Sy.mem = none) :
    UsizeAt d'.dmem (b + BitVec.ofNat 64 o) (v.eval (c.envAt k g st.data)).toNat :=
  usizeAt_of_bytes fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact known_byte hA hm hw hb hn hnone i hi

end

variable [Kraken.Labels] {rt : Runtime} {σ0 σ : RtState} {m0 d d' : MachineData}

/-- `RtOk` across writes, keeping data memory and the hole, to bytes neither the runtime's nor its GOT slots'. -/
theorem RtOk.frame (h : RtOk rt σ0 m0 σ d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hh : HoleKept d d') (hR : ∀ a, R a → ¬σ.own a)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬R (gotAddr l + BitVec.ofNat 64 i)) : RtOk rt σ0 m0 σ d' :=
  ⟨⟨rt.inv_frame σ _ _ h.1.1 fun a ha => hs a fun hr => hR a hr ha,
    ProverAsm.Runtime.LibcWitness.LiveApart.kept h.1.2.1 hk,
    ProverAsm.Runtime.LibcWitness.GotSlots.frame h.1.2.2 fun l hl i hi => hs _ (hg l hl i hi)⟩, h.2, h.hole.trans hh,
        h.threads⟩

/-- `RtOk` across writes, keeping data memory, to bytes neither the runtime's nor its GOT slots' that were data
memory at the entry (so not the hole's, `HoleKept`). -/
theorem RtOk.frame0 (h : RtOk rt σ0 m0 σ d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hR0 : ∀ a, R a → (m0.dmem.get? a).isSome)
    (hR : ∀ a, R a → ¬σ.own a) (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬R (gotAddr l + BitVec.ofNat 64 i)) :
    RtOk rt σ0 m0 σ d' :=
  ⟨⟨rt.inv_frame σ _ _ h.1.1 fun a ha => hs a fun hr => hR a hr ha,
    ProverAsm.Runtime.LibcWitness.LiveApart.kept h.1.2.1 hk,
    ProverAsm.Runtime.LibcWitness.GotSlots.frame h.1.2.2 fun l hl i hi => hs _ (hg l hl i hi)⟩, h.2,
    fun p hp hn => by
      rw [hs p fun hr => by have := hR0 p hr; rw [Option.isNone_iff_eq_none.mp hn] at this; cases this]
      exact h.hole p hp hn, h.threads⟩

/-- **A walk leaves the hole alone**: it writes only its regions, which are data memory at its start. -/
theorem holeKept_of_match {env : Env} {Sy : SState} {d d' : MachineData} (hm : Match env Sy d')
    (hwf : env.WFRo) (he : env.mem0 = d.dmem) : HoleKept d d' := fun p _ hn => by
  by_cases hin : ∃ (r : Nat) (b : BitVec 64) (sz : Nat), env.regions[r]? = some (b, sz) ∧
      b.toNat ≤ p.toNat ∧ p.toNat < b.toNat + sz
  · obtain ⟨r, b, sz, hb, h1, h2⟩ := hin
    have hmp := hwf.mapped r b sz hb (p.toNat - b.toNat) (by omega)
    rw [← Env.addr_in_ro hwf hb h1, he, Option.isNone_iff_eq_none.mp hn] at hmp
    cases hmp
  · rw [hm.outside p fun r b sz hb hc => hin ⟨r, b, sz, hb, hc⟩, he]
    exact hn

omit [Kraken.Labels] in
/-- **A change of bytes that were data memory at the entry leaves the hole alone**: a callee writing the frame
and its scratch stack. -/
theorem holeKept_of_entry {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hk0 : Kept m0.dmem d.dmem)
    (hR : ∀ a, R a → (m0.dmem.get? a).isSome) : HoleKept d d' :=
  HoleKept.of_sameOutside hs fun a h => hk0 a (hR a h)

omit [Kraken.Labels] in
/-- `holeKept_of_entry` in a function that has called the runtime: the bytes are not the runtime's. -/
theorem holeKept_of_entry_rt {R Rel : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk0 : KeptRel (rtRel Rel) m0.dmem d.dmem) (hR : ∀ a, R a → (m0.dmem.get? a).isSome ∧ ¬Rel a) :
    HoleKept d d' :=
  HoleKept.of_sameOutside hs fun a h => hk0.getRt (hR a h).2 (hR a h).1

/-- The runtime at the entry. -/
theorem rtOk_entry {S : Nat} (h : RtPre rt S σ0 m0) : RtOk rt σ0 m0 σ0 m0 :=
  ⟨⟨h.2.1, h.2.2.1, h.2.2.2.2.1⟩, fun _ ha => .inl ha, HoleKept.refl m0, rfl, rfl⟩

omit [Kraken.Labels] in
/-- `NewBlk` across writes that keep data memory. -/
theorem NewBlk.kept {b : BitVec 64} {n : Nat} (h : NewBlk σ0 m0 σ d b n)
    (hk : Kept d.dmem d'.dmem) : NewBlk σ0 m0 σ d' b n :=
  ⟨fun i hi => hk _ (h.1 i hi), h.2.1, h.2.2⟩

omit [Kraken.Labels] in
/-- A part of a block the runtime handed out. -/
theorem NewBlk.sub {b : BitVec 64} {n o n' : Nat} (h : NewBlk σ0 m0 σ d b n) (hle : o + n' ≤ n) (hn : 0 < n') :
    NewBlk σ0 m0 σ d (b + BitVec.ofNat 64 o) n' :=
  ⟨h.1.shift hle, h.2.1.shift hle hn, fun i hi => by rw [addr_add]; exact h.2.2 _ (by omega)⟩

omit [Kraken.Labels] in
/-- `NewBlk` across a call that keeps data memory and owns only what its caller's runtime owned and what was
not data memory. -/
theorem NewBlk.step {σ' : RtState} {b : BitVec 64} {n : Nat} (h : NewBlk σ0 m0 σ d b n) (hk : Kept d.dmem d'.dmem)
    (hown : ∀ a, σ'.own a → σ.own a ∨ (d.dmem.get? a).isNone) : NewBlk σ0 m0 σ' d' b n :=
  ⟨fun i hi => hk _ (h.1 i hi), h.2.1, fun i hi => ⟨(h.2.2 i hi).1, fun ho => by
    rcases hown _ ho with h' | h'
    · exact (h.2.2 i hi).2 h'
    · have := h.1 i hi
      rw [Option.isNone_iff_eq_none.mp h'] at this
      cases this⟩⟩

omit [Kraken.Labels] in
/-- `NewBlk` across a call that releases at most the runtime's memory and bytes `Gr` off the block
(`RtPost.keep`, `.keepFree`), and owns only what its caller's runtime owned and what was not data memory. -/
theorem NewBlk.step_rt {σ' : RtState} {Rel : BitVec 64 → Prop} {b : BitVec 64} {n : Nat}
    (h : NewBlk σ0 m0 σ d b n) (hk : KeptRel (rtRel Rel) d.dmem d'.dmem)
    (hown : ∀ a, σ'.own a → σ.own a ∨ (d.dmem.get? a).isNone)
    (hRel : ∀ i < n, ¬Rel (b + BitVec.ofNat 64 i)) : NewBlk σ0 m0 σ' d' b n :=
  ⟨fun i hi => hk.getRt (hRel i hi) (h.1 i hi), h.2.1, fun i hi => ⟨(h.2.2 i hi).1, fun ho => by
    rcases hown _ ho with h' | h'
    · exact (h.2.2 i hi).2 h'
    · have := h.1 i hi
      rw [Option.isNone_iff_eq_none.mp h'] at this
      cases this⟩⟩

omit [Kraken.Labels] in
/-- `newBlk_of_handed` in a function that states what it keeps with `rtRel`. -/
theorem newBlk_of_handed_rt {Sr : Nat} {σ1 σ2 : RtState} {d1 d2 : MachineData}
    (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem)
    (hown : ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a) {b : BitVec 64} {n : Nat}
    (hH : Handed Sr σ1 σ2 (fun _ => False) d1 d2 b n) : NewBlk σ0 m0 σ2 d2 b n :=
  ⟨hH.1, hH.2.1, fun i hi => ⟨by
    rcases (hH.2.2 i hi).1 with h | h | h
    · exact hown _ h
    · exact hk0.isNoneRt h
    · exact h.elim, (hH.2.2 i hi).2.1⟩⟩

omit [Kraken.Labels] in
/-- **A block a call handed out** (`Handed`, nothing given) is one the function allocated. -/
theorem newBlk_of_handed {Sr : Nat} {σ1 σ2 : RtState} {d1 d2 : MachineData} (hk0 : Kept m0.dmem d1.dmem)
    (hown : ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a) {b : BitVec 64} {n : Nat}
    (hH : Handed Sr σ1 σ2 (fun _ => False) d1 d2 b n) : NewBlk σ0 m0 σ2 d2 b n :=
  ⟨hH.1, hH.2.1, fun i hi => ⟨by
    rcases (hH.2.2 i hi).1 with h | h | h
    · exact hown _ h
    · exact .inr (unm_of_kept hk0 h)
    · exact h.elim, (hH.2.2 i hi).2.1⟩⟩

/-! ## A callee's stack, below a frame of `fsz` bytes -/

section
variable {S Sr fsz : Nat}

/-- The stack's bytes are data memory at the entry and not the runtime's. -/
theorem rtPre_stack_ok (h : RtPre rt S σ0 m0) {a : BitVec 64} (ha : scratchRet m0 S a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  have hS0 := h.1.1
  have hlo := rsp_sub (x := rspOf m0) hS0
  have h1 := h.1.2.1
  refine ⟨?_, h.2.2.2.1 a ha⟩
  unfold scratchRet at ha
  rw [inRange_iff (by rw [hlo]; omega), hlo] at ha
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  exact h.1.2.2 i hi

/-- A callee's stack and return address, entered `fsz` bytes below the entry's RSP with `Sr` bytes,
are the function's stack, below the frame's return address. -/
theorem rtPre_callee_stack (h : RtPre rt S σ0 m0) (hSr : Sr + fsz ≤ S)
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {a : BitVec 64} (ha : scratchRet d Sr a) :
    scratchRet m0 S a ∧ a.toNat < (rspOf m0).toNat - fsz + 8 := by
  have hS0 := h.1.1
  have hS1 := h.1.2.1
  have hf := rsp_sub (x := rspOf m0) (n := fsz) (by omega)
  unfold scratchRet at ha ⊢
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - fsz - Sr :=
    by rw [rsp_sub (by omega), hf]
  rw [inRange_iff (by omega), h3] at ha
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A callee's scratch stack, entered `fsz` bytes below the entry's RSP: the stack below the frame. -/
theorem rtPre_callee_scratch (h : RtPre rt S σ0 m0) (hSr : Sr + fsz ≤ S)
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {a : BitVec 64} (ha : scratch d Sr a) :
    InRange (rspOf m0 - BitVec.ofNat 64 S) (S - fsz) a ∧ scratchRet m0 S a ∧ a.toNat < (rspOf m0).toNat - fsz := by
  have hS0 := h.1.1
  have hS1 := h.1.2.1
  have hf := rsp_sub (x := rspOf m0) (n := fsz) (by omega)
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - fsz - Sr :=
    by rw [rsp_sub (by omega), hf]
  rw [inRange_iff (by omega), h3] at ha
  refine ⟨?_, ?_, by omega⟩
  · rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  · unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega

/-- **A callee's stack is there**, entered `fsz` bytes below the entry's RSP. -/
theorem rtPre_callee_stackOk (h : RtPre rt S σ0 m0) (hSr : Sr + fsz ≤ S)
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) (hk : Kept m0.dmem d.dmem) : StackOk d Sr := by
  have hS0 := h.1.1
  have hS1 := h.1.2.1
  have hf := rsp_sub (x := rspOf m0) (n := fsz) (by omega)
  refine ⟨by rw [hd, hf]; omega, by rw [hd, hf]; omega, fun i hi => ?_⟩
  have := hk _ (h.1.2.2 (S - fsz - Sr + i) (by omega))
  have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - fsz - Sr + i) =
      rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [hd, toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0,
      toNat_add_ofNat _ _ (by rw [rsp_sub (by omega), hf]; omega), rsp_sub (by omega), hf]
    omega
  rwa [he] at this

/-- **A callee's runtime precondition**, entered `fsz` bytes below the entry's RSP, the runtime at `σ`. -/
theorem rtPre_callee_rtPre (h : RtPre rt S σ0 m0) (hSr : Sr + fsz ≤ S)
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) (hk : Kept m0.dmem d.dmem) (hrt : RtOk rt σ0 m0 σ d) :
    RtPre rt Sr σ d := by
  refine ⟨rtPre_callee_stackOk h hSr hd hk, hrt.1.1, hrt.1.2.1, fun a ha ho => ?_, hrt.1.2.2,
    fun l hl i hi hs => h.2.2.2.2.2 l hl i hi (rtPre_callee_stack h hSr hd hs).1⟩
  obtain ⟨hm, hn⟩ := rtPre_stack_ok h (rtPre_callee_stack h hSr hd ha).1
  rcases hrt.2 a ho with h' | h'
  · exact hn h'
  · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm; cases hm

omit [Kraken.Labels] in
/-- The bytes `StackOk` maps are the stack's. -/
theorem scratchRet_add {i : Nat} (hS0 : S ≤ (rspOf m0).toNat) (hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64)
    (hi : i < S + 8) : scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i) := by
  have hlo := rsp_sub (x := rspOf m0) hS0
  unfold scratchRet
  rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

omit [Kraken.Labels] in
/-- **A callee's stack is there**, entered `fsz` bytes below the entry's RSP, when the function's own stack
still is (`hm`). -/
theorem callee_stackOk_of (hS0 : S ≤ (rspOf m0).toNat) (hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64) (hSr : Sr + fsz ≤ S)
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz)
    (hm : ∀ a, scratchRet m0 S a → (d.dmem.get? a).isSome) : StackOk d Sr := by
  have hf := rsp_sub (x := rspOf m0) (n := fsz) (by omega)
  refine ⟨by rw [hd, hf]; omega, by rw [hd, hf]; omega, fun i hi => ?_⟩
  have := hm _ (scratchRet_add (i := S - fsz - Sr + i) hS0 hS1 (by omega))
  have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - fsz - Sr + i) =
      rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [hd, toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0,
      toNat_add_ofNat _ _ (by rw [rsp_sub (by omega), hf]; omega), rsp_sub (by omega), hf]
    omega
  rwa [he] at this

/-- `rtPre_callee_stackOk` in a function that states what it keeps with `rtRel`: the stack is not the
runtime's. -/
theorem rtPre_callee_stackOk_rt (h : RtPre rt S σ0 m0) (hSr : Sr + fsz ≤ S)
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) :
    StackOk d Sr :=
  callee_stackOk_of h.1.1 h.1.2.1 hSr hd fun _ ha => hk.getRt (rtPre_stack_ok h ha).2 (rtPre_stack_ok h ha).1

/-- `rtPre_callee_rtPre` in a function that states what it keeps with `rtRel`. -/
theorem rtPre_callee_rtPre_rt (h : RtPre rt S σ0 m0) (hSr : Sr + fsz ≤ S)
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    (hrt : RtOk rt σ0 m0 σ d) : RtPre rt Sr σ d := by
  refine ⟨rtPre_callee_stackOk_rt h hSr hd hk, hrt.1.1, hrt.1.2.1, fun a ha ho => ?_, hrt.1.2.2,
    fun l hl i hi hs => h.2.2.2.2.2 l hl i hi (rtPre_callee_stack h hSr hd hs).1⟩
  obtain ⟨hm, hn⟩ := rtPre_stack_ok h (rtPre_callee_stack h hSr hd ha).1
  rcases hrt.2 a ho with h' | h'
  · exact hn h'
  · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm; cases hm

/-- `RtOk.of_post` in a function that states what it keeps with `rtRel`. -/
theorem RtOk.of_post_rt {σ' : RtState} (hk0 : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    (hpost : RtPost rt Sr σ σ' (fun _ => False) d d') (hh : HoleKept d d') (hrt : RtOk rt σ0 m0 σ d) :
    RtOk rt σ0 m0 σ' d' := by
  refine ⟨⟨hpost.inv, hpost.apart, hpost.got⟩, fun a h => ?_, hrt.hole.trans hh,
    hpost.threads.1.trans hrt.threads.1, hpost.threads.2.trans hrt.threads.2⟩
  rcases hpost.owns a h with h | h | h
  · exact hrt.2 a h
  · exact hk0.isNoneRt h
  · exact h.elim

/-- The runtime after an allocator's call that the caller gives nothing: what it owns, the entry's or
what was not data memory then. -/
theorem RtOk.of_post {σ' : RtState} (hk0 : Kept m0.dmem d.dmem)
    (hpost : RtPost rt Sr σ σ' (fun _ => False) d d') (hh : HoleKept d d') (hrt : RtOk rt σ0 m0 σ d) :
    RtOk rt σ0 m0 σ' d' := by
  refine ⟨hpost.rtAt, fun a h => ?_, hrt.hole.trans hh,
    hpost.threads.1.trans hrt.threads.1, hpost.threads.2.trans hrt.threads.2⟩
  rcases hpost.2.2.2.2.1 a h with h | h | h
  · exact hrt.2 a h
  · exact .inr (unm_of_kept hk0 h)
  · exact h.elim

end

end

end ProverAsm.Bus.X64.LayoutTables
