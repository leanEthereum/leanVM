module

public import ProverAsm.Bus.X64.LayoutOf.Tail.Callees
public import ProverAsm.Contract.Bus.LayoutHeight
import ProverAsm.Heavy

/-!
# `extend_trusted`: the state of its loop

The `Vec`'s buffer holds the blocks `bs`; the iterator's buffer holds the tuples `css` that remain. Each round opens the
place of the new `Block` and the place of the next tuple.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Extend

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage ProverAsm.Model.End ProverAsm.Model.Layout
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Contract.Bus.LayoutDrop
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Body (Blk BlkAt live_apart inRegions_append inRegions_perm inRegions_one Same off_off)
open LeanVM.Protocol.Verifier (globalColumnBases)

@[expose] public section

/-- The buffers: `q` of the `Vec`, for `c` blocks, and `p` of the iterator, for `cap` tuples; the iterator had `n`
tuples. -/
structure Bufs where
  q : BitVec 64
  c : Nat
  p : BitVec 64
  cap : Nat
  n : Nat

/-- Their heap blocks. -/
def Bufs.blocks (x : Bufs) : List Blk := bufB x.q 40 x.c ++ bufB x.p 24 x.cap

/-- The numbers, with `m` blocks in the `Vec` and `r` tuples that remain. -/
structure Geo (x : Bufs) (m r : Nat) : Prop where
  hq : HdrOk x.c x.q (m + r)
  hc : x.c ≤ blkCap
  hp : HdrOk x.cap x.p x.n
  hr : r ≤ x.n
  wq : x.q.toNat + 40 * x.c < 2 ^ 64
  wp : x.p.toNat + 24 * x.cap < 2 ^ 64

/-- The place of the `m`th block. -/
def Bufs.blk (x : Bufs) (m : Nat) : Blk := (off x.q (40 * m), 40)

/-- The place of the first of the `r` last tuples. -/
def Bufs.tup (x : Bufs) (r : Nat) : Blk := (off x.p (24 * (x.n - r)), 24)

/-- The ghosts of the loop, with `m` blocks and `r` tuples that remain. -/
def Gh (x : Bufs) (m r : Nat) (g : Nat → BitVec 64) : Prop :=
  g 24 = x.p ∧ g 25 = BitVec.ofNat 64 x.cap ∧ g 26 = off x.p (24 * x.n) ∧ g 30 = BitVec.ofNat 64 x.c ∧ g 31 = x.q ∧
    g 40 = (x.tup r).1 ∧ g 41 = (x.blk m).1 ∧ g 42 = BitVec.ofNat 64 m

/-- What the buffers hold: the blocks `bs`, and the tuples `css` at the end. -/
def Data (x : Bufs) (bs : List Block) (css : List (List Coord)) (hV hT : List Blk) (d : DataMem) : Prop :=
  ArrAt BlkAt 40 d x.q bs hV ∧ ArrAt TupE 24 d (off x.p (24 * (x.n - css.length))) css hT

/-- **At the loop's head**; `L` are the heap blocks. -/
def Inv (x : Bufs) (L : List Blk) (bs : List Block) (css : List (List Coord)) (hV hT : List Blk) (g : Nat → BitVec 64)
    (d : DataMem) : Prop :=
  Geo x bs.length css.length ∧ Gh x bs.length css.length g ∧ L = hV ++ hT ++ x.blocks ∧ Data x bs css hV hT d

/-- **In a round**: the place of the new block and the tuple before `css` are open; `hc` are the tuple's blocks. -/
def Opn (x : Bufs) (L : List Blk) (bs : List Block) (css : List (List Coord)) (hV hc hT : List Blk) (d : DataMem) :
    Prop :=
  Geo x bs.length (css.length + 1) ∧ L = hV ++ (hc ++ hT) ++ x.blocks ∧ Data x bs css hV hT d

/-- The open places hold no byte of `h`, and no byte of the other elements. -/
structure Sep (x : Bufs) (m r : Nat) (h : List Blk) : Prop where
  heap : ∀ y, InRegions h y → ¬ InRange (x.blk m).1 40 y ∧ ¬ InRange (x.tup r).1 24 y
  q : ∀ j < 40 * x.c, (j < 40 * m ∨ 40 * m + 40 ≤ j) → InRegions x.blocks (x.q + BitVec.ofNat 64 j) ∧
    ¬ InRange (x.blk m).1 40 (x.q + BitVec.ofNat 64 j) ∧ ¬ InRange (x.tup r).1 24 (x.q + BitVec.ofNat 64 j)
  p : ∀ j < 24 * x.cap, (j < 24 * (x.n - r) ∨ 24 * (x.n - r) + 24 ≤ j) →
    InRegions x.blocks (x.p + BitVec.ofNat 64 j) ∧ ¬ InRange (x.blk m).1 40 (x.p + BitVec.ofNat 64 j) ∧
      ¬ InRange (x.tup r).1 24 (x.p + BitVec.ofNat 64 j)

mutual

/-- `OffOk`, as a check. -/
def offB (base : Nat) : Coord → Bool
  | .col i => decide (base + i < 2 ^ 64)
  | .scaled i _ => decide (base + i < 2 ^ 64)
  | .prod i j _ => decide (base + i < 2 ^ 64) && decide (base + j < 2 ^ 64)
  | .sum cs => offsB base cs
  | _ => true

/-- `OffsOk`, as a check. -/
def offsB (base : Nat) : List Coord → Bool
  | [] => true
  | c :: cs => offB base c && offsB base cs

end

end

public section

variable {x : Bufs} {L : List Blk} {bs : List Block} {css : List (List Coord)} {hV hc hT h : List Blk} {m r : Nat}
  {d d' : DataMem}

/-! ## The places -/

theorem Geo.blk_nat (G : Geo x m r) (hr : 0 < r) : (x.blk m).1.toNat = x.q.toNat + 40 * m ∧ m < x.c := by
  have h1 := G.hq.1
  have h2 := G.wq
  exact ⟨NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), by omega⟩

theorem Geo.tup_nat (G : Geo x m r) (hr : 0 < r) : (x.tup r).1.toNat = x.p.toNat + 24 * (x.n - r) ∧
    x.n - r < x.cap := by
  have h1 := G.hp.1
  have h2 := G.wp
  have h3 := G.hr
  exact ⟨NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), by omega⟩

/-- The open places are parts of the buffers. -/
theorem Geo.part (G : Geo x m r) (hr : 0 < r) :
    (∀ y, InRange (x.blk m).1 40 y → InRegions (bufB x.q 40 x.c) y) ∧
      ∀ y, InRange (x.tup r).1 24 y → InRegions (bufB x.p 24 x.cap) y := by
  obtain ⟨e1, e2⟩ := G.blk_nat hr
  obtain ⟨e3, e4⟩ := G.tup_nat hr
  have h1 := G.wq
  have h2 := G.wp
  refine ⟨fun y hy ↦ ⟨_, mem_bufB (by omega), ?_⟩, fun y hy ↦ ⟨_, mem_bufB (by omega), ?_⟩⟩
  · rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hy
    refine (NativeRustcX64.Sym.inRange_iff (x := x.q) (n := 40 * x.c) (by omega)).mpr ?_
    omega
  · rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hy
    refine (NativeRustcX64.Sym.inRange_iff (x := x.p) (n := 24 * x.cap) (by omega)).mpr ?_
    omega

theorem Geo.sep [Kraken.Labels] {z : Pm} {op : List Blk} {P : DataMem → Prop} {σ : RtState} {dd : MachineData}
    (G : Geo x m r) (hr : 0 < r) (H : HeldO z L op P σ dd) (e : L = h ++ x.blocks) : Sep x m r h := by
  obtain ⟨e1, e2⟩ := G.blk_nat hr
  obtain ⟨e3, e4⟩ := G.tup_nat hr
  obtain ⟨p1, p2⟩ := G.part hr
  have h1 := G.wq
  have h2 := G.wp
  have hl := H.live
  rw [e] at hl
  have hh : ∀ y, InRegions h y → ¬ InRegions x.blocks y := fun y hy ↦ live_apart H.apart hl hy
  have hb : ∀ y, InRegions (bufB x.q 40 x.c) y → ¬ InRegions (bufB x.p 24 x.cap) y := fun y hy ↦ by
    refine live_apart (r := h ++ z.r0) H.apart (hl.trans ?_) hy
    exact (List.perm_append_comm.append_right z.r0).trans (.of_eq (List.append_assoc _ _ _))
  have hq : ∀ j < 40 * x.c, InRegions (bufB x.q 40 x.c) (x.q + BitVec.ofNat 64 j) := fun j hj ↦
    ⟨_, mem_bufB (by omega), inRange_base hj⟩
  have hp : ∀ j < 24 * x.cap, InRegions (bufB x.p 24 x.cap) (x.p + BitVec.ofNat 64 j) := fun j hj ↦
    ⟨_, mem_bufB (by omega), inRange_base hj⟩
  refine ⟨fun y hy ↦ ⟨fun hi ↦ hh y hy (inRegions_append.mpr (.inl (p1 y hi))), fun hi ↦
    hh y hy (inRegions_append.mpr (.inr (p2 y hi)))⟩,
    fun j hj hne ↦ ⟨inRegions_append.mpr (.inl (hq j hj)), fun hi ↦ ?_, fun hi ↦ hb _ (hq j hj) (p2 _ hi)⟩,
    fun j hj hne ↦ ⟨inRegions_append.mpr (.inr (hp j hj)), fun hi ↦
        hb _ (p1 _ hi) (hp j hj), fun hi ↦ ?_⟩⟩
  · rw [NativeRustcX64.Sym.inRange_iff (by omega), NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] at hi
    omega
  · rw [NativeRustcX64.Sym.inRange_iff (by omega), NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] at hi
    omega

/-- The open places, as open ranges. -/
theorem Geo.opIn [Kraken.Labels] {z : Pm} {op : List Blk} {P : DataMem → Prop} {σ : RtState} {dd : MachineData}
    (G : Geo x m r) (hr : 0 < r) (H : HeldO z L op P σ dd) (e : L = h ++ x.blocks) : OpIn L [x.blk m, x.tup r] := by
  obtain ⟨e1, e2⟩ := G.blk_nat hr
  obtain ⟨e3, e4⟩ := G.tup_nat hr
  obtain ⟨p1, p2⟩ := G.part hr
  have h1 := G.wq
  have h2 := G.wp
  have hs := G.sep hr H e
  refine ⟨fun b hb ↦ ?_, List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, List.pairwise_singleton _ _⟩⟩
  · rw [e]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨Nat.succ_pos 39, by unfold NoWrap; show (x.blk m).1.toNat + 40 ≤ _; omega, fun y hy ↦
        inRegions_append.mpr (.inr (inRegions_append.mpr (.inl (p1 y hy))))⟩
    · exact ⟨Nat.succ_pos 23, by unfold NoWrap; show (x.tup r).1.toNat + 24 ≤ _; omega, fun y hy ↦
        inRegions_append.mpr (.inr (inRegions_append.mpr (.inr (p2 y hy))))⟩
  · rw [List.mem_singleton] at hb
    subst hb
    have hl := H.live
    rw [e] at hl
    refine apart_of_disjoint (a := (x.blk m).1) (b := (x.tup r).1) (n := 40) (k := 24)
      (by unfold NoWrap; omega) (by unfold NoWrap; omega)
      (Nat.succ_pos 39) (Nat.succ_pos 23) fun y hy hy' ↦ ?_
    refine live_apart (r := h ++ z.r0) H.apart (hl.trans ?_) (p1 y hy) (p2 y hy')
    exact (List.perm_append_comm.append_right z.r0).trans (.of_eq (List.append_assoc _ _ _))

/-! ## The state moves -/

theorem tupE_movable : Movable TupE 24 := vecE_movable coordE_movable

/-- **The data stays** where the bytes outside the open places are the same. -/
theorem Data.move (G : Geo x bs.length (css.length + 1)) (hs : Sep x bs.length (css.length + 1) (hV ++ hT))
    (hd : ∀ y, InRegions (hV ++ hT ++ x.blocks) y → ¬ InRange (x.blk bs.length).1 40 y →
      ¬ InRange (x.tup (css.length + 1)).1 24 y → d'.get? y = d.get? y)
    (h : Data x bs css hV hT d) : Data x bs css hV hT d' := by
  obtain ⟨h1, h2⟩ := h
  have a1 := G.hq.1
  have a2 := G.hp.1
  have a3 := G.hr
  have hin : ∀ y, InRegions (hV ++ hT) y → d'.get? y = d.get? y := fun y hy ↦
    hd y (inRegions_append.mpr (.inl hy)) (hs.heap y hy).1 (hs.heap y hy).2
  refine ⟨h1.move (fun _ _ _ _ _ _ h hs hx ↦ h.move hs hx) (fun j hj ↦ ?_) fun y hy ↦
      hin y (inRegions_append.mpr (.inl hy)),
    h2.move tupE_movable (fun j hj ↦ ?_) fun y hy ↦ hin y (inRegions_append.mpr (.inr hy))⟩
  · obtain ⟨s1, s2, s3⟩ := hs.q j (by omega) (.inl hj)
    exact hd _ (inRegions_append.mpr (.inr s1)) s2 s3
  · have e : off x.p (24 * (x.n - css.length)) + BitVec.ofNat 64 j =
        x.p + BitVec.ofNat 64 (24 * (x.n - css.length) + j) := by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e]
    obtain ⟨s1, s2, s3⟩ := hs.p (24 * (x.n - css.length) + j) (by omega) (.inr (by omega))
    exact hd _ (inRegions_append.mpr (.inr s1)) s2 s3

/-! ## The tables' tuples -/

mutual

theorem offOk_of_B {base : Nat} : ∀ c : Coord, offB base c = true → OffOk base c
  | .col i, h => by simpa only [offB, OffOk, decide_eq_true_eq] using h
  | .scaled i _, h => by simpa only [offB, OffOk, decide_eq_true_eq] using h
  | .prod i j _, h => by simpa only [offB, OffOk, Bool.and_eq_true, decide_eq_true_eq] using h
  | .sum cs, h => by
    simp only [offB] at h
    simp only [OffOk]
    exact offsOk_of_B cs h
  | .const _, _ => by simp only [OffOk]
  | .index, _ => by simp only [OffOk]
  | .pub _, _ => by simp only [OffOk]

theorem offsOk_of_B {base : Nat} : ∀ cs : List Coord, offsB base cs = true → OffsOk base cs
  | [], _ => by simp only [OffsOk]
  | c :: cs, h => by
    simp only [offsB, Bool.and_eq_true] at h
    simp only [OffsOk]
    exact ⟨offOk_of_B c h.1, offsOk_of_B cs h.2⟩

end

theorem flushes_off : ((List.range 6).all fun t ↦
    ((flushesRs.getD t ([], [])).1 ++ (flushesRs.getD t ([], [])).2).all
      (offsB (globalColumnBases.getD t 0))) = true := by
  decide +kernel

/-- **The tuples of the tables** are in range from their table's base, and low. -/
theorem tuple_ok {t : Nat} (ht : t < 6)
    (hcss : css = (flushesRs.getD t ([], [])).1 ∨ css = (flushesRs.getD t ([], [])).2) {cs : List Coord}
    (h : cs ∈ css) :
    OffsOk (globalColumnBases.getD t 0) cs ∧ coordsHeight cs ≤ 2 := by
  have hm : cs ∈ (flushesRs.getD t ([], [])).1 ++ (flushesRs.getD t ([], [])).2 := by
    rcases hcss with rfl | rfl
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ h
  refine ⟨offsOk_of_B _ (List.all_eq_true.mp (List.all_eq_true.mp flushes_off t (List.mem_range.mpr ht)) cs hm),
    coordsHeight_le fun c hc ↦ ?_⟩
  by_cases hl : t < flushesRs.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some] at hm
    exact flushesRs_low _ (List.getElem_mem hl) cs hm c hc
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hm
    exact nomatch hm

end

end ProverAsm.Bus.X64.LayoutOf.Tail.Extend
