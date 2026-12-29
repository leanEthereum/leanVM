module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.PkStep
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.WalksP2

/-!
# `quicksort`'s first partition: the scan's loads and stores

A word `x` goes to the left part's end, the scratch's word `|left|`, when it is below the pivot,
else just below the right part, the word `n - 1 - |right|` (`slot`); `parts_store` is the scratch
after the store. `a0_step`, `b0_step`: the scan's next words are indices of `sizes` (their bounds
checks' panics refuted), with their sizes' addresses and the pivot's (`a1`, `b1`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

theorem frameCut_a1 : FrameCut a1 := ⟨rfl, fun q hq => by simpa [a1, scanCut] using hq⟩
theorem frameCut_b1 : FrameCut b1 := ⟨rfl, fun q hq => by simpa [b1, scanCut] using hq⟩
theorem frameCut_q5 : FrameCut q5 := ⟨rfl, fun q hq => by simpa [q5, scanCut] using hq⟩

/-- The scratch's word that the scan stores `x` to, after the words `ys`. -/
def slot (q : Nat → Bool) (n : Nat) (ys : List Nat) (x : Nat) : Nat :=
  if q x then (ys.filter q).length else n - 1 - (ys.filter fun y => !q y).length

/-- After the bounds check of a partition's unrolled loop's first word, with the side `q`: the four
words (ghost 35 the first), their sizes' addresses and the pivot's (ghosts 36 to 40). -/
def PA1W [Kraken.Labels] (q : Nat → Bool) (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp i t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PA0W q L ℓ m0 sizes xs A cur B e c sp pp i t g d ∧ g 35 = BitVec.ofNat 64 (cur.getD i 0) ∧
    g 36 = szA sp (cur.getD i 0) ∧ g 37 = szA sp (cur.getD (i + 1) 0) ∧
    g 38 = szA sp (cur.getD (i + 2) 0) ∧ g 39 = szA sp (cur.getD (i + 3) 0) ∧
    g 40 = szA sp (cur.getD pp 0)

/-- After a partition's single-word loop's bounds check, with the side `q`: the word (ghost 35), its
size's address and the pivot's (ghosts 36, 40). -/
def PB1W [Kraken.Labels] (q : Nat → Bool) (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp i t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB0W q L ℓ m0 sizes xs A cur B e c sp pp i t g d ∧ g 35 = BitVec.ofNat 64 (cur.getD i 0) ∧
    g 36 = szA sp (cur.getD i 0) ∧ g 40 = szA sp (cur.getD pp 0)

/-- After the bounds check of the unrolled loop's first word (`a1`). -/
abbrev PA1 [Kraken.Labels] (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp i t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PA1W (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t g d

/-- After the single-word loop's bounds check (`b1`). -/
abbrev PB1 [Kraken.Labels] (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp i t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB1W (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t g d

/-- At the single-word loop's store (`q5`): the scan's facts after `i` words with RCX one word lower
(ghost 31); the word (ghost 35), its side (ghost 55, `is_less(word, pivot)`), the store's base (ghost
54, the scratch or RCX) and its slot (ghost 57). -/
def PQ5W [Kraken.Labels] (q : Nat → Bool) (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp i t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LF L ℓ m0 sizes xs A cur B e c g d ∧ 1 ≤ ℓ ∧ Piv cur pp g ∧
    g 28 = BitVec.ofNat 64 (cur.getD pp 0) ∧ g 43 = sp ∧ g 44 = BitVec.ofNat 64 sizes.length ∧
    g 30 = g 22 + BitVec.ofNat 64 (8 * i) ∧
    g 31 = reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - (i + 1))) ∧
    g 32 = BitVec.ofNat 64 ((cur.take i).filter q).length ∧
    g 34 = BitVec.ofNat 64 t ∧ i < t ∧ (t = pp ∨ t = cur.length ∧ pp < i) ∧
    Parts m0 q cur.length (cur.take i) d ∧ g 33 = g 22 + BitVec.ofNat 64 (8 * t) ∧
    g 35 = BitVec.ofNat 64 (cur.getD i 0) ∧ g 36 = szA sp (cur.getD i 0) ∧
    g 40 = szA sp (cur.getD pp 0) ∧ g 55 = Sort4.bitv (q (cur.getD i 0)) ∧
    g 57 = reg m0 .rdx + BitVec.ofNat 64 (8 * slot q cur.length (cur.take i) (cur.getD i 0))

/-- At the first partition's single-word loop's store (`q5`). -/
abbrev PQ5 [Kraken.Labels] (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp i t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PQ5W (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t g d

/-- A word of `cur` read from a region at `cur`'s word `i`, at the offset of word `i + j`. -/
theorem load_cur [Kraken.Labels] {E : Env} {r n : Nat} {v : BitVec 64} {cur : List Nat} {i j : Nat}
    (hr : E.regions[r]? = some (v + BitVec.ofNat 64 (8 * i), n)) (hv : UsizesAt E.mem0 v cur)
    (hj : i + j < cur.length) : E.load r (8 * j) 8 = BitVec.ofNat 64 (cur.getD (i + j) 0) := by
  have hu := hv.2 (i + j) hj
  rw [List.getElem_eq_getD 0, off, Nat.mul_add, ← addr_add] at hu
  exact Coarsen.load_usize hr hu

/-- The ghosts the scan's facts read. -/
abbrev scanJ : List Nat := lfJ ++ [28, 30, 31, 32, 33, 34, 43, 44]

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **The scan's facts at other ghosts** that agree on `scanJ`. -/
theorem ScanW.ghosts {q : Nat → Bool} {ℓ pp i t : Nat} {A cur B : List Nat} {g g' : Nat → BitVec 64}
    {d : MachineData} (h : ScanW q L ℓ m0 sizes xs A cur B e c sp pp i t g d)
    (f : ∀ j, j ∈ scanJ → g' j = g j) : ScanW q L ℓ m0 sizes xs A cur B e c sp pp i t g' d := by
  obtain ⟨hlf, hℓ0, hpv, e28, e43, e44, e30, e31, e32, e34, rest⟩ := h
  have fl : ∀ j, j ∈ lfJ → g' j = g j := fun j hj => f j (List.mem_append_left _ hj)
  exact ⟨hlf.ghosts fl, hℓ0, hpv.ghosts fl, by rw [f 28 (by decide)]; exact e28,
    by rw [f 43 (by decide)]; exact e43, by rw [f 44 (by decide)]; exact e44,
    by rw [f 30 (by decide), f 22 (by decide)]; exact e30, by rw [f 31 (by decide)]; exact e31,
    by rw [f 32 (by decide)]; exact e32, by rw [f 34 (by decide)]; exact e34, rest⟩

/-- **The scratch's parts across a change of memory** that keeps the scratch. -/
theorem Parts.keepS (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {q : Nat → Bool} {n : Nat}
    {ys : List Nat} {d d' : MachineData} (h : Parts m0 q n ys d) (hys : ys.length ≤ n)
    (hn : n ≤ (reg m0 .rcx).toNat)
    (hk : ∀ a, InRange (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) a → d'.dmem.get? a = d.dmem.get? a) :
    Parts m0 q n ys d' := by
  have hlr := List.length_eq_length_filter_add (l := ys) q
  have hrl : (ys.filter fun y => !q y).reverse.length = (ys.filter fun y => !q y).length :=
    List.length_reverse
  exact ⟨StackOffsets.UsizesAt.of_eq h.1 fun i hi =>
      hk _ (piece_s hpre (o := 0) (m := (ys.filter q).length) (by omega) hi),
    StackOffsets.UsizesAt.of_eq h.2 fun i hi =>
      hk _ (piece_s hpre (o := n - (ys.filter fun y => !q y).length)
        (m := (ys.filter fun y => !q y).reverse.length) (by omega) hi)⟩

/-- **The scratch's parts across a change of memory** that keeps `v` and the scratch. -/
theorem Parts.keep (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {q : Nat → Bool} {n : Nat}
    {ys : List Nat} {d d' : MachineData} (h : Parts m0 q n ys d) (hys : ys.length ≤ n)
    (hn : n ≤ (reg m0 .rcx).toNat) (hk : ∀ a, VS m0 a → d'.dmem.get? a = d.dmem.get? a) :
    Parts m0 q n ys d' :=
  h.keepS hpre hys hn fun a ha => hk a (.inr ha)

/-- **The scan's facts across a change of memory** that keeps `v` and the scratch. -/
theorem ScanW.keep (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {q : Nat → Bool} {ℓ pp i t : Nat}
    {A cur B : List Nat} {g : Nat → BitVec 64} {d d' : MachineData}
    (h : ScanW q L ℓ m0 sizes xs A cur B e c sp pp i t g d)
    (hk : ∀ a, VS m0 a → d'.dmem.get? a = d.dmem.get? a) :
    ScanW q L ℓ m0 sizes xs A cur B e c sp pp i t g d' := by
  obtain ⟨hlf, hℓ0, hpv, e28, e43, e44, e30, e31, e32, e34, hit, ht, hp⟩ := h
  have hperm := hlf.2.1.2.2.2.1
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have := (pre_parts hpre).2.2.2.2.2.2.1
  exact ⟨hlf.keep hpre hk, hℓ0, hpv, e28, e43, e44, e30, e31, e32, e34, hit, ht,
    hp.keep hpre (by simp) (by omega) hk⟩

/-! ## The scratch's parts across a store -/

/-- **The scan's store**: the parts after `ys ++ [x]`, from the parts after `ys` and `x` at its
slot, the leaf having changed only the slot and the frame. -/
theorem parts_store (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S)
    {d d' : MachineData} {R : BitVec 64 → Prop} (hso : SameOutside d.dmem d'.dmem R)
    {q : Nat → Bool} {n : Nat} {ys : List Nat} {x : Nat} (hn : n ≤ (reg m0 .rcx).toNat)
    (hys : ys.length < n) (hp : Parts m0 q n ys d)
    (hR : ∀ a, R a → InRange (reg m0 .rdx + BitVec.ofNat 64 (8 * slot q n ys x)) 8 a ∨ FrameByte m0 a)
    (hv : UsizeAt d'.dmem (reg m0 .rdx + BitVec.ofNat 64 (8 * slot q n ys x)) x) :
    Parts m0 q n (ys ++ [x]) d' := by
  have hnw := (s_region hpre).1.1
  unfold NoWrap at hnw
  have hlr := List.length_eq_length_filter_add (l := ys) q
  obtain ⟨hl, hr⟩ := hp
  unfold slot at hR hv
  have hrl : (ys.filter fun y => !q y).reverse.length = (ys.filter fun y => !q y).length :=
    List.length_reverse
  by_cases hx : q x
  · simp only [hx, ↓reduceIte] at hR hv
    have hr' := piece_keep' hpre hso hR hS hr (by omega) (by omega) (.inl (by omega))
    refine ⟨?_, by simpa [Parts, List.filter_append, hx] using hr'⟩
    rw [List.filter_append, List.filter_singleton, hx, Bool.cond_true]
    refine UsizesAt.append (piece_keep' hpre hso hR hS hl (by omega) (by omega) (.inr (by omega)))
      (usizes_one ?_ (by rwa [Nat.mul_zero, BitVec.add_zero])) ?_ <;> unfold NoWrap <;>
      simp only [Nat.mul_zero, BitVec.add_zero, List.length_append, List.length_singleton]
    · rw [toNat_add_ofNat _ _ (by omega)]; omega
    · omega
  · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hR hv
    have hl' := piece_keep' hpre hso hR hS hl (by omega) (by omega) (.inr (by omega))
    refine ⟨by simpa [Parts, List.filter_append, hx] using hl', ?_⟩
    rw [List.filter_append, List.filter_singleton, show (!q x) = true by simpa using hx, Bool.cond_true,
      List.reverse_append, List.reverse_singleton, List.length_append, List.length_singleton]
    have hr' := piece_keep' hpre hso hR hS hr (by omega) (by omega) (.inl (by omega))
    refine UsizesAt.append (usizes_one ?_ (by rwa [show n - ((ys.filter fun y => !q y).length + 1) =
      n - 1 - (ys.filter fun y => !q y).length by omega])) ?_ ?_
    · unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · rw [List.length_singleton, addr_add, show 8 * (n - ((ys.filter fun y => !q y).length + 1)) + 8 * 1 =
        8 * (n - (ys.filter fun y => !q y).length) by omega]
      exact hr'
    · unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]
      simp only [List.length_append, List.length_singleton, List.length_reverse]; omega

/-! ## The bounds checks -/

/-- **`a1`'s regions**: the scan's four words, their sizes' words and the pivot's, read only. -/
theorem a1_regs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64}
    {A cur B : List Nat} (hperm : (A ++ cur ++ B).Perm xs) (hclo : Clo m0 e c g)
    (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128)
    (e22 : g 22 = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length)) {i pp : Nat}
    (e30 : g 30 = g 22 + BitVec.ofNat 64 (8 * i)) (hi : i + 4 ≤ cur.length) (hpp : pp < cur.length)
    (e36 : g 36 = szA sp (cur.getD i 0)) (e37 : g 37 = szA sp (cur.getD (i + 1) 0))
    (e38 : g 38 = szA sp (cur.getD (i + 2) 0)) (e39 : g 39 = szA sp (cur.getD (i + 3) 0))
    (e40 : g 40 = szA sp (cur.getD pp 0)) : RegsOk σ S m0 a1 g ∧ BornApart a1 g := by
  have hw : ∀ j < cur.length, cur.getD j 0 < sizes.length := fun j hj =>
    (cur_word hpre hperm (getD_mem hj)).1
  refine regs_of hpre hclo e17 rfl (by decide) (by decide) (fun r hr b n hbr => ?_)
    (fun r r2 b b2 n n2 hlt hr hr2 _ _ => ?_)
  · match r, hbr with
    | 5, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk σ S m0 a1 5 (g 30) (8 * 4)
      rw [e30, e22]
      exact cur_born hpre hperm (m := 4) (by decide) (by decide) (by decide) hi
    | 6, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e36]; exact size_regionOk hpre (by decide) (by decide) (hw _ (by omega))
    | 7, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e37]; exact size_regionOk hpre (by decide) (by decide) (hw _ (by omega))
    | 8, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e38]; exact size_regionOk hpre (by decide) (by decide) (hw _ (by omega))
    | 9, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e39]; exact size_regionOk hpre (by decide) (by decide) (hw _ (by omega))
    | 10, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e40]; exact size_regionOk hpre (by decide) (by decide) (hw _ hpp)
    | r + 11, hbr => cases hbr
  · simp only [a1, scanCut, List.mem_cons, List.not_mem_nil, or_false] at hr hr2
    omega

/-- **`b1`'s regions**: the scan's word, its size's word and the pivot's, read only. -/
theorem b1_regs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64}
    {A cur B : List Nat} (hperm : (A ++ cur ++ B).Perm xs) (hclo : Clo m0 e c g)
    (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128)
    (e22 : g 22 = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length)) {i pp : Nat}
    (e30 : g 30 = g 22 + BitVec.ofNat 64 (8 * i)) (hi : i < cur.length) (hpp : pp < cur.length)
    (e36 : g 36 = szA sp (cur.getD i 0)) (e40 : g 40 = szA sp (cur.getD pp 0)) :
    RegsOk σ S m0 b1 g ∧ BornApart b1 g := by
  have hw : ∀ j < cur.length, cur.getD j 0 < sizes.length := fun j hj =>
    (cur_word hpre hperm (getD_mem hj)).1
  refine regs_of hpre hclo e17 rfl (by decide) (by decide) (fun r hr b n hbr => ?_)
    (fun r r2 b b2 n n2 hlt hr hr2 _ _ => ?_)
  · match r, hbr with
    | 5, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk σ S m0 b1 5 (g 30) (8 * 1)
      rw [e30, e22]
      exact cur_born hpre hperm (m := 1) (by decide) (by decide) (by decide) (by omega)
    | 6, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e36]; exact size_regionOk hpre (by decide) (by decide) (hw _ hi)
    | 7, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e40]; exact size_regionOk hpre (by decide) (by decide) (hw _ hpp)
    | r + 8, hbr => cases hbr
  · simp only [b1, scanCut, List.mem_cons, List.not_mem_nil, or_false] at hr hr2
    omega

omit [Host] in
/-- A size's address from `sizes`' pointer (ghost 43) and an index. -/
theorem ev_sizeAt [Kraken.Labels] {E : Env} {x : Sym} {sp : BitVec 64} {y : Nat} (h43 : E.vars 43 = sp)
    (hx : x.eval E = BitVec.ofNat 64 y) : (sizeAt x).eval E = szA sp y := by
  rw [sizeAt, ev_add, mul8, ev_mulLit hx, BitVec.ofNat_mul]
  exact congrArg (· + _) h43

/-- **The unrolled loop's first bounds check**: the word `cur[i]` an index of `sizes`; the four
words' sizes' addresses and the pivot's (`a1`). -/
theorem a0_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp i t : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) a0
      (Pq rt σ S m0 a0 (PA0 L ℓ m0 sizes xs A cur B e c sp pp i t)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) a1
        (Pq rt σ S m0 a1 (PA1 L ℓ m0 sizes xs A cur B e c sp pp i t)) g st (rtRel σ.own)) ∨ Stp st) st := by
  obtain ⟨-, -, hreg, -, hP⟩ := hA.p
  obtain ⟨⟨hlf, -, hpv, -, e43, e44, e30, -⟩, -, hi4⟩ := _root_.id hP
  have ht : t ≤ cur.length := by
    have := hpv.1
    rcases hP.1.2.2.2.2.2.2.2.2.2.2.2.1 with h | ⟨h, -⟩ <;> omega
  obtain ⟨hclo, ⟨e22, -, hv, hperm, -⟩, -⟩ := _root_.id hlf
  set E := a0.envAt k g st.data with hE
  have hvc : UsizesAt st.data.dmem (g 22) cur := by
    rw [e22]; exact (UsizesAt.split (UsizesAt.split hv).1).2
  have hr5 : E.regions[5]? = some (g 22 + BitVec.ofNat 64 (8 * i), 32) := by rw [← e30]; rfl
  have Lj : ∀ j, j < 4 → E.load 5 (8 * j) 8 = BitVec.ofNat 64 (cur.getD (i + j) 0) :=
    fun j hj => load_cur hr5 hvc (by omega)
  have hw := cur_word hpre hperm (getD_mem (show i + 0 < cur.length by omega))
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wA0 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `cur[i]`'s bounds check: refuted
    refine (panic_false hc.1 ?_).elim
    show (E.load 5 (8 * 0) 8).toNat < (g 44).toNat
    rw [Lj 0 (by decide), e44, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw.2,
      Nat.mod_eq_of_lt (slen_lt hpre)]
    exact hw.1
  · -- the four words' sizes (`a1`)
    have hk' := keeps_leaf hpre hS hA frameCut_a0 hreg.bornVS hm (ww_of_edgeOkF okA0A1).1
    have e17' := e17_edge hA okA0A1
    set g' := gOf σA0A1 E with hg'
    have f : ∀ j, j ∈ scanJ → g' j = g j := fix_of (by decide)
    have h43 : E.vars 43 = sp := e43
    have hsz : ∀ j, j < 4 → (Sym.load 5 (8 * j) 8).eval E = BitVec.ofNat 64 (cur.getD (i + j) 0) :=
      Lj
    have e28 : (Sym.var 28).eval E = BitVec.ofNat 64 (cur.getD pp 0) := hP.1.2.2.2.1
    have hP' : PA1 L ℓ m0 sizes xs A cur B e c sp pp i t g' st'.data :=
      ⟨⟨(hP.1.keep hpre fun a ha => frame_kept hpre hS hA frameCut_a0 hm wrA0 (a := a) ha).ghosts f,
        by rw [f 33 (by decide), f 22 (by decide)]; exact hP.2.1, hi4⟩,
        hsz 0 (by decide), ev_sizeAt h43 (hsz 0 (by decide)), ev_sizeAt h43 (hsz 1 (by decide)),
        ev_sizeAt h43 (hsz 2 (by decide)), ev_sizeAt h43 (hsz 3 (by decide)), ev_sizeAt h43 e28⟩
    obtain ⟨hreg', hba'⟩ := a1_regs hpre hperm hP'.1.1.1.1 e17' (by rw [f 22 (by decide)]; exact e22)
      hP'.1.1.2.2.2.2.2.2.1 (by omega) hpv.1 hP'.2.2.1 hP'.2.2.2.1 hP'.2.2.2.2.1 hP'.2.2.2.2.2.1
      hP'.2.2.2.2.2.2
    refine .done _ (.inl ⟨g', next_at hpre hS hA frameCut_a0 frameCut_a1 (by decide) hm hpc okA0A1
      hreg' hba' (fun q hq => ?_) (fun q hq => by cases hq) hP'⟩)
    set E' := a1.envAt k g' st'.data
    have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
    have hvc' : UsizesAt st'.data.dmem (g' 22) cur := by
      rw [hP'.1.1.1.2.1.1]; exact (UsizesAt.split (UsizesAt.split hP'.1.1.1.2.1.2.2.1).1).2
    have hr5' : E'.regions[5]? = some (g' 22 + BitVec.ofNat 64 (8 * i), 32) := by
      rw [← hP'.1.1.2.2.2.2.2.2.1]; rfl
    have h43' : E'.vars 43 = sp := hP'.1.1.2.2.2.2.1
    change q ∈ clos2 ++ _ at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact clos2_al hpre (B := a1) rfl e17' hP'.1.1.1.1 hk' q hq
    simp only [szAl, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact al_var (B' := a1) (r := 5) 32 rfl
    · rw [base_of (B := a1) (r := 6) (j := 36) (n := 8) rfl, z0, BitVec.add_zero]
      exact (ev_sizeAt (x := .var 35) h43' hP'.2.1).trans hP'.2.2.1.symm
    · rw [base_of (B := a1) (r := 7) (j := 37) (n := 8) rfl, z0, BitVec.add_zero]
      exact (ev_sizeAt (x := .load 5 (8 * 1) 8) h43' (load_cur (j := 1) hr5' hvc' (by omega))).trans hP'.2.2.2.1.symm
    · rw [base_of (B := a1) (r := 8) (j := 38) (n := 8) rfl, z0, BitVec.add_zero]
      exact (ev_sizeAt (x := .load 5 (8 * 2) 8) h43' (load_cur (j := 2) hr5' hvc' (by omega))).trans hP'.2.2.2.2.1.symm
    · rw [base_of (B := a1) (r := 9) (j := 39) (n := 8) rfl, z0, BitVec.add_zero]
      exact (ev_sizeAt (x := .load 5 (8 * 3) 8) h43' (load_cur (j := 3) hr5' hvc' (by omega))).trans
        hP'.2.2.2.2.2.1.symm
    · rw [base_of (B := a1) (r := 10) (j := 40) (n := 8) rfl, z0, BitVec.add_zero]
      exact (ev_sizeAt (x := .var 28) h43' hP'.1.1.2.2.2.1).trans hP'.2.2.2.2.2.2.symm

/-- **The single-word loop's bounds check**: the word `cur[i]` an index of `sizes`; its size's
address and the pivot's (`b1`). -/
theorem b0_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp i t : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) b0
      (Pq rt σ S m0 b0 (PB0 L ℓ m0 sizes xs A cur B e c sp pp i t)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) b1
        (Pq rt σ S m0 b1 (PB1 L ℓ m0 sizes xs A cur B e c sp pp i t)) g st (rtRel σ.own)) ∨ Stp st) st := by
  obtain ⟨-, -, hreg, -, hP⟩ := hA.p
  obtain ⟨⟨hlf, -, hpv, -, e43, e44, e30, -⟩, -, hit⟩ := _root_.id hP
  have ht : t ≤ cur.length := by
    have := hpv.1
    rcases hP.1.2.2.2.2.2.2.2.2.2.2.2.1 with h | ⟨h, -⟩ <;> omega
  obtain ⟨hclo, ⟨e22, -, hv, hperm, -⟩, -⟩ := _root_.id hlf
  set E := b0.envAt k g st.data with hE
  have hvc : UsizesAt st.data.dmem (g 22) cur := by
    rw [e22]; exact (UsizesAt.split (UsizesAt.split hv).1).2
  have hr5 : E.regions[5]? = some (g 22 + BitVec.ofNat 64 (8 * i), 8) := by rw [← e30]; rfl
  have L0 : E.load 5 (8 * 0) 8 = BitVec.ofNat 64 (cur.getD (i + 0) 0) := load_cur hr5 hvc (by omega)
  have hw := cur_word hpre hperm (getD_mem (show i + 0 < cur.length by omega))
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wB0 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `cur[i]`'s bounds check: refuted
    refine (panic_false hc.1 ?_).elim
    show (E.load 5 (8 * 0) 8).toNat < (g 44).toNat
    rw [L0, e44, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw.2,
      Nat.mod_eq_of_lt (slen_lt hpre)]
    exact hw.1
  · -- its size (`b1`)
    have hk' := keeps_leaf hpre hS hA frameCut_b0 hreg.bornVS hm (ww_of_edgeOkF okB0B1).1
    have e17' := e17_edge hA okB0B1
    set g' := gOf σB0B1 E with hg'
    have f : ∀ j, j ∈ scanJ → g' j = g j := fix_of (by decide)
    have h43 : E.vars 43 = sp := e43
    have e28 : (Sym.var 28).eval E = BitVec.ofNat 64 (cur.getD pp 0) := hP.1.2.2.2.1
    have hP' : PB1 L ℓ m0 sizes xs A cur B e c sp pp i t g' st'.data :=
      ⟨⟨(hP.1.keep hpre fun a ha => frame_kept hpre hS hA frameCut_b0 hm wrB0 (a := a) ha).ghosts f,
        by rw [f 33 (by decide), f 22 (by decide)]; exact hP.2.1, hit⟩,
        L0, ev_sizeAt h43 L0, ev_sizeAt h43 e28⟩
    obtain ⟨hreg', hba'⟩ := b1_regs hpre hperm hP'.1.1.1.1 e17' (by rw [f 22 (by decide)]; exact e22)
      hP'.1.1.2.2.2.2.2.2.1 (by omega) hpv.1 hP'.2.2.1 hP'.2.2.2
    refine .done _ (.inl ⟨g', next_at hpre hS hA frameCut_b0 frameCut_b1 (by decide) hm hpc okB0B1
      hreg' hba' (fun q hq => ?_) (fun q hq => by cases hq) hP'⟩)
    set E' := b1.envAt k g' st'.data
    have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
    have h43' : E'.vars 43 = sp := hP'.1.1.2.2.2.2.1
    change q ∈ clos2 ++ _ at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact clos2_al hpre (B := b1) rfl e17' hP'.1.1.1.1 hk' q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact al_var (B' := b1) (r := 5) 8 rfl
    · rw [base_of (B := b1) (r := 6) (j := 36) (n := 8) rfl, z0, BitVec.add_zero]
      exact (ev_sizeAt (x := .var 35) h43' hP'.2.1).trans hP'.2.2.1.symm
    · rw [base_of (B := b1) (r := 7) (j := 40) (n := 8) rfl, z0, BitVec.add_zero]
      exact (ev_sizeAt (x := .var 28) h43' hP'.1.1.2.2.2.1).trans hP'.2.2.2.symm

/-! ## The single-word loop's side -/

/-- **`q5`'s regions**: the scan's word, its size's word and the pivot's (read only), its slot. -/
theorem q5_regs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64}
    {A cur B : List Nat} (hperm : (A ++ cur ++ B).Perm xs) (hclo : Clo m0 e c g)
    (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128)
    (e22 : g 22 = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length)) {i pp j : Nat}
    (e30 : g 30 = g 22 + BitVec.ofNat 64 (8 * i)) (hi : i < cur.length) (hpp : pp < cur.length)
    (e36 : g 36 = szA sp (cur.getD i 0)) (e40 : g 40 = szA sp (cur.getD pp 0))
    (e57 : g 57 = reg m0 .rdx + BitVec.ofNat 64 (8 * j)) (hj : j < cur.length) :
    RegsOk σ S m0 q5 g ∧ BornApart q5 g := by
  obtain ⟨-, -, -, -, -, -, hk, -⟩ := pre_parts hpre
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hw : ∀ j < cur.length, cur.getD j 0 < sizes.length := fun j hj =>
    (cur_word hpre hperm (getD_mem hj)).1
  refine regs_of hpre hclo e17 rfl (by decide) (by decide) (fun r hr b n hbr => ?_)
    (fun r r2 b b2 n n2 hlt hr hr2 hb hb2 => ?_)
  · match r, hbr with
    | 5, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk σ S m0 q5 5 (g 30) (8 * 1)
      rw [e30, e22]
      exact cur_born hpre hperm (m := 1) (by decide) (by decide) (by decide) (by omega)
    | 6, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e36]; exact size_regionOk hpre (by decide) (by decide) (hw _ hi)
    | 7, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e40]; exact size_regionOk hpre (by decide) (by decide) (hw _ hpp)
    | 8, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk σ S m0 q5 8 (g 57) (8 * 1)
      rw [e57]
      exact s_born hpre (by decide) (by decide) (by decide) (by omega)
    | r + 9, hbr => cases hbr
  · simp only [q5, scanCut, List.mem_cons, List.not_mem_nil, or_false] at hr hr2
    obtain ⟨rfl, rfl⟩ : r = 5 ∧ r2 = 8 := by omega
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2).symm
    show Apart (g 30) (8 * 1) (g 57) (8 * 1)
    rw [e30, e22, e57, cur_addr]
    exact vs_apart hpre (by omega) (by omega) (by decide) (by decide)

omit [Host] in
/-- `-8 + (b + 8 (y + 1)) = b + 8 y`. -/
theorem sub8 (b : BitVec 64) (y : Nat) :
    BitVec.ofNat 64 18446744073709551608 + (b + BitVec.ofNat 64 (8 * (y + 1))) =
      b + BitVec.ofNat 64 (8 * y) := by
  rw [Nat.mul_succ, ← addr_add, BitVec.add_comm, BitVec.add_assoc,
    show BitVec.ofNat 64 8 + BitVec.ofNat 64 18446744073709551608 = 0#64 by decide, BitVec.add_zero]

omit [Host] in
/-- `b + 8 (y + 1) - 8 = b + 8 y`. -/
theorem sub8' (b : BitVec 64) (y : Nat) :
    b + BitVec.ofNat 64 (8 * (y + 1)) + BitVec.ofNat 64 18446744073709551608 =
      b + BitVec.ofNat 64 (8 * y) := by
  rw [BitVec.add_comm]; exact sub8 b y

/-- **The single-word loop's side**: `is_less(word, pivot)`, the store's base and slot (`q5`). -/
theorem b1_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp i t : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) b1
      (Pq rt σ S m0 b1 (PB1 L ℓ m0 sizes xs A cur B e c sp pp i t)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) q5
        (Pq rt σ S m0 q5 (PQ5 L ℓ m0 sizes xs A cur B e c sp pp i t)) g st (rtRel σ.own)) ∨ Stp st) st := by
  obtain ⟨-, -, hreg, -, hP⟩ := hA.p
  obtain ⟨⟨⟨hlf, hℓ0, hpv, e28, e43, e44, e30, e31, e32, e34, -, ht, hparts⟩, e33, hit⟩, e35, e36, e40⟩ :=
    _root_.id hP
  have htn : t ≤ cur.length := by have := hpv.1; rcases ht with h | ⟨h, -⟩ <;> omega
  obtain ⟨hclo, ⟨e22, -, -, hperm, -⟩, -⟩ := _root_.id hlf
  have hkeep := keeps_at hpre hS hA frameCut_b1
  set E := b1.envAt k g st.data with hE
  set q := qP sizes cur pp
  set x := cur.getD i 0
  have hwx := cur_word hpre hperm (getD_mem (show i < cur.length by omega))
  have hwp := cur_word hpre hperm (getD_mem hpv.1)
  have L6 : E.load 6 0 8 = BitVec.ofNat 64 (sizes.getD x 0) :=
    load_size' hpre (show E.regions[6]? = some (szA sp x, 8) by rw [← e36]; rfl) hkeep hwx.1
  have L7 : E.load 7 0 8 = BitVec.ofNat 64 (sizes.getD (cur.getD pp 0) 0) :=
    load_size' hpre (show E.regions[7]? = some (szA sp (cur.getD pp 0), 8) by rw [← e40]; rfl)
      hkeep hwp.1
  have hless : Sort4.isLessV ((Sym.load 7 0 8).eval E) ((Sym.load 6 0 8).eval E) ((Sym.var 35).eval E)
      ((Sym.var 28).eval E) = q x := by
    rw [show (Sym.load 7 0 8).eval E = E.load 7 0 8 from rfl,
      show (Sym.load 6 0 8).eval E = E.load 6 0 8 from rfl, L6, L7,
      show (Sym.var 35).eval E = g 35 from rfl, show (Sym.var 28).eval E = g 28 from rfl, e35, e28,
      isLessV_key sizes hwx.2 hwp.2 (size_lt hpre _) (size_lt hpre _)]
    rfl
  have hlr := List.length_eq_length_filter_add (l := cur.take i) q
  rw [List.length_take, Nat.min_eq_left (by omega)] at hlr
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wB1 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk' := keeps_leaf hpre hS hA frameCut_b1 hreg.bornVS hm (ww_of_edgeOkF okB1Q5).1
  have e17' := e17_edge hA okB1Q5
  set g' := gOf σB1Q5 E with hg'
  have f : ∀ j, j ∈ lfJ ++ [28, 30, 32, 33, 34, 35, 36, 40, 43, 44] → g' j = g j := fix_of (by decide)
  have fl : ∀ j, j ∈ lfJ → g' j = g j := fun j hj => f j (List.mem_append_left _ hj)
  have e31' : g' 31 = reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - (i + 1))) := by
    show BitVec.ofNat 64 18446744073709551608 + g 31 = _
    rw [e31, show cur.length - i = cur.length - (i + 1) + 1 by omega]
    exact sub8 _ _
  have e55' : g' 55 = Sort4.bitv (q x) := by
    show (Sort4.lessBit (.load 7 0 8) (.load 6 0 8) (.var 35) (.var 28)).eval E = _
    rw [Sort4.eval_lessBit, hless]
  have e57' : g' 57 = reg m0 .rdx + BitVec.ofNat 64 (8 * slot q cur.length (cur.take i) x) := by
    show (add64 (Sym.ite (lessId (.load 7 0 8) (.load 6 0 8) (.var 35) (.var 28)) (.var 3)
      (add64 (.lit 18446744073709551608) (.var 31))) (.bin .mul .W64 (.var 32) (.lit 8))).eval E = _
    rw [ev_add, ev_mulLit (a := .var 32) (show (Sym.var 32).eval E = _ from e32)]
    show (if (lessId (.load 7 0 8) (.load 6 0 8) (.var 35) (.var 28)).eval E then g 3 else
      BitVec.ofNat 64 18446744073709551608 + g 31) + _ = _
    rw [lessId_eval, hless, show g 3 = reg m0 .rdx from hA.fixed.regs .rdx, slot]
    by_cases hq : q x
    · simp only [hq, ↓reduceIte]; rw [Nat.mul_comm]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      rw [e31, show cur.length - i = cur.length - (i + 1) + 1 by omega, sub8, addr_add]
      congr 2
      omega
  have hP' : PQ5 L ℓ m0 sizes xs A cur B e c sp pp i t g' st'.data := by
    have hfr : ∀ a, VS m0 a → st'.data.dmem.get? a = st.data.dmem.get? a := fun a ha =>
      frame_kept hpre hS hA frameCut_b1 hm wrB1 (a := a) ha
    have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
    simp only [List.length_append] at hlen
    have := (pre_parts hpre).2.2.2.2.2.2.1
    refine ⟨(hlf.keep hpre hfr).ghosts fl, hℓ0, hpv.ghosts fl, ?_, ?_, ?_, ?_, e31', ?_, ?_,
      by omega, ht, hparts.keep hpre (by simp) (by omega) hfr, ?_, ?_, ?_, ?_, e55', e57'⟩ <;>
      rw [f _ (by decide)]
    exacts [e28, e43, e44, by rw [f 22 (by decide)]; exact e30, e32, e34,
      by rw [f 22 (by decide)]; exact e33, e35, e36, e40]
  have hslot : slot q cur.length (cur.take i) x < cur.length := by
    unfold slot; split <;> omega
  obtain ⟨hlf', -, -, e28', e43', -, e30', -, -, -, -, -, -, -, e35', e36', e40', -⟩ := _root_.id hP'
  obtain ⟨hreg', hba'⟩ := q5_regs hpre hperm hlf'.1 e17' hlf'.2.1.1 e30' (by omega)
    hpv.1 e36' e40' e57' hslot
  refine .done _ (.inl ⟨g', next_at hpre hS hA frameCut_b1 frameCut_q5 (by decide) hm hpc okB1Q5
    hreg' hba' (fun q hq => ?_) (fun q hq => by cases hq) hP'⟩)
  set E' := q5.envAt k g' st'.data
  have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
  have h43' : E'.vars 43 = sp := e43'
  change q ∈ clos2 ++ _ at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact clos2_al hpre (B := q5) rfl e17' hlf'.1 hk' q hq
  simp only [dAl, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact al_var (B' := q5) (r := 5) 8 rfl
  · rw [base_of (B := q5) (r := 6) (j := 36) (n := 8) rfl, z0, BitVec.add_zero]
    exact (ev_sizeAt (x := .var 35) h43' e35').trans e36'.symm
  · rw [base_of (B := q5) (r := 7) (j := 40) (n := 8) rfl, z0, BitVec.add_zero]
    exact (ev_sizeAt (x := .var 28) h43' e28').trans e40'.symm
  · rw [base_of (B := q5) (r := 8) (j := 57) (n := 8) rfl, z0, BitVec.add_zero]
    rfl


end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
