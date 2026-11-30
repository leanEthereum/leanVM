module

public import X86.Std.Vec

/-!
# Std: dropping a `Vec<T>` (`if cap != 0 { free(ptr) }`)

The binary drops a vector inline: a test of the capacity, then `free(ptr)` (342 such sites in `fv_entry`). The
`cap != 0` arm's call is libc's `free` (`Alloc.Libc.free`), so the contract is `FreePre`/`FreePost` read at the
vector: `dropPre` gives `free`'s precondition from `VecAt` and the caller's `StackRange`; `dropPost` reads `free`'s
postcondition as `Freed` (the block's bytes and entry gone, every other entry, byte and callee-saved register kept);
`Freed.wordEq`, `Freed.vecKeep` and `Freed.itemsEq` carry a word, another vector and its items over it; `dropRegInv` the
registry's invariant.
-/

namespace X86.RustStd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit

@[expose] public section

variable [AllocModel]

/-- **`free(ptr)`'s precondition at a vector's drop**: the capacity nonzero, the block apart from the caller's stack
range that holds the call's window. -/
theorem dropPre {m : MachineData} {v W : BitVec 64} {N e : Nat} (hs : StackRange m.dmem W N) (hw : Within W N m)
    (hdf : m.df = false) (hV : VecAt m.dmem v e) (hc : capAt m.dmem v ≠ 0) (hdi : reg m .rdi = ptrAt m.dmem v)
    (ha : Apart (ptrAt m.dmem v) (capAt m.dmem v * e) W N) : FreePre m :=
  ⟨hs.toBase hw hdf, .inr ⟨_, by rw [hdi]; exact vecOwned hV hw hc ha⟩⟩

/-- **What `free` did** to the live block `(p, n)`. -/
structure Freed (m m' : MachineData) (p : BitVec 64) (n : Nat) : Prop where
  gone : ∀ i < n, m'.dmem.get? (p + BitVec.ofNat 64 i) = none
  dead : live m'.dmem p = none
  keep : ∀ q, q ≠ p → live m'.dmem q = live m.dmem q
  frame : AFrame m m' (InRange p n)
  saved : SavedOut m m' (InRange p n)

/-- **`free`'s postcondition at a vector's drop**. -/
theorem dropPost {m m' : MachineData} {v : BitVec 64} {e : Nat} (hV : VecAt m.dmem v e) (hc : capAt m.dmem v ≠ 0)
    (hdi : reg m .rdi = ptrAt m.dmem v) (hq : FreePost m m') : Freed m m' (ptrAt m.dmem v) (capAt m.dmem v * e) := by
  obtain ⟨o1, o2, -⟩ := hV.own hc
  have h := hq.2 _ (by rw [hdi]; exact o2) (by rw [hdi]; exact o1)
  rw [hdi] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- The registry's invariant over the drop. -/
theorem dropRegInv {m m' : MachineData} (h : RegInv m.dmem) (hpre : FreePre m) (hq : FreePost m m') :
    RegInv m'.dmem :=
  Pilot.Reg0Alloc.regInv_free h hpre hq

omit [AllocModel] in
/-- A part of a range apart from another is apart from it. -/
theorem apart_part {a b : BitVec 64} {N n o k : Nat} (h : Apart a N b n) (ha : NoWrap a N) (ho : o + k ≤ N)
    (hk : 0 < k) :
    Apart (a + BitVec.ofNat 64 o) k b n := by
  unfold Apart NoWrap at *
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- A byte apart from the block, the registry and the call's window is kept. -/
theorem Freed.byteEq {m m' : MachineData} {p : BitVec 64} {n : Nat} (h : Freed m m' p n) {q : BitVec 64}
    (h1 : ¬InRange p n q) (h2 : ¬InRange base size q) (h3 : ¬InRange (win m) stack q) :
    m'.dmem.get? q = m.dmem.get? q :=
  h.frame q fun h' => h'.elim h1 fun h' => h'.elim h2 h3

/-- **A word apart from the block, the registry and the call's window** is kept. -/
theorem Freed.wordEq {m m' : MachineData} {p : BitVec 64} {n : Nat} (h : Freed m m' p n) {a : BitVec 64}
    (ha : NoWrap a 8) (hp : NoWrap p n) (hb : NoWrap base size) (hwn : NoWrap (win m) stack)
    (h1 : Apart a 8 p n) (h2 : Apart a 8 base size) (h3 : Apart a 8 (win m) stack) :
    word m'.dmem a = word m.dmem a :=
  word_shift fun _ hi => h.byteEq (not_inRange_of_apart h1 ha hp hi) (not_inRange_of_apart h2 ha hb hi)
    (not_inRange_of_apart h3 ha hwn hi)

/-- **Items apart from the block, the registry and the call's window** are kept. -/
theorem Freed.itemsEq {α : Type} {D : Dec α} {m m' : MachineData} {p q : BitVec 64} {n k : Nat}
    (h : Freed m m' p n) (hq : NoWrap q (D.e * k)) (hp : NoWrap p n) (hb : NoWrap base size)
    (hwn : NoWrap (win m) stack) (h1 : Apart q (D.e * k) p n) (h2 : Apart q (D.e * k) base size)
    (h3 : Apart q (D.e * k) (win m) stack) : RustStd.itemsAt D m'.dmem q k = RustStd.itemsAt D m.dmem q k :=
  itemsAt_keep h.frame fun _ hi h' => h'.elim (not_inRange_of_apart h1 hq hp hi)
    fun h' => h'.elim (not_inRange_of_apart h2 hq hb hi) (not_inRange_of_apart h3 hq hwn hi)

/-- **Another vector over a drop**: its header apart from the block, the registry and the call's window, its block
another one; still a vector, with the same header. -/
theorem Freed.vecKeep {m m' : MachineData} {p u : BitVec 64} {n e : Nat} (h : Freed m m' p n) (hV : VecAt m.dmem u e)
    (hun : NoWrap u 24) (hp : NoWrap p n) (hb : NoWrap base size) (hwn : NoWrap (win m) stack)
    (h1 : Apart u 24 p n) (h2 : Apart u 24 base size) (h3 : Apart u 24 (win m) stack)
    (hne : capAt m.dmem u ≠ 0 → ptrAt m.dmem u ≠ p) (hbp : capAt m.dmem u ≠ 0 → Apart (ptrAt m.dmem u)
      (capAt m.dmem u * e) p n) :
    VecAt m'.dmem u e ∧ capAt m'.dmem u = capAt m.dmem u ∧ ptrAt m'.dmem u = ptrAt m.dmem u ∧
      lenAt m'.dmem u = lenAt m.dmem u := by
  have hw : ∀ o, o + 8 ≤ 24 → word m'.dmem (u + BitVec.ofNat 64 o) = word m.dmem (u + BitVec.ofNat 64 o) :=
    fun o ho => by
      exact h.wordEq (hun.shift ho (by decide)) hp hb hwn (apart_part h1 hun ho (by decide))
        (apart_part h2 hun ho (by decide)) (apart_part h3 hun ho (by decide))
  have hc : capAt m'.dmem u = capAt m.dmem u := by
    have := hw 0 (by decide)
    unfold capAt
    simp only [BitVec.add_zero] at this
    rw [this]
  have hpt : ptrAt m'.dmem u = ptrAt m.dmem u := hw 8 (by decide)
  have hl : lenAt m'.dmem u = lenAt m.dmem u := by unfold lenAt; rw [hw 16 (by decide)]
  refine ⟨⟨by rw [hl, hc]; exact hV.le, by rw [hc]; exact hV.capOk, fun h0 => ?_⟩, hc, hpt, hl⟩
  rw [hc] at h0 ⊢
  rw [hpt]
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hV.own h0
  refine ⟨o1, by rw [h.keep _ (hne h0)]; exact o2, fun i hi => h.saved.2.1 _ ?_ (o3 i hi), o4, o5, o6⟩
  exact not_inRange_of_apart (hbp h0) o4 hp hi

end

end X86.RustStd
