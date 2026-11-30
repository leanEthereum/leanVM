module

public import X86.Pilot.ToBytesPhKit

/-!
# `write_phase`: the insertion's kit

`vecOk_keepG`, `Mid.keepG`: the output vector and `Mid` through a change off its header and buffer (an owned block's
bytes, the frame, a callee's window), the vector's registry entry kept. `kept_out`: what was data memory at the entry
stays so through a callee that frees only blocks fresh since. `ins_get`: `distinct` after an insertion at `pos`.
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg X86.Pilot.ToBytesSort

@[expose] public section

/-! ## The insertion as a list -/

/-- **`distinct` after inserting a new path** at the count of smaller keys. -/
theorem ins_eq {m : MachineData} {p i : Nat} (hnew : ∀ x ∈ dlI m p i, pkey m p x ≠ pkey m p i) :
    dlI m p (i + 1) = (dlI m p i).takeWhile (fun x => decide (pkey m p x < pkey m p i)) ++
      i :: (dlI m p i).dropWhile (fun x => decide (pkey m p x < pkey m p i)) := by
  have hany : ((dlI m p i).any fun x => pkey m p x == pkey m p i) = false := by
    rw [Bool.eq_false_iff]
    intro h
    obtain ⟨x, hx, he⟩ := List.any_eq_true.mp h
    exact hnew x hx (beq_iff_eq.mp he)
  show distinctOf (pkey m p) (i + 1) = _
  rw [distinctOf_succ]
  unfold insOne
  simp only [hany, Bool.false_eq_true, ↓reduceIte]

/-- Its elements: the ones before `pos`, path `i`, the others one place up. -/
theorem ins_get {m : MachineData} {p i : Nat} (hnew : ∀ x ∈ dlI m p i, pkey m p x ≠ pkey m p i) {pos : Nat}
    (hpos : pos = ((dlI m p i).takeWhile fun x => decide (pkey m p x < pkey m p i)).length) (j : Nat) :
    (dlI m p (i + 1)).getD j 0 =
      if j < pos then (dlI m p i).getD j 0 else if j = pos then i else (dlI m p i).getD (j - 1) 0 := by
  rw [ins_eq hnew]
  generalize ht : (dlI m p i).takeWhile (fun x => decide (pkey m p x < pkey m p i)) = t at hpos
  generalize hd : (dlI m p i).dropWhile (fun x => decide (pkey m p x < pkey m p i)) = dw
  have hl : dlI m p i = t ++ dw := by rw [← ht, ← hd, List.takeWhile_append_dropWhile]
  rw [hl]
  subst hpos
  simp only [List.getD_eq_getElem?_getD]
  by_cases h1 : j < t.length
  · simp only [h1, ↓reduceIte, List.getElem?_append_left h1]
  · by_cases h2 : j = t.length
    · subst h2
      simp
    · simp only [h1, h2, ↓reduceIte, List.getElem?_append_right (show t.length ≤ j by omega),
        List.getElem?_append_right (show t.length ≤ j - 1 by omega)]
      rw [show j - t.length = (j - 1 - t.length) + 1 by omega, List.getElem?_cons_succ]

theorem ins_len {m : MachineData} {p i : Nat} (hnew : ∀ x ∈ dlI m p i, pkey m p x ≠ pkey m p i) :
    (dlI m p (i + 1)).length = (dlI m p i).length + 1 := by
  rw [ins_eq hnew]
  have := congrArg List.length
    (List.takeWhile_append_dropWhile (p := fun x => decide (pkey m p x < pkey m p i)) (l := dlI m p i))
  simp only [List.length_append, List.length_cons] at this ⊢
  omega

section
variable [AllocModel]

omit [AllocModel] in
theorem inRange_self {a : BitVec 64} {n i : Nat} (hnw : NoWrap a n) (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold NoWrap at hnw
  rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The output vector through a change** off its header and buffer, its registry entry kept. -/
theorem vecOk_keepG {m : MachineData} {d d' : DataMem} {bs : List UInt8} (hv : VecOk G m d bs)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hV : ∀ q, X q → ¬InRange (V G m) 24 q)
    (hP : capW d (V G m) ≠ 0 → ∀ q, X q → ¬InRange (ptrW d (V G m)) (capW d (V G m)) q)
    (hlv : capW d (V G m) ≠ 0 → live d' (ptrW d (V G m)) = live d (ptrW d (V G m))) : VecOk G m d' bs := by
  have hd := hv.hdr
  have hsN := hd.sNw
  have hs : ∀ i < 24, ¬X (V G m + BitVec.ofNat 64 i) := fun i hi hx => hV _ hx (inRange_self hsN hi)
  have hw : ∀ o, o + 8 ≤ 24 → word d' (V G m + BitVec.ofNat 64 o) = word d (V G m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun j hj => by rw [← add_ofNat_add]; exact hs _ (by omega)
  have hc : capW d' (V G m) = capW d (V G m) := by
    have := hw 0 (by decide)
    rw [show V G m + BitVec.ofNat 64 0 = V G m from BitVec.add_zero _] at this
    unfold capW; rw [this]
  have hp : ptrW d' (V G m) = ptrW d (V G m) := hw 8 (by decide)
  have hl : lenW d' (V G m) = lenW d (V G m) := by unfold lenW; rw [hw 16 (by decide)]
  have hb : capW d (V G m) ≠ 0 → ∀ i < capW d (V G m), ¬X (ptrW d (V G m) + BitVec.ofNat 64 i) :=
      fun h0 i hi hx => by
    obtain ⟨-, -, -, o4, -, -, -⟩ := hd.own h0
    simp only [Nat.mul_one] at o4
    exact hP h0 _ hx (inRange_self o4 hi)
  refine ⟨⟨fun i hi => by rw [hf _ (hs i hi)]; exact hd.sMap i hi, hd.sNw, hd.sG, hd.sW,
    by rw [hc, hl]; exact hd.lenle, by rw [hc]; exact hd.capOk, fun h0 => ?_⟩, by rw [hl]; exact hv.len, ?_,
    by rw [hc, hp]; exact hv.fresh⟩
  · rw [hc] at h0 ⊢
    rw [hp, hlv h0]
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hd.own h0
    refine ⟨o1, o2, fun i hi => ?_, o4, o5, o6, o7⟩
    rw [hf _ (hb h0 i (by simpa using hi))]
    exact o3 i hi
  · rw [hp]
    by_cases h0 : capW d (V G m) = 0
    · have : bs.length = 0 := by have := hd.lenle; have := hv.len; omega
      rw [this]
      have := hv.bytes
      rw [List.eq_nil_of_length_eq_zero (by omega : bs.length = 0)] at this ⊢
      rfl
    · rw [bytesOf_congr hf fun i hi => hb h0 i (by have := hd.lenle; have := hv.len; omega)]
      exact hv.bytes

/-- **`Mid` through a change** in `Xf`, off the output vector's header and buffer and the caller's words, the
vector's registry entry and those at data memory at the entry kept. -/
theorem Mid.keepG {ws : List (Nat × BitVec 64)} {m d d' : MachineData} {bs : List UInt8} (hM : Mid G ws m bs d)
    {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X) (hk : Kept m.dmem d'.dmem) (hdf : d'.df = d.df)
    (hX : ∀ q, X q → Xf G m q ∧ ¬InRange (V G m) 24 q ∧
      (capW d.dmem (V G m) ≠ 0 → ¬InRange (ptrW d.dmem (V G m)) (capW d.dmem (V G m)) q))
    (hlv : capW d.dmem (V G m) ≠ 0 → live d'.dmem (ptrW d.dmem (V G m)) = live d.dmem (ptrW d.dmem (V G m)))
    (hws : ∀ p ∈ ws, ∀ j < 8, ¬X (B G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j))
    (hl : ∀ q, (m.dmem.get? q).isSome → live d'.dmem q = live d.dmem q) : Mid G ws m bs d' :=
  Mid.ofLv ⟨⟨hM.cf.words.keep hf hws, hdf.trans hM.cf.df, hk⟩,
    vecOk_keepG hM.vec hf (fun q hq => (hX q hq).2.1) (fun h0 q hq => (hX q hq).2.2 h0) hlv,
    (hM.fr.trans hf).mono fun q hq => hq.elim id fun hq => (hX q hq).1⟩ hM hl

omit [AllocModel] in
/-- What was data memory at the entry stays so through a callee freeing only bytes that were not. -/
theorem kept_out {m d d' : MachineData} {Rf : BitVec 64 → Prop} (hk : Kept m.dmem d.dmem) (hs : SavedOut d d' Rf)
    (hR : ∀ q, Rf q → m.dmem.get? q = none) : Kept m.dmem d'.dmem := fun q hq =>
  hs.2.1 q (fun h => by rw [hR q h] at hq; exact absurd hq (by decide)) (hk q hq)

/-- A byte of an owned block is in `Xf`, off the header and the output vector's buffer. -/
theorem Buf.xf {m : MachineData} {d : DataMem} {bs : List UInt8} {q : BitVec 64} {n : Nat} (h : Win G m)
    (hb : Buf m d q n) (hv : VecOk G m d bs) {x : BitVec 64} (hx : InRange q n x) :
    Xf G m x ∧ ¬InRange (V G m) 24 x ∧
      (capW d (V G m) ≠ 0 → ¬InRange (ptrW d (V G m)) (capW d (V G m)) x) := by
  have hn : m.dmem.get? x = none := none_of_in hb.fresh hx
  refine ⟨.inr (.inr hn), fun hx' => ?_, fun h0 => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := of_inRange hx'
    have := hdr_mapped h j hj
    rw [hn] at this
    exact absurd this (by decide)
  · obtain ⟨j, hj, rfl⟩ := of_inRange hx
    obtain ⟨-, -, -, o4, -, -, -⟩ := hv.hdr.own h0
    simp only [Nat.mul_one] at o4
    exact not_inRange_of_apart (hb.out h0) hb.nw o4 hj

end

end

end X86.Pilot.ToBytes
