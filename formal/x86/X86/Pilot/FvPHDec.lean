module

public import X86.Pilot.RHintView
public import X86.Pilot.PushKit
public import X86.Pilot.FvPModel
import all Kraken.Mem

/-!
# `leanvm_fv_prove`'s guest: what a stored `RHint` means

`VFit`: an `RHint`'s vector's bytes inside its owned block. `RDec`: an `RHint` means a hint (`RHint.rhintOf` of its
view) and fits. `HDec`: every `RHint` of the groups at `p` decodes to the model's. `rdec_shift`: through a change
keeping its 40 bytes (or copying them elsewhere) and its block; `hdec_same`: every `Drop_4` block kept; `hdec_new`,
`hdec_last`: a hint pushed to a new group or to the last group.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf mem_buf SameB)
open X86.Pilot.Drop4 (eAt vv rAt blks rblk)
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.FvPModel
open X86.Pilot.ADCallees (bytesAt)

@[expose] public section

section
variable [AllocModel]

/-- **An `RHint`'s vector within its block**: where its tag owns one, its bytes empty or inside the block. -/
def VFit (d : DataMem) (r : BitVec 64) : Prop :=
  ∀ o e, rhVec (Drop4.tg d r) = some (o, e) → e * lenOf d (r + BitVec.ofNat 64 o) = 0 ∨
    (capOf d (r + BitVec.ofNat 64 o) ≠ 0 ∧
      e * lenOf d (r + BitVec.ofNat 64 o) ≤ szOf d (ptrOf d (r + BitVec.ofNat 64 o)))

/-- **An `RHint` decoded** to `hv`, its vector inside its block. -/
def RDec (d : DataMem) (r : BitVec 64) (hv : HintV) : Prop :=
  RHint.rhintOf (rhView d r).1 (rhView d r).2 = (hv.w, hv.sizes, hv.name) ∧ VFit d r

/-- **Every `RHint` of the groups at `p` decodes** to the model's. -/
def HDec (d : DataMem) (p : BitVec 64) (hs : List (Nat × List HintV)) : Prop :=
  ∀ g (hg : g < hs.length) j (hj : j < hs[g].2.length), RDec d (rAt d (eAt p g) j) hs[g].2[j]

theorem hdec_nil (d : DataMem) (p : BitVec 64) : HDec d p [] := fun _ hg => absurd hg (Nat.not_lt_zero _)

/-- What a hint's vector holds: an `AllocArm`'s sizes as `u32`s, else its name (`RHint.vecBytes`). -/
def vecB (t : Nat) (hv : HintV) : List UInt8 := if t = 4 then hv.sizes.flatMap RHint.le4 else hv.name

/-- A word from the `u32`s `i` and `i + 1` of `rv`. -/
def rw64 (rv : List Nat) (i : Nat) : Nat := rv.getD i 0 + 2 ^ 32 * rv.getD (i + 1) 0

/-- **A record to store**: the ten `u32`s `rv` of an `RHint` meaning `hv`: `hintR` reads `hv` from the record's
words `w`, `rv` holds the tag and each field of the variant (`RHint.lay`) at its offset, and the vector its words
name holds the sizes or the name in `d`, inside its block. -/
def RecOk (d : DataMem) (rv : List Nat) (hv : HintV) : Prop :=
  ∃ w : List Nat, w.length = 10 ∧ (∀ x ∈ w, x < 2 ^ 32) ∧ (∃ g g', (hintR w).run g = some (hv, g')) ∧
    (∀ p ∈ (0, 0) :: RHint.lay (w.getD 0 0) (w.getD 8 0 = 1), rv.getD (p.2 / 4) 0 = w.getD p.1 0) ∧
    ∀ o e, rhVec (w.getD 0 0) = some (o, e) →
      bytesAt d (BitVec.ofNat 64 (rw64 rv (o / 4 + 2))) (e * rw64 rv (o / 4 + 4)) = vecB (w.getD 0 0) hv ∧
      (e * rw64 rv (o / 4 + 4) = 0 ∨
        (rw64 rv (o / 4) ≠ 0 ∧ e * rw64 rv (o / 4 + 4) ≤ szOf d (BitVec.ofNat 64 (rw64 rv (o / 4 + 2)))))

omit [AllocModel] in
theorem wordN_eq {d d' : DataMem} {a a' : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    wordN d' a' n = wordN d a n := by
  unfold wordN Mem.loadInt Mem.loadBytes
  rw [List.map_congr_left fun i hi => h i (List.mem_range.mp hi)]

omit [AllocModel] in
theorem bytesAt_shift {d d' : DataMem} {a a' : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    bytesAt d' a' n = bytesAt d a n := by
  unfold bytesAt
  exact List.map_congr_left fun i hi => by rw [h i (List.mem_range.mp hi)]

/-- **An `RHint` decoded at another address** (or the same): its 40 bytes copied, its owned block kept. -/
theorem rdec_shift {d d' : DataMem} {r r' : BitVec 64} {hv : HintV} (h : RDec d r hv)
    (hs : ∀ i < 40, d'.get? (r' + BitVec.ofNat 64 i) = d.get? (r + BitVec.ofNat 64 i))
    (hb : ∀ b ∈ rblk d r, SameB d d' b.1 b.2 ∧ live d' b.1 = live d b.1) : RDec d' r' hv := by
  obtain ⟨hd, hf⟩ := h
  have htg : Drop4.tg d' r' = Drop4.tg d r := by
    unfold Drop4.tg; rw [wordN_eq fun i hi => hs i (by omega)]
  have hw : ∀ o, o + 8 ≤ 40 → word d' (r' + BitVec.ofNat 64 o) = word d (r + BitVec.ofNat 64 o) := fun o ho =>
    PushKit.word_shift fun i hi => by rw [← add_ofNat_add, ← add_ofNat_add]; exact hs _ (by omega)
  have hw4 : ∀ o, o ≤ 16 → capOf d' (r' + BitVec.ofNat 64 o) = capOf d (r + BitVec.ofNat 64 o) ∧
      ptrOf d' (r' + BitVec.ofNat 64 o) = ptrOf d (r + BitVec.ofNat 64 o) ∧
      lenOf d' (r' + BitVec.ofNat 64 o) = lenOf d (r + BitVec.ofNat 64 o) := fun o ho =>
    ⟨hw o (by omega), by unfold ptrOf; rw [← add_ofNat_add, ← add_ofNat_add]; exact hw _ (by omega),
      by unfold lenOf; rw [← add_ofNat_add, ← add_ofNat_add, hw _ (by omega)]⟩
  have hcls : ∀ o e, rhVec (Drop4.tg d r) = some (o, e) → Drop4.cls (Drop4.tg d r) = some o ∧ o ≤ 16 := by
    intro o e hv
    unfold rhVec at hv
    cases hcl : Drop4.cls (Drop4.tg d r) with
    | none => rw [hcl] at hv; cases hv
    | some c =>
      rw [hcl] at hv
      cases hv
      exact ⟨rfl, by rcases RHint.cls_val hcl with rfl | rfl <;> decide⟩
  have hsb : ∀ o, Drop4.cls (Drop4.tg d r) = some o → capOf d (r + BitVec.ofNat 64 o) ≠ 0 →
      SameB d d' (ptrOf d (r + BitVec.ofNat 64 o)) (szOf d (ptrOf d (r + BitVec.ofNat 64 o))) ∧
        live d' (ptrOf d (r + BitVec.ofNat 64 o)) = live d (ptrOf d (r + BitVec.ofNat 64 o)) := fun o hc h0 =>
    hb _ (by unfold rblk; rw [hc]; exact mem_buf h0)
  have hview : rhView d' r' = rhView d r := by
    unfold rhView
    rw [htg]
    cases hv : rhVec (Drop4.tg d r) with
    | none =>
      simp only
      rw [bytesAt_shift fun i hi => hs i hi]
    | some p =>
      obtain ⟨o, e⟩ := p
      obtain ⟨hc, ho⟩ := hcls o e hv
      simp only
      have hpo : ptrOf d (r + BitVec.ofNat 64 o) = word d (r + BitVec.ofNat 64 (o + 8)) := by
        unfold ptrOf; rw [← add_ofNat_add]
      have hlo : lenOf d (r + BitVec.ofNat 64 o) = (word d (r + BitVec.ofNat 64 (o + 16))).toNat := by
        unfold lenOf; rw [← add_ofNat_add]
      rw [bytesAt_shift (a := r) (a' := r') (n := o) fun i hi => hs i (by omega),
        bytesAt_shift (a := r + BitVec.ofNat 64 (o + 16)) (a' := r' + BitVec.ofNat 64 (o + 16)) (n := 24 - o)
          fun i hi => by rw [← add_ofNat_add, ← add_ofNat_add]; exact hs _ (by omega),
        hw (o + 8) (by omega), hw (o + 16) (by omega)]
      congr 1
      rcases hf o e hv with h0 | ⟨h0, hle⟩
      · rw [← hlo, h0]
        rfl
      · rw [← hpo]
        refine bytesAt_shift fun i hi => (hsb o hc h0).1 i ?_
        rw [← hlo] at hi
        omega
  refine ⟨by rw [hview]; exact hd, fun o e hv => ?_⟩
  rw [htg] at hv
  obtain ⟨hc, ho⟩ := hcls o e hv
  obtain ⟨c1, p1, l1⟩ := hw4 o ho
  rw [c1, p1, l1]
  rcases hf o e hv with h0 | ⟨h0, hle⟩
  · exact .inl h0
  · refine .inr ⟨h0, ?_⟩
    unfold szOf
    rw [(hsb o hc h0).2]
    exact hle

/-- **The first `n` groups' `RHint`s kept**: their vectors' pointers kept (the groups now at `p'`), their `Drop_4`
blocks' bytes and registry entries kept. -/
theorem hdec_pre {d d' : DataMem} {p p' : BitVec 64} {hs : List (Nat × List HintV)} {n : Nat} (hn : n ≤ hs.length)
    (h : HDec d p hs) (hg : Drop4.Good d p n)
    (hlen : ∀ g (hg : g < hs.length), lenOf d (vv (eAt p g)) = hs[g].2.length)
    (hp : ∀ g < n, ptrOf d' (vv (eAt p' g)) = ptrOf d (vv (eAt p g)))
    (hb : ∀ b ∈ blks d p n, SameB d d' b.1 b.2 ∧ live d' b.1 = live d b.1) :
    ∀ g (hgl : g < n) j (hj : j < (hs[g]'(Nat.lt_of_lt_of_le hgl hn)).2.length),
      RDec d' (rAt d' (eAt p' g) j) (hs[g]'(Nat.lt_of_lt_of_le hgl hn)).2[j] := by
  intro g hgl j hj
  have hgs : g < hs.length := Nat.lt_of_lt_of_le hgl hn
  have hr : rAt d' (eAt p' g) j = rAt d (eAt p g) j := by unfold rAt; rw [hp g hgl]
  rw [hr]
  have hjl : j < lenOf d (vv (eAt p g)) := by rw [hlen g hgs]; exact hj
  have hG := hg g hgl
  have hc : capOf d (vv (eAt p g)) ≠ 0 := fun h0 => by rw [hG.1 h0] at hjl; omega
  have hle := hG.2.1 hc
  have hbuf := hb _ (Drop4.mem_blks hgl (List.mem_append_right _ (mem_buf hc)))
  refine rdec_shift (h g hgs j hj) (fun i hi => ?_)
    fun b hb' => hb b (Drop4.mem_blks hgl (List.mem_append_left _ (Drop4.mem_ins hjl hb')))
  unfold rAt
  rw [← add_ofNat_add]
  exact hbuf.1 _ (by omega)

/-- **The `RHint`s kept**: the groups' vectors' pointers kept (the groups now at `p'`), every `Drop_4` block's bytes
and registry entry kept. -/
theorem hdec_same {d d' : DataMem} {p p' : BitVec 64} {hs : List (Nat × List HintV)} (h : HDec d p hs)
    (hg : Drop4.Good d p hs.length) (hlen : ∀ g (hg : g < hs.length), lenOf d (vv (eAt p g)) = hs[g].2.length)
    (hp : ∀ g < hs.length, ptrOf d' (vv (eAt p' g)) = ptrOf d (vv (eAt p g)))
    (hb : ∀ b ∈ blks d p hs.length, SameB d d' b.1 b.2 ∧ live d' b.1 = live d b.1) : HDec d' p' hs :=
  hdec_pre (Nat.le_refl _) h hg hlen hp hb

/-- **A hint in a new group**: the earlier groups' `RHint`s and the new one decode. -/
theorem hdec_new {d : DataMem} {p : BitVec 64} {hs : List (Nat × List HintV)} {pc : Nat} {h : HintV}
    (hd : ∀ g (hg : g < hs.length) j (hj : j < hs[g].2.length), RDec d (rAt d (eAt p g) j) hs[g].2[j])
    (hn : RDec d (rAt d (eAt p hs.length) 0) h) : HDec d p (hs ++ [(pc, [h])]) := by
  intro g hg j hj
  simp only [List.length_append, List.length_singleton] at hg
  rcases Nat.lt_or_ge g hs.length with hg' | hg'
  · simp only [List.getElem_append_left hg'] at hj ⊢
    exact hd g hg' j hj
  · have e : g = hs.length := by omega
    subst e
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero,
      List.length_singleton] at hj ⊢
    have e : j = 0 := by omega
    subst e
    exact hn

/-- **A hint in the last group** (`n' + 1` groups): the other `RHint`s and the new one decode. -/
theorem hdec_last {d : DataMem} {p : BitVec 64} {hs : List (Nat × List HintV)} {n' : Nat} (hn : hs.length = n' + 1)
    {pc : Nat} {h : HintV}
    (hd : ∀ g (hg : g < hs.length) j (hj : j < hs[g].2.length), RDec d (rAt d (eAt p g) j) hs[g].2[j])
    (hl : RDec d (rAt d (eAt p n') (hs.getLast (List.ne_nil_of_length_eq_add_one hn)).2.length) h) :
    HDec d p (hs.dropLast ++ [(pc, (hs.getLast (List.ne_nil_of_length_eq_add_one hn)).2 ++ [h])]) := by
  have hne := List.ne_nil_of_length_eq_add_one hn
  have hlast : hs[n']'(by omega) = hs.getLast hne := by rw [List.getLast_eq_getElem]; simp [hn]
  intro g hg j hj
  simp only [List.length_append, List.length_dropLast, List.length_singleton, hn] at hg
  rcases Nat.lt_or_ge g n' with hg' | hg'
  · have hgd : g < hs.dropLast.length := by simp [hn]; omega
    simp only [List.getElem_append_left hgd, List.getElem_dropLast] at hj ⊢
    exact hd g (by omega) j hj
  · have e : g = n' := by omega
    subst e
    have hgd : hs.dropLast.length = g := by simp [hn]
    simp only [List.getElem_append_right (Nat.le_of_eq hgd), hgd, Nat.sub_self, List.getElem_cons_zero,
      List.length_append, List.length_singleton] at hj ⊢
    rcases Nat.lt_or_ge j (hs.getLast hne).2.length with hj' | hj'
    · simp only [List.getElem_append_left hj']
      have := hd g (by omega) j (by rw [hlast]; exact hj')
      simp only [hlast] at this
      exact this
    · have e : j = (hs.getLast hne).2.length := by omega
      subst e
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      exact hl

end

end

end X86.Pilot.FvPH
