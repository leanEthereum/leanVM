module

public import X86.Pilot.New3Defs
public import X86.Sym.ByteChain

/-!
# `BitFold::new`: facts the steps share

The scratch the loop's steps write (`Z`: the stack below the return slot's end and the table) and `Core` through a
step whose frame lies in it or in the current chunk of the block (`Core.keep`).
-/

namespace X86.Pilot.New3

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.New3Model

@[expose] public section

section
variable [AllocModel]

omit [AllocModel] in
theorem mapped_in {d : DataMem} {a q : BitVec 64} {n : Nat} (hm : Mapped d a n) (hq : InRange a n q) :
    (d.get? q).isSome := by
  have e : a + BitVec.ofNat 64 (q - a).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have := hm _ hq
  rwa [e] at this

/-- The scratch: the stack below the return slot's end (the callees' red zones and the return slot) and the table. -/
def Z (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (W 4232 m) (stack + 48) q ∨ InRange (B m + BitVec.ofNat 64 40) 4096 q

theorem Z_num {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : Z m q) :
    ((W 4232 m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 8) ∨
      ((B m).toNat + 40 ≤ q.toNat ∧ q.toNat < (B m).toNat + 4136) := by
  obtain ⟨hW, hB, hs0, hr8⟩ := hpre.nat
  have w0 := hpre.stk.wNw
  unfold NoWrap at w0
  rcases h with h | h
  · rw [inRange_iff (by omega_only [w0])] at h
    exact .inl (by omega_only [h, hW, hB, hs0])
  · rw [inRange_iff (by rw [hpre.at (by decide)]; omega_only [hB, hr8, hs0]), hpre.at (by decide)] at h
    exact .inr (by omega_only [h])

/-- A scratch byte is a stack byte below the return address. -/
theorem Z_fr {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : Z m q) : InRange (W 4232 m) (stack + 4232) q := by
  obtain ⟨hW, hB, hs0, hr8⟩ := hpre.nat
  have w0 := hpre.stk.wNw
  unfold NoWrap at w0
  have h' := Z_num hpre h
  rw [inRange_iff (by omega_only [w0])]
  omega_only [h', hW, hB, hs0]

/-- A scratch byte was data memory at the entry. -/
theorem Z_get {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : Z m q) : (m.dmem.get? q).isSome :=
  mapped_in hpre.stk.wMap ((Z_fr hpre h).mono (by omega))

/-- A scratch byte is not the registry's. -/
theorem Z_g {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : Z m q) : ¬InRange base size q := fun hg => by
  obtain ⟨hW, hB, hs0, hr8⟩ := hpre.nat
  have g := hpre.stk.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at g
  unfold NoWrap at b0
  rw [inRange_iff b0] at hg
  have h' := Z_num hpre h
  omega_only [h', hg, g, hW, hB, hs0]

/-- A byte of chunk `t` is a byte of the block. -/
theorem chunk_in {m : MachineData} {d : DataMem} {p q : BitVec 64} {t : Nat} (hb : Blk m d p (4096 * cOf m))
    (ht : t < cOf m) (hq : InRange (p + BitVec.ofNat 64 (4096 * t)) 4096 q) : InRange p (4096 * cOf m) q :=
  hq.widen (by omega) hb.nw (by decide)

/-- **`Core` through a step** whose frame lies in the scratch or chunk `t` of the block. -/
theorem Core.keep {m : MachineData} (hpre : Pre m) {t : Nat} {p : BitVec 64} {d d' : MachineData}
    (hc : Core m t p d) {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ q, X q → Z m q ∨ InRange (p + BitVec.ofNat 64 (4096 * t)) 4096 q) (hdf : d'.df = d.df)
    (hk : Kept d.dmem d'.dmem) : Core m t p d' := by
  have hb := hc.blk
  have hlt := hc.lt
  obtain ⟨hW, hB, hs0, hr8⟩ := hpre.nat
  obtain ⟨hFm, hFn, hFg⟩ := hpre.frame
  have bN := hb.nw
  have b63 := hb.n63
  unfold NoWrap at bN
  -- A byte of the frame's locals or pushes is not in `X`.
  have nX : ∀ o, (16 ≤ o ∧ o < 40) ∨ (4144 ≤ o ∧ o < 4200) → ¬X (B m + BitVec.ofNat 64 o) := fun o ho hx => by
    rcases hX _ hx with h | h
    · have h' := Z_num hpre h
      rw [hpre.at (by omega)] at h'
      omega_only [h', ho, hW, hB, hs0]
    · exact born_not hb.born (hFm o (by omega)) (chunk_in hb hlt h)
  have hl : ∀ q, live d'.dmem q = live d.dmem q := live_keep hf fun i hi hx => by
    rcases hX _ hx with h | h
    · exact Z_g hpre h ((inRange_iff base_nw).mpr ⟨by
        rw [toNat_add_ofNat _ _ (by have := base_nw (self := ‹AllocModel›); unfold NoWrap at this; omega)]; omega,
        by rw [toNat_add_ofNat _ _ (by have := base_nw (self := ‹AllocModel›); unfold NoWrap at this; omega)]; omega⟩)
    · have hg := hb.g
      have b0 := base_nw (self := ‹AllocModel›)
      unfold Apart at hg
      unfold NoWrap at b0
      have h' := chunk_in hb hlt h
      rw [inRange_iff bN, toNat_add_ofNat _ _ (by omega)] at h'
      omega
  have hwd : ∀ o, 16 ≤ o → o + 8 ≤ 40 → word d'.dmem (B m + BitVec.ofNat 64 o) =
      word d.dmem (B m + BitVec.ofNat 64 o) := fun o h1 h2 =>
    hf.word fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact nX _ (.inl ⟨by omega, by omega⟩)
  refine ⟨hlt, hc.cf.keep hf (fun q hq j hj => ?_) hdf hk, (hwd 16 (by decide) (by decide)).trans hc.w16,
    (hwd 24 (by decide) (by decide)).trans hc.w24, (hwd 32 (by decide) (by decide)).trans hc.w32, hb.keep hl hk,
    fun t' ht' v hv l hl' => ?_, (hc.fr.trans hf).mono fun q hq => hq.elim id fun hx => ?_⟩
  · have ho : 4144 ≤ q.1 ∧ q.1 ≤ 4192 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact nX _ (.inr ⟨by omega, by omega⟩)
  · rw [← hc.done t' ht' v hv l hl']
    refine hf.word fun j hj hx => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    have hin : InRange p (4096 * cOf m) (p + BitVec.ofNat 64 (4096 * t' + 16 * v + 8 * l + j)) :=
      (inRange_iff bN).mpr ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega,
        by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
    rcases hX _ hx with h | h
    · exact born_not hb.born (Z_get hpre h) hin
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
        toNat_add_ofNat _ _ (by omega)] at h
      omega
  · rcases hX q hx with h | h
    · exact .inr (.inr (Z_fr hpre h))
    · exact .inl (born_get hb.born (chunk_in hb hlt h))

omit [AllocModel] in
/-- A word of zero bytes. -/
theorem word_zero {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8)
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some 0) :
    word d a = 0 := by
  rw [X86.word_eq hm]
  have e : (List.range 8).map (fun t => (d.get? (a + BitVec.ofNat 64 t)).getD 0) = List.replicate 8 0 := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate, h i h1, Option.getD_some]
  rw [e]
  rfl

end

end

end X86.Pilot.New3
