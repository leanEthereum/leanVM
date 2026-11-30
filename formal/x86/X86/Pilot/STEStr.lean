module

public import X86.Pilot.STEMiss2
public import X86.Pilot.STHPost

/-!
# `Hints::extend`: `Hints::stream` in the hints' terms, its precondition

`SC m1 H R`: at `Hints::stream`'s call `m1`, the hints at RDI hold `H`, separated with their header and the ranges `R`
(data memory), the name inside one of `R`; the header and blocks apart from its window, the name too. `SC.pre`: its
precondition; `SC.idx`: its search is `findIdx?` on the name `nm1 m1`.
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model
  X86.Pilot.STHPush

@[expose] public section

variable [AllocModel]

/-- **`Hints::stream`'s call in the hints' terms.** -/
structure SC (m1 : MachineData) (H : List Strm) (R : List (BitVec 64 × Nat)) : Prop where
  stk : Stk 280 m1
  al : (rspOf m1).toNat % 16 = 8
  hints : HintsAt m1.dmem (STStream.vOf m1) H
  sep : Sep ((STStream.vOf m1, 24) :: hBlksOf m1.dmem (STStream.vOf m1) H ++ R)
  vM : Mapped m1.dmem (STStream.vOf m1) 24
  vN : NoWrap (STStream.vOf m1) 24
  vG : Apart (STStream.vOf m1) 24 base size
  rOk : ∀ r ∈ R, r.2 ≠ 0 → Mapped m1.dmem r.1 r.2 ∧ NoWrap r.1 r.2
  win : ∀ r ∈ (STStream.vOf m1, 24) :: hBlksOf m1.dmem (STStream.vOf m1) H, r.2 ≠ 0 →
    Apart r.1 r.2 (STStream.W m1) (stack + 288)
  nIn : STStream.nOf m1 ≠ 0 → ∃ r ∈ R, r.1.toNat ≤ (STStream.nmOf m1).toNat ∧
    (STStream.nmOf m1).toNat + STStream.nOf m1 ≤ r.1.toNat + r.2
  nW : STStream.nOf m1 ≠ 0 → Apart (STStream.nmOf m1) (STStream.nOf m1) (STStream.W m1) (stack + 288)
  nG : STStream.nOf m1 ≠ 0 → Apart (STStream.nmOf m1) (STStream.nOf m1) base size
  n32 : STStream.nOf m1 < 2 ^ 32
  l32 : H.length < 2 ^ 32

omit [AllocModel] in
/-- A range inside another: data memory, not wrapping. -/
theorem sub_ok {d : DataMem} {a b : BitVec 64} {k n : Nat} (hM : Mapped d a k) (hN : NoWrap a k)
    (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat + n ≤ a.toNat + k) : Mapped d b n ∧ NoWrap b n := by
  unfold NoWrap at hN
  have e : a + BitVec.ofNat 64 (b.toNat - a.toNat) = b := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  refine ⟨fun i hi => ?_, by unfold NoWrap; omega⟩
  rw [← e, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hM _ (by omega)

section
variable {m1 : MachineData} {H : List Strm} {R : List (BitVec 64 × Nat)}

/-- The name: data memory, not wrapping, apart from every range `R`'s members are apart from. -/
theorem SC.name (c : SC m1 H R) : Mapped m1.dmem (STStream.nmOf m1) (STStream.nOf m1) ∧
    NoWrap (STStream.nmOf m1) (STStream.nOf m1) ∧ (STStream.nOf m1 ≠ 0 → ∀ x, (∀ r ∈ R, SR x r) →
      x.2 ≠ 0 → Apart x.1 x.2 (STStream.nmOf m1) (STStream.nOf m1)) := by
  by_cases hn : STStream.nOf m1 = 0
  · refine ⟨fun i hi => absurd hi (by omega), by unfold NoWrap; rw [hn]; exact Nat.le_of_lt (BitVec.isLt _),
      fun h => absurd hn h⟩
  obtain ⟨r, hr, h1, h2⟩ := c.nIn hn
  have r0 : r.2 ≠ 0 := by omega
  obtain ⟨rM, rN⟩ := c.rOk r hr r0
  obtain ⟨m, nw⟩ := sub_ok rM rN h1 h2
  exact ⟨m, nw, fun _ x hx hx0 => sr_sub (hx r hr) h1 h2 hx0 hn⟩

omit [AllocModel] in
theorem ent_eq (m1 : MachineData) (j : Nat) :
    STStream.sPtr m1.dmem (STStream.ptrM m1) j = ptrAt m1.dmem (hEnt m1.dmem (STStream.vOf m1) j) ∧
      STStream.sLen m1.dmem (STStream.ptrM m1) j = lenAt m1.dmem (hEnt m1.dmem (STStream.vOf m1) j) := ⟨rfl, rfl⟩

/-- **`Hints::stream`'s precondition.** -/
theorem SC.pre (c : SC m1 H R) : STStream.Pre m1 := by
  obtain ⟨hvec, hlen, hent⟩ := hintsAt_iff.mp c.hints
  obtain ⟨nM, nN, nA⟩ := c.name
  have bW : ∀ r ∈ hBlksOf m1.dmem (STStream.vOf m1) H, r.2 ≠ 0 → Apart r.1 r.2 (STStream.W m1) (stack + 288) :=
    fun r hr => c.win r (List.mem_cons_of_mem _ hr)
  refine ⟨c.stk, c.al, c.vM, c.vN, c.vG, c.win _ List.mem_cons_self (by simp), hvec, fun hc => ?_, fun he => ?_,
    by have := c.n32; omega, nM, nN, c.nW, c.nG, fun i hi hl hn => ?_⟩
  · have := bW _ mem_blk0 (by rw [STHPush.blk_eq hc]; exact Nat.mul_ne_zero hc (by decide))
    rwa [STHPush.blk_eq hc] at this
  · have he' := he
    unfold STStream.lenM STStream.capM at he'
    exact ncap_fit (by decide) (by show capAt m1.dmem (STStream.vOf m1) < 2 ^ 32; rw [← he', hlen]; exact c.l32)
  · have hi' : i < H.length := by unfold STStream.lenM at hi; omega
    obtain ⟨sp, sl⟩ := ent_eq m1 i
    rw [sp]
    rw [sl] at hl
    obtain ⟨v1, -⟩ := hent i hi'
    have hc : capAt m1.dmem (hEnt m1.dmem (STStream.vOf m1) i) ≠ 0 := by have := v1.le; omega
    obtain ⟨-, -, sM, sN, -, -⟩ := v1.own hc
    have hle : STStream.nOf m1 ≤ capAt m1.dmem (hEnt m1.dmem (STStream.vOf m1) i) * 1 := by
      have := v1.le; omega
    have nz : (blkR m1.dmem (hEnt m1.dmem (STStream.vOf m1) i) 1).2 ≠ 0 := by
      rw [STHPush.blk_eq hc]
      exact Nat.mul_ne_zero hc (by decide)
    have hw := bW _ (mem_blkN hi') nz
    have hR : ∀ r ∈ R, SR (blkR m1.dmem (hEnt m1.dmem (STStream.vOf m1) i) 1) r := fun r hr =>
      (sep_cons.mp c.sep).2 |> fun h => (List.pairwise_append.mp h).2.2 _ (mem_blkN hi') r hr
    have ha := nA hn _ hR nz
    rw [STHPush.blk_eq hc] at hw ha
    exact ⟨sM.mono hle, sN.mono hle, hw.mono hle (Nat.le_refl _), ha.mono hle (Nat.le_refl _)⟩

/-- **`Hints::stream`'s search is `findIdx?` on the name.** -/
theorem SC.idx (c : SC m1 H R) : STStream.idxOf m1 = H.findIdx? (·.1 == nm1 m1) := by
  obtain ⟨-, hl, he⟩ := hintsAt_iff.mp c.hints
  have hlen : STStream.lenM m1 = H.length := hl
  unfold STStream.idxOf STStream.idxIn
  rw [hlen]
  refine (findIdx_eq _ H _ fun j hj => ?_).symm
  obtain ⟨-, nb, -⟩ := he j hj
  unfold STStream.hitAt
  rw [(ent_eq m1 j).1, (ent_eq m1 j).2]
  show _ = (H[j].1 == bytesOf m1.dmem (STStream.nmOf m1) (STStream.nOf m1))
  rw [← nb, bytesAt_eq, bytes_beq]

end

end

end X86.Pilot.STE
