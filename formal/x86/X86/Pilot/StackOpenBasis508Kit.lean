module

public import X86.Pilot.StackOpenBasis496Kit
public import X86.Pilot.StackOpenBasis400Kit

/-!
# `stack_open::open`'s basis: a lane's element (kit for `h508`)

`esAt_set` (a vector's elements after one element's 16 bytes are written), `vecE_getD`, `aE` (`a[c + l n_terms]`'s
address) and `aE_blk` (its bytes: in `A`'s block, mapped, none in the erased entry), `gL_blk` (`gamma`'s lane `l`),
`lam_sb` (`lambda_c`'s bytes are data memory at the base).
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenHead X86.Pilot.StackOpenBasis309

@[expose] public section

/-- **One element written**: the elements with entry `i` replaced. -/
theorem esAt_set {d d' : DataMem} {p : BitVec 64} {n i : Nat} (hi : i < n) (hnw : NoWrap p (16 * n))
    (hf : ∀ q, InRange p (16 * n) q → ¬InRange (p + BitVec.ofNat 64 (16 * i)) 16 q → d'.get? q = d.get? q)
    {lo hi' : BitVec 64}
    (hlo : word d' (p + BitVec.ofNat 64 (16 * i)) = lo) (hhi : word d' (p + BitVec.ofNat 64 (16 * i + 8)) = hi') :
    esAt d' p n = (esAt d p n).set i (pair hi' lo) := by
  have hnw' := hnw
  unfold NoWrap at hnw
  apply List.ext_getElem
  · simp [esAt]
  intro j h1 h2
  simp only [esAt, List.length_map, List.length_range] at h1
  rw [List.getElem_set]
  simp only [esAt, List.getElem_map, List.getElem_range]
  by_cases hj : i = j
  · subst hj
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    unfold eAt
    rw [hlo, hhi]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hj)]
    have key : ∀ o, o + 8 ≤ 16 →
        word d' (p + BitVec.ofNat 64 (16 * j + o)) = word d (p + BitVec.ofNat 64 (16 * j + o)) :=
      fun o ho => word_congr fun k hk => hf _ (by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_add hnw' (by omega)) fun h => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_add_iff (by omega),
          toNat_add_ofNat _ _ (by omega)] at h
        omega
    unfold eAt
    rw [key 8 (by decide), show 16 * j = 16 * j + 0 from rfl, key 0 (by decide)]

/-- An element of a vector's elements. -/
theorem vecE_getD {d : DataMem} {v : BitVec 64} {i : Nat} (h : i < lenAt d v) :
    (vecE d v).getD i 0 = eAt d (ptrAt d v) i := by
  unfold vecE esAt
  exact X86.Pilot.LeafBalanceEqTab.getD_map_range h

section
variable [XHostV] [AllocModel]

/-- `a[c + l n_terms]`'s address. -/
def aE (m : MachineData) (d : DataMem) (c l : Nat) : BitVec 64 := at' (ptrAt d (at' (B m) 560)) (16 * (c + l * ntOf m))

/-- **`a[c + l n_terms]`'s bytes**: in `A`'s block, mapped, not wrapping, none in the erased entry, apart from the
registry. -/
theorem aE_blk {m : MachineData} {lam : V} {c l : Nat} {d : DataMem} (tb : TabR m lam c l d)
    (hc : c < clN m + 1) (hl : l < 64) :
    (∀ q, InRange (aE m d c l) 16 q → InBlk d (at' (B m) 560) 16 q) ∧ Mapped d (aE m d c l) 16 ∧
      NoWrap (aE m d c l) 16 ∧ (∀ q, InRange (aE m d c l) 16 q → (mE m).dmem.get? q = none) ∧
      Apart (aE m d c l) 16 base size ∧ c + l * ntOf m < lenAt d (at' (B m) 560) ∧
      NoWrap (ptrAt d (at' (B m) 560)) (16 * lenAt d (at' (B m) 560)) := by
  have hlen : lenAt d (at' (B m) 560) = ntOf m * 2 ^ 6 := by
    have := congrArg List.length tb.aV
    simp only [vecE, esAt, aRows, List.length_map, List.length_range] at this
    exact this
  have hnt : c < ntOf m := by unfold ntOf; omega
  have hi : c + l * ntOf m < lenAt d (at' (B m) 560) := by
    rw [hlen]
    have := Nat.mul_le_mul_right (ntOf m) (show l + 1 ≤ 64 by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hle := tb.aO.vec.le
  have h0 : capAt d (at' (B m) 560) ≠ 0 := by omega
  obtain ⟨-, -, oM, oN, oA, -⟩ := tb.aO.vec.own h0
  have ho : 16 * (c + l * ntOf m) + 16 ≤ capAt d (at' (B m) 560) * 16 := by omega
  refine ⟨fun q hq => inR_shift hq ho, oM.shift ho, nw_sub oN ho, fun q hq => tb.aO.fr h0 q (inR_shift hq ho),
    apart_sub oA oN ho, hi, by unfold NoWrap at oN ⊢; omega⟩

omit [XHostV] in
/-- **`gamma`'s lane `l`**: in its block, mapped, not wrapping, none in the erased entry, apart from the registry. -/
theorem gL_blk {m : MachineData} {d : DataMem} {l : Nat} (gO : OwnV m d (at' (B m) 688) 16)
    (gLen : lenAt d (at' (B m) 688) = 64) (hl : l < 64) :
    (∀ q, InRange (at' (ptrAt d (at' (B m) 688)) (16 * l)) 16 q → InBlk d (at' (B m) 688) 16 q) ∧
      Mapped d (at' (ptrAt d (at' (B m) 688)) (16 * l)) 16 ∧ NoWrap (at' (ptrAt d (at' (B m) 688)) (16 * l)) 16 ∧
      (∀ q, InRange (at' (ptrAt d (at' (B m) 688)) (16 * l)) 16 q → (mE m).dmem.get? q = none) ∧
      Apart (at' (ptrAt d (at' (B m) 688)) (16 * l)) 16 base size ∧
      NoWrap (ptrAt d (at' (B m) 688)) 1024 := by
  have hle := gO.vec.le
  have h0 : capAt d (at' (B m) 688) ≠ 0 := by omega
  obtain ⟨-, -, oM, oN, oA, -⟩ := gO.vec.own h0
  have ho : 16 * l + 16 ≤ capAt d (at' (B m) 688) * 16 := by omega
  exact ⟨fun q hq => inR_shift hq ho, oM.shift ho, nw_sub oN ho, fun q hq => gO.fr h0 q (inR_shift hq ho),
    apart_sub oA oN ho, by unfold NoWrap at oN ⊢; omega⟩

/-- **`lambda_c`'s bytes are data memory at the base.** -/
theorem lam_sb {C : Callees} {K : Nat} {m : MachineData} {lam : V} {phi : List V} {sb st : MachineState}
    (hb : BaseA C K m lam phi sb st) {c : Nat} (hc : c < clN m + 1) :
    lamP m st.data.dmem c = lamP m sb.data.dmem c ∧
      ∀ q, InRange (lamP m st.data.dmem c) 16 q → (sb.data.dmem.get? q).isSome := by
  obtain ⟨hp, -⟩ := hdr_in (a := at' (B m) 1128) (o := 0) (by decide) fun q hq => hb.since.kb q (.inl hq)
  rw [show at' (at' (B m) 1128) 0 = at' (B m) 1128 from BitVec.add_zero _] at hp
  have e : lamP m st.data.dmem c = lamP m sb.data.dmem c := by unfold lamP; rw [hp]
  obtain ⟨lM, -, -, -⟩ := lam_blk hb.fx hc
  exact ⟨e, fun q hq => mapped_get lM (by rw [← e]; exact hq)⟩

end

end

end X86.Pilot.StackOpenBasis
