module

public import X86.Auto.FRecFr

/-!
# `fors_recover`: a leaf's frame writes, by ranges

`frameSame`: a leaf whose writes in region 0 all lie below `lo` or from `hi` on keeps the frame bytes `[lo, hi)`.
-/

namespace X86.Auto.FRec

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat}

omit [AllocModel] in
/-- A leaf keeps the frame bytes `[lo, hi)` its writes (all in region 0) miss. -/
theorem frameSame {m0 : MachineData} {O : List (BitVec 64 × Nat)} {A : Cut2H}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}
    (hA : At2H k m0 560 O A P g st) (hr0 : A.rs[0]? = some (17, 568))
    (hm : Match (A.envAt k g st.data) S st'.data) {lo hi : Nat} (hhi : hi ≤ 568)
    (hL : ∀ q ∈ limOf S, q.1 = 0 ∧ (q.2.2 ≤ lo ∨ hi ≤ q.2.1)) :
    SameOn st.data.dmem st'.data.dmem (g 17 + BitVec.ofNat 64 lo, hi - lo) := by
  intro a ha
  have hso := hm.sameOutside_within hA.wf (writesWithin_limOf S)
  have hb : (A.envAt k g st.data).regions[0]? = some (g 17, 568) := by
    show (A.regions g)[0]? = _
    rw [Cut.regions_get, hr0]
    rfl
  have hn := hA.wf.noWrap 0 (g 17) 568 hb
  refine (hso a fun ⟨p, hp, b, sz, hb', h1, h2⟩ => ?_)
  obtain ⟨h0, h128⟩ := hL p hp
  rw [h0, hb, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, -⟩ := hb'
  have hin : InRange (g 17 + BitVec.ofNat 64 lo) (hi - lo) a := ha
  rcases Nat.lt_or_ge lo hi with hlh | hlh
  · have hn' : (g 17 + BitVec.ofNat 64 lo).toNat + (hi - lo) ≤ 2 ^ 64 := by
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    rw [inRange_iff hn', toNat_add_ofNat _ _ (by omega)] at hin
    omega
  · unfold InRange at hin
    omega

end

end

end X86.Auto.FRec
