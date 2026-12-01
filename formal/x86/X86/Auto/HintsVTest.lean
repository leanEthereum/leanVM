module

public import X86.Auto.HintsPushV

/-!
# Two pushes in a row as views (a test of `HintsV`)

The shape of a loop that pushes each turn (`path_fold`'s `visit`, `Hints_lean_sphincs_hints`): a push by
`Hints::push`'s views contract, `malloc`'s fresh block for the next entry, the entry's writes, the next push. The
views at the end are the caller's owned and read-only cells again, the streams pushed twice.
-/

namespace X86.Auto.HintsPush

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit X86.Auto.V
open X86.Pilot.ADCallees (Strm hPush vecV)
open X86.Pilot.ADCallees.HPush (hOf nameOf eOf)
open X86.Pilot.MallocKit (W)

@[expose] public section

/-- **Two pushes compose**: the second push's precondition views come from the first's postcondition, `malloc`'s
block and the writes of the entry. -/
theorem twoPushes [AllocModel] {K : Nat} {hs : List Strm} {m1 m2 m3 m4 : MachineData} {d : DataMem}
    {own ro F0 F1 : List Rng} {I1 I0 I I2 : List Nat} {iH : Nat} {p : BitVec 64} {n : Nat}
    (hV : HintsV m1.dmem (own ++ [blk m1]) ro (hOf m1) hs) (hH : own[iH]? = some (hOf m1, 24))
    (hq1 : PostV K hs m1 m2) (hF1 : All2 (WIn own) I1 [(hOf m1, 24), (W K m1, stack + K)])
    (he : Eff m2.dmem d F0) (hF0 : All2 (WIn own) I0 F0) (h0 : iH ∉ I0) (hf : Fresh m2.dmem d p n)
    (ha : Adds m2.dmem d p n)
    (hso : SameOutside d m3.dmem fun a => ∃ c ∈ F1, In c a) (hk : Kept d m3.dmem)
    (hF : All2 (WIn (own ++ [(p, n)])) I F1) (h1 : iH ∉ I)
    (hv3 : hOf m3 = hOf m1) (hb : blk m3 = (p, n))
    (hq2 : PostV K (hPush hs (nameOf m1) (vecV m1.dmem (eOf m1))) m3 m4)
    (hF2 : All2 (WIn own) I2 [(hOf m3, 24), (W K m3, stack + K)]) :
    HintsV m4.dmem own ro (hOf m1)
      (hPush (hPush hs (nameOf m1) (vecV m1.dmem (eOf m1))) (nameOf m3) (vecV m3.dmem (eOf m3))) := by
  obtain ⟨hV2, -, -⟩ := postOf hV hq1 hF1
  obtain ⟨hV3, -, -⟩ := hV2.fresh he hF0 hH h0 hf ha
  have hH' : (own ++ [(p, n)])[iH]? = some (hOf m1, 24) := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hH).1]
    exact hH
  obtain ⟨hV4, -, -, -⟩ := hV3.leafC hF hso hk hH' h1
  rw [← hb, ← hv3] at hV4
  have := (postOf hV4 hq2 hF2).1
  rwa [hv3] at this

end

end X86.Auto.HintsPush
