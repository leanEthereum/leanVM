module

public import X86.Pilot.TB2LvPush

/-!
# Pilot: `AggregateClaims::to_bytes` with the registry kept

`specLv`: `spec` with `PostLv`, every entry of the registry at a byte of data memory at the entry kept. The vector's
buffers were not data memory at the entry, and `spec_extend`'s `PostLv` keeps the dangling pointer's entry, so every
call keeps those entries (`extCallL`, `growCallL`); the walks write the frame and `out` only.
-/

namespace X86.Pilot.ToBytes2

open X86.Sym X86.Code.F.To_bytes_2 X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Cfg X86.Pilot.MallocKit

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **The contract with the registry kept**: `spec`, with `PostLv` (`spec_extend` by `SpecExtend.PostLv`). -/
theorem specLv {k : Nat} (hp : Placed code k) (hse : Spec (Labels.label seL) SpecExtend.Pre SpecExtend.PostLv)
    (hgo : Spec (Labels.label goL) (GrowNNInline.Pre 1 1 GrowNNOne4.nc) (GrowNNInline.Post 1 1 GrowNNOne4.nc)) :
    Spec (Host.addrOf k) Pre PostLv := by
  intro m hpre
  have hL := hpre.lenOk
  have l1 := len_encC m.dmem (ptr1 m) (cnt1 m)
  have l2 := len_encC m.dmem (ptr2 m) (cnt2 m)
  have h49 : Eventually (stepX) (AtCL k m (encC m.dmem (ptr1 m) (cnt1 m)) 49) ⟨m, Host.addrOf k⟩ := by
    refine Eventually.bind (entryL hp hse hpre) fun st h1 => ?_
    rcases h1 with ⟨h0, hA⟩ | hH
    · refine .done _ ?_
      unfold encC
      rw [h0, Nat.mul_zero, show bytesOf m.dmem (ptr1 m) 0 = [] from rfl, List.append_nil]
      exact hA
    · exact loopL hp hse hpre ⟨hpre.aMap, hpre.aNw, hpre.aW, hpre.aG⟩
        (by simp only [le8, List.length_map, List.length_range]; omega) wL29 wM42 wE47' _ 0 st rfl hH
  have h86 : Eventually (stepX)
      (AtCL k m (encC m.dmem (ptr1 m) (cnt1 m) ++ encC m.dmem (ptr2 m) (cnt2 m)) 86) ⟨m, Host.addrOf k⟩ := by
    refine Eventually.bind h49 fun st hA => ?_
    refine Eventually.bind (c49L hp hse hpre (by omega) st hA) fun st' h2 => ?_
    rcases h2 with ⟨h0, hA'⟩ | hH
    · refine .done _ ?_
      unfold encC at hA' ⊢
      rw [h0, Nat.mul_zero, show bytesOf m.dmem (ptr2 m) 0 = [] from rfl, List.append_nil]
      exact hA'
    · have := loopL hp hse hpre ⟨hpre.bMap, hpre.bNw, hpre.bW, hpre.bG⟩
        (by simp only [List.length_append, le8, List.length_map, List.length_range]; omega) wL66 wM79 wE84 _ 0 st'
        rfl hH
      unfold encC
      simp only [List.append_assoc] at this ⊢
      exact this
  refine Eventually.bind h86 fun st hA => ?_
  refine Eventually.bind (tailL hp hpre st hA) fun st' h5 => ?_
  rcases h5 with ⟨ht, hT, hR⟩ | ⟨ht, hT⟩
  · have hbs : encC m.dmem (ptr1 m) (cnt1 m) ++ encC m.dmem (ptr2 m) (cnt2 m) ++ [1] ++
        bytesOf m.dmem (selfOf m + BitVec.ofNat 64 49) 32 = enc m := by
      unfold enc encT
      simp only [ht, ↓reduceIte]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rcases hT with ⟨hT, hfull⟩ | ⟨hT, hroom⟩
    · refine Eventually.bind (growL hp hgo hpre wG130_ok (by simp only [List.length_append]; omega) w130 w134 st' hT
        hfull) fun st'' ⟨hT', hroom', hR'⟩ => ?_
      exact push96L hp hse hpre hbs (by simp only [List.length_append]; omega) st'' hT' hroom' (hR' hR)
    · exact push96L hp hse hpre hbs (by simp only [List.length_append]; omega) st' hT hroom hR
  · have hbs : encC m.dmem (ptr1 m) (cnt1 m) ++ encC m.dmem (ptr2 m) (cnt2 m) ++ [0] = enc m := by
      unfold enc encT
      simp only [ht, ↓reduceIte]
    rcases hT with ⟨hT, hfull⟩ | ⟨hT, hroom⟩
    · refine Eventually.bind (growL hp hgo hpre wG135_ok (by simp only [List.length_append]; omega) w135 w138' st' hT
        hfull) fun st'' ⟨hT', hroom', _⟩ => ?_
      exact p112L hp hpre hbs (by simp only [List.length_append]; omega) st'' hT' hroom'
    · exact p112L hp hpre hbs (by simp only [List.length_append]; omega) st' hT hroom

end

end

end X86.Pilot.ToBytes2
