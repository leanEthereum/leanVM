module

public import X86.Pilot.STEDefs
public import X86.Pilot.STHKeep

/-!
# `Hints::extend`: the model by turns

`hExt_succ`: turn `t` appends `os[t]` (`hApp`). `hApp_hit`, `hApp_miss`: `hApp` as `Hints::stream`'s result (stream
`i`, or an empty stream appended) whose entries take `es` (`appI`). `oAt t`: `other` before turn `t` (its first `t`
streams emptied).
-/

namespace X86.Pilot.STE

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees
open X86.Pilot.ADModel X86.Pilot.SampleVecModel X86.Pilot.STHPush

@[expose] public section

/-- Stream `i`'s entries with `es` appended. -/
def appI (hs : List Strm) (i : Nat) (es : List (List V)) : List Strm := hs.modify i fun s => (s.1, s.2 ++ es)

theorem hApp_hit {hs : List Strm} {name : List UInt8} {es : List (List V)} {i : Nat}
    (h : hs.findIdx? (·.1 == name) = some i) : hApp hs name es = appI hs i es := by
  unfold hApp; rw [h]; rfl

theorem hApp_miss {hs : List Strm} {name : List UInt8} {es : List (List V)} (h : hs.findIdx? (·.1 == name) = none) :
    hApp hs name es = appI (hs ++ [(name, [])]) hs.length es := by
  unfold hApp appI; rw [h, modify_last]; rfl

/-- **Turn `t`**: `os[t]` appended. -/
theorem hExt_succ (hs os : List Strm) {t : Nat} (ht : t < os.length) :
    hExt hs (os.take (t + 1)) = hApp (hExt hs (os.take t)) os[t].1 os[t].2 := by
  unfold hExt
  rw [List.take_succ_eq_append_getElem ht, List.foldl_append]
  rfl

/-- `other` before turn `t`. -/
def oAt (os : List Strm) (t : Nat) : List Strm := hEmpty (os.take t) ++ os.drop t

theorem oAt_zero (os : List Strm) : oAt os 0 = os := by simp [oAt, hEmpty]

theorem oAt_len (os : List Strm) : oAt os os.length = hEmpty os := by simp [oAt]

theorem oAt_length (os : List Strm) (t : Nat) : (oAt os t).length = os.length := by
  simp only [oAt, hEmpty, List.length_append, List.length_map, List.length_take, List.length_drop]
  omega

end

end X86.Pilot.STE
