module

public import X86.Pilot.NC35BodyPre5
import all X86.Pilot.NC35BodyWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): a turn of the runs' initialization loop

From the loop's head at run `r` (91): run `r`'s tag byte zeroed, `memset` of its sums and mass (2064 bytes from 1056),
the counters stepped, to the next run's head or past the last run to 104 (`lturn`).
-/

namespace X86.Pilot.NC35BodyPre6

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_77bcc9ac X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre5

@[expose] public section

theorem word_zero_of {d : DataMem} {a : BitVec 64} {n : Nat} (h : bytesOf d a n = List.replicate n 0)
    (hm : Mapped d a n) {o : Nat} (ho : o + 8 ≤ n) : word d (a + BitVec.ofNat 64 o) = 0 := by
  have hget : ∀ i < 8, d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = some ((fun _ => (0 : UInt8)) i) :=
    fun i hi => by
      rw [← add_ofNat_add]
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm (o + i) (by omega))
      have hb := congrArg (fun l => l[o + i]?) h
      simp only [bytesOf, List.getElem?_map, List.getElem?_range (show o + i < n by omega), Option.map_some, hy,
        Option.getD_some, List.getElem?_replicate, show o + i < n by omega, ↓reduceIte] at hb
      rw [hy, hb]
  unfold word
  rw [loadInt_of_get? _ _ 8 _ hget]
  rfl

variable [AllocModel]

/-- The saves and the return address miss a change below them or apart from the stack. -/
theorem sv_safe' {m : MachineData} (hpre : Pre m) {X : BitVec 64 → Prop}
    (hX : ∀ q, X q → q.toNat < (SA m).toNat ∨ ¬InRange (Z m) (stack + 8200) q) :
    ∀ p ∈ svWs m, ∀ j < 8, ¬X (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  intro p hp j hj h
  obtain ⟨i1, i2⟩ := sv_in hpre p hp j hj
  rcases hX _ h with h | h
  · omega_only [h, i1]
  · exact h (by rw [inRange_iff (by omega_only [h5])]; omega_only [i1, i2, h0, h1])

variable [XHostV]

end

end X86.Pilot.NC35BodyPre6
