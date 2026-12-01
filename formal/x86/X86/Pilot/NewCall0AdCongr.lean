module

public import X86.Pilot.NewCall0SModel
public import X86.Pilot.ImageFacts
import all Kraken.Mem

/-!
# `New_call`'s adapter: a signer model reads only its element and `g_pow`'s tables

`Ag N d1 T1 d2 T2`: the `N` bytes from `T1` in `d1` are those from `T2` in `d2`. Reads inside them agree (`Ag.bytes`,
`Ag.wd`, `Ag.wdN`, `Ag.w128`); `cnt` (`g_pow` over the tables in memory) agrees between memories with the image
loaded (`cnt_eq`); `ag_of`: two mapped ranges with the same bytes agree. The fold and `flatMap` congruences over a
list's members.
-/

namespace X86.Pilot.NewCall0AdCongr

open X86 X86.Alloc X86.Pilot.ADCallees

@[expose] public section

/-- **The `N` bytes from `T1` in `d1` are those from `T2` in `d2`.** -/
def Ag (N : Nat) (d1 : DataMem) (T1 : BitVec 64) (d2 : DataMem) (T2 : BitVec 64) : Prop :=
  ∀ j < N, d1.get? (T1 + BitVec.ofNat 64 j) = d2.get? (T2 + BitVec.ofNat 64 j)

section
variable {N : Nat} {d1 d2 : DataMem} {T1 T2 : BitVec 64}

theorem Ag.at (h : Ag N d1 T1 d2 T2) {o n : Nat} (hle : o + n ≤ N) :
    ∀ i < n, d1.get? (T1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d2.get? (T2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  intro i hi
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

theorem Ag.bytes (h : Ag N d1 T1 d2 T2) {o n : Nat} (hle : o + n ≤ N) :
    bytesOf d1 (T1 + BitVec.ofNat 64 o) n = bytesOf d2 (T2 + BitVec.ofNat 64 o) n := by
  unfold bytesOf
  exact List.map_congr_left fun i hi => by rw [h.at hle i (List.mem_range.mp hi)]

theorem Ag.load (h : Ag N d1 T1 d2 T2) {o n : Nat} (hle : o + n ≤ N) :
    Mem.loadInt d1 (T1 + BitVec.ofNat 64 o) n = Mem.loadInt d2 (T2 + BitVec.ofNat 64 o) n := by
  unfold Mem.loadInt Mem.loadBytes
  rw [List.map_congr_left fun i hi => h.at hle i (List.mem_range.mp hi)]

theorem Ag.wd (h : Ag N d1 T1 d2 T2) {o : Nat} (hle : o + 8 ≤ N) :
    word d1 (T1 + BitVec.ofNat 64 o) = word d2 (T2 + BitVec.ofNat 64 o) := by
  unfold X86.word
  rw [h.load hle]

theorem Ag.wdN (h : Ag N d1 T1 d2 T2) {o n : Nat} (hle : o + n ≤ N) :
    wordN d1 (T1 + BitVec.ofNat 64 o) n = wordN d2 (T2 + BitVec.ofNat 64 o) n := by
  unfold X86.wordN
  rw [h.load hle]

theorem Ag.w128 (h : Ag N d1 T1 d2 T2) {o : Nat} (hle : o + 16 ≤ N) :
    word128 d1 (T1 + BitVec.ofNat 64 o) = word128 d2 (T2 + BitVec.ofNat 64 o) := by
  unfold word128
  rw [BitVec.add_assoc T1, ← BitVec.ofNat_add, BitVec.add_assoc T2, ← BitVec.ofNat_add,
    h.wd (o := o + 8) (by omega), h.wd (by omega)]

/-- Two mapped ranges with the same bytes agree. -/
theorem ag_of (h1 : Mapped d1 T1 N) (h2 : Mapped d2 T2 N) (hb : bytesAt d1 T1 N = bytesAt d2 T2 N) :
    Ag N d1 T1 d2 T2 := by
  intro j hj
  have e := congrArg (·[j]?) hb
  simp only [bytesAt, List.getElem?_map, List.getElem?_range hj, Option.map_some] at e
  obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp (h1 j hj)
  obtain ⟨v2, hv2⟩ := Option.isSome_iff_exists.mp (h2 j hj)
  rw [hv1, hv2] at e ⊢
  simpa using e

end

theorem foldl_congr2 {α β : Type} {l : List α} {f g : β → α → β} {a b : β} (hab : a = b)
    (h : ∀ x ∈ l, ∀ c, f c x = g c x) : l.foldl f a = l.foldl g b := by
  subst hab
  induction l generalizing a with
  | nil => rfl
  | cons x t ih =>
    simp only [List.foldl_cons]
    rw [h x (by simp) a]
    exact ih (fun y hy => h y (by simp [hy]))

theorem flatMap_congr2 {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.flatMap_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem len_toList (t : ByteArray) : t.data.toList.length = t.size := by rw [Array.length_toList]; rfl

section
variable [XHostV]

/-- `g_pow`'s words agree between memories with the image loaded. -/
theorem gWords {m1 m2 : MachineData} (h1 : X86.Code.ImageLoaded m1) (h2 : X86.Code.ImageLoaded m2) {k : Nat}
    (hk : k < 65536) :
    word m1.dmem (GPow.loT + BitVec.ofNat 64 (8 * k)) = word m2.dmem (GPow.loT + BitVec.ofNat 64 (8 * k)) ∧
      word m1.dmem (GPow.hiT + BitVec.ofNat 64 (8 * k)) = word m2.dmem (GPow.hiT + BitVec.ofNat 64 (8 * k)) := by
  have g1 := ImageFacts.gPow_tables h1
  have g2 := ImageFacts.gPow_tables h2
  have lL : X86.Tables.gLow.data.toList.length = 524288 := (len_toList _).trans X86.Tables.gLow_size
  have lH : X86.Tables.gHigh.data.toList.length = 524288 := (len_toList _).trans X86.Tables.gHigh_size
  refine ⟨word_congr fun i hi => ?_, word_congr fun i hi => ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, g1.1 _ (by omega), g2.1 _ (by omega)]
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, g1.2 _ (by omega), g2.2 _ (by omega)]

/-- **`count` agrees** between memories with the image loaded. -/
theorem cnt_eq {m1 m2 : MachineData} (h1 : X86.Code.ImageLoaded m1) (h2 : X86.Code.ImageLoaded m2) :
    NewCall0XModel.cnt m1.dmem = NewCall0XModel.cnt m2.dmem := by
  funext n
  unfold NewCall0XModel.cnt DigH.gpE
  have h32 : (BitVec.ofNat 64 n).toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  split
  · rw [(gWords h1 h2 (by omega)).1]
  · rw [(gWords h1 h2 (Nat.mod_lt _ (by decide))).1, (gWords h1 h2 (by omega)).2]

end

end

end X86.Pilot.NewCall0AdCongr
