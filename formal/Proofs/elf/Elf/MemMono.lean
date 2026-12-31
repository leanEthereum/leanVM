module

public import Kraken.Mem
public import Bridge.Elf.ReadRegions
import all Kraken.Mem

/-!
# Data-memory monotonicity and framing for Kraken `Mem 64`

Proves that `Mem.loadBytes` and `Mem.loadInt` are monotone under sub-memory inclusion (`MemSub`),
and that `Mem.storeBytes` and `Mem.storeInt` on already-mapped bytes preserve sub-memory inclusion,
exact mapped domain, and every byte outside the sub-memory's domain (`MemFrame`).
-/

namespace NativeRustc

@[expose] public section

/-- `d₁` is a sub-memory of `d₂`: every mapped byte in `d₁` has the same value in `d₂`. -/
def MemSub (d₁ d₂ : Mem 64) : Prop :=
  ∀ p b, d₁.get? p = some b → d₂.get? p = some b

/-- Framing invariant relating an initial sub-memory `d₀` and initial superset `d₂₀` to an evolved
sub-memory `d₁` and superset `d₂`: `d₁ ⊆ d₂`, `dom(d₁) = dom(d₀)`, and `d₂` agrees with `d₂₀`
everywhere outside `dom(d₀)`. -/
structure MemFrame (d₀ d₂₀ d₁ d₂ : Mem 64) : Prop where
  sub : MemSub d₁ d₂
  dom : ∀ p, d₁.get? p = none ↔ d₀.get? p = none
  out : ∀ p, d₀.get? p = none → d₂.get? p = d₂₀.get? p

end

public section

theorem MemSub.refl (d : Mem 64) : MemSub d d := fun _ _ h => h

theorem MemSub.trans {d₁ d₂ d₃ : Mem 64} (h₁ : MemSub d₁ d₂) (h₂ : MemSub d₂ d₃) :
    MemSub d₁ d₃ := fun p b h => h₂ p b (h₁ p b h)

theorem MemFrame.init {d₀ d₂₀ : Mem 64} (h : MemSub d₀ d₂₀) : MemFrame d₀ d₂₀ d₀ d₂₀ where
  sub := h
  dom _ := Iff.rfl
  out _ _ := rfl

theorem restrictMemory_sub (d : Mem 64) (areas : List (BitVec 64 × Nat)) :
    MemSub (restrictMemory d areas) d := by
  intro p b h
  by_cases hr : ReadRegions areas p
  · obtain ⟨⟨a, n⟩, ha, i, hi, rfl⟩ := hr
    rwa [restrictMemory_inside d ha hi] at h
  · rw [restrictMemory_outside d hr] at h
    cases h

private theorem mapM_loop_id_some_iff {α : Type} :
    ∀ (xs : List (Option α)) (acc ys : List α),
      List.mapM.loop id xs acc = some ys ↔
        ∃ zs, xs = zs.map some ∧ ys = acc.reverse ++ zs
  | [], acc, ys => by
    simp only [List.mapM.loop, Option.pure_def, Option.some.injEq]
    constructor
    · intro h
      exact ⟨[], rfl, by simpa using h.symm⟩
    · rintro ⟨zs, hzs, rfl⟩
      cases zs with
      | nil => simp
      | cons _ _ => cases hzs
  | x :: xs, acc, ys => by
    cases x with
    | none =>
      simp only [List.mapM.loop, id_eq, Option.bind_eq_bind, Option.bind_none, reduceCtorEq,
        false_iff]
      rintro ⟨zs, hzs, _⟩
      cases zs with
      | nil => cases hzs
      | cons _ _ => simp at hzs
    | some a =>
      simp only [List.mapM.loop, id_eq, Option.bind_eq_bind, Option.bind_some]
      rw [mapM_loop_id_some_iff xs (a :: acc) ys]
      constructor
      · rintro ⟨zs, rfl, rfl⟩
        exact ⟨a :: zs, rfl, by simp [List.reverse_cons, List.append_assoc]⟩
      · rintro ⟨zs, hzs, rfl⟩
        cases zs with
        | nil => cases hzs
        | cons z zs =>
          simp only [List.map_cons, List.cons.injEq, Option.some.injEq] at hzs
          obtain ⟨rfl, rfl⟩ := hzs
          exact ⟨zs, rfl, by simp [List.reverse_cons, List.append_assoc]⟩

private theorem mapM_id_some_iff {α : Type} {xs : List (Option α)} {ys : List α} :
    xs.mapM id = some ys ↔ xs = ys.map some := by
  show List.mapM.loop id xs [] = some ys ↔ xs = ys.map some
  rw [mapM_loop_id_some_iff]
  constructor
  · rintro ⟨zs, rfl, rfl⟩
    simp
  · intro h
    exact ⟨ys, h, by simp⟩

theorem loadBytes_some_get? {d : Mem 64} {a : BitVec 64} {n : Nat} {bs : List UInt8}
    (h : Mem.loadBytes d a n = some bs) :
    bs.length = n ∧ ∀ i, i < n → d.get? (a + BitVec.ofNat 64 i) = bs[i]? := by
  unfold Mem.loadBytes at h
  have hmap := mapM_id_some_iff.mp h
  have hlen : n = bs.length := by
    have := congrArg List.length hmap
    simpa using this
  refine ⟨hlen.symm, fun i hi => ?_⟩
  have hget := congrArg (·[i]?) hmap
  simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some,
    List.getElem?_eq_getElem (by omega : i < bs.length), Option.some.injEq] at hget
  rw [List.getElem?_eq_getElem (by omega : i < bs.length)]
  exact hget

theorem loadBytes_mono {d₁ d₂ : Mem 64} (hsub : MemSub d₁ d₂) {a : BitVec 64} {n : Nat}
    {bs : List UInt8} (h : Mem.loadBytes d₁ a n = some bs) :
    Mem.loadBytes d₂ a n = some bs := by
  obtain ⟨hlen, hget⟩ := loadBytes_some_get? h
  unfold Mem.loadBytes
  rw [mapM_id_some_iff]
  apply List.ext_getElem (by simpa using hlen.symm)
  intro i hi₁ hi₂
  have hi : i < n := by simpa using hi₁
  have hbi : i < bs.length := by omega
  simp only [List.getElem_map, List.getElem_range]
  have h1 := hget i hi
  rw [List.getElem?_eq_getElem hbi] at h1
  exact hsub _ _ h1

theorem loadInt_mono {d₁ d₂ : Mem 64} (hsub : MemSub d₁ d₂) {a : BitVec 64} {n : Nat}
    {v : Int} (h : Mem.loadInt d₁ a n = some v) :
    Mem.loadInt d₂ a n = some v := by
  unfold Mem.loadInt at h ⊢
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [loadBytes_mono hsub hbs]
  rfl

theorem loadInt_some_mapped {d : Mem 64} {a : BitVec 64} {n : Nat} {v : Int}
    (h : Mem.loadInt d a n = some v) :
    ∀ i < n, (d.get? (a + BitVec.ofNat 64 i)).isSome := by
  unfold Mem.loadInt at h
  obtain ⟨bs, hbs, _⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hlen, hget⟩ := loadBytes_some_get? hbs
  intro i hi
  have h1 := hget i hi
  rw [List.getElem?_eq_getElem (by omega : i < bs.length)] at h1
  rw [h1]
  rfl

theorem get?_storeBytes {d : Mem 64} {a : BitVec 64} {bs : List UInt8} (p : BitVec 64) :
    (Mem.storeBytes d a bs).get? p = ((bs.At a).get? p).or (d.get? p) := by
  simp only [Mem.storeBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.getElem?_union]

theorem storeBytes_frame {d₀ d₂₀ d₁ d₂ : Mem 64} (hf : MemFrame d₀ d₂₀ d₁ d₂)
    {a : BitVec 64} {bs : List UInt8}
    (hm : ∀ i < bs.length, (d₁.get? (a + BitVec.ofNat 64 i)).isSome) :
    MemFrame d₀ d₂₀ (Mem.storeBytes d₁ a bs) (Mem.storeBytes d₂ a bs) where
  sub p b h := by
    rw [get?_storeBytes] at h ⊢
    cases hat : (bs.At a).get? p with
    | some v =>
      rw [hat] at h
      simp only [Option.some_or] at h ⊢
      exact h
    | none =>
      rw [hat] at h
      simp only [Option.none_or] at h ⊢
      exact hf.sub p b h
  dom p := by
    rw [get?_storeBytes]
    cases hat : (bs.At a).get? p with
    | some v =>
      simp only [Option.some_or, reduceCtorEq, false_iff]
      have hmem : p ∈ bs.At a := by
        rw [Std.ExtHashMap.mem_iff_isSome_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, hat]
        rfl
      obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs a p).mp hmem
      have hsome := hm i hi
      intro hnone
      have h1none := (hf.dom _).mpr hnone
      rw [h1none] at hsome
      cases hsome
    | none =>
      simp only [Option.none_or]
      exact hf.dom p
  out p hp := by
    rw [get?_storeBytes]
    have hnotmem : p ∉ bs.At a := by
      intro hmem
      obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs a p).mp hmem
      have hsome := hm i hi
      have h1none := (hf.dom _).mpr hp
      rw [h1none] at hsome
      cases hsome
    have hnone : (bs.At a).get? p = none := by
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_eq_none hnotmem]
    rw [hnone, Option.none_or]
    exact hf.out p hp

theorem storeInt_frame {d₀ d₂₀ d₁ d₂ : Mem 64} (hf : MemFrame d₀ d₂₀ d₁ d₂)
    {a : BitVec 64} {n : Nat} {v₀ : Int} (hm : Mem.loadInt d₁ a n = some v₀) (v : Int) :
    MemFrame d₀ d₂₀ (Mem.storeInt d₁ a n v) (Mem.storeInt d₂ a n v) := by
  refine storeBytes_frame hf fun i hi => ?_
  rw [Int.toBytes_length] at hi
  exact loadInt_some_mapped hm i hi

end

end NativeRustc
