module

public import X86.Pilot.STEModel

/-!
# `Hints::extend`: the model's sizes

`cs hs`: the entries the streams hold. `hExt` keeps the names `hs` and `os` hold (`hExt_names`), adds `os`'s entries
(`hExt_cs`) and at most `os`'s streams (`hExt_len`). `oAt_succ`: turn `t` empties `other`'s stream `t`.
-/

namespace X86.Pilot.STE

open X86 X86.Model X86.Pilot.ADCallees X86.Pilot.ADModel X86.Pilot.SampleVecModel X86.Pilot.STHPush

@[expose] public section

/-- The entries the streams hold. -/
def cs (hs : List Strm) : Nat := (hs.map fun s => s.2.length).sum

theorem cs_append (a b : List Strm) : cs (a ++ b) = cs a + cs b := by
  simp [cs]

theorem cs_cons (s : Strm) (a : List Strm) : cs (s :: a) = s.2.length + cs a := by
  simp [cs]

theorem modify_split {α : Type} {l : List α} {i : Nat} (h : i < l.length) :
    l = l.take i ++ l[i] :: l.drop (i + 1) := by
  rw [← List.drop_eq_getElem_cons h, List.take_append_drop]

theorem appI_fst (hs : List Strm) (i : Nat) (es : List (List V)) : (appI hs i es).map Prod.fst = hs.map Prod.fst := by
  unfold appI
  rcases Nat.lt_or_ge i hs.length with h | h
  · rw [List.modify_eq_take_cons_drop h]
    have hm := modify_split (l := hs.map Prod.fst) (i := i) (by simpa using h)
    rw [List.getElem_map] at hm
    simp only [List.map_append, List.map_cons, List.map_take, List.map_drop]
    exact hm.symm
  · rw [List.modify_eq_self h]

theorem appI_cs {hs : List Strm} {i : Nat} (es : List (List V)) (h : i < hs.length) :
    cs (appI hs i es) = cs hs + es.length := by
  unfold appI
  rw [List.modify_eq_take_cons_drop h]
  conv => rhs; rw [modify_split h]
  simp only [cs_append, cs_cons, List.length_append]
  omega

theorem appI_cnt {hs : List Strm} {i : Nat} (es : List (List V)) (h : i < hs.length) :
    (appI hs i es)[i]'(by simp [appI, h]) = (hs[i].1, hs[i].2 ++ es) := by
  simp [appI]

theorem appI_length (hs : List Strm) (i : Nat) (es : List (List V)) : (appI hs i es).length = hs.length := by
  simp [appI]

theorem le_cs {hs : List Strm} {i : Nat} (h : i < hs.length) : hs[i].2.length ≤ cs hs := by
  conv => rhs; rw [modify_split h]
  simp only [cs_append, cs_cons]
  omega

theorem hApp_cs (hs : List Strm) (name : List UInt8) (es : List (List V)) :
    cs (hApp hs name es) = cs hs + es.length := by
  rcases e : hs.findIdx? (·.1 == name) with _ | i
  · rw [hApp_miss e, appI_cs _ (by simp), cs_append]
    simp [cs]
  · rw [hApp_hit e, appI_cs _ (List.findIdx?_eq_some_iff_findIdx_eq.mp e).1]

theorem hApp_len (hs : List Strm) (name : List UInt8) (es : List (List V)) :
    (hApp hs name es).length ≤ hs.length + 1 := by
  rcases e : hs.findIdx? (·.1 == name) with _ | i
  · rw [hApp_miss e, appI_length]
    simp
  · rw [hApp_hit e, appI_length]
    omega

theorem hApp_names (hs : List Strm) (name : List UInt8) (es : List (List V)) :
    ∀ x ∈ (hApp hs name es).map Prod.fst, x ∈ hs.map Prod.fst ∨ x = name := by
  intro x hx
  rcases e : hs.findIdx? (·.1 == name) with _ | i
  · rw [hApp_miss e, appI_fst] at hx
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hx
    exact hx
  · rw [hApp_hit e, appI_fst] at hx
    exact .inl hx

theorem foldl_props (os : List Strm) : ∀ acc : List Strm,
    cs (os.foldl (fun a s => hApp a s.1 s.2) acc) = cs acc + cs os ∧
      (os.foldl (fun a s => hApp a s.1 s.2) acc).length ≤ acc.length + os.length ∧
      ∀ x ∈ (os.foldl (fun a s => hApp a s.1 s.2) acc).map Prod.fst, x ∈ acc.map Prod.fst ∨ x ∈ os.map Prod.fst := by
  induction os with
  | nil => intro acc; simp [cs]
  | cons s os ih =>
    intro acc
    obtain ⟨h1, h2, h3⟩ := ih (hApp acc s.1 s.2)
    refine ⟨?_, ?_, fun x hx => ?_⟩
    · rw [List.foldl_cons, h1, hApp_cs, cs_cons]
      omega
    · rw [List.foldl_cons]
      have := hApp_len acc s.1 s.2
      simp only [List.length_cons]
      omega
    · rw [List.foldl_cons] at hx
      rcases h3 x hx with h | h
      · rcases hApp_names acc s.1 s.2 x h with h' | h'
        · exact .inl h'
        · exact .inr (by simp [h'])
      · exact .inr (by simp [h])

theorem hExt_cs (hs os : List Strm) : cs (hExt hs os) = cs hs + cs os := (foldl_props os hs).1

theorem hExt_len (hs os : List Strm) : (hExt hs os).length ≤ hs.length + os.length := (foldl_props os hs).2.1

theorem hExt_names (hs os : List Strm) :
    ∀ x ∈ (hExt hs os).map Prod.fst, x ∈ hs.map Prod.fst ∨ x ∈ os.map Prod.fst := (foldl_props os hs).2.2

theorem cs_take (os : List Strm) (t : Nat) : cs (os.take t) ≤ cs os := by
  conv => rhs; rw [← List.take_append_drop t os]
  rw [cs_append]
  omega

/-- `other` before turn `t`, stream `t`: as it was. -/
theorem oAt_get {os : List Strm} {t : Nat} (ht : t < os.length) :
    (oAt os t)[t]'(by rw [oAt_length]; exact ht) = os[t] := by
  have h1 : (oAt os t)[t]? = os[t]? := by
    unfold oAt hEmpty
    rw [List.getElem?_append_right (by simp; omega)]
    simp [Nat.min_eq_left (Nat.le_of_lt ht)]
  rw [List.getElem?_eq_getElem (by rw [oAt_length]; exact ht), List.getElem?_eq_getElem ht] at h1
  exact Option.some.inj h1

/-- Turn `t` empties `other`'s stream `t`. -/
theorem oAt_succ {os : List Strm} {t : Nat} (ht : t < os.length) :
    oAt os (t + 1) = (oAt os t).modify t fun s => (s.1, []) := by
  unfold oAt hEmpty
  rw [List.take_succ_eq_append_getElem ht, List.map_append, List.append_assoc]
  have hl : (List.map (fun s : Strm => (s.1, ([] : List (List V)))) (List.take t os)).length = t := by simp; omega
  generalize List.map (fun s : Strm => (s.1, ([] : List (List V)))) (List.take t os) = A at hl ⊢
  subst hl
  rw [List.modify_eq_take_cons_drop (by simp; omega), List.take_left' rfl,
    List.getElem_append_right (Nat.le_refl _), List.drop_length_add_append]
  simp [List.drop_drop, Nat.add_comm]

end

end X86.Pilot.STE
