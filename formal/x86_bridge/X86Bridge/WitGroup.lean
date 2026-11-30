module

public import X86Bridge.WitXStrm
public import X86.Pilot.NodeAggModel

/-!
# The node's streams: pushes made in order are `formal/`'s `group`, and `Hints::extend` of them is pushing them

`formal/`'s `honestStreams` is `group (honestPushes ..)`: the pushes grouped by stream, the streams in the order of
their first push. The x86 model pushes the node's own entries one by one (`hPush`) and merges each signer's or child's
streams into the node's (`Hints::extend`, `NodeAggModel.hExt`). Here, over `E` (`strmE`):

* `pushStrm_group`: the streams of pushes made in order from none are `group`'s, the names as their bytes (`nm`
  is injective, `nm_injective`);
* `extE_pushStrm`: extending streams `H` by the streams of pushes `ps` is pushing `ps` onto `H` in order;
* `strmE_hExt`: the x86 `hExt` read as `E` is `extE`, so `strmE_hExt_pushStrm`: extending by a signer's streams
  that are `pushStrm ps` (`lxHs_formal`, `lsHs_formal`) is pushing `ps`.

`appR` is `Hints::push`'s append written recursively (`appE_eq`).
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM.Guest.Prover
open X86.Pilot.NewCall0XModel (nm)
open X86.Pilot.ADCallees (Strm hPush)
open X86Bridge.BatchAD (vE)

/-! ## Appending to a stream -/

/-- `stream(n).append(es)` over `E`, recursively. -/
def appR : List StrmE → List UInt8 → List Entry → List StrmE
  | [], n, es => [(n, es)]
  | s :: H, n, es => if s.1 = n then (s.1, s.2 ++ es) :: H else s :: appR H n es

/-- `stream(n).append(es)` over `E`, as `NodeAggModel.hApp` states it. -/
def appE (H : List StrmE) (n : List UInt8) (es : List Entry) : List StrmE :=
  match H.findIdx? (·.1 == n) with
  | some i => H.modify i fun s => (s.1, s.2 ++ es)
  | none => H ++ [(n, es)]

theorem appE_eq (n : List UInt8) (es : List Entry) : ∀ H, appE H n es = appR H n es
  | [] => rfl
  | s :: H => by
    have ih := appE_eq n es H
    unfold appE at ih ⊢
    rw [List.findIdx?_cons]
    by_cases h : s.1 = n
    · simp [h, appR]
    · have hb : (s.1 == n) = false := beq_eq_false_iff_ne.mpr h
      simp only [hb, Bool.false_eq_true, ↓reduceIte, appR, h]
      revert ih
      cases H.findIdx? (·.1 == n) with
      | none => intro ih; simp only [Option.map_none, List.cons_append] at ih ⊢; rw [ih]
      | some i => intro ih; simp only [Option.map_some, List.modify_succ_cons] at ih ⊢; rw [ih]

theorem hPushE_eq (H : List StrmE) (n : List UInt8) (e : Entry) : hPushE H n e = appR H n [e] := appE_eq n [e] H

/-- `Hints::extend` over `E`. -/
def extE (H O : List StrmE) : List StrmE := O.foldl (fun h s => appR h s.1 s.2) H

theorem appR_same (n : List UInt8) (a b : List Entry) : ∀ X, appR (appR X n a) n b = appR X n (a ++ b)
  | [] => by simp [appR]
  | s :: X => by
    by_cases h : s.1 = n
    · simp [appR, h, List.append_assoc]
    · simp [appR, h, appR_same n a b X]

theorem mem_appR_self (n : List UInt8) (a : List Entry) : ∀ X, n ∈ (appR X n a).map Prod.fst
  | [] => by simp [appR]
  | s :: X => by
    by_cases h : s.1 = n
    · simp [appR, h]
    · simp [appR, h, mem_appR_self n a X]

theorem mem_appR (n m : List UInt8) (a : List Entry) : ∀ X, m ∈ X.map Prod.fst → m ∈ (appR X n a).map Prod.fst
  | [], h => by simp at h
  | s :: X, h => by
    by_cases hs : s.1 = n
    · simpa [appR, hs] using h
    · simp only [appR, hs, ↓reduceIte, List.map_cons, List.mem_cons] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (mem_appR n m a X h)

theorem mem_appR_inv (n m : List UInt8) (a : List Entry) :
    ∀ X, m ∈ (appR X n a).map Prod.fst → m ∈ X.map Prod.fst ∨ m = n
  | [], h => by simp [appR] at h; exact Or.inr h
  | s :: X, h => by
    by_cases hs : s.1 = n
    · simp only [appR, hs, ↓reduceIte, List.map_cons, List.mem_cons] at h
      rcases h with h | h
      · exact Or.inr h
      · exact Or.inl (List.mem_cons_of_mem _ h)
    · simp only [appR, hs, ↓reduceIte, List.map_cons, List.mem_cons] at h
      rcases h with h | h
      · exact Or.inl (by simp [h])
      · rcases mem_appR_inv n m a X h with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h

theorem appR_comm (n m : List UInt8) (a b : List Entry) (hnm : n ≠ m) :
    ∀ X, n ∈ X.map Prod.fst → appR (appR X m b) n a = appR (appR X n a) m b
  | [], h => by simp at h
  | s :: X, h => by
    by_cases hs : s.1 = n
    · have hm : s.1 ≠ m := hs ▸ hnm
      simp [appR, hs, hnm]
    · by_cases hs' : s.1 = m
      · have hn : ¬m = n := fun e => hnm e.symm
        simp [appR, hs', hn]
      · have hX : n ∈ X.map Prod.fst := by
          simp only [List.map_cons, List.mem_cons] at h
          rcases h with h | h
          · exact absurd h.symm hs
          · exact h
        simp [appR, hs, hs', appR_comm n m a b hnm X hX]

theorem appR_extE (n : List UInt8) (a : List Entry) :
    ∀ B X, n ∉ B.map Prod.fst → n ∈ X.map Prod.fst → appR (extE X B) n a = extE (appR X n a) B
  | [], _, _, _ => rfl
  | b :: B, X, hB, hX => by
    have hb : b.1 ≠ n := fun e => hB (by simp [e])
    have hB' : n ∉ B.map Prod.fst := fun e => hB (List.mem_cons_of_mem _ e)
    show appR (extE (appR X b.1 b.2) B) n a = extE (appR (appR X n a) b.1 b.2) B
    rw [appR_extE n a B _ hB' (mem_appR _ _ _ X hX), appR_comm n b.1 a b.2 (Ne.symm hb) X hX]

theorem extE_appR (n : List UInt8) (e : Entry) :
    ∀ S H, (S.map Prod.fst).Nodup → extE H (appR S n [e]) = appR (extE H S) n [e]
  | [], _, _ => rfl
  | s :: S, H, hd => by
    have hd' := List.nodup_cons.mp hd
    by_cases hs : s.1 = n
    · subst hs
      have e1 : appR (s :: S) s.1 [e] = (s.1, s.2 ++ [e]) :: S := by simp [appR]
      rw [e1]
      show extE (appR H s.1 (s.2 ++ [e])) S = appR (extE (appR H s.1 s.2) S) s.1 [e]
      rw [appR_extE s.1 [e] S _ hd'.1 (mem_appR_self s.1 s.2 H), appR_same]
    · have e1 : appR (s :: S) n [e] = s :: appR S n [e] := by simp [appR, hs]
      rw [e1]
      exact extE_appR n e S _ hd'.2

theorem nodup_appR (n : List UInt8) (a : List Entry) :
    ∀ X, (X.map Prod.fst).Nodup → ((appR X n a).map Prod.fst).Nodup
  | [], _ => by simp [appR]
  | s :: X, hd => by
    have hd' := List.nodup_cons.mp hd
    by_cases hs : s.1 = n
    · simp only [appR, hs, ↓reduceIte, List.map_cons]
      rw [← hs]
      exact List.nodup_cons.mpr hd'
    · simp only [appR, hs, ↓reduceIte, List.map_cons]
      refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_appR n a X hd'.2⟩
      rcases mem_appR_inv n s.1 a X hm with h | h
      · exact hd'.1 h
      · exact hs h

theorem nodup_pushFrom : ∀ (ps : List (String × Entry)) (H : List StrmE), (H.map Prod.fst).Nodup →
    ((pushFrom H ps).map Prod.fst).Nodup
  | [], _, h => h
  | p :: ps, H, h => nodup_pushFrom ps (hPushE H (nm p.1) p.2) (by rw [hPushE_eq]; exact nodup_appR _ _ H h)

theorem pushStrm_snoc (ps : List (String × Entry)) (p : String × Entry) :
    pushStrm (ps ++ [p]) = appR (pushStrm ps) (nm p.1) [p.2] := by
  unfold pushStrm
  rw [pushFrom_append]
  exact hPushE_eq _ _ _

/-- **Extending streams by pushes' streams** is pushing them in order. -/
theorem extE_pushStrm (ps : List (String × Entry)) : ∀ H, extE H (pushStrm ps) = pushFrom H ps := by
  induction ps using List.reverseRecOn with
  | nil => intro H; rfl
  | append_singleton ps p ih =>
    intro H
    have hd : ((pushStrm ps).map Prod.fst).Nodup := nodup_pushFrom ps [] List.nodup_nil
    rw [pushStrm_snoc, extE_appR _ _ _ _ hd, ih, pushFrom_append]
    exact (hPushE_eq _ _ _).symm

/-! ## The x86 model's `Hints::extend` -/

theorem strmE_hApp (hs : List Strm) (n : List UInt8) (es : List (List X86.Model.V)) :
    strmE (X86.Pilot.NodeAggModel.hApp hs n es) = appR (strmE hs) n (es.map (·.map vE)) := by
  rw [← appE_eq]
  unfold X86.Pilot.NodeAggModel.hApp appE strmE
  rw [List.findIdx?_map]
  have hp : ((fun s : StrmE => s.1 == n) ∘ fun s : Strm => (s.1, s.2.map (·.map vE))) = fun s => s.1 == n := rfl
  rw [hp]
  generalize hs.findIdx? (fun s => s.1 == n) = o
  cases o with
  | none => simp
  | some i => exact map_modify _ _ _ (fun a => by simp) hs i

/-- **`Hints::extend` read as `E`** is `extE`. -/
theorem strmE_hExt (hs o : List Strm) :
    strmE (X86.Pilot.NodeAggModel.hExt hs o) = extE (strmE hs) (strmE o) := by
  unfold X86.Pilot.NodeAggModel.hExt extE
  induction o generalizing hs with
  | nil => rfl
  | cons s o ih =>
    simp only [List.foldl_cons]
    rw [ih, strmE_hApp]
    rfl

/-- **Extending by a signer's streams**: when they are the streams of pushes `ps`, the result is pushing `ps`. -/
theorem strmE_hExt_pushStrm (hs o : List Strm) (ps : List (String × Entry)) (ho : strmE o = pushStrm ps) :
    strmE (X86.Pilot.NodeAggModel.hExt hs o) = pushFrom (strmE hs) ps := by
  rw [strmE_hExt, ho, extE_pushStrm]

/-! ## `group` -/

/-- `group`'s names: each stream's, in the order of its first push. -/
def gN (ps : List (String × Entry)) : List String :=
  ps.foldl (fun ns p ↦ if ns.contains p.1 then ns else ns ++ [p.1]) []

/-- `group`'s entries of stream `n`. -/
def gF (ps : List (String × Entry)) (n : String) : List Entry := (ps.filter (·.1 == n)).map (·.2)

theorem group_eq (ps : List (String × Entry)) : group ps = (gN ps).map fun n => (n, gF ps n) := rfl

theorem gN_snoc (ps : List (String × Entry)) (p : String × Entry) :
    gN (ps ++ [p]) = if p.1 ∈ gN ps then gN ps else gN ps ++ [p.1] := by
  unfold gN
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, List.contains_iff_mem]

theorem gF_snoc (ps : List (String × Entry)) (p : String × Entry) (n : String) :
    gF (ps ++ [p]) n = gF ps n ++ (if p.1 = n then [p.2] else []) := by
  unfold gF
  by_cases h : p.1 = n <;> simp [List.filter_append, h]

theorem mem_gN (ps : List (String × Entry)) (n : String) : n ∈ gN ps ↔ ∃ x ∈ ps, x.1 = n := by
  induction ps using List.reverseRecOn with
  | nil => simp [gN]
  | append_singleton ps p ih =>
    rw [gN_snoc]
    by_cases h : p.1 ∈ gN ps
    · simp only [h, ↓reduceIte, ih, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, Or.inl hx, rfl⟩
      · rintro ⟨x, hx | rfl, rfl⟩
        · exact ⟨x, hx, rfl⟩
        · exact ih.mp h
    · simp only [h, ↓reduceIte, List.mem_append, ih, List.mem_singleton]
      constructor
      · rintro (⟨x, hx, rfl⟩ | rfl)
        · exact ⟨x, Or.inl hx, rfl⟩
        · exact ⟨p, Or.inr rfl, rfl⟩
      · rintro ⟨x, hx | rfl, rfl⟩
        · exact Or.inl ⟨x, hx, rfl⟩
        · exact Or.inr rfl

theorem gF_nil {ps : List (String × Entry)} {n : String} (h : n ∉ gN ps) : gF ps n = [] := by
  unfold gF
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro x hx hb
  exact h ((mem_gN ps n).mpr ⟨x, hx, by simpa using hb⟩)

theorem nodup_gN (ps : List (String × Entry)) : (gN ps).Nodup := by
  induction ps using List.reverseRecOn with
  | nil => simp [gN]
  | append_singleton ps p ih =>
    rw [gN_snoc]
    by_cases h : p.1 ∈ gN ps
    · simp only [h, ↓reduceIte]
      exact ih
    · simp only [h, ↓reduceIte]
      exact List.nodup_append.mpr ⟨ih, List.nodup_singleton _, fun a ha b hb e => h (by
        rw [List.mem_singleton] at hb
        rw [← hb, ← e]
        exact ha)⟩

/-! ## `nm` is injective -/

theorem toList_loop (bs : ByteArray) (i : ℕ) (r : List UInt8) :
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  rw [ByteArray.toList.loop]
  split
  · rename_i h
    rw [toList_loop bs (i + 1)]
    have hi : i < bs.data.toList.length := by simpa using h
    rw [List.drop_eq_getElem_cons hi]
    simp [ByteArray.get!, h]
  · rename_i h
    rw [List.drop_of_length_le (by simp; simpa using h), List.append_nil]
termination_by bs.size - i

theorem byteArray_toList (bs : ByteArray) : bs.toList = bs.data.toList := by
  rw [ByteArray.toList, toList_loop]
  simp

/-- **A stream's name determines it**: `nm` (a string's UTF-8 bytes) is injective. -/
theorem nm_injective : Function.Injective nm := fun a b h => by
  unfold nm at h
  rw [byteArray_toList, byteArray_toList] at h
  have e : a.toUTF8 = b.toUTF8 := ByteArray.ext (Array.toList_inj.mp h)
  simp only [String.toUTF8_eq_toByteArray] at e
  exact String.toByteArray_inj.mp e

/-- The node model's stream names are the signer models'. -/
theorem nm_node : X86.Pilot.NodeAggModel.nm = nm := rfl

section
variable (hnm : Function.Injective nm)
include hnm

/-- Pushing onto the streams of names `N` with entries `f`. -/
theorem appR_build (f : String → List Entry) (q : String) (e : Entry) :
    ∀ N : List String, N.Nodup → appR (N.map fun n => (nm n, f n)) (nm q) [e] =
      if q ∈ N then N.map (fun n => (nm n, if n = q then f n ++ [e] else f n))
      else (N ++ [q]).map (fun n => (nm n, if n = q then [e] else f n))
  | [], _ => by simp [appR]
  | a :: N, hd => by
    have hd' := List.nodup_cons.mp hd
    by_cases ha : a = q
    · subst ha
      have hr : N.map (fun n => (nm n, if n = a then f n ++ [e] else f n)) = N.map fun n => (nm n, f n) :=
        List.map_congr_left fun n hn => by
          have : n ≠ a := fun h => hd'.1 (h ▸ hn)
          simp [this]
      simp [appR, hr]
    · have hq : ¬nm a = nm q := fun h => ha (hnm h)
      have hqa : ¬q = a := fun h => ha h.symm
      have ih := appR_build f q e N hd'.2
      by_cases hqN : q ∈ N <;> simp [appR, hq, ih, hqa, ha, hqN]

/-- **The streams of pushes made in order are `group`'s**, the names as their bytes. -/
theorem pushStrm_group' (ps : List (String × Entry)) : pushStrm ps = (group ps).map fun p => (nm p.1, p.2) := by
  induction ps using List.reverseRecOn with
  | nil => rfl
  | append_singleton ps p ih =>
    rw [pushStrm_snoc, ih, group_eq, group_eq, List.map_map, List.map_map]
    have hb := appR_build hnm (gF ps) p.1 p.2 (gN ps) (nodup_gN ps)
    simp only [Function.comp_def] at hb ⊢
    rw [hb, gN_snoc]
    by_cases h : p.1 ∈ gN ps
    · simp only [h, ↓reduceIte]
      refine List.map_congr_left fun n _ => ?_
      rw [gF_snoc]
      by_cases hn : n = p.1
      · simp [hn]
      · simp [hn, Ne.symm hn]
    · simp only [h, ↓reduceIte]
      refine List.map_congr_left fun n hn => ?_
      rw [gF_snoc]
      by_cases hn' : n = p.1
      · subst hn'
        simp [gF_nil h]
      · simp [hn', Ne.symm hn']

end

/-- **The streams of pushes made in order are `group`'s**, the names as their bytes. -/
theorem pushStrm_group (ps : List (String × Entry)) : pushStrm ps = (group ps).map fun p => (nm p.1, p.2) :=
  pushStrm_group' nm_injective ps

end X86Bridge.Wit

end
