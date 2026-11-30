module

public import X86.Cfg.TsoRed3Sim

/-!
# The reduction, a flush of an owned entry (case 4)

A flush of an entry of a buffer's owned prefix leaves the coupling with the same SC state and replay: the entry's
bytes are its thread's, already in SC memory, and the thread's view is unchanged (`TsoBuf`'s flush lemmas). The
buffers' total size drops. `Coupled3.setMemBuf` is the general form: a change of memory and of one buffer that keeps
the owned prefix's and the whole buffer's views and memory outside the thread's bytes.
-/

namespace X86.Conc

open Std

@[expose] public section

theorem ownedPrefix_cons {g : Ghost} {i : Nat} {e : Entry} (es : List Entry) (he : OwnedEntry g i e) :
    ownedPrefix g i (e :: es) = e :: ownedPrefix g i es :=
  List.takeWhile_cons_of_pos (@decide_eq_true _ (Classical.propDecidable _) he)

theorem ownedEntry_of_ownedPrefix_ne {g : Ghost} {i : Nat} {e : Entry} {es : List Entry}
    (h : ownedPrefix g i (e :: es) ≠ []) : OwnedEntry g i e :=
  Classical.byContradiction fun hn ↦
    h (List.takeWhile_cons_of_neg (fun hd ↦ hn (@of_decide_eq_true _ (Classical.propDecidable _) hd)))

theorem OwnedEntry.erase {g : Ghost} {i : Nat} {e : Entry} (he : OwnedEntry g i e) (p : BitVec 64) :
    OwnedEntry g i { e with bytes := e.bytes.erase p } :=
  fun q hq ↦ he q (ExtHashMap.mem_erase.mp hq).2

theorem ownedPrefix_restAfter {g : Ghost} {i : Nat} {e : Entry} (es : List Entry) (he : OwnedEntry g i e)
    (p : BitVec 64) : ownedPrefix g i (restAfter e es p) = restAfter e (ownedPrefix g i es) p := by
  unfold restAfter
  split
  · rfl
  · exact ownedPrefix_cons es (he.erase p)

/-- The total size grows strictly with one buffer below the bound, the others equal. -/
theorem bufTotal_lt {τ τ' : TState} {i : Nat} (heq : ∀ j, j ≠ i → τ'.buf j = τ.buf j)
    (hlt : bufSize (τ'.buf i) < bufSize (τ.buf i)) : ∀ N, i < N → bufTotal τ' N < bufTotal τ N := by
  have hle : ∀ N, bufTotal τ' N ≤ bufTotal τ N := by
    intro N
    induction N with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      simp only [bufTotal]
      by_cases hn : n = i
      · subst hn; omega
      · rw [heq n hn]; omega
  intro N hN
  induction N with
  | zero => omega
  | succ n ih =>
    simp only [bufTotal]
    by_cases hn : n = i
    · subst hn; have := hle n; omega
    · rw [heq n hn]; have := ih (by omega); omega

theorem setBuf_self (bs : Nat → List Entry) (i : Nat) (b : List Entry) : setBuf bs i b i = b := by
  simp [setBuf]

theorem setBuf_ne (bs : Nat → List Entry) {i j : Nat} (b : List Entry) (h : j ≠ i) : setBuf bs i b j = bs j := by
  simp [setBuf, h]

variable [Host]

/-- **A change of memory and of thread `i`'s buffer keeps the coupling** when it keeps memory outside `i`'s bytes,
the views of `i`'s owned prefix and of its buffer, and the shape of the buffer. -/
theorem Coupled3.setMemBuf {O : Oracle} {τ : TState} {x y : CState × Ghost} {l : List (Nat × Entry)}
    (hc : Coupled3 O τ x l y) {i : Nat} {m' : DataMem} {rest : List Entry}
    (hm : ∀ p, x.2.own p ≠ .thread i → m'[p]? = τ.c.mem[p]?)
    (hOP : bufMem (ownedPrefix x.2 i rest) m' = bufMem (ownedPrefix x.2 i (τ.buf i)) τ.c.mem)
    (hV : bufMem rest m' = bufMem (τ.buf i) τ.c.mem) (hbuf : rest = ownedPrefix x.2 i rest ++ lagOf i l)
    (hmapped : ∀ e ∈ rest, ∀ p, p ∈ e.bytes → p ∈ m') (hmono : ∀ p, p ∈ τ.c.mem → p ∈ m') :
    Coupled3 O (τ.setMemBuf m' i rest) x l y where
  replay := hc.replay
  live := hc.live
  mem p := by
    rw [hc.mem p]
    show _ = (match x.2.own p with
      | .thread j => bufGet (ownedPrefix x.2 j (setBuf τ.buf i rest j)) p | _ => none).or m'[p]?
    cases ho : x.2.own p with
    | thread j =>
      by_cases hj : j = i
      · subst hj
        simp only [setBuf_self]
        rw [← getElem?_bufMem, ← getElem?_bufMem, hOP]
      · simp only [setBuf_ne _ _ hj, hm p (by rw [ho]; exact fun h ↦ hj (Owner.thread.inj h))]
    | shared => simp only [hm p (by rw [ho]; exact Owner.noConfusion)]
    | ro => simp only [hm p (by rw [ho]; exact Owner.noConfusion)]
    | free => simp only [hm p (by rw [ho]; exact Owner.noConfusion)]
  threads := hc.threads
  view j p ho := by
    rw [hc.view j p ho]
    show _ = (bufMem (setBuf τ.buf i rest j) m')[p]?
    by_cases hj : j = i
    · subst hj
      rw [setBuf_self, hV]
      rfl
    · rw [setBuf_ne _ _ hj]
      exact getElem?_bufMem_congr _ (hm p (by rw [ho]; exact fun h ↦ hj (Owner.thread.inj h))).symm
  buf j := by
    show setBuf τ.buf i rest j = ownedPrefix x.2 j (setBuf τ.buf i rest j) ++ lagOf j l
    by_cases hj : j = i
    · subst hj
      rw [setBuf_self]
      exact hbuf
    · rw [setBuf_ne _ _ hj]
      exact hc.buf j
  first := hc.first
  dirty := hc.dirty
  mapped j e he p hp := by
    change e ∈ setBuf τ.buf i rest j at he
    by_cases hj : j = i
    · subst hj
      rw [setBuf_self] at he
      exact hmapped e he p hp
    · rw [setBuf_ne _ _ hj] at he
      exact hmono p (hc.mapped j e he p hp)

/-- **A flush of an owned entry**: the same SC state and replay, the buffers smaller. -/
theorem Coupled3.flush_owned {O : Oracle} {τ : TState} {x y : CState × Ghost} {l : List (Nat × Entry)}
    (hc : Coupled3 O τ x l y) {N : Nat} (hb : BufBelow τ N) {i : Nat} {e : Entry} {es : List Entry}
    (hi : τ.buf i = e :: es) (he : OwnedEntry x.2 i e) :
    tflush τ i fun τ' ↦ Coupled3 O τ' x l y ∧ BufBelow τ' N ∧ bufTotal τ' N < bufTotal τ N := by
  have hiN : i < N := Classical.byContradiction fun h ↦ by rw [hb i (by omega)] at hi; cases hi
  have hes : es = ownedPrefix x.2 i es ++ lagOf i l := by
    have h := hc.buf i
    rw [hi, ownedPrefix_cons es he] at h
    exact List.cons.inj h |>.2
  have hmem : ∀ e' ∈ τ.buf i, ∀ p, p ∈ e'.bytes → p ∈ τ.c.mem := fun e' h ↦ hc.mapped i e' h
  have hown : ∀ p, x.2.own p ≠ .thread i → p ∉ e.bytes := fun p hp hm ↦ hp (he p hm)
  have hbelow' : ∀ (m : DataMem) (rest : List Entry), BufBelow (τ.setMemBuf m i rest) N := fun m rest j hj ↦ by
    show setBuf τ.buf i rest j = []
    rw [setBuf_ne _ _ (by omega)]
    exact hb j hj
  have htot : ∀ (m : DataMem) (rest : List Entry), bufSize rest < bufSize (τ.buf i) →
      bufTotal (τ.setMemBuf m i rest) N < bufTotal τ N := fun m rest hlt ↦ by
    have h1 : (τ.setMemBuf m i rest).buf i = rest := setBuf_self _ _ _
    exact bufTotal_lt (fun j hj ↦ setBuf_ne _ _ hj) (by rw [h1]; exact hlt) N hiN
  have hsz : bufSize es < bufSize (τ.buf i) := by rw [hi]; simp only [bufSize]; omega
  unfold tflush
  rw [hi]
  refine ⟨fun _ ↦ ⟨hmem e (by rw [hi]; simp), ?_, hbelow' _ _, htot _ _ hsz⟩,
    fun _ ↦ ⟨fun hemp ↦ ?_, fun p b hp ↦ ?_⟩⟩
  · refine hc.setMemBuf (fun p hp ↦ getElem?_union_of_not_mem (hown p hp)) ?_ ?_ hes ?_ ?_
    · rw [hi, ownedPrefix_cons es he]
      rfl
    · rw [hi]
      rfl
    · exact fun e' he' p hp ↦ ExtHashMap.mem_union_of_left (hmem e' (by rw [hi]; simp [he']) p hp)
    · exact fun p hp ↦ ExtHashMap.mem_union_of_left hp
  · refine ⟨hc.setMemBuf (fun _ _ ↦ rfl) ?_ ?_ hes (fun e' he' ↦ hmem e' (by rw [hi]; simp [he']))
      (fun _ h ↦ h), hbelow' _ _, htot _ _ hsz⟩
    · rw [hi, ownedPrefix_cons es he]
      exact bufMem_flush_empty hemp _ _
    · rw [hi]
      exact bufMem_flush_empty hemp _ _
  · have hpm : p ∈ e.bytes := ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hp]; rfl)
    have hpτ : p ∈ τ.c.mem := hmem e (by rw [hi]; simp) p hpm
    refine ⟨hpτ, ?_, hbelow' _ _, htot _ _ (by rw [hi]; exact bufSize_restAfter hp es)⟩
    have hrest : restAfter e es p = restAfter e (ownedPrefix x.2 i es) p ++ lagOf i l ∧
        ownedPrefix x.2 i (restAfter e es p) = restAfter e (ownedPrefix x.2 i es) p := by
      refine ⟨?_, ownedPrefix_restAfter es he p⟩
      unfold restAfter
      split
      · exact hes
      · rw [List.cons_append, ← hes]
    show Coupled3 O (τ.setMemBuf (τ.c.mem.insert p b) i (restAfter e es p)) x l y
    refine hc.setMemBuf (fun q hq ↦ getElem?_insert_ne fun h ↦ hown q hq (h ▸ hpm)) ?_ ?_ ?_ ?_ ?_
    · rw [hrest.2, hi, ownedPrefix_cons es he]
      exact bufMem_flush_byte hp _ _
    · rw [hi]
      exact bufMem_flush_byte hp _ _
    · rw [hrest.2]
      exact hrest.1
    · intro e' he' q hq
      refine ExtHashMap.mem_insert.mpr (.inr ?_)
      unfold restAfter at he'
      split at he'
      · exact hmem e' (by rw [hi]; simp [he']) q hq
      · rcases List.mem_cons.mp he' with rfl | he'
        · exact hmem e (by rw [hi]; simp) q (ExtHashMap.mem_erase.mp hq).2
        · exact hmem e' (by rw [hi]; simp [he']) q hq
    · exact fun q hq ↦ ExtHashMap.mem_insert.mpr (.inr hq)

end

end X86.Conc
