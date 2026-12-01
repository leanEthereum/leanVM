module

public import X86.Cfg.TsoRed3FlushKit

/-!
# The reduction, a flush of a lagging thread's first entry (case 5, `flushLagCase`)

Thread `i`'s buffer is its replayed entries; the first is an atomic store `e` to its own and shared bytes. The SC
state moves past `i`'s steps up to its next entry that is not its own: those steps are pulled to the front of the
disciplined replay (`DReplay.pull`), which keeps every thread's order, so the reordered replay is a coupling of the
same TSO state (`Coupled3.of_filter`) and its nodes avoid `Q`: the new SC state `x1` is a forced descendant of `x`.
After the flush the rest of `i`'s pulled entries, its own, are `i`'s owned prefix, in `x1`'s memory.
-/

namespace X86.Conc

open Std

@[expose] public section

theorem armOf_setBuf_ne {g : Ghost} {b : Nat → List Entry} {i : Nat} {b' : List Entry} {p : BitVec 64}
    (h : g.own p ≠ .thread i) : armOf g (setBuf b i b') p = armOf g b p := by
  unfold armOf
  cases ho : g.own p with
  | thread k =>
    have hki : k ≠ i := fun hk ↦ h (by rw [ho, hk])
    simp only [setBuf_ne _ _ hki]
  | shared => rfl
  | ro => rfl
  | free => rfl

variable [Host]

/-- **Case 5**: a flush of a lagging thread's first entry. -/
theorem flushLagCase (hK : TsoReduction.KrakenKeeps) (hS : KrakenStores) {O : Oracle}
    {Q : CState × Ghost → Prop} {Qd : CState → Prop} {G : CState × Ghost → Prop}
    (hQ : ∀ z, Qd z.1 → Q z) (hG : ClosedOut O (QG Qd) G) : FlushLagCase O Q Qd G := by
  intro x mid ht hm τ l y N hc hb hg i e es hbi hop
  have hiN : i < N := Classical.byContradiction fun h ↦ by rw [hb i (by omega)] at hbi; cases hbi
  have hlag : τ.buf i = lagOf i l := by
    have h := hc.buf i
    rw [hop, List.nil_append] at h
    exact h
  obtain ⟨e0, he0⟩ := exists_mem_of_lagOf_ne (by rw [← hlag, hbi]; exact List.cons_ne_nil _ _)
  obtain ⟨l1, e1, l2, hl, hl1⟩ := exists_first he0
  have hn1 : ¬ OwnedEntry x.2 i e1 := hc.first i e1 l1 l2 hl hl1
  have hok := hc.replay.ok ((hc.noQ hg).mono hQ) hG (fun _ ↦ ⟨mid, ht, hm⟩)
  have hat : e1.atomic := ((hok i e1 (by rw [hl]; simp)).resolve_left hn1).1
  have hne1 : e1.bytes.isEmpty = false := not_isEmpty_of_not_owned hn1
  have hfi := filter_split hl hl1
  obtain ⟨L2, hL2⟩ : ∃ L2, (l2.filter fun ie ↦ ie.1 == i).map (·.2) = L2 := ⟨_, rfl⟩
  have hbuf : e :: es = e1 :: pushes L2 := by
    rw [← hbi, hlag, lagOf_eq_pushes, hfi, List.map_cons, hL2, pushes_cons hne1]
  obtain ⟨he, hes⟩ := List.cons.inj hbuf
  subst he hes
  have hdr := hc.replay.disc ((hc.noQ hg).mono hQ) hG (fun _ ↦ ⟨mid, ht, hm⟩) hc.firstOk
  have hTD : ownedPrefix x.2 i L2 ++ L2.dropWhile (fun e ↦ @decide (OwnedEntry x.2 i e) (Classical.propDecidable _))
      = L2 := List.takeWhile_append_dropWhile
  have hle : (ownedPrefix x.2 i L2).length + 1 ≤ (l.filter fun ie ↦ ie.1 == i).length := by
    rw [hfi, List.length_cons, Nat.add_le_add_iff_right]
    exact Nat.le_trans (List.takeWhile_sublist _).length_le (by rw [← hL2, List.length_map]; exact Nat.le_refl _)
  obtain ⟨P, x1, l', y', hlen, hP, hl', ha, hf, hfiP⟩ := hdr.pull hK hS _ hle
  have hsplit : P ++ (l'.filter fun ie ↦ ie.1 == i).map (·.2) =
      (e :: ownedPrefix x.2 i L2) ++
        L2.dropWhile (fun e ↦ @decide (OwnedEntry x.2 i e) (Classical.propDecidable _)) := by
    have hPm : ∀ R : List Entry, (R.map (i, ·)).map (·.2) = R := fun R ↦ by
      induction R with
      | nil => rfl
      | cons a R ih => simp only [List.map_cons, ih]
    have h := congrArg (List.map (·.2)) hfiP
    rw [hfi, List.map_cons, hL2, List.map_append, hPm] at h
    rw [List.cons_append, hTD, h]
  obtain ⟨rfl, hD⟩ := List.append_inj hsplit (by rw [hlen]; rfl)
  have hown1 : x1.2.own = x.2.own := hP.replay.own
  have hTo : ∀ f ∈ pushes (ownedPrefix x.2 i L2), OwnedEntry x.2 i f := fun f hf ↦
    ownedEntry_of_mem_ownedPrefix (mem_pushes hf)
  have hes : pushes L2 = pushes (ownedPrefix x.2 i L2) ++
      pushes (L2.dropWhile (fun e ↦ @decide (OwnedEntry x.2 i e) (Classical.propDecidable _))) := by
    rw [← pushes_append, hTD]
  have hopes : ownedPrefix x.2 i (pushes L2) = pushes (ownedPrefix x.2 i L2) := by
    rw [hes, ownedPrefix_append_of_eq (ownedPrefix_of_all hTo)]
    cases hDd : L2.dropWhile (fun e ↦ @decide (OwnedEntry x.2 i e) (Classical.propDecidable _)) with
    | nil => rw [show pushes [] = [] from rfl, ownedPrefix_nil, List.append_nil]
    | cons d r =>
      have hd : ¬ OwnedEntry x.2 i d := fun h ↦ by
        have := dropWhile_head hDd
        simp only [decide_eq_false_iff_not] at this
        exact this h
      rw [pushes_cons (not_isEmpty_of_not_owned hd), ownedPrefix_cons_neg hd, List.append_nil]
  have hxmem : ∀ p, x1.1.mem[p]? = (bufGet (pushes (ownedPrefix x.2 i L2)) p).or (e.bytes[p]?.or x.1.mem[p]?) :=
    fun p ↦ by
      rw [Replay.mem_single hK hS _ hP.replay p, pushes_cons hne1]
      simp only [bufGet, Option.or_assoc]
  have hc2 := hc.of_filter (hP.replay.append hl'.replay) ha fun k ↦ by
    rw [List.filter_append]
    by_cases hk : k = i
    · subst hk
      rw [hfiP]
      congr 1
      exact List.filter_eq_self.mpr fun ie hie ↦ by obtain ⟨f, -, rfl⟩ := List.mem_map.mp hie; simp
    · rw [hf k hk, List.filter_eq_nil_iff.mpr fun ie hie ↦ by
        obtain ⟨f, -, rfl⟩ := List.mem_map.mp hie
        simpa using Ne.symm hk]
      rfl
  have htrans := hP.replay.transGen3 (Q := Q) (fun l1 l2 z h r1 r2 ↦ hc2.noQ hg l1 (l2 ++ l') z
    (by rw [h, List.append_assoc]) r1 (r2.append hl'.replay)) (by simp)
  have hc' : Coupled3 O (τ.setMemBuf (τ.c.mem ∪ e.bytes) i (pushes L2)) x1 l' y' := by
    refine ⟨hl'.replay, hP.replay.live.trans hc.live, fun p ↦ ?_, ha.2.2.2.1.trans hc.threads, fun k p ho ↦ ?_,
      fun k ↦ ?_, fun k f m1 m2 h hm1 ↦ ?_, fun k f hm ↦ ?_, fun k f hf' p hp ↦ ?_⟩
    · show x1.1.mem[p]? = (armOf x1.2 (setBuf τ.buf i (pushes L2)) p).or (τ.c.mem ∪ e.bytes)[p]?
      rw [armOf_congr hown1, hxmem p, show x.1.mem[p]? = (armOf x.2 τ.buf p).or τ.c.mem[p]? from hc.mem p,
        ExtHashMap.getElem?_union]
      by_cases hpi : x.2.own p = .thread i
      · rw [armOf_of_thread hpi, armOf_of_thread hpi, setBuf_self, hopes, hop]
        simp [bufGet]
      · rw [bufGet_eq_none fun f hf hp ↦ hpi (hTo f hf p hp), armOf_setBuf_ne hpi, Option.none_or]
        cases hep : e.bytes[p]? with
        | none => rfl
        | some b =>
          have hp : p ∈ e.bytes := ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hep]; rfl)
          rcases (hok i e (by rw [hl]; simp)).bytes hp with h | h
          · exact absurd h hpi
          · unfold armOf
            rw [h]
            rfl
    · rw [hown1] at ho
      have hy : y'.1.mem[p]? = y.1.mem[p]? := by
        rcases ha.2.2.2.2 p with h | ⟨hs, _⟩
        · exact h
        · rw [hc.replay.own, ho] at hs; cases hs
      rw [hy, hc.view k p ho]
      show _ = (bufMem (setBuf τ.buf i (pushes L2) k) (τ.c.mem ∪ e.bytes))[p]?
      by_cases hk : k = i
      · rw [hk, setBuf_self, bufMem_flush_atomic, ← hbi]
        rfl
      · rw [setBuf_ne _ _ hk]
        refine getElem?_bufMem_congr _ (getElem?_union_of_not_mem fun hp ↦ ?_).symm
        rcases (hok i e (by rw [hl]; simp)).bytes hp with h | h <;> rw [ho] at h
        · exact hk (Owner.thread.inj h)
        · cases h
    · show setBuf τ.buf i (pushes L2) k = ownedPrefix x1.2 k (setBuf τ.buf i (pushes L2) k) ++ lagOf k l'
      rw [ownedPrefix_congr hown1]
      by_cases hk : k = i
      · subst hk
        rw [setBuf_self, hopes, lagOf_eq_pushes, hD, hes]
      · rw [setBuf_ne _ _ hk, lagOf_of_filter (hf k hk)]
        exact hc.buf k
    · rw [OwnedEntry.congr hown1]
      have h2 := filter_split h hm1
      by_cases hk : k = i
      · subst hk
        have h3 := congrArg (List.map (·.2)) h2
        rw [hD, List.map_cons] at h3
        have := dropWhile_head h3
        simp only [decide_eq_false_iff_not] at this
        exact this
      · rw [hf k hk] at h2
        obtain ⟨n1, n2, hn, hn1⟩ := split_of_filter h2
        exact hc.first k f n1 n2 hn hn1
    · rw [ha.2.1]
      have hmf : (k, f) ∈ l'.filter fun ie ↦ ie.1 == k := List.mem_filter.mpr ⟨hm, by simp⟩
      by_cases hk : k = i
      · subst hk
        have : (k, f) ∈ l.filter fun ie ↦ ie.1 == k := by rw [hfiP]; exact List.mem_append_right _ hmf
        exact hc.dirty k f (List.mem_filter.mp this).1
      · rw [hf k hk] at hmf
        exact hc.dirty k f (List.mem_filter.mp hmf).1
    · change f ∈ setBuf τ.buf i (pushes L2) k at hf'
      refine ExtHashMap.mem_union_of_left ?_
      by_cases hk : k = i
      · subst hk
        rw [setBuf_self] at hf'
        exact hc.mapped k f (by rw [hbi]; exact List.mem_cons_of_mem _ hf') p hp
      · rw [setBuf_ne _ _ hk] at hf'
        exact hc.mapped k f hf' p hp
  unfold tflush
  rw [hbi]
  refine ⟨fun _ ↦ ⟨fun p hp ↦ hc.mapped i e (by rw [hbi]; exact List.mem_cons_self) p hp,
    .inr ⟨x1, l', y', hc', .inr ⟨⟨N, fun k hk ↦ ?_⟩, .inl htrans⟩⟩⟩, fun hna ↦ absurd hat hna⟩
  show setBuf τ.buf i _ k = []
  rw [setBuf_ne _ _ (by omega)]
  exact hb k hk

end

end X86.Conc
