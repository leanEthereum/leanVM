module

public import X86.Cfg.TsoRed3Kit4
public import X86.Cfg.TsoRed3Fix

/-!
# The reduction, an unlocked step of a thread that does not lag (case 1)

A thread `j` with no replayed entry sees on TSO what its disciplined SC view at `x` holds (`Coupled3.inStep_view`),
so its TSO step has only its SC step's outcomes (`step_transfer`), with the same entry. If the entry is `j`'s own the
SC state moves to the derivation's successor `x1`, and the replay, of other threads, is transported to it
(`DReplay.transport`, `Coupled3.inStep_owned`). Otherwise the entry is an atomic `mov` store to a shared byte: `x`
stays, and the step joins the replay at its end (`RStep.transport2`, `Coupled3.push`).
-/

namespace X86.Conc

open Std

@[expose] public section

theorem ownedPrefix_congr {g g' : Ghost} (h : g'.own = g.own) (i : Nat) (b : List Entry) :
    ownedPrefix g' i b = ownedPrefix g i b := by
  unfold ownedPrefix
  congr 1
  funext e
  exact decide_eq_decide.mpr (OwnedEntry.congr h)

theorem ownedPrefix_cons_neg {g : Ghost} {i : Nat} {e : Entry} (he : ¬ OwnedEntry g i e) (l : List Entry) :
    ownedPrefix g i (e :: l) = [] :=
  List.takeWhile_cons_of_neg (fun hd ↦ he (@of_decide_eq_true _ (Classical.propDecidable _) hd))

theorem ownedPrefix_append_of_eq {g : Ghost} {i : Nat} {b : List Entry} (h : ownedPrefix g i b = b)
    (c : List Entry) : ownedPrefix g i (b ++ c) = b ++ ownedPrefix g i c := by
  induction b with
  | nil => rfl
  | cons e es ih =>
    by_cases he : OwnedEntry g i e
    · rw [ownedPrefix_cons _ he] at h
      rw [List.cons_append, ownedPrefix_cons _ he, ih (List.cons.inj h).2]
      rfl
    · rw [ownedPrefix_cons_neg he] at h
      cases h

theorem ownedPrefix_nil (g : Ghost) (i : Nat) : ownedPrefix g i [] = [] := rfl

theorem ownedPrefix_single_neg {g : Ghost} {i : Nat} {e : Entry} (he : ¬ OwnedEntry g i e) :
    ownedPrefix g i [e] = [] :=
  ownedPrefix_cons_neg he []

theorem bufGet_pushEntry (b : List Entry) (e : Entry) (p : BitVec 64) :
    bufGet (pushEntry b e) p = e.bytes[p]?.or (bufGet b p) := by
  have h := getElem?_bufMem_push b e ∅ p
  rw [getElem?_bufMem, getElem?_bufMem, ExtHashMap.getElem?_empty, Option.or_none, Option.or_none] at h
  exact h

theorem norm_setThread_after {ts ts' : Nat → Option Thread} {j : Nat} {t : Thread} {d L : DataMem}
    {s0 s' : MachineState} (hpc : s0.pc = s'.pc) (hdat : { s'.data with dmem := s0.data.dmem } = s0.data) :
    normThreads (setThread ts j { t.withDmem d with cpu := { s0.data with dmem := L }, pc := s0.pc }) j =
      normThreads (setThread ts' j { t with cpu := s'.data, pc := s'.pc }) j := by
  simp only [normThreads, setThread, ↓reduceIte, Option.map_some]
  rw [← hdat, hpc]
  rfl

variable [Host]

theorem Replay.threads_of_not_mem {O : Oracle} {x y : CState × Ghost} {l : List (Nat × Entry)}
    (h : Replay O x l y) {j : Nat} (hj : ∀ e, (j, e) ∉ l) : y.1.threads j = x.1.threads j := by
  induction h with
  | nil => rfl
  | cons _ _ _ i e _ hs _ ih =>
    rw [ih fun e' h' ↦ hj e' (List.mem_cons_of_mem _ h'), hs.threads_ne fun h ↦ hj e (h ▸ List.mem_cons_self)]

theorem Replay.dirty_of_not_mem {O : Oracle} {x y : CState × Ghost} {l : List (Nat × Entry)}
    (h : Replay O x l y) {j : Nat} (hj : ∀ e, (j, e) ∉ l) : y.2.dirty j = x.2.dirty j := by
  induction h with
  | nil => rfl
  | cons _ _ _ i e _ hs _ ih =>
    rw [ih fun e' h' ↦ hj e' (List.mem_cons_of_mem _ h'), hs.dirty_ne fun h ↦ hj e (h ▸ List.mem_cons_self)]

/-- **A thread that does not lag sees on TSO what its disciplined SC view holds.** -/
theorem Coupled3.inStep_view {O : Oracle} {τ : TState} {x y : CState × Ghost} {l : List (Nat × Entry)}
    (hc : Coupled3 O τ x l y) {j : Nat} (hj : lagOf j l = []) (t : Thread) :
    ∀ p, accOf x.2 j t p → x.1.mem[p]? = (τ.view j)[p]? := by
  intro p hp
  have hb : ownedPrefix x.2 j (τ.buf j) = τ.buf j := by
    have h := hc.buf j
    rw [hj, List.append_nil] at h
    exact h.symm
  have hn : x.2.own p ≠ .thread j → bufGet (τ.buf j) p = none := fun hne ↦
    bufGet_eq_none fun e he hp' ↦ hne (ownedEntry_of_mem_ownedPrefix (hb ▸ he) p hp')
  rw [hc.mem p, TState.view, getElem?_bufMem]
  rcases hp with ho | ho | ⟨ho, _⟩
  · rw [ho]
    simp only [hb]
  · rw [ho, hn (by rw [ho]; exact Owner.noConfusion)]
  · rw [ho, hn (by rw [ho]; exact Owner.noConfusion)]

/-- The coupling after an owned unlocked step of a thread that does not lag, the replay transported. -/
theorem Coupled3.inStep_owned (hK : TsoReduction.KrakenKeeps) (hS : KrakenStores) {O : Oracle} {τ : TState}
    {x y x1 uN : CState × Ghost} {l : List (Nat × Entry)} (hc : Coupled3 O τ x l y) {j : Nat}
    (hj : lagOf j l = []) {e : Entry} (hrs : RStep O j e x x1) (hown : OwnedEntry x.2 j e)
    (hok : ∀ k e', (k, e') ∈ l → OkEntry x.2 k e') (hrN : Replay O x1 l uN)
    (hdN : ∀ k, k ≠ j → uN.2.dirty k = y.2.dirty k)
    (hthN : ∀ k, k ≠ j → normThreads uN.1.threads k = normThreads y.1.threads k)
    (htjN : uN.1.threads j = x1.1.threads j)
    (hmemN : ∀ p : BitVec 64, uN.1.mem[p]? = y.1.mem[p]? ∨ (uN.1.mem[p]? = x1.1.mem[p]? ∧ y.1.mem[p]? = x.1.mem[p]?))
    {t : Thread} {s' : MachineState}
    (hthr : normThreads x1.1.threads j = normThreads (τ.exec j t s' e).c.threads j)
    (hmap : ∀ p, p ∈ e.bytes → p ∈ τ.c.mem) :
    Coupled3 O (τ.exec j t s' e) x1 l uN := by
  have hnj := hc.not_mem_of_lagOf hj
  have hown1 : x1.2.own = x.2.own := hrs.own
  have hb : ownedPrefix x.2 j (τ.buf j) = τ.buf j := by
    have h := hc.buf j
    rw [hj, List.append_nil] at h
    exact h.symm
  have hpush : ownedPrefix x.2 j (pushEntry (τ.buf j) e) = pushEntry (τ.buf j) e := by
    unfold pushEntry
    split
    · exact hb
    · rw [ownedPrefix_append_of_eq hb, ownedPrefix_cons _ hown, ownedPrefix_nil]
  have hx1 : ∀ p, x1.1.mem[p]? = e.bytes[p]?.or x.1.mem[p]? := fun p ↦ by
    rw [hrs.mem hK hS, ExtHashMap.getElem?_union]
  have hne : ∀ p, x.2.own p ≠ .thread j → e.bytes[p]? = none := fun p hp ↦
    ExtHashMap.getElem?_eq_none fun hm ↦ hp (hown p hm)
  have hoth : ∀ p k, x.2.own p = .thread k → k ≠ j → x1.1.mem[p]? = x.1.mem[p]? := fun p k ho hk ↦ by
    rw [hx1, hne p (by rw [ho]; exact fun h ↦ hk (Owner.thread.inj h)), Option.none_or]
  refine ⟨hrN, hrs.live.trans hc.live, fun p ↦ ?_, ?_, fun i p ho ↦ ?_, fun k ↦ ?_, fun k e' l1 l2 hl hl1 ↦ ?_,
    fun k e' hm ↦ ?_, fun k e' he' p hp ↦ ?_⟩
  · rw [hx1, hc.mem p, hown1]
    simp only [ownedPrefix_congr hown1]
    show _ = (match x.2.own p with
      | .thread k => bufGet (ownedPrefix x.2 k (setBuf τ.buf j (pushEntry (τ.buf j) e) k)) p
      | _ => none).or τ.c.mem[p]?
    cases ho : x.2.own p with
    | thread k =>
      by_cases hk : k = j
      · subst hk
        simp only [setBuf_self, hpush, hb, bufGet_pushEntry, Option.or_assoc]
      · simp only [setBuf_ne _ _ hk, hne p (by rw [ho]; exact fun h ↦ hk (Owner.thread.inj h)), Option.none_or]
    | shared => simp only [hne p (by rw [ho]; exact Owner.noConfusion), Option.none_or]
    | ro => simp only [hne p (by rw [ho]; exact Owner.noConfusion), Option.none_or]
    | free => simp only [hne p (by rw [ho]; exact Owner.noConfusion), Option.none_or]
  · funext k
    by_cases hk : k = j
    · subst hk
      show Option.map Thread.norm (uN.1.threads k) = _
      rw [htjN]
      exact hthr
    · show Option.map Thread.norm (uN.1.threads k) = Option.map Thread.norm (setThread τ.c.threads j _ k)
      simp only [setThread, hk, ↓reduceIte]
      exact (hthN k hk).trans (congrFun hc.threads k)
  · rw [hown1] at ho
    show _ = (bufMem (setBuf τ.buf j (pushEntry (τ.buf j) e) i) τ.c.mem)[p]?
    by_cases hi : i = j
    · subst hi
      have hnl : ∀ ie ∈ l, p ∉ ie.2.bytes := fun ie hie hp ↦ by
        rcases (hok ie.1 ie.2 hie).bytes hp with h | h <;> rw [ho] at h
        · exact hnj ie.2 (by rw [Owner.thread.inj h]; exact hie)
        · cases h
      rw [hrN.getElem?_of_not_mem hK hS hnl, hx1, setBuf_self, getElem?_bufMem_push, hc.inStep_view hj t p (.inl ho)]
      rfl
    · rw [setBuf_ne _ _ hi]
      rcases hmemN p with h | ⟨h1, h2⟩
      · rw [h]; exact hc.view i p ho
      · rw [h1, hoth p i ho hi, ← h2]; exact hc.view i p ho
  · show setBuf τ.buf j (pushEntry (τ.buf j) e) k =
      ownedPrefix x1.2 k (setBuf τ.buf j (pushEntry (τ.buf j) e) k) ++ lagOf k l
    rw [ownedPrefix_congr hown1]
    by_cases hk : k = j
    · subst hk
      rw [setBuf_self, hpush, hj, List.append_nil]
    · rw [setBuf_ne _ _ hk]
      exact hc.buf k
  · rw [OwnedEntry.congr hown1]
    exact hc.first k e' l1 l2 hl hl1
  · have hk : k ≠ j := fun h ↦ hnj e' (h ▸ hm)
    rw [hdN k hk]
    exact hc.dirty k e' hm
  · change e' ∈ setBuf τ.buf j (pushEntry (τ.buf j) e) k at he'
    by_cases hk : k = j
    · subst hk
      rw [setBuf_self] at he'
      rcases mem_pushEntry he' with h | rfl
      · exact hc.mapped k e' h p hp
      · exact hmap p hp
    · rw [setBuf_ne _ _ hk] at he'
      exact hc.mapped k e' he' p hp

/-- **Case 1, unlocked**: an unlocked step of a thread that does not lag. -/
theorem inStep_unlocked (hF : KrakenFrame) (hC : KrakenFrameConv) (hK : TsoReduction.KrakenKeeps)
    (hS : KrakenStores) {O : Oracle} {Q : CState × Ghost → Prop} {Qd : CState → Prop} {G : CState × Ghost → Prop}
    (hQ : ∀ z, Qd z.1 → Q z) (hG : ClosedOut O (QG Qd) G) {x : CState × Ghost} {mid : CState × Ghost → Prop}
    (ht : dstep3 O x mid) (hm : ∀ m, mid m → G m) {τ : TState} {l : List (Nat × Entry)}
    {y : CState × Ghost} {N : Nat} (hc : Coupled3 O τ x l y) (hb : BufBelow τ N) (hg : NoQX O Q τ x) {j : Nat}
    (hj : lagOf j l = []) {t : Thread} (htj : τ.c.threads j = some t) (hs : t.status = .run)
    (hx : ¬ O.isExt t.pc) (hlk : lockedAt t.pc = false) :
    step1 Host.exe (t.view (τ.view j)) fun s' ↦ Kept (τ.view j) s'.data.dmem ∧
      Next O Q Qd x y τ N mid (τ.exec j t s' (entryOf t (τ.view j) s'.data.dmem)) := by
  have hnj := hc.not_mem_of_lagOf hj
  have hxy : y.1.threads j = x.1.threads j := hc.replay.threads_of_not_mem hnj
  obtain ⟨t', hyt, ht'⟩ := normThreads_some_at (congrFun hc.threads j) htj
  generalize t'.cpu.dmem = d at ht'
  subst ht'
  have hxt : x.1.threads j = some (t.withDmem d) := hxy ▸ hyt
  have hok : ∀ k e, (k, e) ∈ l → OkEntry x.2 k e := hc.replay.ok ((hc.noQ hg).mono hQ) hG (fun _ ↦ ⟨mid, ht, hm⟩)
  have hsc : step1 Host.exe (t.view (restrictTo x.1.mem (accOf x.2 j t))) fun s ↦
      UnlockedOk x.2 j t (entryOf t (restrictTo x.1.mem (accOf x.2 j t)) s.data.dmem) ∧
      mid (x.1.after j (t.withDmem d)
          ⟨{ s.data with dmem := liftView x.1.mem (accOf x.2 j t) s.data.dmem }, s.pc⟩,
        { x.2 with dirty := dexec.setDirty x.2 j t (entryOf t (restrictTo x.1.mem (accOf x.2 j t)) s.data.dmem) }) :=
    ((ht.2 j ⟨_, hxt, hs⟩).1 _ hxt hs).2.2 hx hlk
  have h2 := hK _ _ (hS t _ _ (step_transfer hF hS (fun p hp ↦ .inl (hc.inStep_view hj t p hp)) hsc)).1
  refine step1_imp h2 fun s' ⟨hkept, ⟨s0, ho, ⟨hok0, hmid⟩, hpc, hdat, hent⟩, hwr⟩ ↦ ⟨hkept, ?_⟩
  rw [← hent] at hok0 hmid
  obtain ⟨x1, hrs0, hmid', hthr⟩ : ∃ x1, RStep O j (entryOf t (τ.view j) s'.data.dmem) x x1 ∧ mid x1 ∧
      normThreads x1.1.threads j =
        normThreads (τ.exec j t s' (entryOf t (τ.view j) s'.data.dmem)).c.threads j :=
    ⟨_, ⟨t.withDmem d, s0, hxt, hs, hx, hlk, ho, hent, rfl⟩, hmid,
      norm_setThread_after (ts := x.1.threads) (ts' := τ.c.threads) (j := j) (t := t) (d := d)
        (L := liftView x.1.mem (accOf x.2 j t) s0.data.dmem) hpc hdat⟩
  have hmap : ∀ p, p ∈ (entryOf t (τ.view j) s'.data.dmem).bytes → p ∈ τ.c.mem := fun p hp ↦
    mem_of_mem_bufMem (hc.mapped j) (hwr p (written_of_mem_entryOf hp))
  have hdr := hc.replay.disc ((hc.noQ hg).mono hQ) hG (fun _ ↦ ⟨mid, ht, hm⟩) hc.firstOk
  by_cases hown : OwnedEntry x.2 j (entryOf t (τ.view j) s'.data.dmem)
  · have hmem0 : ∀ p, p ∈ x.1.mem → x1.1.mem[p]? = x.1.mem[p]? ∨ (∃ k, ¬ k ≠ j ∧ x.2.own p = .thread k) ∨
        (x.2.own p = .shared ∧ p ∈ x1.1.mem) := fun p _ ↦ by
      rw [hrs0.mem hK hS]
      by_cases hp : p ∈ (entryOf t (τ.view j) s'.data.dmem).bytes
      · exact .inr (.inl ⟨j, fun h ↦ h rfl, hown p hp⟩)
      · exact .inl (getElem?_union_of_not_mem hp)
    obtain ⟨uN, hrN, -, hdN, -, hthN, htjN, -, hmemN⟩ := DReplay.transport hF hC hK hS hmem0 hdr
      (fun k e h hk ↦ hnj e (hk ▸ h)) _ hrs0.own rfl
      (fun k hk ↦ hrs0.dirty_ne hk)
      (fun k hk ↦ by
        show Option.map Thread.norm (x1.1.threads k) = Option.map Thread.norm (x.1.threads k)
        rw [hrs0.threads_ne hk])
      (fun p ↦ .inr ⟨rfl, rfl⟩)
    exact .inr ⟨_, l, uN, hc.inStep_owned hK hS hj hrs0 hown hok hrN hdN hthN (htjN j hnj) hmemN hthr hmap,
      .inr ⟨⟨_, bufBelow_exec hb j t s' _⟩, .inr hmid'⟩⟩
  · have hmov : movStoreAt t.pc = true := by
      rcases hok0 with h | ⟨h, _⟩
      · exact absurd h hown
      · exact h
    obtain ⟨y1, hry, hthy, -, -, -, hdy, -⟩ := hrs0.transport2 hF hC hS (by simp only [normThreads, hxy]) hc.replay.own
      (hc.replay.dirty_of_not_mem hnj)
      (fun t1 p ht1 _ hp ↦ by
        rw [hxt] at ht1
        cases ht1
        exact .inr ⟨hmov, (hc.replay.mem_iff hK hS p).mpr hp⟩)
    have hqy : ¬ Q y := hc.noQ hg l [] y (List.append_nil l).symm hc.replay (.nil y)
    have hb' : ownedPrefix x.2 j (τ.buf j) = τ.buf j := by
      have h := hc.buf j
      rw [hj, List.append_nil] at h
      exact h.symm
    have hop : ownedPrefix x.2 j (pushEntry (τ.buf j) (entryOf t (τ.view j) s'.data.dmem)) =
        ownedPrefix x.2 j (τ.buf j) := by
      unfold pushEntry
      split
      · rename_i h
        rw [not_isEmpty_of_not_owned hown] at h
      · rw [ownedPrefix_append_of_eq hb', ownedPrefix_single_neg hown, List.append_nil, hb']
    refine .inr ⟨x, _, y1, hc.push hK hS hry hop (.inr hown) ?_ (hthy.trans hthr)
      (fun p hp ↦ hok0.bytes hp) hmap,
      .inl ⟨rfl, .inl ⟨⟨_, bufBelow_exec hb j t s' _⟩, rstep_succ3 hqy hry⟩⟩⟩
    rw [hdy]
    exact hrs0.dirty_self_of (.inr (hok0.okEntry.shared_of_not_owned hown))

end

end X86.Conc
