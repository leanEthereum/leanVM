module

public import X86.Cfg.TsoRed3ExtKit

/-!
# The reduction, an external call of a thread that does not lag (case 2)

With the caller's buffer empty the TSO memory and threads differ from the SC state's only in what the caller cannot
see (`Unseen3`: other threads' buffered own bytes, other running threads), so by locality (`LocalCall3`) each TSO
outcome is the same move as an SC outcome `σ'`, which the derivation follows to `(σ', g')`. Replayed threads run, so
the call leaves them (`KeepsRunning`), and it writes only the caller's bytes and bytes not mapped before: the replay
is transported to `(σ', g)`, a coupling of the TSO state after the call, then replayed again under `g'` as for a
locked step. The correspondence of outcomes is `Coupled3.ext_outcome`.
-/

namespace X86.Conc

open Std

@[expose] public section

variable [Host]

/-- **An external call of a thread whose buffer is empty**, through locality (`LocalCall3`): the bytes no other
thread owns the same in SC and TSO memory, and each TSO outcome the same move as an SC outcome `σ'`, which writes
only the caller's bytes and bytes not mapped before, with its ghost in `mid`. -/
theorem Coupled3.ext_outcome {O : Oracle} {x : CState × Ghost} {mid : CState × Ghost → Prop} (ht : dstep3 O x mid)
    {τ : TState} {l : List (Nat × Entry)} {y : CState × Ghost} (hc : Coupled3 O τ x l y) {j : Nat}
    (hbj : τ.buf j = []) {t : Thread} (htj : τ.c.threads j = some t) (hs : t.status = .run) (hx : O.isExt t.pc) :
    lagOf j l = [] ∧ (∀ p, (∀ k, k ≠ j → x.2.own p ≠ .thread k) → x.1.mem[p]? = τ.c.mem[p]?) ∧
      (∃ σ2', O.call t.pc j τ.c σ2') ∧ ∀ σ2', O.call t.pc j τ.c σ2' → ∃ σ', O.call t.pc j x.1 σ' ∧
        SameMove3 x.1 σ' τ.c σ2' ∧ (∀ p, σ'.mem[p]? ≠ x.1.mem[p]? → x.2.own p = .thread j ∨ x.1.mem[p]? = none) ∧
        ∃ g', ownFrame x.1 x.2 g' j ∧ mid (σ', g') := by
  have hj : lagOf j l = [] := by
    have h := hc.buf j
    rw [hbj] at h
    exact (List.append_eq_nil_iff.mp h.symm).2
  have hnj := hc.not_mem_of_lagOf hj
  have hxy : y.1.threads j = x.1.threads j := hc.replay.threads_of_not_mem hnj
  obtain ⟨t', hyt, ht'⟩ := normThreads_some_at (congrFun hc.threads j) htj
  generalize t'.cpu.dmem = d at ht'
  subst ht'
  have hxt : x.1.threads j = some (t.withDmem d) := hxy ▸ hyt
  have hd3 := ht.2 j ⟨_, hxt, hs⟩
  have hlc : LocalCall3 O t.pc x.1 x.2 j := hd3.2 (t.withDmem d) hxt hs hx
  have hext := (hd3.1 _ hxt hs).1 hx
  have harm0 : ∀ p, (∀ k, k ≠ j → x.2.own p ≠ .thread k) → x.1.mem[p]? = τ.c.mem[p]? := fun p h ↦ by
    rw [hc.mem p]
    show (armOf x.2 τ.buf p).or _ = _
    rw [armOf_of_not hbj h, Option.none_or]
  have hun : Unseen3 x.2 j x.1 τ.c := by
    refine ⟨hc.live.symm, (congrFun hc.threads j).symm.trans (by simp only [normThreads, hxy]), fun k _ ↦ ?_,
      fun p ↦ ?_⟩
    · by_cases hkl : ∃ e, (k, e) ∈ l
      · obtain ⟨e, he⟩ := hkl
        exact .inr ⟨hc.replay.running_start he, hc.running he⟩
      · refine .inl ((congrFun hc.threads k).symm.trans ?_)
        simp only [normThreads, hc.replay.threads_of_not_mem (j := k) fun e he ↦ hkl ⟨e, he⟩]
    · by_cases ho : ∃ k, k ≠ j ∧ x.2.own p = .thread k
      · exact .inr ⟨ho, (hc.mem_iff p).symm⟩
      · exact .inl (harm0 p fun k hk h ↦ ho ⟨k, hk, h⟩).symm
  refine ⟨hj, harm0, (hlc τ.c hun).1, fun σ2' hcall ↦ ?_⟩
  obtain ⟨σ', hcall', hsm⟩ := (hlc τ.c hun).2 σ2' hcall
  exact ⟨σ', hcall', hsm, hext.2 σ' hcall'⟩

/-- **Case 2**: an external call of a thread whose buffer is empty. -/
theorem inStep_ext (hF : KrakenFrame) (hC : KrakenFrameConv) (hK : TsoReduction.KrakenKeeps)
    (hS : KrakenStores) {O : Oracle} (hkr : KeepsRunning O) {Q : CState × Ghost → Prop} {Qd : CState → Prop}
    {G : CState × Ghost → Prop} (hQ : ∀ z, Qd z.1 → Q z) (hG : ClosedOut O (QG Qd) G) {x : CState × Ghost}
    {mid : CState × Ghost → Prop} (ht : dstep3 O x mid) (hm : ∀ m, mid m → G m) {τ : TState}
    {l : List (Nat × Entry)} {y : CState × Ghost} {N : Nat} (hc : Coupled3 O τ x l y) (hb : BufBelow τ N)
    (hg : NoQX O Q τ x) (hbr : BufRun τ) {j : Nat} (hbj : τ.buf j = []) {t : Thread}
    (htj : τ.c.threads j = some t) (hs : t.status = .run) (hx : O.isExt t.pc) :
    (∃ σ2', O.call t.pc j τ.c σ2') ∧ ∀ σ2', O.call t.pc j τ.c σ2' → Next O Q Qd x y τ N mid (τ.ext σ2') := by
  obtain ⟨hj, harm0, hex, hall⟩ := hc.ext_outcome ht hbj htj hs hx
  have hnj := hc.not_mem_of_lagOf hj
  have hok : ∀ k e, (k, e) ∈ l → OkEntry x.2 k e := hc.replay.ok ((hc.noQ hg).mono hQ) hG (fun _ ↦ ⟨mid, ht, hm⟩)
  refine ⟨hex, fun σ2' hcall ↦ ?_⟩
  obtain ⟨σ', hcall', ⟨hlive', hthr', hmem'⟩, hfr, g', hof, hmid⟩ := hall σ2' hcall
  have hσx : ∀ p, x.1.mem[p]? ≠ none → (∀ k, x.2.own p = .thread k → k ≠ j) → σ'.mem[p]? = x.1.mem[p]? :=
    fun p h1 h2 ↦ Classical.byContradiction fun hne ↦ by
      rcases hfr p hne with h | h
      · exact h2 j h rfl
      · exact h1 h
  have hR : ∀ k e, (k, e) ∈ l → k ≠ j := fun k e h hk ↦ hnj e (hk ▸ h)
  have hbuf : (τ.ext σ2').buf = τ.buf := funext fun k ↦ by
    show (if (τ.c.threads k).isSome then τ.buf k else []) = τ.buf k
    split
    · rfl
    · rename_i h
      refine Classical.byContradiction fun hne ↦ ?_
      obtain ⟨t1, ht1, _⟩ := hbr k fun h' ↦ hne h'.symm
      rw [ht1] at h
      exact h rfl
  rw [TState.eq_of (τ1 := τ.ext σ2') (τ2 := ⟨σ2', τ.buf⟩) rfl hbuf]
  have hdr := hc.replay.disc ((hc.noQ hg).mono hQ) hG (fun _ ↦ ⟨mid, ht, hm⟩) hc.firstOk
  obtain ⟨uN, hrN, -, hdN, -, hthN, htjN, -, hmemN⟩ := DReplay.transport hF hC hK hS
    (R := fun k ↦ ∃ e, (k, e) ∈ l) (u0 := (σ', x.2)) (w0 := x)
    (fun p hp ↦ by
      by_cases ho : ∃ k, ¬ (∃ e, (k, e) ∈ l) ∧ x.2.own p = .thread k
      · exact .inr (.inl ho)
      · refine .inl (hσx p (fun h ↦ by rw [ExtHashMap.mem_iff_isSome_getElem?, h] at hp; cases hp) ?_)
        exact fun k hk hkj ↦ ho ⟨k, fun ⟨e, he⟩ ↦ hnj e (hkj ▸ he), hk⟩)
    hdr (fun k e h ↦ ⟨e, h⟩) (σ', x.2) rfl rfl (fun _ _ ↦ rfl)
    (fun k ⟨e, he⟩ ↦ by
      obtain ⟨tk, htk, hsk⟩ := hc.replay.running_start he
      show Option.map Thread.norm (σ'.threads k) = Option.map Thread.norm (x.1.threads k)
      rw [hkr _ _ _ _ hcall' k (hR k e he) tk htk hsk, htk])
    (fun p ↦ .inr ⟨rfl, rfl⟩)
  have hc0 : Coupled3 O ⟨σ2', τ.buf⟩ (σ', x.2) l uN := by
    refine ⟨hrN, hlive'.symm, fun p ↦ ?_, ?_, fun i p ho ↦ ?_, hc.buf, hc.first, fun k e hm ↦ ?_,
      fun k e he p hp ↦ ?_⟩
    · show σ'.mem[p]? = (armOf x.2 τ.buf p).or σ2'.mem[p]?
      cases ha : armOf x.2 τ.buf p with
      | none =>
        have hxp : x.1.mem[p]? = τ.c.mem[p]? := by
          rw [hc.mem p]
          show (armOf x.2 τ.buf p).or _ = _
          rw [ha, Option.none_or]
        rw [Option.none_or, (hmem' p).1 hxp.symm]
      | some v =>
        obtain ⟨k, hk, hv⟩ := armOf_some ha
        have hkj : k ≠ j := fun h ↦ by rw [h, hbj, ownedPrefix_nil] at hv; cases hv
        have hxp : x.1.mem[p]? = some v := by
          rw [hc.mem p]
          show (armOf x.2 τ.buf p).or _ = _
          rw [ha]
          rfl
        rw [hσx p (by rw [hxp]; exact fun h ↦ by cases h) (fun k' hk' ↦ by
          rw [hk] at hk'
          rw [← Owner.thread.inj hk']
          exact hkj), hxp]
        rfl
    · funext k
      show Option.map Thread.norm (uN.1.threads k) = Option.map Thread.norm (σ2'.threads k)
      by_cases hkl : ∃ e, (k, e) ∈ l
      · obtain ⟨e, he⟩ := hkl
        obtain ⟨tk, htk, hsk⟩ := hc.running he
        rw [hkr _ _ _ _ hcall k (hR k e he) tk htk hsk, ← htk]
        exact (hthN k ⟨e, he⟩).trans (congrFun hc.threads k)
      · rw [htjN k fun e he ↦ hkl ⟨e, he⟩]
        have hxk : normThreads τ.c.threads k = normThreads x.1.threads k :=
          (congrFun hc.threads k).symm.trans (by
            simp only [normThreads, hc.replay.threads_of_not_mem (j := k) fun e he ↦ hkl ⟨e, he⟩])
        exact ((hthr' k).1 hxk).symm
    · show uN.1.mem[p]? = (bufMem (τ.buf i) σ2'.mem)[p]?
      by_cases hi : i = j
      · rw [hi] at ho
        rw [hi, hbj]
        have hnl : ∀ ie ∈ l, p ∉ ie.2.bytes := fun ie hie hp ↦ by
          rcases (hok ie.1 ie.2 hie).bytes hp with h | h <;> rw [ho] at h
          · exact hnj ie.2 (by rw [Owner.thread.inj h]; exact hie)
          · cases h
        rw [hrN.getElem?_of_not_mem hK hS hnl]
        show σ'.mem[p]? = σ2'.mem[p]?
        exact ((hmem' p).1 (harm0 p fun k hk h ↦ by
          rw [ho] at h
          exact hk (Owner.thread.inj h).symm).symm).symm
      · rw [getElem?_bufMem]
        by_cases hpx : p ∈ x.1.mem
        · have hσp : σ'.mem[p]? = x.1.mem[p]? := hσx p
            (fun h ↦ by rw [ExtHashMap.mem_iff_isSome_getElem?, h] at hpx; cases hpx)
            (fun k hk ↦ by
              rw [ho] at hk
              rw [← Owner.thread.inj hk]
              exact hi)
          have huy : uN.1.mem[p]? = y.1.mem[p]? := by
            rcases hmemN p with h | ⟨h1, h2⟩
            · exact h
            · rw [h1, h2]
              exact hσp
          rw [huy, hc.view i p ho, TState.view, getElem?_bufMem]
          cases hbg : bufGet (τ.buf i) p with
          | some v => rfl
          | none =>
            simp only [Option.none_or]
            have hxp : x.1.mem[p]? = τ.c.mem[p]? := by
              rw [hc.mem p]
              show (armOf x.2 τ.buf p).or _ = _
              rw [armOf_of_thread ho, bufGet_ownedPrefix_none hbg, Option.none_or]
            rw [(hmem' p).1 hxp.symm, hσp, hxp]
        · have hnl : ∀ ie ∈ l, p ∉ ie.2.bytes := hc.replay.not_mem_bytes hK hS hpx
          rw [hrN.getElem?_of_not_mem hK hS hnl]
          have hy : y.1.mem[p]? = none := by
            rw [hc.replay.getElem?_of_not_mem hK hS hnl]
            exact ExtHashMap.getElem?_eq_none hpx
          have hv := hc.view i p ho
          rw [hy, TState.view, getElem?_bufMem] at hv
          cases hbg : bufGet (τ.buf i) p with
          | some v => rw [hbg] at hv; cases hv
          | none =>
            rw [hbg, Option.none_or] at hv
            simp only [Option.none_or]
            exact ((hmem' p).1 (by rw [← hv, ExtHashMap.getElem?_eq_none hpx])).symm
    · rw [hdN k ⟨e, hm⟩]
      exact hc.dirty k e hm
    · show p ∈ σ2'.mem
      have hp0 := hc.mapped k e he p hp
      have hown : ∀ k', x.2.own p = .thread k' → k' ≠ j := by
        intro k' hk' hk'j
        have hkk : x.2.own p = .thread k := by
          rw [hc.buf k] at he
          rcases List.mem_append.mp he with he | he
          · exact ownedEntry_of_mem_ownedPrefix he p hp
          · rcases (hok k e (mem_lagOf he)).bytes hp with h | h
            · exact h
            · rw [hk'] at h; cases h
        rw [hk', hk'j] at hkk
        have hkj : k = j := (Owner.thread.inj hkk).symm
        rw [hkj, hbj] at he
        cases he
      by_cases hτx : τ.c.mem[p]? = x.1.mem[p]?
      · rw [ExtHashMap.mem_iff_isSome_getElem?, (hmem' p).1 hτx,
          hσx p (by rw [← hτx]; exact fun h ↦ by rw [ExtHashMap.mem_iff_isSome_getElem?, h] at hp0; cases hp0) hown,
          ← hτx]
        exact ExtHashMap.mem_iff_isSome_getElem?.mp hp0
      · rw [ExtHashMap.mem_iff_isSome_getElem?, ((hmem' p).2 hτx).1]
        exact ExtHashMap.mem_iff_isSome_getElem?.mp hp0
  have hexist : ∀ k e, (k, e) ∈ l → x.1.threads k ≠ none := fun k e he h ↦ by
    obtain ⟨t, ht, _⟩ := hc.replay.running_start he
    rw [h] at ht; cases ht
  have hown' : ∀ p k, k ≠ j → x.1.threads k ≠ none → (g'.own p = .thread k ↔ x.2.own p = .thread k) :=
    fun p _ hk hn ↦ hof.own_iff p hk hn
  have hnew : ∀ k, k ≠ j → x.1.threads k = none → τ.buf k = [] := fun k _ hn ↦ by
    refine Classical.byContradiction fun hb ↦ ?_
    obtain ⟨t1, ht1, _⟩ := hbr k hb
    have hy : y.1.threads k = x.1.threads k := hc.replay.threads_of_not_mem fun e he ↦ hexist k e he hn
    have := congrFun hc.threads k
    simp only [normThreads, hy, hn, ht1, Option.map_none, Option.map_some] at this
    cases this
  rcases Replay.reghost hF hC hK hS hG hrN (σ', g') rfl (hm _ hmid) (fun k e l1 l2 hl hl1 ↦ by
      have hk : k ≠ j := fun h ↦ hnj e (by rw [hl, ← h]; simp)
      have hn := hexist k e (by rw [hl]; simp)
      exact .inl (by rw [OwnedEntry.congr' (hown' · k hk hn)]; exact hc.first k e l1 l2 hl hl1))
    with ⟨l1, l2, z, hl, r1, r2, hz⟩ | ⟨vN, rv, hvN, hall⟩
  · exact .inl ⟨_, l, uN, hc0, l1, l2, z, hl, r1, r2, hz⟩
  · have hreg : ∀ k, k ≠ j → (∀ p, g'.own p = .thread k ↔ x.2.own p = .thread k) ∨
        (τ.buf k = [] ∧ (∀ e, (k, e) ∉ l) ∧ ∀ p, (x.2.own p = .thread k → g'.own p = .thread k) ∧
          (g'.own p = .thread k → x.2.own p = .thread k ∨
            σ'.mem[p]? = (TState.view ⟨σ2', τ.buf⟩ k)[p]?)) := by
      intro k hk
      by_cases hn : x.1.threads k = none
      · refine .inr ⟨hnew k hk hn, fun e he ↦ hexist k e he hn, fun p ↦ ⟨hof.own_of p hk, fun h' ↦ ?_⟩⟩
        by_cases h0 : x.2.own p = .thread k
        · exact .inl h0
        · right
          obtain ⟨-, hno⟩ := hof.new_src hk h' h0
          show σ'.mem[p]? = (bufMem (τ.buf k) σ2'.mem)[p]?
          rw [hnew k hk hn]
          show σ'.mem[p]? = σ2'.mem[p]?
          exact ((hmem' p).1 (harm0 p hno).symm).symm
      · exact .inl fun p ↦ hown' p k hk hn
    refine .inr ⟨(σ', g'), l, vN, hc0.reghost hK hS hbj (x' := (σ', g')) rfl hreg rv hvN
      (fun k e h ↦ (hall k e h).1) (fun k e h ↦ (hall k e h).2) hnj fun p hp ↦ ?_, .inr ⟨⟨N, hb⟩, .inr hmid⟩⟩
    show σ'.mem[p]? = (bufMem (τ.buf j) σ2'.mem)[p]?
    rw [hbj]
    show σ'.mem[p]? = σ2'.mem[p]?
    have hxj : ∀ k, k ≠ j → x.2.own p ≠ .thread k := fun k hk h ↦ by
      have := hof.own_of p hk h
      rw [hp] at this
      exact hk (Owner.thread.inj this).symm
    exact ((hmem' p).1 (harm0 p hxj).symm).symm

end

end X86.Conc
