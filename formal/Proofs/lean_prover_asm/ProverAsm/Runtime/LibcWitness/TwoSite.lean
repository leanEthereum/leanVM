module

public import ProverAsm.Runtime.LibcWitness.TwoEnd
public import ProverAsm.Runtime.LibcWitness.LateStart
public import ProverAsm.Runtime.Late

/-!
# From `POOL`'s setup through a dispatch to the next one

- `two_site`: from the setup's entry `mS` the host runs the setup (`T = 2`, worker `1` PENDING at its end), the dispatch site, `drain` with the job
  `pairJob`, and the site's wait. It reaches the instruction after the wait, with no stop. There the job's words hold what the claims stored, and the
  pool is ready for the next dispatch (`PoolReady`, with `PoolPre.align` and `PoolPre.closed`), also after each `Late`.
- `late_open`: worker `1` can start between the opening store and the call of `drain`. The state is a concrete one: its `CURRENT`, its handle and its
  `Once` word change, the site's invariant holds after it (`QuietOpen.others`).
- `late_after`: if worker `1` is still PENDING where the site's wait ends, it can start there, and the pool is ready for the next dispatch after it.

The host runs one worker: `drain` makes both tasks in one claim here. Two claims at the same time are `two_overlap`'s, on the pool's machine.
-/

@[expose] public section

namespace ProverAsm.Runtime.LibcWitness.Two

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (PoolReady PoolReadyCore Scratches)

/-- The workers' scratches: both empty. -/
def scE : Scratches := ⟨tbE, 0, lines⟩

/-- Bytes that a dispatch leaves as they were at the call: no claim's, no thread's, not the pool's counts. -/
def Keep (n : Nat) : Prop := (0x8000 ≤ n ∧ n < 0x9000) ∨ (0x9020 ≤ n ∧ n < 0x9200) ∨ (0x9300 ≤ n ∧ n < 0xB500) ∨
  (0x10000080 ≤ n ∧ n < 0x10000100) ∨ (0x10000108 ≤ n ∧ n < 0x10000180) ∨ (0x10000188 ≤ n ∧ n < 0x10000200) ∨ (0x10000208 ≤ n ∧ n < 0x10000300) ∨
  (0x10000310 ≤ n ∧ n < 0x10000328) ∨ (0x10000390 ≤ n ∧ n < 0x100003B8) ∨ (0x30000000 ≤ n ∧ n < 0x30000088)

/-- The program's memory at the entry: data memory that the runtime does not own. -/
def Prog (q : BitVec 64) : Prop := q.toNat < 0x40001000 ∧ ¬ σ2.own q

/-- **What a dispatch and the threads after it leave of the pool**, in the runtime's state `σ'` and the memory `d'`. -/
structure Aft [End] (σ' : RtState) (d' : DataMem) : Prop where
  rt : RtAt (wrt 64) σ' d'
  thr : SameThreads σ2 σ'
  keep : ∀ q : BitVec 64, Keep q.toNat → d'.get? q = m.dmem.get? q
  map : ∀ q, Prog q → (d'.get? q).isSome
  own : ∀ q, Prog q → ¬ σ'.own q
  live : ∀ b ∈ σ2.live, b ∈ σ'.live
  fresh : ∀ b ∈ σ'.live, b ∈ σ2.live ∨ ∀ q, InRange b.1 b.2 q → ¬ Prog q
  shut : ∃ v, entryClosed ≤ v ∧ WordAt d' 0x10000180#64 8 v
  woken : WordAt d' (onceAddr wE 1) 4 0 → threadOf d' wE 1 = recA

/-- **The job's words at the end**: each claim's word and the shared value hold null or a live block that the dispatch allocated, no block twice; the
`Once` word is COMPLETE. -/
def Res (σ' : RtState) (d' : DataMem) : Prop := ∃ (cs : List Claim) (p : Nat → BitVec 64), Tiles 2 0 2 cs ∧
  (∀ c ∈ cs, WordAt d' (0x9000#64 + BitVec.ofNat 64 (8 * c.start)) 8 (p c.start).toNat) ∧ WordAt d' 0x9010#64 4 0 ∧ WordAt d' 0x9018#64 8 (p 3).toNat ∧
  (∀ a, p a = 0 ∨ ((p a, 64) ∈ σ'.live ∧ (p a, 64) ∉ σ2.live)) ∧ ∀ a b, a ≠ b → p a = p b → p a = 0

section
variable [End] {σ' : RtState} {d' : DataMem}

theorem Aft.word (h : Aft σ' d') {A n v : Nat} (hw : WordAt m.dmem (BitVec.ofNat 64 A) n v) (hk : ∀ i < n, Keep (A + i)) (hA : A + n < 2 ^ 64) :
    WordAt d' (BitVec.ofNat 64 A) n v := hw.of_agree fun i hi ↦ h.keep _ (by rw [ofN (by omega)]; exact hk i hi)

omit [End] in
theorem prog_of {q : BitVec 64} (h : (0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000300) ∨ (0x10000310 ≤ q.toNat ∧ q.toNat < 0x10000340) ∨
    (0x10000350 ≤ q.toNat ∧ q.toNat < 0x10000380) ∨ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) ∨ (0x10000430 ≤ q.toNat ∧ q.toNat < 0x10000490) ∨
    q.toNat < 0x10000000 ∨ (0x20000000 ≤ q.toNat ∧ q.toNat < 0x40001000)) : Prog q :=
  ⟨by omega, fun h ↦ by have := own2 h; omega⟩

omit [End] in
theorem inTask : tbE 0 + addrOf inTaskDtpoffLabel = 0x30000090#64 := by
  rw [host_inTask]; decide

theorem Aft.off0 (h : Aft σ' d') : ¬ WordAt d' (onceAddr wE 0) 4 0 := fun h' ↦ by
  have := h.word (A := 0x10000318) (once2 (i := 0) (by decide)) (by unfold Keep; omega) (by decide)
  exact absurd (WordAt.eq h' this) (by decide)

theorem Aft.poolMem (h : Aft σ' d') {q : BitVec 64} (hq : PoolMem pE wE 2 d' q) : (0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000300) ∨
    (0x10000310 ≤ q.toNat ∧ q.toNat < 0x10000340) ∨ (WordAt d' (onceAddr wE 1) 4 0 ∧ 0x10000378 ≤ q.toNat ∧ q.toNat < 0x1000037C) :=
  poolMem2 h.off0 h.woken hq

theorem Aft.lateMem (h : Aft σ' d') {q : BitVec 64} (hq : LateMem σ' 2 tbE q) : LateMem σ2 2 tbE q := by
  unfold LateMem StartMem at hq ⊢
  rw [h.thr.2] at hq
  exact hq

/-- **The threads' memory is ready for the next dispatch.** -/
theorem Aft.start (h : Aft σ' d') : StartReady σ' 2 tbE d' := fun _ ↦ by
  have hs : ∀ q, StartMem σ' 2 tbE q → StartMem σ2 2 tbE q := fun q hq ↦ by
    unfold StartMem at hq ⊢; rw [h.thr.2] at hq; exact hq
  obtain ⟨i1, i2, i3, i4⟩ := image2
  have k : ∀ {a b : BitVec 64} {o n v N : Nat}, WordAt m.dmem (a + BitVec.ofNat 64 o) n v → (∀ q, InRange a N q → ThreadRo q) → o + n ≤ N → N ≤ 64 →
      WordAt d' (a + BitVec.ofNat 64 o) n v := fun {a b o n v N} hw hr hn hN ↦ hw.of_agree fun i hi ↦ h.keep _ (by
    have := ro2 (hr (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) (by rw [addr_add]; exact inRange_ofNat (by omega) (by omega)))
    unfold Keep; omega)
  refine ⟨fun q hq ↦ h.map q (prog_of ?_), ⟨fun q hq ↦ startApart2.1 q (hs q hq), startApart2.2⟩, fun l hl ↦ ?_, ?_, ?_, fun l hl ↦ ?_⟩
  · rcases hq with hq | hq
    · have := startMem2 (hs q hq); omega
    · have := ro2 hq; omega
  · have := k (b := 0) (o := 0) (N := 8) (by simpa using i1 l hl) (fun q hq ↦ .inl (.inl ⟨l, hl, hq⟩)) (by decide) (by decide)
    simpa using this
  · exact k (b := 0) (o := 24) (N := 32) i2 (fun q hq ↦ .inl (.inr (.inl hq))) (by decide) (by decide)
  · exact k (b := 0) (o := 32) (N := 40) i3 (fun q hq ↦ .inl (.inr (.inr hq))) (by decide) (by decide)
  · exact k (b := 0) (o := 8) (N := 16) (i4 l hl) (fun q hq ↦ .inr ⟨l, hl, hq⟩) (by decide) (by decide)

theorem Aft.tls (h : Aft σ' d') : TlsScratch σ' 2 tbE 0 lines d' := by
  intro i hi
  obtain ⟨t1, -, t3, -, -, -, -⟩ := tls2 i hi
  refine ⟨scratchAt_same t1 fun q hq ↦ h.keep q ?_, fun h ↦ absurd h (by simp [lines, scratchEmpty]), t3, fun p hp ↦ ⟨h.own p (prog_of ?_), no_line⟩,
    congrFun h.thr.1 i, fun p hp ↦ ⟨h.map p (prog_of ?_), h.own p (prog_of ?_), fun j hj h' ↦ ?_⟩, fun p hp b hb h' ↦ ?_⟩
  · have := cellR hi hq; unfold Keep; omega
  · have := cellR hi hp; omega
  · have := threadR hi hp; omega
  · have := threadR hi hp; omega
  · have := threadR hi hp
    have := cellR hj h'
    omega
  · rcases h.fresh b hb with hb | hb
    · have := live2 hb h'
      rcases hp with hp | hp
      · have := cellR hi hp; omega
      · have := threadR hi hp; omega
    · refine hb p h' (prog_of ?_)
      rcases hp with hp | hp
      · have := cellR hi hp; omega
      · have := threadR hi hp; omega

theorem Aft.poolPre (h : Aft σ' d') : PoolPre pE wE 2 (tbE 0 + addrOf inTaskDtpoffLabel) widCell σ' d' := by
  have pm {q : BitVec 64} (hq : PoolMem pE wE 2 d' q) := h.poolMem hq
  rw [inTask]
  refine ⟨by decide, h.shut, ?_, .inl (by decide), fun q hq ↦ ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩, fun hq ↦ ?_, fun i hi hq ↦ ?_, fun q hq ↦ h.own q (prog_of ?_),
    fun l hl i hi hq ↦ ?_, fun i hi hw ↦ ?_⟩
  · unfold PoolAt NoPanic
    rw [host_pool, host_panic]
    refine ⟨h.word (A := 0x8800) w_pool (by unfold Keep; omega) (by decide), h.word (A := 0x8808) w_poolOnce (by unfold Keep; omega) (by decide),
      fun i hi ↦ h.map _ (prog_of ?_), by unfold NoWrap; decide, h.word (A := 0x10000298) w_dlock (by unfold Keep; omega) (by decide),
      h.word (A := 0x100002A0) w_plock (by unfold Keep; omega) (by decide), h.word (A := 0x100002A8) w_payload (by unfold Keep; omega) (by decide),
      h.word (A := 0x100002C0) w_workers (by unfold Keep; omega) (by decide), h.word (A := 0x100002C8) w_len (by unfold Keep; omega) (by decide),
      fun i hi ↦ h.map _ (prog_of ?_), by unfold NoWrap; decide, fun q hq ↦ h.map q (prog_of ?_),
      h.word (A := 0x9800) (low_word (SetupRun.word 0x9800 8 0 (by decide) (by decide) (by decide)) (by decide)) (by unfold Keep; omega) (by decide)⟩
    · have := rg (A := 0x10000080) (n := 640) (inRange_ofNat (a := pE) hi (by decide)) (by decide); omega
    · have := rg (A := 0x10000310) (n := 48) (inRange_ofNat (a := wE) hi (by decide)) (by decide); omega
    · have := pm hq; omega
  · have := pm hq; have := statR h'; omega
  · have := pm hq; have := panR h'; omega
  · have := pm hq; simp at this
  · have := pm hq
    have := widR (inRange_ofNat (a := widCell) hi (by decide))
    omega
  · have := pm hq; omega
  · have := pm hq; have := gotAddr_bounds hl hi; omega
  · have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact absurd hw h.off0
    · have e : parkerOf d' wE 1 = 0x10000378#64 := by
        show threadOf d' wE 1 + BitVec.ofNat 64 threadParker = _
        rw [h.woken hw]; decide
      rw [e]
      refine ⟨by unfold NoWrap; decide, fun j hj ↦ ?_⟩
      have := rg (A := 0x10000378) (n := 4) (inRange_ofNat (a := 0x10000378#64) hj (by decide)) (by decide)
      exact ⟨fun h' ↦ by have := rg (A := 0x10000080) (n := 640) h' (by decide); omega,
        fun h' ↦ by have := rg (A := 0x10000310) (n := 48) h' (by decide); omega⟩

/-- **The pool is ready for the next dispatch.** -/
theorem Aft.ready (h : Aft σ' d') : PoolReady σ' 2 pE wE widCell scE d' := by
  have t : ∀ {A n v : Nat}, WordAt m.dmem (BitVec.ofNat 64 A) n v → (∀ i < n, Keep (A + i)) → A + n < 2 ^ 64 → WordAt d' (BitVec.ofNat 64 A) n v := h.word
  refine ⟨⟨?_, fun _ ↦ h.poolPre, ?_, h.tls, rfl, by rw [widCell_eq]; unfold NoWrap; decide, fun _ ↦ ?_, ?_, h.poolPre.pool.2.2.2.2.2.2.2.2.2.2.2.2⟩, cellsGot2,
    fun _ q hq ↦ lateOff2 (by decide) q (h.lateMem hq), fun _ ↦ ⟨fun hq ↦ ?_, fun i h0 hi ↦ ?_, fun q hq ↦ ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩⟩⟩
  · obtain ⟨p, e, w1, w2, w3, r⟩ := topo2
    unfold TopologyAt
    rw [host_topo] at w1 w2 w3 ⊢
    exact ⟨p, e, t (A := 0x8000) w1 (by unfold Keep; omega) (by decide), t (A := 0x8008) w2 (by unfold Keep; omega) (by decide),
      t (A := 0x8010) w3 (by unfold Keep; omega) (by decide), r⟩
  · have := w_wid
    rw [widCell_eq] at this ⊢
    exact t this (by unfold Keep; omega) (by decide)
  · refine ⟨h.live _ poolLive2.1, h.live _ poolLive2.2.1, fun i hi hw ↦ ?_, fun i h0 hi ↦ ?_⟩
    · have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact absurd hw h.off0
      · rw [h.woken hw]
        exact ⟨h.live _ (by rw [live_eq2]; simp [threadBytes]), by decide⟩
    · obtain rfl : i = 1 := by omega
      rw [h.thr.2, show σ2.thr 1 = recA by decide]
      exact ⟨h.live _ (by rw [live_eq2]; simp [threadBytes]), by decide, h.woken⟩
  · rw [host_pool]
    intro i hi
    have := rg (A := 0x8800) (n := 12) (inRange_ofNat (a := poolW) hi (by decide)) (by decide)
    exact h.map _ (prog_of (by omega))
  · have := late2 (h.lateMem (show LateMem σ' 2 tbE (tbE 0 + addrOf inTaskDtpoffLabel) from hq))
    rw [inTask] at this
    simp at this
  · obtain rfl : i = 1 := by omega
    rw [h.thr.1]; decide
  · have := ro2 hq; have := h.poolMem h'; omega
  · have := ro2 hq; have := late2 (h.lateMem h'); omega

end

/-! ## From the machine's end to the real one -/

theorem free_thr {σ : RtState} (h : SameThreads σ2 σ) {q : BitVec 64} (hq : LateFree σ wE 2 tbE q) : LateFree σ2 wE 2 tbE q := by
  unfold LateFree LateMem StartMem at hq ⊢
  rw [h.2] at hq
  exact hq

/-- **The machine's end gives the real one**, whatever the pool's threads do after it. -/
theorem post_after [End] [Plc] {γ : Ghost} {M : DataMem} (h : Post γ M) {j : Nat} {d : DataMem}
    (hd : EndMem 512 2 stk m j M d) {σ' : RtState} {d' : DataMem} (hl : Late (wrt 64) 2 wE tbE γ.rt d σ' d') : Aft σ' d' ∧ Res σ' d' := by
  obtain ⟨cs, p, h1, h2, h3, h4, h5, h6, -, h8, h9, h10, h11, h12, h13⟩ := h
  obtain ⟨e1, ⟨e2, e2'⟩, e3⟩ := hd
  have pr : ∀ {q}, Prog q → Prot q := fun hq ↦ ⟨mem_some hq.1, hq.2⟩
  have hwin : ∀ q : BitVec 64, q.toNat < 0x3FFFFD88 → ¬ ∃ w < 2, InRange (stk w - BitVec.ofNat 64 512) (512 + 8) q := fun q hq ⟨w, hw, h'⟩ ↦ by
    have := stkR hw h'; omega
  have cn : ∀ {q}, Counts (reg m .rdi) q → (0x10000180 ≤ q.toNat ∧ q.toNat < 0x10000188) ∨ (0x10000200 ≤ q.toNat ∧ q.toNat < 0x10000208) := fun hq ↦
    hq.imp (fun h ↦ rg (A := 0x10000180) (n := 8) h (by decide)) fun h ↦ rg (A := 0x10000200) (n := 8) h (by decide)
  have eM : ∀ q : BitVec 64, q.toNat < 0x3FFFFD88 → ¬ (0x10000180 ≤ q.toNat ∧ q.toNat < 0x10000188) → ¬ (0x10000200 ≤ q.toNat ∧ q.toNat < 0x10000208) →
      d.get? q = M.get? q := fun q a b c ↦ e3 q (hwin q a) fun h ↦ (cn h).elim b c
  have mapD : ∀ q, Prog q → (d.get? q).isSome := fun q hq ↦ by
    by_cases hw : ∃ w < 2, InRange (stk w - BitVec.ofNat 64 512) (512 + 8) q
    · rw [e1 q hw]; exact m_some hq.1
    · by_cases hc : Counts (reg m .rdi) q
      · exact hc.elim e2.1.isSome_of_inRange e2'.1.isSome_of_inRange
      · rw [e3 q hw hc]; exact (h11 q (pr hq)).1
  have nn : ∀ {q}, Prog q → ¬ (d.get? q).isNone := fun {q} hq h ↦ by
    have := mapD q hq
    rw [Option.isNone_iff_eq_none.1 h] at this; cases this
  -- What the threads do not write is as at the wait's end.
  have eL : ∀ q, Prog q → ¬ LateFree σ2 wE 2 tbE q → d'.get? q = d.get? q := fun q hq hf ↦ hl.same q fun h ↦
    h.elim (fun h ↦ hf (free_thr h8 h)) fun h ↦ h.elim (h11 q (pr hq)).2 (nn hq)
  have eK : ∀ q : BitVec 64, (Keep q.toNat ∨ (0x10000328 ≤ q.toNat ∧ q.toNat < 0x10000340)) → M.get? q = m.dmem.get? q := fun q hq ↦ by
    unfold Keep at hq
    have hm : mem.get? q = m.dmem.get? q := Plc.ok.same q fun w hw h' ↦ hwin q (by omega) ⟨w, hw, h'⟩
    by_cases hi : 0x30000080 ≤ q.toNat ∧ q.toNat < 0x30000088
    · refine (h13 q (.inl ?_)).trans hm
      show InRange widCell 8 q
      rw [widCell_eq]; exact rgN' hi (by decide)
    · exact (h12 q (pr (prog_of (by omega))) (fun h ↦ by have := loc h; omega) (by omega)).trans hm
  have on1 : ¬ WordAt d (onceAddr wE 1) 4 0 := fun h' ↦ by
    have : WordAt d (BitVec.ofNat 64 0x10000330) 4 3 := (once2 (i := 1) (by decide)).of_agree fun i hi ↦ by
      have h0 := ofN (A := 0x10000330) (i := i) (by omega)
      exact (eM (BitVec.ofNat 64 0x10000330 + BitVec.ofNat 64 i) (by omega) (by omega) (by omega)).trans (eK _ (.inr (by omega)))
    exact absurd (WordAt.eq h' this) (by decide)
  have thr' : SameThreads σ2 σ' := ⟨hl.threads.1.trans h8.1, hl.threads.2.trans h8.2⟩
  -- The job's words.
  have eJ : ∀ q : BitVec 64, 0x9000 ≤ q.toNat ∧ q.toNat < 0x9020 → d'.get? q = M.get? q := fun q hq ↦
    (eL q (prog_of (by omega)) fun h ↦ by have := free2 h; omega).trans (eM q (by omega) (by omega) (by omega))
  have wJ : ∀ {A n v : Nat}, WordAt M (BitVec.ofNat 64 A) n v → 0x9000 ≤ A ∧ A + n ≤ 0x9020 → WordAt d' (BitVec.ofNat 64 A) n v := fun hw hA ↦
    hw.of_agree fun i hi ↦ eJ _ (by rw [ofN (by omega)]; omega)
  refine ⟨⟨hl.rt, thr', fun q hq ↦ ?_, fun q hq ↦ hl.kept q (h11 q (pr hq)).2 (mapD q hq), fun q hq ho ↦ ?_, fun b hb ↦ hl.live ▸ h9 b hb, fun b hb ↦ ?_,
    ⟨entryClosed + j, Nat.le_add_right _ _, ?_⟩, fun hw ↦ ?_⟩, cs, p, h1, fun c hc ↦ ?_, wJ (A := 0x9010) h3 (by decide), wJ (A := 0x9018) h4 (by decide), fun a ↦ ?_, h6⟩
  · have hq' := hq
    unfold Keep at hq'
    exact (eL q (prog_of (by omega)) fun h ↦ by have := free2 h; omega).trans ((eM q (by omega) (by omega) (by omega)).trans (eK q (.inl hq)))
  · exact (hl.own q ho).elim (h11 q (pr hq)).2 (nn hq)
  · rw [hl.live] at hb
    exact (h10 b hb).imp_right fun h q hq hp ↦ h q hq (pr hp)
  · refine WordAt.of_agree (d := d) e2 fun i hi ↦ ?_
    have h0 := ofN (A := 0x10000180) (i := i) (by omega)
    exact eL _ (prog_of (by omega)) fun h ↦ by have := free2 h; omega
  · rw [(hl.woken 1 (by decide) (by decide)).2 on1 hw, h8.2]; decide
  · have hs : c.start < 2 := by
      have : ∀ {cs : List Claim} {a : Nat}, Tiles 2 a 2 cs → c ∈ cs → c.start < 2 := by
        intro cs
        induction cs with
        | nil => intro a _ h; cases h
        | cons k cs ih =>
          intro a ht hc
          rcases List.mem_cons.1 hc with rfl | hc
          · have := ht.1; have := ht.2.1; have := ht.2.2.1; omega
          · exact ih ht.2.2.2.2 hc
      exact this h1 hc
    have := h2 c hc
    unfold slot at this
    rw [← BitVec.ofNat_add] at this ⊢
    exact wJ this (by omega)
  · rw [hl.live]; exact h5 a

/-! ## The whole run -/

/-- What holds at the end of the site's wait, and after whatever the pool's threads do from there on. -/
def Done [End] (σ : RtState) (d : DataMem) : Prop :=
  RtAt (wrt 64) σ d ∧ ∀ σ' d', Late (wrt 64) 2 wE tbE σ d σ' d' → Aft σ' d' ∧ Res σ' d'

/-- **From the setup's end through the dispatch**: the site runs, `drain` meets its contract, the wait ends. -/
theorem site_done [End] : Eventually (step1 Host.exe) (fun st ↦ st.pc = sa 15 ∧ rspOf st.data = 0x40000010#64 ∧
    (∃ j < entryClosed, Waited pE j st.data.dmem) ∧ ∃ σ, Done σ st.data.dmem) ⟨End.e, sa 0⟩ := by
  obtain ⟨k, hp⟩ := host_libc
  obtain ⟨_, hL⟩ := host_lib 64
  refine site_head.bind ?_
  rintro _ rfl
  refine (drain_spec hp (S := 512) (cell := widCell) (dtpoff := 0) hL 2 job 0 σ2 tbE lines (fun γ d ↦ Done γ.rt d) (fun _ ↦ False) (sa 15) (fun _ ↦ False)
    (SiteJ pE m) (SiteI pE m) (fun _ ↦ False) siteμ wE ⟨o, sa 7⟩ m drainPre2 rfl rtM tls2 cellsGot2 (fun p hp ↦ ?_) there2 ⟨by decide, by decide⟩
    w_entry w_exited open2 wait2 ⟨fun _ h ↦ h.elim, .inl fun _ h ↦ h.elim⟩ fun stk mem hP ↦ ?_).mono fun st h ↦ ?_
  · have := scrRet hp
    exact offRt (fun h ↦ by have := own2 h; omega) (by omega) (by omega)
  · let _ : Plc := ⟨stk, mem, hP⟩
    refine ⟨fun q hq ↦ (hq.elim id id).elim, _, GInv, gfp, Safe.post_mono (D := D) pair_safe fun γ M h j _ d hd σ' d' hl ↦ ⟨hl.rt, fun σ'' d'' hl' ↦ ?_⟩⟩
    exact post_after h hd (hl.trans hl')
  · obtain ⟨h1, h2, h3, γ, h4⟩ := h.resolve_left id
    refine ⟨h1, ?_, h3, γ.rt, h4⟩
    rw [h2.rsp, m_rsp]; rfl

theorem ret_mS : retOf SetupRun.mS = sa 0 := by
  have h : WordAt SetupRun.mS.dmem (rspOf SetupRun.mS) 8 (0x600000#64).toNat := SetupRun.word 0x40000008 8 0x600000 (by decide) (by decide) (by decide)
  rw [retOf_word h]
  unfold sa
  rw [host_site.2.1 0 (by decide)]
  decide

/-- **The setup returns to the site, in a state of `End`.** -/
theorem setup_site : Eventually (step1 Host.exe) (fun st ↦ ∃ E : End, st = ⟨E.e, sa 0⟩) ⟨SetupRun.mS, Kraken.label! poolInitLabel⟩ := by
  refine (SetupRun.setup_returns.2.2.dfKept host_dfKept).mono fun st ⟨⟨h1, h2, _, σ', p, wp, ⟨_, ha⟩, h3, _⟩, hdf⟩ ↦ ?_
  rw [show alignUp heapStart = hE by decide] at ha
  obtain ⟨rfl, rfl, rfl, hs, hk, hlow⟩ := ha
  have hr := h3.1
  have sv := hr.1.1
  refine ⟨{
    e := st.data
    rsp := h2.trans (by decide)
    rbx := (sv .rbx (by decide)).trans rfl
    r12 := (sv .r12 (by decide)).trans rfl
    r13 := (sv .r13 (by decide)).trans rfl
    r14 := (sv .r14 (by decide)).trans rfl
    r15 := (sv .r15 (by decide)).trans rfl
    df := hdf.trans rfl
    st := hs
    kept := fun q hq ↦ hk q (SetupRun.mem_some hq)
    low := hlow
    rt := ⟨hr.2.1, hr.2.2.1, hr.2.2.2.2.2.1⟩ }, ?_⟩
  obtain ⟨sd, spc⟩ := st
  dsimp only at h1
  rw [h1, ret_mS]
  rfl

/-- **From `POOL`'s setup to the end of the first dispatch**, `T = 2`: the host returns from the setup with worker `1` PENDING, and reaches the instruction
after the site's wait with no stop. There all workers that joined are gone, the job's words are in place (`Res`), and the pool is ready for the next
dispatch: `Pool::entry` is closed and the `Pool` is aligned (`PoolPre`), whatever the pool's threads do from there on. -/
theorem two_site : Eventually (step1 Host.exe) (fun st ↦ st.pc = sa 15 ∧ rspOf st.data = rspOf SetupRun.mS + 8#64 ∧
    (∃ j < entryClosed, Waited pE j st.data.dmem) ∧ ∃ σ, RtAt (wrt 64) σ st.data.dmem ∧
      ∀ σ' d', Late (wrt 64) 2 wE tbE σ st.data.dmem σ' d' → Res σ' d' ∧ PoolReady σ' 2 pE wE widCell scE d' ∧ StartReady σ' 2 tbE d')
    ⟨SetupRun.mS, Kraken.label! poolInitLabel⟩ := by
  refine setup_site.bind ?_
  rintro _ ⟨E, rfl⟩
  exact site_done.mono fun st' ⟨a, b, c, σ, d, e⟩ ↦ ⟨a, b, c, σ, d, fun σ' d' hl ↦ ⟨(e σ' d' hl).2, (e σ' d' hl).1.ready, (e σ' d' hl).1.start⟩⟩

/-- **Two claims at the same time, from a real end of the setup**, with the claims' stacks where they always may be (`Placed.own`): worker 1 finds the
`Once` word RUNNING and waits (`C₄`), and both claims run to the dispatch's end (`C₆`), three blocks in the job's words. -/
theorem two_overlap_own : ∃ (_ : End) (_ : Plc), stk = (fun _ ↦ rspOf m - 16#64) ∧ ∃ C₄ C₆, ∃ b₀ b₁ v : BitVec 64, MRun C₀ C₄ ∧ MRun C₄ C₆ ∧ Waits C₄ 1 ∧
    (∀ w, C₆.thr w = none) ∧ C₆.next = 2 ∧ (b₀ ≠ 0 ∧ b₁ ≠ 0 ∧ v ≠ 0) ∧ (Apart b₀ 64 b₁ 64 ∧ Apart b₀ 64 v 64 ∧ Apart b₁ 64 v 64) ∧
    WordAt C₆.mem 0x9000#64 8 b₀.toNat ∧ WordAt C₆.mem 0x9008#64 8 b₁.toNat ∧ WordAt C₆.mem 0x9018#64 8 v.toNat := by
  obtain ⟨_, E, -⟩ := SetupRun.reached setup_site
  let P : Plc := ⟨_, _, Placed.own (σ := σ2) (m := m) (S := 512) (T := 2) drainPre2.1 drainPre2.2.1 fun q hq ↦ m_some (by have := scr hq; omega)⟩
  obtain ⟨C₂, C₃, C₄, C₅, C₆, b₀, b₁, v, r1, r2, r3, r4, r5, -, -, ⟨-, -, hw⟩, -, ⟨h1, h2⟩, h3, -, h4, h5⟩ := two_overlap
  exact ⟨E, P, rfl, C₄, C₆, b₀, b₁, v, (r1.trans r2).trans r3, r4.trans r5, hw, h1, h2, h3, h4, h5⟩

/-! ## The late start -/

/-- The word that says where the library's worker is. -/
theorem thr_word {σ : RtState} {d : DataMem} {h : Nat} (hi : HeapInv σ d h) (ht : SameThreads σ2 σ) : WordAt d thrW 8 0x10000350 := by
  obtain ⟨v, hv, e1, -⟩ := hi.threads
  have h1 : wtls v 1 = 0x10000390#64 := by rw [← e1, ht.1]; decide
  have hlt : v < 2 ^ 64 := by rw [← hv.2]; exact wordOf_lt_pow _ _ 8
  have : v = 0x10000350 := by
    have := congrArg BitVec.toNat h1
    unfold wtls at this
    rw [BitVec.toNat_ofNat] at this
    simp only [show (1 : Nat) ≠ 0 by decide, ite_false, true_and] at this
    split at this
    · simp at this; omega
    · simp at this
  rwa [this] at hv

section
variable [End]

/-- The site's state after the opening store. -/
def opened : MachineState := ⟨{ o with dmem := put sm 0x10000180#64 0#64 }, sa 8⟩

theorem opened_J : SiteJ pE m opened where
  df := End.df
  rdi := rfl
  sv g hg := by cases g <;> first | rfl | (exact absurd hg (by decide))
  map i hi := by
    rw [m_rsp]
    refine put_kept _ _ _ _ (sm_kept _ (End.kept _ ?_))
    have := ofN (A := 0x40000008) (i := i) (by omega)
    omega
  gen q hq := by
    rw [m_mem]
    refine (put_out fun h ↦ ?_).symm
    have := rg (A := 0x10000080) (n := 8) hq (by decide)
    have := rg (A := 0x40000008) (n := 8) h (by decide)
    omega
  at_ := .inl ⟨rfl, by rw [m_rsp]; exact (show rspOf o = _ from End.rsp).trans (by decide)⟩

/-- A byte that the site's call does not write. -/
theorem opened_eq {q : BitVec 64} (h : ¬ (0x40000008 ≤ q.toNat ∧ q.toNat < 0x40000010)) : opened.data.dmem.get? q = m.dmem.get? q := by
  rw [m_mem]
  exact (put_out fun h' ↦ h (rg (A := 0x40000008) (n := 8) h' (by decide))).symm

/-- **Worker `1` starts late, inside the window of the site**: at the state after the opening store the library's worker is PENDING. From there one step
of `Late` leads to a memory in which it has started: `CURRENT` goes from `0` to its record's address plus 16, its entry has its handle and the `Once`
word `0`. The site allows that change (`OthersOpen`), and its invariant holds after it. -/
theorem late_open : WordAt opened.data.dmem 0x10000428#64 8 0 ∧ ∃ σ' d', Late (wrt 64) 2 wE tbE σ2 opened.data.dmem σ' d' ∧
    WordAt d' 0x10000428#64 8 0x10000360 ∧ WordAt d' (onceAddr wE 1) 4 0 ∧ threadOf d' wE 1 = recA ∧
    OthersOpen 2 pE wE σ2.thr (fun q ↦ False ∨ False ∨ scratchRet m (512 + drainFrame) q ∨ InRange pE 8 q ∨
      InRange (pE + BitVec.ofNat 64 poolWorkers) 16 q ∨ ¬ GotApart q 1) opened.data.dmem d' ∧
    SiteJ pE m ⟨{ opened.data with dmem := d' }, opened.pc⟩ := by
  have hrt : RtAt (wrt 64) σ2 opened.data.dmem := rtAt_congr rtM (fun q h ↦ opened_eq (by have := own2 h; omega))
    (fun b hb q h ↦ by have := live2 hb h; rw [opened_eq (by omega)]; exact m_some (by omega))
    fun l hl i hi ↦ opened_eq (by have := gotAddr_bounds hl hi; omega)
  have hhp : HeapInv σ2 opened.data.dmem 0x100004C0 := heapM.frame fun q h ↦ opened_eq (by have := own2 h; omega)
  have ow : ∀ {A n v : Nat}, WordAt m.dmem (BitVec.ofNat 64 A) n v → A + n ≤ 0x40000008 → WordAt opened.data.dmem (BitVec.ofNat 64 A) n v := fun hw hA ↦
    hw.of_agree fun i hi ↦ opened_eq (by rw [ofN (by omega)]; omega)
  have hc : WordAt opened.data.dmem (BitVec.ofNat 64 (0x10000350 + 216)) 8 0 := ow (A := 0x10000428) (old (stw (b := 952) End.st.cu) (by decide) (by decide)) (by decide)
  have h1 : WordAt opened.data.dmem (onceAddr wE 1) 4 3 := ow (A := 0x10000330) (once2 (i := 1) (by decide)) (by decide)
  obtain ⟨σ', d', hl, -, -, c1, c2, c3, -⟩ := late_start (tbs := tbE) (w := 0x10000310) hrt hhp (thr_word hhp ⟨rfl, rfl⟩) (by decide) hc (by decide)
    (by rw [live_eq2]; simp [workerBytes]) fun h ↦ absurd (WordAt.eq h h1) (by decide)
  have t1 : σ'.tls 1 = 0x10000390#64 := by rw [hl.threads.1]; decide
  have t2 : σ'.thr 1 = recA := by rw [hl.threads.2]; decide
  rw [t1, t2] at c1
  have ho : OthersOpen 2 pE wE σ2.thr (fun q ↦ False ∨ False ∨ scratchRet m (512 + drainFrame) q ∨ InRange pE 8 q ∨
      InRange (pE + BitVec.ofNat 64 poolWorkers) 16 q ∨ ¬ GotApart q 1) opened.data.dmem d' := by
    have mp : ∀ q : BitVec 64, q.toNat < 0x40001000 → (opened.data.dmem.get? q).isSome := fun q hq ↦ put_kept _ _ _ q (sm_kept q (End.kept q hq))
    refine ⟨fun q hq ↦ ?_, fun q hq hs ↦ hl.kept q (fun h ↦ ?_) hs, hl.woken⟩
    · have hr : (0x3FFFFD88 ≤ q.toNat ∧ q.toNat < 0x40000010) ∨ (0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000300) ∨ (0xA000 ≤ q.toNat ∧ q.toNat < 0xA068) := by
        rcases hq with h | h | h | h | h | h
        · exact h.elim
        · exact h.elim
        · exact .inl (scrRet h)
        · have := rg (A := 0x10000080) (n := 8) h (by decide); omega
        · have := rg (A := 0x100002C0) (n := 16) h (by decide); omega
        · refine .inr (.inr (Classical.byContradiction fun h' ↦ h fun l hl i hi hr ↦ ?_))
          have := gotAddr_bounds hl hi
          rw [inRange_iff (by omega)] at hr
          omega
      refine hl.same q fun h ↦ ?_
      rcases h with h | h | h
      · have := free2 h; omega
      · have := own2 h; omega
      · have := mp q (by omega)
        rw [Option.isNone_iff_eq_none.1 h] at this; cases this
    · have := own2 h
      rcases hq with hq | hq | ⟨i, h0, hi, hq⟩
      · have := rg (A := 0x10000080) (n := 640) hq (by decide); omega
      · have := rg (A := 0x10000310) (n := 48) hq (by decide); omega
      · obtain rfl : i = 1 := by omega
        have := rg (A := 0x10000350) (n := 48) hq (by decide); omega
  exact ⟨hc, σ', d', hl, c1, c2, c3.trans t2, ho, (open2.others opened d' opened_J ho).1⟩

/-- **Worker `1` starts late, after the site's wait**: if the library's worker is still PENDING there, one step of `Late` starts it, and the pool is ready
for the next dispatch with a worker that has started. -/
theorem late_after {σ : RtState} {d : DataMem} (h : Done σ d) (hc : WordAt d 0x10000428#64 8 0) (hn : ¬ WordAt d (onceAddr wE 1) 4 0) :
    ∃ σ' d', Late (wrt 64) 2 wE tbE σ d σ' d' ∧ WordAt d' 0x10000428#64 8 0x10000360 ∧ WordAt d' (onceAddr wE 1) 4 0 ∧ threadOf d' wE 1 = recA ∧
      Res σ' d' ∧ PoolReady σ' 2 pE wE widCell scE d' ∧ StartReady σ' 2 tbE d' := by
  have A := (h.2 σ d (Late.refl h.1)).1
  obtain ⟨b, hb⟩ := h.1.1
  obtain ⟨σ', d', hl, -, -, c1, c2, c3, -⟩ := late_start (tbs := tbE) (w := 0x10000310) h.1 hb (thr_word hb A.thr) (by decide) hc (by decide)
    (A.live _ (by rw [live_eq2]; simp [workerBytes])) hn
  have B := h.2 σ' d' hl
  have t1 : σ'.tls 1 = 0x10000390#64 := by rw [B.1.thr.1]; decide
  have t2 : σ'.thr 1 = recA := by rw [B.1.thr.2]; decide
  rw [t1, t2] at c1
  exact ⟨σ', d', hl, c1, c2, c3.trans t2, B.2, B.1.ready, B.1.start⟩

end

#guard_axioms two_site
#guard_axioms two_overlap_own
#guard_axioms open2
#guard_axioms wait2
#guard_axioms late_open
#guard_axioms late_after

end ProverAsm.Runtime.LibcWitness.Two

end
