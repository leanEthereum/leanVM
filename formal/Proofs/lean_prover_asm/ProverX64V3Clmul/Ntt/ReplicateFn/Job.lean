module

public import ProverX64V3Clmul.Ntt.ReplicateFn.Model
public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# `replicate`'s job on the pool (x86-64)

`replicate` publishes its closure (`Replicate.Capture` at the environment `env`) as a job of
`chunks · replicas` tasks (`replJob`), whose trampoline is the task closure `ReplSpec` proves. Its
invariant (`ReplInv`): the captures in memory, the window mapped, the message's bytes `B`, held apart
from the window or the window's own first replica, the captures apart from the window. Its bytes
(`replJ`): the captures, the window, the message.

`replJob_keepsLive`: under `ReplSpec`, the trampoline meets the pool's contract for a job whose claims
keep the live blocks (`KeepsLiveJob`), with the effect of `replicate`'s tasks (`regionsEff`, `task`):
a claim calls only `memcpy`, so the runtime is untouched. `replInv_frame`: the invariant reads no byte a
task writes.
-/

namespace ProverX64V3Clmul.Ntt.ReplicateFn

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.Replicate (Capture CaptureAt reads ReplSpec ReplPre ReplPost replLabel replStack)

@[expose] public section

/-- `replicate`'s job: the environment `env`, its vtable, `chunks · replicas` tasks, the task closure. -/
def replJob [Kraken.Labels] (env : BitVec 64) (c : Capture) : Job :=
  ⟨env, addrOf replicateVtableLabel, ntask c, Kraken.label! replLabel⟩

/-- The job's bytes: the captures (`reads`), the window, the message held apart. -/
def replJ (env : BitVec 64) (c : Capture) (p : BitVec 64) : Prop :=
  (∃ r ∈ reads env c, InRange r.1 r.2 p) ∨ InRange c.dst c.winBytes p ∨
    (c.inPlace = false ∧ InRange c.msg (8 * c.msgLen) p)

/-- **The job's invariant**: the captures at `env`, at least one replica, the window mapped and not
wrapping around, the message's `8 · msg_len` bytes `B`, the window's first replica or held apart from the
window, the captures apart from the window, the dispatcher's `WORKER_ID` at `cell` apart from the window. -/
structure ReplInv (env : BitVec 64) (c : Capture) (B : Nat → UInt8) (cell : BitVec 64) (d : DataMem) : Prop where
  cap : CaptureAt d env c
  pos : 0 < c.replicas
  win : Mapped d c.dst c.winBytes
  winNw : NoWrap c.dst c.winBytes
  msg : c.inPlace = true ∧ c.msg = c.dst ∨
    c.inPlace = false ∧ NoWrap c.msg (8 * c.msgLen) ∧ Apart c.msg (8 * c.msgLen) c.dst c.winBytes
  bytes : ∀ k < 8 * c.msgLen, d.get? (c.msg + BitVec.ofNat 64 k) = some (B k)
  readsWin : ∀ r ∈ reads env c, Apart r.1 r.2 c.dst c.winBytes
  cellWin : ∀ i < 8, ¬ InRange c.dst c.winBytes (cell + BitVec.ofNat 64 i)

end

/-! ## Helpers -/

public section

theorem eq_add_of_inRange' {a q : BitVec 64} {n : Nat} (h : InRange a n q) :
    ∃ j < n, q = a + BitVec.ofNat 64 j :=
  ⟨(q - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

theorem inRange_self' (x : BitVec 64) : InRange x 1 x := by simp [InRange]

theorem inRange_add_lt {b : BitVec 64} {N i : Nat} (hi : i < N) : InRange b N (b + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-- Bytes off the runtime's GOT slots (`GotApart` each) are apart from a slot. -/
theorem got_apart [Kraken.Labels] {l : Label} (hl : l ∈ runtimeSyms) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (h : ∀ i < n, GotApart (a + BitVec.ofNat 64 i) 1) : Apart (gotAddr l) 8 a n :=
  ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) hn fun i hi hin ↦ by
    obtain ⟨j, hj, he⟩ := eq_add_of_inRange' hin
    exact h i hi l hl j hj (by rw [he]; exact inRange_self' _)

/-- Bytes of `J` are apart from the stack, `J`'s bytes of a region all of `J`. -/
theorem apart_stack {m : MachineData} {n : Nat} {J : BitVec 64 → Prop} {a : BitVec 64} {k : Nat} (hk : 0 < k)
    (hJ : ∀ p, scratchRet m n p → ¬ J p) (ha : ∀ i < k, J (a + BitVec.ofNat 64 i)) :
    Apart a k (stackBelow m n) (n + 8) :=
  ProverX64V3Clmul.Trace.apart_of_not_inRange hk (by omega) fun i hi hin ↦ by
    obtain ⟨j, hj, he⟩ := eq_add_of_inRange' hin
    exact hJ _ (show InRange (rspOf m - BitVec.ofNat 64 n) (n + 8) _ from inRange_add_lt hi) (he ▸ ha j hj)

end

/-! ## The trampoline -/

public section

/-- The tasks of `replicate`, a range of them. -/
theorem tasks_pos {c : Capture} {cl : Claim} (hc : cl.start < cl.stop) (hcn : cl.stop ≤ ntask c) :
    0 < c.msgLen ∧ 0 < c.replicas := by
  unfold ntask Capture.chunks at hcn
  rcases Nat.eq_zero_or_pos c.msgLen with h | h
  · rw [h] at hcn; simp [Replicate.chunk] at hcn; omega
  · rcases Nat.eq_zero_or_pos c.replicas with h' | h'
    · rw [h'] at hcn; simp at hcn; omega
    · exact ⟨h, h'⟩

end

public section

variable [Host] {k : Nat}

/-- **`replicate`'s trampoline keeps the live blocks**: under `ReplSpec`, on every claim of the job, the
tasks' copies of the message's bytes `B`, the runtime untouched. -/
theorem replJob_keepsLive {Smc : Nat} (hrepl : ReplSpec Smc) (rt : Runtime) (T : Nat)
    (tbs : Nat → BitVec 64) (off : Nat) (env : BitVec 64) (c : Capture) (B : Nat → UInt8) (cell : BitVec 64)
    (Ready : Claim → DataMem → Prop) :
    KeepsLiveJob rt (replStack Smc) T tbs off (replJob env c) cell (ReplInv env c B cell) (replJ env c) Ready
      (regionsEff (task c B) (ntask c)) Eq (fun _ ↦ []) := by
  intro cl ⟨hc, hcn, _⟩ σ lines m ⟨⟨hrdi, hrsi, hrdx, hst, _, hJ, _, hinv, _, hdf⟩, _, hrt, htls, hoff⟩
  obtain ⟨hL, hR⟩ := tasks_pos hc hcn
  have hwb : 0 < c.winBytes := by unfold Capture.winBytes; have := Nat.mul_pos hR hL; omega
  have hst' : StackOk m (replStack Smc) := hst
  have hwinJ : ∀ i < c.winBytes, replJ env c (c.dst + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inl (inRange_add_lt hi))
  have hgot : "memcpy" ∈ runtimeSyms := by simp [runtimeSyms]
  -- `ReplPre`.
  have hpre : ReplPre Smc c m := by
    refine ⟨hst', hdf, by rw [hrdi]; exact hinv.cap, hR, fun _ ↦ by rw [hrdx]; exact hcn, hinv.win, hinv.winNw,
      ?_, ?_, apart_stack hwb hJ hwinJ, fun r hr ↦ ⟨hinv.readsWin r (by rw [hrdi] at hr; exact hr), ?_⟩⟩
    · rcases hinv.msg with h | ⟨h1, h2, h3⟩
      · exact .inl h
      · refine .inr ⟨fun i hi ↦ by rw [hinv.bytes i hi]; rfl, h2, h3, apart_stack (by omega) hJ fun i hi ↦
          .inr (.inr ⟨h1, inRange_add_lt hi⟩)⟩
    · refine ⟨fun l hl ↦ ?_, by simp⟩
      simp only [List.mem_singleton] at hl
      subst hl
      obtain ⟨hw, hnw, -⟩ := hrt.2.2.1 _ hgot
      refine ⟨ProverAsm.Runtime.bytesAt_of_word (v := (Kraken.Labels.label! "memcpy").toBitVec) hw, hnw,
        got_apart hgot (by omega) fun i hi ↦ (hoff _ (.inr ?_)).2.1, fun a ha ↦ ?_⟩
      · exact inRange_add_lt hi
      · simp only [List.mem_singleton] at ha
        subst ha
        exact got_apart hgot hwb fun i hi ↦ (hoff _ (.inl (hwinJ i hi))).2.1
    · rw [hrdi] at hr
      have h0 : 0 < r.2 := by
        simp only [reads, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      exact apart_stack h0 hJ fun i hi ↦ .inl ⟨r, hr, inRange_add_lt hi⟩
  have hspec := hrepl c m hpre
  rw [show (replJob env c).entry = Kraken.label! replLabel from rfl]
  have hTR := taskRegions (c := c) B hR hinv.winNw hinv.cellWin
  refine hspec.mono fun st ⟨hpc, hrsp, hcopy, hso, hsv, hdf'⟩ ↦ Or.inl ⟨hpc, hrsp, σ, lines, ?_⟩
  -- A task's copy is its region.
  have hskip : ∀ t, ¬ c.Skip t → taskSz c t = 8 * c.len t := fun t hs ↦ by
    unfold taskSz; exact ite_eq_right (show ¬ (c.inPlace = true ∧ t % c.replicas = 0) from hs)
  have hcopied : ∀ t p, ¬ c.Skip t → InRange (c.copyDst t) (8 * c.len t) p → taskReg c t p := fun t p hs hp ↦ by
    show InRange (c.copyDst t) (taskSz c t) p
    rw [hskip t hs]; exact hp
  have hcopied' : ∀ t p, taskReg c t p → ¬ c.Skip t ∧ InRange (c.copyDst t) (8 * c.len t) p := fun t p hp ↦ by
    have hp' : InRange (c.copyDst t) (taskSz c t) p := hp
    by_cases hs : c.Skip t
    · unfold taskSz at hp'
      rw [ite_eq_left (show c.inPlace = true ∧ t % c.replicas = 0 from hs)] at hp'
      unfold InRange at hp'; omega
    · rw [hskip t hs] at hp'; exact ⟨hs, hp'⟩
  have hrsi' : (reg m .rsi).toNat = cl.start := hrsi
  have hrdx' : (reg m .rdx).toNat = cl.stop := hrdx
  -- Memory after the claim: its tasks' copies, the rest as before but the stack.
  have heff : ∀ p, ¬ scratch m (replStack Smc) p → st.data.dmem.get? p = (regionsEff (task c B) (ntask c) cl m.dmem).get? p := by
    intro p hp
    have hrng : cl.start + (cl.stop - cl.start) = cl.stop := by omega
    show _ = ((List.range' cl.start (cl.stop - cl.start)).foldl (fun d t ↦ taskAt (task c B) (ntask c) t d) m.dmem).get? p
    by_cases hreg : ∃ t, regionAt (taskReg c) (ntask c) t p
    · obtain ⟨t, htN, htr⟩ := hreg
      rw [hTR.foldl_get?_of_mem cl.start (cl.stop - cl.start) m.dmem ⟨htN, htr⟩, hrng]
      by_cases hin : cl.start ≤ t ∧ t < cl.stop
      · rw [ite_eq_left hin]
        obtain ⟨hs, hp'⟩ := hcopied' t p htr
        rw [taskAt, ite_eq_left htN, task, get?_bytesWrite _ _ _ (taskSz_le c t),
          ite_eq_left (show bytesReg c.copyDst (taskSz c) t p from htr)]
        obtain ⟨k, hk, rfl⟩ := eq_add_of_inRange' hp'
        have hlt : 8 * c.len t ≤ 2 ^ 64 := by have := taskSz_le c t; rw [hskip t hs] at this; exact this
        have hb := hcopy t (by rw [hrsi']; exact hin.1) (by rw [hrdx']; exact hin.2) hs k
          (by simp only [bytesOf, List.length_map, List.length_range]; exact hk)
        rw [hb, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hsl := start_add_len_le (c := c) (t := t) htN hR
        simp only [bytesOf, List.getElem_map, List.getElem_range]
        rw [show c.copySrc t + BitVec.ofNat 64 k = c.msg + BitVec.ofNat 64 (8 * c.start t + k) by
          rw [show c.copySrc t = c.msg + BitVec.ofNat 64 (8 * c.start t) from rfl, BitVec.add_assoc,
            ← BitVec.ofNat_add], hinv.bytes _ (by omega)]
        rfl
      · rw [ite_eq_right hin]
        refine hso p fun h ↦ h.elim (fun ⟨t', h1, h2, hs', hp'⟩ ↦ ?_) hp
        rw [hrsi'] at h1; rw [hrdx'] at h2
        have ht' : t' < ntask c := by show t' < (replJob env c).tasks; omega
        by_cases he : t' = t
        · subst he; exact hin ⟨h1, h2⟩
        · exact hTR.disjoint t' t ht' htN he p (hcopied t' p hs' hp') htr
    · rw [hTR.foldl_writes cl.start (cl.stop - cl.start) m.dmem p fun ⟨t, _, _, hr⟩ ↦ hreg ⟨t, hr⟩]
      refine hso p fun h ↦ h.elim (fun ⟨t', h1, h2, hs', hp'⟩ ↦ hreg ⟨t', ?_, hcopied t' p hs' hp'⟩) hp
      rw [hrdx'] at h2; show t' < (replJob env c).tasks; omega
  refine ⟨⟨⟨_, rfl, fun p hp ↦ heff p fun h ↦ hp (.inl h)⟩, hsv, hdf'.trans hdf⟩, ?_, (fun _ h ↦ nomatch h),
    rfl, fun b hb h ↦ h.elim (fun hn ↦ absurd hb hn) fun hl ↦ .inr hl⟩
  -- The runtime untouched: memory changed only in the job's bytes and the stack.
  have hW : SameOutside m.dmem st.data.dmem (fun p ↦ replJ env c p ∨ scratchRet m (replStack Smc) p) := fun p hp ↦
    hso p fun h ↦ hp (h.elim (fun ⟨t', h1, h2, hs', hp'⟩ ↦ by
      rw [hrdx'] at h2
      exact .inl (.inr (.inl (taskReg_win (show t' < (replJob env c).tasks by omega) hR hinv.winNw
        (hcopied t' p hs' hp'))))) fun h ↦
      .inr (by unfold scratchRet InRange; unfold stackBelow InRange at h; omega))
  exact ProverX64V3Clmul.Runtime.rtStep_of_offRt hrt htls hsv.2 hW hoff

end

end ProverX64V3Clmul.Ntt.ReplicateFn
