module

public import ProverX64V3Clmul.Ntt.HandOver.Seq
public import ProverAsm.Runtime.Bytes

/-!
# The sink's calls of a claim, with the claim's own writes in between

`Acc` (`HandOver.Seq`) carries a claim from sink call to sink call. The deep pass also writes between the
calls:
- `acc_write`: the window's rows of the task, in memory and in the calls' effects alike (`run_layers`, unless
  deferred): the sink's `Same` survives it (`SinkJob.SameWrite`), the bytes being off the sink's bytes and its
  heap (`sinkRel_write`);
- `acc_rt0`: a runtime call that hands out no block (`__tls_get_addr`, `register`), or the claim's write to bytes
  the runtime could change at the claim's start but no block handed out since covers (worker `0`'s lines):
  those bytes now unstated.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.HandOver (Acc Safe inRange_base isNone_of_kept some_none)

public section

section
variable [Kraken.Labels] {rt : Runtime} {Stk : BitVec 64 → Prop} {σ0 : RtState} {T : Nat}
  {lines lines' : Nat → BitVec 64 × Nat} {m0 : MachineData} {j : SinkJob} {J : BitVec 64 → Prop}
  {H : DataMem → List (BitVec 64 × Nat)}

omit [Kraken.Labels] in
/-- **`SinkRel` survives one write of both sides** to the `n` bytes from `a`, off the sink's bytes and the
heaps' blocks, the written memory data memory there. -/
theorem sinkRel_write {G : BitVec 64 → Prop} {m m' E E' : DataMem} {a : BitVec 64} {n : Nat}
    (hrel : SinkRel j G m E) (hsw : j.SameWrite J H) (hHR : HeapReads J H)
    (hGJ : ∀ p, G p → ¬ J p) (hGH : ∀ p, G p → ∀ b ∈ H m, ¬ InRange b.1 b.2 p) (hn : n ≤ 2 ^ 64)
    (hs : SameOutside m m' (InRange a n)) (hsE : SameOutside E E' (InRange a n))
    (heq : ∀ p, InRange a n p → m'.get? p = E'.get? p) (hmap : ∀ p, InRange a n p → (m'.get? p).isSome)
    (hRJ : ∀ p, InRange a n p → ¬ J p) (hRH : ∀ p, InRange a n p → ¬ HeapAt H m p)
    (hRE : ∀ p, InRange a n p → ¬ HeapAt H E p) : SinkRel j G m' E' := by
  obtain ⟨d, hd, ho⟩ := hrel
  let d' := writeBytes d a (fun i ↦ (m'.get? (a + BitVec.ofNat 64 i)).getD 0) n
  have hd' : ∀ p, d'.get? p = if (p - a).toNat < n then m'.get? p else d.get? p := fun p ↦ by
    show (writeBytes d a _ n).get? p = _
    rw [get?_writeBytes _ _ _ _ _ hn]
    split
    · rename_i h
      rw [(inRange_base (n := n) h).1]
      cases hm : m'.get? p with
      | none => have := hmap p h; rw [hm] at this; cases this
      | some v => rfl
    · rfl
  have hHd : H m = H d := hHR m d fun p hp ↦
    ho p fun hg ↦ hp.elim (hGJ p hg) fun ⟨b, hb, hin⟩ ↦ hGH p hg b hb hin
  refine ⟨d', hsw (InRange a n) d E d' E' hd (fun p hp ↦ by rw [hd' p, ite_eq_right (show ¬ (p - a).toNat < n from hp)])
    hsE (fun p hp ↦ by rw [hd' p, ite_eq_left (show (p - a).toNat < n from hp), heq p hp])
    (fun p hp ↦ ⟨hRJ p hp, fun ⟨b, hb, hin⟩ ↦ hRH p hp ⟨b, by rw [hHd]; exact hb, hin⟩, hRE p hp⟩),
    fun p hp ↦ ?_⟩
  rw [hd' p]
  by_cases hR : (p - a).toNat < n
  · rw [ite_eq_left hR]
  · rw [ite_eq_right hR, hs p hR, ho p hp]

/-- **The window's write** (task `t`'s rows), in memory and in the effects alike, keeps `Acc`. -/
theorem acc_write {G : BitVec 64 → Prop} {σ : RtState} {m m' E E' : DataMem} {a : BitVec 64} {n : Nat}
    (h : Acc rt Stk σ0 T lines lines' m0 j J H G σ m E) (hsw : j.SameWrite J H) (hHR : HeapReads J H)
    (hn : n ≤ 2 ^ 64) (hR : ∀ p, InRange a n p → Safe σ0 T lines m0 J H p)
    (hRg : ∀ p, InRange a n p → GotApart p 1)
    (hs : SameOutside m m' (InRange a n)) (hsE : SameOutside E E' (InRange a n))
    (heq : ∀ p, InRange a n p → m'.get? p = E'.get? p) (hmap : ∀ p, InRange a n p → (m'.get? p).isSome)
    (hRE : ∀ p, InRange a n p → ¬ HeapAt H E p) (hk : Kept m m') :
    Acc rt Stk σ0 T lines lines' m0 j J H G σ m' E' := by
  have hRH : ∀ p, InRange a n p → ¬ HeapAt H m p := fun p hp ⟨b, hb, hin⟩ ↦ h.safe_not_heap (hR p hp) b hb hin
  have hH : H m' = H m := (hHR m m' fun p hp ↦ (hs p fun hr ↦ hp.elim (hR p hr).1 (hRH p hr)).symm).symm
  refine ⟨sinkRel_write h.rel hsw hHR h.offJ h.offH hn hs hsE heq hmap (fun p hp ↦ (hR p hp).1) hRH hRE,
    h.sub, h.offJ, fun p hg b hb ↦ h.offH p hg b (hH ▸ hb), fun p hp ↦ hk p (h.kept p hp),
    HandOver.RtAt.frame h.rtAt hk hs (fun p hr ↦ h.safe_not_own (hR p hr)) hRg, h.keeps, h.linesLive, h.linesNew,
    h.own, h.newMem, by rw [hH]; exact h.heapLive, by rw [hH]; exact h.heapOld, h.pos0,
    fun b hb hn ↦ by rw [hH]; exact h.newInH b hb hn, fun b hb ↦ by rw [hH]; exact h.heapMono b hb,
    fun p hh hu ↦ ?_⟩
  by_cases hr : InRange a n p
  · exact (some_none (hR p hr).2.2.1 hu).elim
  · rw [hs p hr]; exact h.hole p hh hu

/-- **A runtime call that hands out no block**, or the claim's write to memory the runtime could change at the
claim's start outside the blocks handed out since: its writes `W` now unstated. -/
theorem acc_rt0 {G W : BitVec 64 → Prop} {σ σ' : RtState} {m m' E : DataMem}
    (h : Acc rt Stk σ0 T lines lines' m0 j J H G σ m E) (hrt : RtAt rt σ' m') (hlive : σ'.live = σ.live)
    (hown : ∀ p, σ'.own p → σ.own p ∨ (m.get? p).isNone) (hk : Kept m m') (hs : SameOutside m m' W)
    (hH : H m' = H m)
    (hW : ∀ p, W p → Stk p ∨ (RtMem σ0 T lines m0.dmem p ∧ ¬ NewLive σ0 σ T lines lines' p))
    (hWJ : ∀ p, W p → ¬ J p) (hWH : ∀ p, W p → ∀ b ∈ H m, ¬ InRange b.1 b.2 p)
    (hhole : ∀ p, InHole p → (m.get? p).isNone → (m'.get? p).isNone) :
    Acc rt Stk σ0 T lines lines' m0 j J H (fun p ↦ G p ∨ W p) σ' m' E := by
  obtain ⟨d, hd, ho⟩ := h.rel
  have hNL : ∀ p, NewLive σ0 σ' T lines lines' p ↔ NewLive σ0 σ T lines lines' p := fun p ↦ by
    unfold NewLive; rw [hlive]
  refine ⟨⟨d, hd, fun p hp ↦ ?_⟩, fun p hp ↦ ?_, fun p hp ↦ hp.elim (h.offJ p) (hWJ p), fun p hp b hb ↦ ?_,
    fun p hp ↦ hk p (h.kept p hp), hrt, fun b hb hne ↦ hlive ▸ h.keeps b hb hne,
    fun i hi hpos ↦ hlive ▸ h.linesLive i hi hpos, h.linesNew, fun p ho' ↦ ?_,
    fun b hb hn ↦ h.newMem b (hlive ▸ hb) hn, fun b hb ↦ hlive ▸ h.heapLive b (hH ▸ hb),
    fun b hb ↦ h.heapOld b (hH ▸ hb), h.pos0, fun b hb hn ↦ ?_, fun b hb ↦ hH ▸ h.heapMono b hb,
    fun p hh hn ↦ hhole p hh (h.hole p hh hn)⟩
  · rw [hs p fun hw ↦ hp (.inr hw), ho p fun hg ↦ hp (.inl hg)]
  · rw [hNL]
    exact hp.elim (h.sub p) (hW p)
  · rw [hH] at hb
    exact hp.elim (fun hg ↦ h.offH p hg b hb) fun hw ↦ hWH p hw b hb
  · rcases hown p ho' with h1 | h1
    · exact h.own p h1
    · exact .inr (.inl (isNone_of_kept h.kept h1))
  · rw [hH]; exact h.newInH b (hlive ▸ hb) hn

end

end

end ProverX64V3Clmul.Ntt.Deep
