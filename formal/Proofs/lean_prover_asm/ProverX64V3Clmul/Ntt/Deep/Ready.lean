module

public import ProverX64V3Clmul.Ntt.Deep.Model

/-!
# `DeepPass::in_place`'s closure: the claim's blocks ready, task by task

The sink's laws the closure needs, with no sink trivially (`noJob`): its calls keep the window's words off the
heap (`Ok.jkeep`), its readiness moves across a write off its bytes and its heap (`Ok.jtransfer`), its calls keep
the next aligned blocks ready (`Ok.jsteps`).

`ReadyE` at the claim's start (`readyE_start`, `DeepInPlaceSpec`'s `deepReady` and the sink's invariant) and from
task to task (`readyE_succ`): task `t`'s rows are the entry's (`rows_congr` on the window's rows from `t` on); its
window write (unless deferred) is off the sink's bytes and its heap, so the sink's facts move across it
(`jtransfer`); the sink's call keeps the next blocks ready (`jsteps`) and the window's words (`jkeep`).
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.HandOver (inRange_base inRange_add')

public section

namespace DCtx

variable [Host] {x : DCtx}

omit [Host] in
theorem j_none (hs : x.sink = none) : x.j = noJob := by
  unfold j; rw [hs]

theorem Ok.ctx (hx : x.Ok) {s : Sink × SinkJob} (hs : x.sink = some s) :
    SinkCallCtx x.rt x.Ss s.1 s.2 x.J x.H (x.rs ++ [x.win]) (InRange x.win.1 x.win.2) ∧ s.2.SameWrite x.J x.H :=
  hx.sinkCtx s (by rw [hs]; rfl)

/-- **The sink's calls keep the window's words**, off the heap's blocks, and leave them off. -/
theorem Ok.jkeep (hx : x.Ok) (f : Nat) (xs : List K) (d : DataMem) {p : BitVec 64}
    (hp : InRange x.w (8 * x.len) p) (hh : ¬ HeapAt x.H d p) :
    (x.j.eff f xs d).get? p = d.get? p ∧ ¬ HeapAt x.H (x.j.eff f xs d) p := by
  cases hs : x.sink with
  | none => rw [j_none hs]; exact ⟨rfl, hh⟩
  | some s => rw [j_some hs]; exact (hx.ctx hs).1.seq.keep f xs d p hp hh

/-- `Same` is reflexive. -/
theorem Ok.jrefl (hx : x.Ok) (d : DataMem) : x.j.Same d d := by
  cases hs : x.sink with
  | none => rw [j_none hs]; rfl
  | some s => rw [j_some hs]; exact (hx.ctx hs).1.seq.refl d

/-- **The sink's facts move across bytes `G` off its bytes and its heap**, from `e` to the memory `m` that is
`e` up to `Same` but for `G`. -/
theorem Ok.jtransfer (hx : x.Ok) {G : BitVec 64 → Prop} {m e : DataMem}
    (hG : ∀ p, G p → ¬ x.Jx p ∧ ¬ HeapAt x.H m p) (hr : SinkRel x.j G m e) :
    (x.j.Inv e → x.j.Inv m) ∧ (∀ f, ¬ x.j.Done e f → ¬ x.j.Done m f) ∧
      (∀ k f n, x.j.Fits k f n e → x.j.Fits k f n m) ∧ ∀ f xs, x.j.Pre f xs e → x.j.Pre f xs m := by
  cases hs : x.sink with
  | none => rw [j_none hs]; exact ⟨fun _ ↦ trivial, fun _ h ↦ h, fun _ _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩
  | some s =>
    rw [j_some hs] at hr ⊢
    rw [jx_some hs] at hG
    exact (hx.ctx hs).1.seq.transfer G m e hG hr

/-- **The sink's calls keep the next aligned blocks ready.** -/
theorem Ok.jsteps (hx : x.Ok) : x.j.Steps := by
  cases hs : x.sink with
  | none =>
    rw [j_none hs]
    exact fun _ _ _ _ _ _ _ _ _ ↦ ⟨trivial, fun _ h ↦ h, fun _ _ _ _ ↦ ⟨fun h ↦ h, fun _ h ↦ h, fun h ↦ h⟩⟩
  | some s => rw [j_some hs]; exact (hx.ctx hs).1.steps

/-! ## The claim's start -/

theorem Ok.inv (hx : x.Ok) : x.Inv x.m0.dmem := hx.pre.1.2.2.2.2.2.2.2.1

theorem Ok.ready (hx : x.Ok) : x.Ready x.c x.m0.dmem := hx.pre.1.2.2.2.2.2.2.2.2.1

/-- The window's bytes are among the job's regions. -/
theorem win_mem {p : BitVec 64} (hp : InRange x.w (8 * x.len) p) : InRegions (x.rs ++ [x.win]) p :=
  ⟨x.win, List.mem_append_right _ (List.mem_singleton_self _), hp⟩

/-- **The claim's blocks are ready at its start.** -/
theorem Ok.readyE_start (hx : x.Ok) : x.ReadyE x.c.start := by
  rw [ReadyE, E_start]
  have hi := DArgs.inv_iff.mp hx.inv
  refine ⟨?_, fun i h1 h2 ↦ ?_, fun _ _ _ ↦ rfl, ?_, fun i hi' b hb hin ↦ ?_⟩
  · cases hs : x.sink with
    | none => rw [j_none hs]; trivial
    | some s => rw [j_some hs]; exact hi.2.1 s (by rw [hs]; rfl)
  · cases hs : x.sink with
    | none => rw [j_none hs]; exact ⟨fun h ↦ h, trivial, trivial⟩
    | some s =>
      rw [j_some hs]
      have := hx.ready s.2 (by rw [hs]; rfl) i h1 h2
      exact this
  · exact hi.1.2.2.2.2.2.1
  · cases hs : x.sink with
    | none => rw [hx.heapNone hs] at hb; cases hb
    | some s =>
      obtain ⟨e, hlt⟩ := inRange_base hin
      exact hi.2.2 s (by rw [hs]; rfl) b hb _ hlt (by rw [e]; exact win_mem (inRange_add' hi'))

/-! ## From task to task -/

theorem Ok.stop_le (hx : x.Ok) : x.c.stop ≤ x.held / 2 ^ x.lt := hx.claim.2.1

theorem Ok.len_eq (hx : x.Ok) : x.len = x.held / 2 ^ x.lt * x.chunk := by
  unfold len chunk
  rw [Nat.mul_comm x.p.numNtts, ← Nat.mul_assoc, Nat.div_mul_cancel hx.dvdHeld]

omit [Host] in
/-- Byte `b` of task `t`'s words is the window's byte `8 · t · chunk + b`, task `t`'s. -/
theorem task_byte {t b : Nat} (hb : b < 8 * x.chunk) : (8 * (t * x.chunk) + b) / 8 / x.chunk = t := by
  have hc : 0 < x.chunk := by
    rcases Nat.eq_zero_or_pos x.chunk with h | h
    · rw [h] at hb; omega
    · exact h
  rw [show 8 * (t * x.chunk) + b = b + 8 * (t * x.chunk) by omega, Nat.add_mul_div_left _ _ (by decide),
    Nat.add_mul_div_right _ _ hc, Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem Ok.task_lt (hx : x.Ok) {t b : Nat} (ht : t < x.held / 2 ^ x.lt) (hb : b < 8 * x.chunk) :
    8 * (t * x.chunk) + b < 8 * x.len := by
  rw [hx.len_eq]
  have : (t + 1) * x.chunk ≤ x.held / 2 ^ x.lt * x.chunk := Nat.mul_le_mul_right _ ht
  rw [Nat.succ_mul] at this
  omega

/-- The window's bytes of task `t`. -/
def TaskB (t : Nat) (p : BitVec 64) : Prop :=
  ∃ b < 8 * x.len, b / 8 / x.chunk = t ∧ p = x.w + BitVec.ofNat 64 b

/-- Task `t`'s write, unless deferred. -/
def W (t : Nat) (d : DataMem) : DataMem :=
  if x.defer then d else writeWin d x.w x.p.numNtts x.firstRow x.held
    (ownEff (deepOwn x.lt x.k0) (layers (AdditiveNtt.standard x.p.logD).twiddle x.p.logD x.p.deepStart
      (x.p.logD - x.p.deepStart)) t (winBuf d x.w x.p.numNtts x.firstRow))

omit [Host] in
theorem W_def (t : Nat) (d : DataMem) : x.W t d = if x.defer then d else writeWin d x.w x.p.numNtts x.firstRow x.held
    (ownEff (deepOwn x.lt x.k0) (layers (AdditiveNtt.standard x.p.logD).twiddle x.p.logD x.p.deepStart
      (x.p.logD - x.p.deepStart)) t (winBuf d x.w x.p.numNtts x.firstRow)) := by
  unfold W; rfl

omit [Host] in
theorem taskB_def {t : Nat} {p : BitVec 64} :
    x.TaskB t p ↔ ∃ b < 8 * x.len, b / 8 / x.chunk = t ∧ p = x.w + BitVec.ofNat 64 b := by
  unfold TaskB; exact Iff.rfl

omit [Host] in
theorem body_W (t : Nat) (d : DataMem) : x.body t d = x.j.eff (x.first t) (x.rows d t) (x.W t d) := body_eq t d

omit [Host] in
/-- A byte of the window is the window's byte at its offset. -/
theorem win_off {p : BitVec 64} (hp : InRange x.w (8 * x.len) p) :
    p = x.w + BitVec.ofNat 64 (p - x.w).toNat ∧ (p - x.w).toNat < 8 * x.len :=
  ⟨(inRange_base hp).1.symm, hp⟩

/-- **Task `t`'s write changes only its bytes**, and keeps the window data memory. -/
theorem Ok.W_same (hx : x.Ok) {d : DataMem} (hmap : Mapped d x.w (8 * x.len)) (t : Nat) :
    SameOutside d (x.W t d) (x.TaskB t) ∧ Mapped (x.W t d) x.w (8 * x.len) := by
  have hnw := hx.win_nw
  unfold W
  split
  · exact ⟨fun _ _ ↦ rfl, hmap⟩
  · refine ⟨fun p hp ↦ ?_, fun b hb ↦ ?_⟩
    · by_cases hin : InRange x.w (8 * x.len) p
      · obtain ⟨e, hb⟩ := win_off hin
        rw [e, hx.writeWin_get hmap _ t hb, ite_eq_right (fun h ↦ hp ⟨_, hb, h, e⟩)]
      · unfold writeWin
        rw [get?_writeBytes _ _ _ _ _ (by unfold len at hnw; omega), ite_eq_right (by unfold InRange len at hin; exact hin)]
    · rw [hx.writeWin_get hmap _ t hb]
      split
      · rfl
      · exact hmap b hb

/-- The heap is the same across task `t`'s write, off the sink's bytes and the heap's blocks. -/
theorem Ok.H_W (hx : x.Ok) {d : DataMem} (hmap : Mapped d x.w (8 * x.len))
    (hoff : ∀ i < 8 * x.len, ∀ b ∈ x.H d, ¬ InRange b.1 b.2 (x.w + BitVec.ofNat 64 i)) (t : Nat) :
    x.H (x.W t d) = x.H d := by
  have hT : ∀ p, (x.Jx p ∨ ∃ bl ∈ x.H d, InRange bl.1 bl.2 p) → ¬ x.TaskB t p := by
    rintro p hp ⟨b, hb, _, rfl⟩
    rcases hp with ⟨hs, hj⟩ | ⟨bl, hbl, hin⟩
    · cases hss : x.sink with
      | none => rw [hss] at hs; cases hs
      | some s => exact (hx.ctx hss).1.apart _ (win_mem (inRange_add' hb)) hj
    · exact hoff b hb bl hbl hin
  exact (hx.heapReads d _ fun p hp ↦ ((hx.W_same hmap t).1 p (hT p hp)).symm).symm

omit [Host] in
theorem first_dvd (i : Nat) : 2 ^ x.lt ∣ x.first i := Dvd.intro_left _ rfl

omit [Host] in
theorem first_ne {i i' : Nat} (hne : i ≠ i') : x.first i ≠ x.first i' := fun he ↦ by
  unfold first at he
  exact hne (by have := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos x.lt) he; omega)

omit [Host] in
theorem length_rows (d : DataMem) (i : Nat) : (x.rows d i).length = 2 ^ x.lt * x.p.numNtts := by
  simp [rows, deepRows]

/-- **A task keeps the next blocks ready.** -/
theorem Ok.readyE_succ (hx : x.Ok) {t : Nat} (ht : x.c.start ≤ t) (hts : t < x.c.stop) (hR : x.ReadyE t) :
    x.ReadyE (t + 1) := by
  obtain ⟨hinv, hb, hwf, hmap, hoff⟩ := hR
  have htk : t < x.held / 2 ^ x.lt := Nat.lt_of_lt_of_le hts hx.stop_le
  set e := x.E t with he
  -- the task's rows are the entry's
  have hr : x.rows e t = x.rows x.m0.dmem t := rows_congr hx fun b hb ↦
    hwf _ (hx.task_lt htk hb) (by rw [task_byte hb])
  obtain ⟨hsW, hmW⟩ := hx.W_same hmap t
  have hHW := hx.H_W hmap hoff t
  have hG : ∀ p, x.TaskB t p → ¬ x.Jx p ∧ ¬ HeapAt x.H (x.W t e) p := fun p ⟨b, hb', _, ep⟩ ↦ by
    subst ep
    refine ⟨fun ⟨hs, hj⟩ ↦ ?_, fun ⟨bl, hbl, hin⟩ ↦ hoff b hb' bl (hHW ▸ hbl) hin⟩
    cases hss : x.sink with
    | none => rw [hss] at hs; cases hs
    | some s => exact (hx.ctx hss).1.apart _ (win_mem (inRange_add' hb')) hj
  have htr := hx.jtransfer hG ⟨e, hx.jrefl e, hsW⟩
  obtain ⟨hd, hf, hpre⟩ := hb t (Nat.le_refl _) hts
  have hst := hx.jsteps x.lt (x.first t) (x.rows x.m0.dmem t) (x.W t e) (first_dvd t) (htr.1 hinv)
    (htr.2.2.2 _ _ hpre) (htr.2.1 _ hd) (by rw [length_rows]; exact htr.2.2.1 _ _ _ hf)
  have hE : x.E (t + 1) = x.j.eff (x.first t) (x.rows x.m0.dmem t) (x.W t e) := by
    rw [E_succ ht, body_W, ← hr]
  -- the window's words, through the sink's call
  have hkeep : ∀ i < 8 * x.len, (x.E (t + 1)).get? (x.w + BitVec.ofNat 64 i) =
      (x.W t e).get? (x.w + BitVec.ofNat 64 i) ∧
      ∀ bl ∈ x.H (x.E (t + 1)), ¬ InRange bl.1 bl.2 (x.w + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hE]
    have := hx.jkeep (x.first t) (x.rows x.m0.dmem t) (x.W t e) (inRange_add' hi)
      fun ⟨bl, hbl, hin⟩ ↦ hoff i hi bl (hHW ▸ hbl) hin
    exact ⟨this.1, fun bl hbl hin ↦ this.2 ⟨bl, hbl, hin⟩⟩
  refine ⟨by rw [hE]; exact hst.1, fun i h1 h2 ↦ ?_, fun i hi hti ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ (hkeep i hi).2⟩
  · obtain ⟨hd', hf', hp'⟩ := hb i (by omega) h2
    obtain ⟨e1, e2, e3⟩ := hst.2.2 (x.first i) (x.rows x.m0.dmem i) (first_dvd i) (first_ne (by omega))
    rw [hE]
    exact ⟨e1 (htr.2.1 _ hd'), e2 _ (htr.2.2.1 _ _ _ hf'), e3 (htr.2.2.2 _ _ hp')⟩
  · have hn : ¬ x.TaskB t (x.w + BitVec.ofNat 64 i) := fun ⟨b, hb', hbt, eb⟩ ↦ by
      have := congrArg (fun q ↦ (q - x.w).toNat) eb
      simp only [BitVec.add_comm x.w, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at this
      have hnw := hx.win_nw
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      subst this
      omega
    rw [(hkeep i hi).1, hsW _ hn]
    exact hwf i hi (by omega)
  · rw [(hkeep i hi).1]
    exact hmW i hi

end DCtx

end

end ProverX64V3Clmul.Ntt.Deep
