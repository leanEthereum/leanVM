module

public import ProverAsm.Contract.Commit.TransformJobs

/-!
# The sink's calls of a dispatch, against the model's run

The hand-over's dispatch leaves memory `dd` that is the claims' effects on the call's memory `m` up to the sink's
`Same`, and `m` is the model's run `e` but for bytes `G` (`SinkRel`). This module carries that relation through
the calls, so that `dd` is the model's run on `e` but for bytes `G' ⊆ G`, off the sink's bytes `J` and off the
blocks of the heap in `dd`: the blocks that the run allocated, wherever `Same` puts them, are not in `G'`.

- `callRun`, `CallPre`: the sink's calls on a list of tasks, and each call finding its block's `Pre`;
- `sinkSeq_run_rel`: the relation through the calls (`SinkSeq.step` each call, the last one into `dd`);
- `callPre_of_steps`: `CallPre` from the sink's `SinkJob.Steps`, for distinct aligned blocks each ready at the start;
- `runClaims_claimEff`, `sinkRun_map`: the claims' effects and `sinkRun` as `callRun`;
- `tiles_tasks_perm`, `blocks_of_tiles`: the tasks of an order of a tiling, and the blocks `Blocks` they give.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters

@[expose] public section

section
variable {j : SinkJob} {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}

/-- The sink's calls on the tasks `is` from `d`, task `i` the call on the block from row `F i` handed `X i`. -/
def callRun (j : SinkJob) (F : Nat → Nat) (X : Nat → List K) (is : List Nat) (d : DataMem) : DataMem :=
  is.foldl (fun d i ↦ j.eff (F i) (X i) d) d

/-- Each call of the run of the tasks `is` from `d` finds its block's `Pre`. -/
def CallPre (j : SinkJob) (F : Nat → Nat) (X : Nat → List K) : List Nat → DataMem → Prop
  | [], _ => True
  | i :: is, d => j.Pre (F i) (X i) d ∧ CallPre j F X is (j.eff (F i) (X i) d)

/-- `SinkRel` for more bytes. -/
theorem SinkRel.mono {G G' : BitVec 64 → Prop} {x e : DataMem} (h : SinkRel j G x e)
    (hG : ∀ p, G p → G' p) : SinkRel j G' x e :=
  let ⟨d, hd, ho⟩ := h
  ⟨d, hd, fun p hp ↦ ho p fun hg ↦ hp (hG p hg)⟩

/-- **One call into `dd`**: from `m`, the model's `e` but for `G` (off `J` and `m`'s heap), a call with its `Pre`
whose effect `dd` is up to `Same`, `dd` is the call's effect on `e` but for the bytes of `G` off the blocks the
call added to the heap, which are off `dd`'s heap. -/
theorem sinkSeq_run_rel_one {Out : BitVec 64 → Prop} (hs : SinkSeq j J H Out) {f : Nat} {xs : List K}
    {G : BitVec 64 → Prop} {m e : DataMem} (hpre : j.Pre f xs m) (hG : ∀ p, G p → ¬ J p ∧ ¬ HeapAt H m p)
    (hrel : SinkRel j G m e) {dd : DataMem} (hdd : j.Same dd (j.eff f xs m)) :
    ∃ G' : BitVec 64 → Prop, (∀ p, G' p → G p) ∧ (∀ p, G' p → ¬ J p ∧ ¬ HeapAt H dd p) ∧
      SinkRel j G' dd (j.eff f xs e) := by
  have h := hs.step G (fun _ ↦ False) f xs m e dd hpre hG (fun _ h ↦ h.elim) hrel ⟨dd, hdd, fun _ _ ↦ rfl⟩
  refine ⟨fun p ↦ G p ∧ ¬ NewHeap H m dd p, fun p h ↦ h.1, fun p ⟨hg, hn⟩ ↦ ⟨(hG p hg).1, ?_⟩,
    SinkRel.mono h fun p hp ↦ hp.elim id False.elim⟩
  rintro ⟨b, hb, hin⟩
  by_cases hbm : b ∈ H m
  · exact (hG p hg).2 ⟨b, hbm, hin⟩
  · exact hn ⟨b, hb, hbm, hin⟩

/-- **The sink's calls against the model's run**: from `m`, the model's `e` but for `G` (off `J` and `m`'s heap),
the calls of the tasks `i :: is`, each with its `Pre`, whose effects `dd` is up to `Same`, `dd` is the calls'
effects on `e` but for bytes `G' ⊆ G` off `J` and off `dd`'s heap. -/
theorem sinkSeq_run_rel {Out : BitVec 64 → Prop} (hs : SinkSeq j J H Out) (F : Nat → Nat) (X : Nat → List K) :
    ∀ (i : Nat) (is : List Nat) (G : BitVec 64 → Prop) (m e : DataMem), CallPre j F X (i :: is) m →
      (∀ p, G p → ¬ J p ∧ ¬ HeapAt H m p) → SinkRel j G m e → ∀ dd, j.Same dd (callRun j F X (i :: is) m) →
      ∃ G' : BitVec 64 → Prop, (∀ p, G' p → G p) ∧ (∀ p, G' p → ¬ J p ∧ ¬ HeapAt H dd p) ∧
        SinkRel j G' dd (callRun j F X (i :: is) e)
  | _, [], _, _, _, ⟨hpre, _⟩, hG, hrel, _, hdd => sinkSeq_run_rel_one hs hpre hG hrel hdd
  | i, i' :: is, _, m, _, ⟨hpre, hrest⟩, hG, hrel, dd, hdd => by
    obtain ⟨G1, h1, h2, h3⟩ := sinkSeq_run_rel_one hs hpre hG hrel (hs.refl (j.eff (F i) (X i) m))
    obtain ⟨G2, h4, h5, h6⟩ := sinkSeq_run_rel hs F X i' is G1 _ _ hrest h2 h3 dd hdd
    exact ⟨G2, fun p h ↦ h1 p (h4 p h), h5, h6⟩

/-- **Each call finds its block's `Pre`**, from the sink's `SinkJob.Steps`: the tasks' blocks distinct and aligned
to `2^k`, each not done, fitting and with its `Pre` at the start, with `Inv`. -/
theorem callPre_of_steps (hst : j.Steps) {k : Nat} (F : Nat → Nat) (X : Nat → List K) :
    ∀ (is : List Nat) (d : DataMem), (is.map F).Nodup → j.Inv d →
      (∀ i ∈ is, 2 ^ k ∣ F i ∧ ¬ j.Done d (F i) ∧ j.Fits k (F i) (X i).length d ∧ j.Pre (F i) (X i) d) →
      CallPre j F X is d
  | [], _, _, _, _ => trivial
  | i :: is, d, hnd, hinv, hr => by
    obtain ⟨hk, hnd0, hfit, hpre⟩ := hr i List.mem_cons_self
    obtain ⟨hinv', -, hoth⟩ := hst k (F i) (X i) d hk hinv hpre hnd0 hfit
    have hnd' := List.nodup_cons.mp hnd
    refine ⟨hpre, callPre_of_steps hst (k := k) F X is _ hnd'.2 hinv' fun i' hi' ↦ ?_⟩
    obtain ⟨hk', hd', hf', hp'⟩ := hr i' (List.mem_cons_of_mem _ hi')
    have hne : F i' ≠ F i := fun he ↦ hnd'.1 (he ▸ List.mem_map_of_mem hi')
    obtain ⟨a, b, c⟩ := hoth (F i') (X i') hk' hne
    exact ⟨hk', a hd', b _ hf', c hp'⟩

end

/-- The tasks of a claim, in order. -/
abbrev tasksOf (c : Claim) : List Nat := List.range' c.start (c.stop - c.start)

/-- **The claims' effects are the calls on their tasks**, in the claims' order. -/
theorem runClaims_claimEff (be : Nat → DataMem → DataMem) :
    ∀ (π : List Claim) (d : DataMem),
      runClaims (claimEff be) π d = (π.flatMap tasksOf).foldl (fun d i ↦ be i d) d
  | [], _ => rfl
  | c :: π, d => by
    rw [runClaims, runClaims_claimEff be π, List.flatMap_cons, List.foldl_append]
    rfl

/-- **`sinkRun` on the blocks of tasks** is the calls on the tasks. -/
theorem sinkRun_map (eff : Nat → List K → DataMem → DataMem) (N start numNtts k : Nat) (lane : Nat → Array K)
    (F : Nat → Nat) : ∀ (is : List Nat) (d : DataMem),
      sinkRun eff N start numNtts k lane (is.map F) d =
        is.foldl (fun d i ↦ eff (F i) (blockRows N start numNtts k lane (F i)) d) d
  | [], _ => rfl
  | _ :: is, _ => sinkRun_map eff N start numNtts k lane F is _

/-- The tasks of a tiling of `[c, n)` are `[c, n)` in order. -/
theorem tiles_flatMap {T : Nat} : ∀ {c n : Nat} {cs : List Claim}, Tiles T c n cs →
    cs.flatMap tasksOf = List.range' c (n - c)
  | c, n, [], h => by
    have : n - c = 0 := by have : n ≤ c := h; omega
    simp [this]
  | c, n, k :: ks, h => by
    obtain ⟨hs, hlt, hle, -, ht⟩ := h
    rw [List.flatMap_cons, tiles_flatMap ht, tasksOf, hs]
    have := List.range'_append (s := c) (m := k.stop - c) (n := n - k.stop) (step := 1)
    rw [show c + 1 * (k.stop - c) = k.stop by omega, show k.stop - c + (n - k.stop) = n - c by omega] at this
    exact this

/-- **Every order of a tiling runs each task once.** -/
theorem tiles_tasks_perm {T n : Nat} {cs π : List Claim} (ht : Tiles T 0 n cs) (hp : π.Perm cs) :
    (π.flatMap tasksOf).Perm (List.range n) := by
  have := hp.flatMap_right tasksOf
  rwa [tiles_flatMap ht, Nat.sub_zero, ← List.range_eq_range'] at this

/-- **The blocks of an order of a tiling** of the `rows / 2^k` tasks, task `i` the block from `first + i * 2^k`. -/
theorem blocks_of_tasks {first rows k : Nat} {is : List Nat} (hp : is.Perm (List.range (rows / 2 ^ k)))
    (hd : rows % 2 ^ k = 0) : Blocks first rows k (is.map fun i ↦ first + i * 2 ^ k) :=
  ⟨hp.map _, hd⟩

/-- The blocks of distinct tasks are distinct. -/
theorem nodup_blocks {first k : Nat} {is : List Nat} (hn : is.Nodup) : (is.map fun i ↦ first + i * 2 ^ k).Nodup :=
  hn.map fun a b h ↦ Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos k) (by omega)

end

end ProverX64V3Clmul.Ntt.Transform
