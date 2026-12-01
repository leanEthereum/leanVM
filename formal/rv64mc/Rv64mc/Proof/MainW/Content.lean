/-
  Rv64mc.Proof.MainW.Content

  Keeping what `main` has read in memory (`Cuts.lean`'s `StW`, `WBufW`, `DBufW`, `PaW`, `PhW`) across its stores and
  calls. A buffer is kept by a memory that keeps its footprint (`keep`) or that grew (`grow`: every word below `NEXT`
  kept, `MainT.Grow`, which `MainT`'s cuts carry from their snapshots `M0`, `Mh`, `Mp`). A store into a header of
  `P` or `Q` is below every object the phases or paths built point to (`loP`, `loQ`, `PathLo`, `PhaseLo`), so a
  memory that keeps every word in `[lo, NEXT)` (`KeepAbove`) and the headers keeps them (`PaW.keep`, `PhW.keep`).

  ## Main definitions

  * `KeepAbove`

  ## Main results

  * `KeepAbove.of_grow`, `KeepAbove.trans`, `KeepAbove.mono`, `KeepAbove.setMem`, `KeepAbove.keeps`
  * `StW.keep`, `StW.grow`, `WBufW.keep`, `WBufW.grow`, `DBufW.keep`, `DBufW.grow`, `PaW.grow`, `PhW.grow`
  * `PathAt.keepAbove`, `PhaseAt.keepAbove`, `PaW.keep`, `PhW.keep`, `PathLo.mono`, `PaW.mono`, `PhW.mono`
-/

import Rv64mc.Proof.MainW.Cuts

namespace Rv64mc.Proof.MainW

open RiscvZkvm.Rv64 Rv64mc.Spec.Transcript LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
  LeanVM.Protocol.Compile

variable {env : Env} {M X Y : MachineState} {lo lo' : Nat}

/-- **Every word in `[lo, NEXT)` of `M` kept by `X`**, `NEXT` no lower. -/
def KeepAbove (env : Env) (lo : Nat) (M X : MachineState) : Prop :=
  (env.next M).toNat ≤ (env.next X).toNat ∧
    ∀ b : Word, lo ≤ b.toNat → b.toNat < (env.next M).toNat → X.getMem b = M.getMem b

theorem KeepAbove.of_grow (h : MainT.Grow env M X) : KeepAbove env lo M X :=
  ⟨h.1, fun b _ hb => h.2 b hb⟩

theorem KeepAbove.refl : KeepAbove env lo M M := ⟨Nat.le_refl _, fun _ _ _ => rfl⟩

theorem KeepAbove.trans (h1 : KeepAbove env lo M X) (h2 : KeepAbove env lo X Y) : KeepAbove env lo M Y :=
  ⟨Nat.le_trans h1.1 h2.1, fun b hl hb => (h2.2 b hl (by have := h1.1; omega)).trans (h1.2 b hl hb)⟩

theorem KeepAbove.mono (h : KeepAbove env lo M X) (hl : lo ≤ lo') : KeepAbove env lo' M X :=
  ⟨h.1, fun b hb hb' => h.2 b (by omega) hb'⟩

/-- A store below `lo` or at or above `NEXT` (not `NEXT`'s address) keeps `KeepAbove`. -/
theorem KeepAbove.setMem {b v : Word} (h : KeepAbove env lo M X)
    (hb : b.toNat < lo ∨ (env.next M).toNat ≤ b.toNat) (hn : b ≠ env.nextAddr) :
    KeepAbove env lo M (X.setMem b v) := by
  have hn' : env.next (X.setMem b v) = env.next X := by
    simp [Env.next, MachineState.getMem, MachineState.setMem, Ne.symm hn]
  refine ⟨by rw [hn']; exact h.1, fun c hl hc => ?_⟩
  have hcb : c ≠ b := fun he => by rw [he] at hl hc; omega
  rw [← h.2 c hl hc]
  simp [MachineState.getMem, MachineState.setMem, hcb]

/-- `KeepAbove` keeps a live footprint at or above `lo`. -/
theorem KeepAbove.keeps {a : Word} {n : Nat} (h : KeepAbove env lo M X) (hlo : lo ≤ a.toNat)
    (hl : env.Live M a n) : Keeps M X a n :=
  fun b hb => h.2 b (by have := hb.1; omega) (by have := hb.2; unfold Env.Live at hl; omega)

/-- An empty footprint is kept. -/
theorem keeps_zero {a : Word} : Keeps M X a 0 := fun b hb => absurd hb.2 (by have := hb.1; omega)

/-- A grown memory keeps a live footprint. -/
theorem keeps_of_grow {a : Word} {n : Nat} (hg : MainT.Grow env M X) (hl : env.Live M a n) : Keeps M X a n :=
  fun b hb => hg.2 b (by have := hb.2; unfold Env.Live at hl; omega)

/-- The stream's elements kept by a memory that keeps their footprint, `NEXT` no lower. -/
theorem StW.keep {ptr cap len : Word} {st : List E} (h : StW env M ptr cap len st)
    (hk : Keeps M X ptr (16 * len.toNat)) (hn : (env.next M).toNat ≤ (env.next X).toNat) :
    StW env X ptr cap len st := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1.keep ?_, h2, h3, h4, by unfold Env.Live at *; omega⟩
  simpa [Layouts.E.byteSize, h2] using hk

theorem StW.grow {ptr cap len : Word} {st : List E} (h : StW env M ptr cap len st) (hg : MainT.Grow env M X) :
    StW env X ptr cap len st :=
  h.keep (keeps_of_grow hg h.2.2.2.2) hg.1

theorem WBufW.keep {ptr cap len : Word} {ws : List Word} (h : WBufW env M ptr cap len ws)
    (hk : Keeps M X ptr (8 * len.toNat)) (hn : (env.next M).toNat ≤ (env.next X).toNat) :
    WBufW env X ptr cap len ws := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1.keep (by rw [h2]; exact hk), h2, h3, h4, by unfold Env.Live at *; omega, h6⟩

theorem WBufW.grow {ptr cap len : Word} {ws : List Word} (h : WBufW env M ptr cap len ws)
    (hg : MainT.Grow env M X) : WBufW env X ptr cap len ws :=
  h.keep (keeps_of_grow hg h.2.2.2.2.1) hg.1

/-- Digests laid end to end from an 8-byte aligned `ptr` kept by a memory that keeps their footprint. -/
theorem digests_keep {ptr : Word} {ds : List (List (BitVec 8))} (h : ArrayAt Layouts.Digest.byteSize DigestAt M ptr ds)
    (hal : ds = [] ∨ ptr.toNat % 8 = 0) (hw : ptr.toNat + 32 * ds.length < 2 ^ 64)
    (hk : Keeps M X ptr (32 * ds.length)) : ArrayAt Layouts.Digest.byteSize DigestAt X ptr ds := by
  intro k hk'
  obtain ⟨hlen, hb⟩ := h k hk'
  refine ⟨hlen, hb.keep fun j hj => getByte_congr (hk _ ?_)⟩
  rcases hal with he | hal
  · subst he; exact absurd hk' (Nat.not_lt_zero _)
  rw [hlen] at hj
  have h1 : (ptr + BitVec.ofNat 64 (Layouts.Digest.byteSize * k)).toNat = ptr.toNat + 32 * k :=
    toNat_add_ofNat (by simp only [Layouts.Digest.byteSize]; omega)
  have h2 : (ptr + BitVec.ofNat 64 (Layouts.Digest.byteSize * k) + BitVec.ofNat 64 j).toNat =
      ptr.toNat + 32 * k + j := by
    rw [toNat_add_ofNat (by rw [h1]; simp only [Layouts.Digest.byteSize] at hj; omega), h1]
  simp only [Layouts.Digest.byteSize] at hj
  constructor <;> rw [toNat_alignToDword, h2] <;> omega

/-- The digests kept by a memory that keeps their footprint, `NEXT` no lower; their buffer 8-byte aligned, so that
    every byte is read from a doubleword of the footprint. -/
theorem DBufW.keep {ptr cap len : Word} {ds : List Digest} (h : DBufW env M ptr cap len ds)
    (hal : len.toNat = 0 ∨ ptr.toNat % 8 = 0) (hk : Keeps M X ptr (32 * len.toNat))
    (hn : (env.next M).toNat ≤ (env.next X).toNat) : DBufW env X ptr cap len ds := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hw := (env.next M).isLt
  unfold Env.Live at h5
  refine ⟨digests_keep h1 ?_ (by simp only [List.length_map]; omega)
      (by simp only [List.length_map]; rw [h2]; exact hk),
    h2, h3, h4, by unfold Env.Live; omega⟩
  rcases hal with h0 | h0
  · left; rw [← List.length_eq_zero_iff, List.length_map]; omega
  · exact Or.inr h0

theorem DBufW.grow {ptr cap len : Word} {ds : List Digest} (h : DBufW env M ptr cap len ds)
    (hal : len.toNat = 0 ∨ ptr.toNat % 8 = 0) (hg : MainT.Grow env M X) : DBufW env X ptr cap len ds :=
  h.keep hal (keeps_of_grow hg h.2.2.2.2) hg.1

/-- A `Vec` header's pointer kept by a memory that keeps the header. -/
theorem vecPtr_keeps {a : Word} {n k : Nat} (hk : Keeps M X a n) (ha : a.toNat + n < 2 ^ 64) (hkn : k + 16 ≤ n) :
    vecPtr X (a + BitVec.ofNat 64 k) = vecPtr M (a + BitVec.ofNat 64 k) := by
  unfold vecPtr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact keeps_get hk ha (by simp only [Layouts.Vec.ptr]; omega)

/-- **A path kept** by a memory that keeps its `56` header bytes and every word in `[lo, NEXT)`. -/
theorem PathAt.keepAbove {a : Word} {o : Opening} (hp : PathAt env M a o) (hal : LeafAl M a o)
    (hlo : PathLo M a lo o) (h : KeepAbove env lo M X) (hk : Keeps M X a Layouts.MerklePath.byteSize)
    (ha : a.toNat + Layouts.MerklePath.byteSize < 2 ^ 64) :
    PathAt env X a o ∧ LeafAl X a o ∧ PathLo X a lo o := by
  have hw := (env.next M).isLt
  simp only [Layouts.MerklePath.byteSize] at hk ha
  have eL : vecPtr X (a + BitVec.ofNat 64 Layouts.MerklePath.leaf) =
      vecPtr M (a + BitVec.ofNat 64 Layouts.MerklePath.leaf) := vecPtr_keeps hk ha (by decide)
  have eS : vecPtr X (a + BitVec.ofNat 64 Layouts.MerklePath.siblings) =
      vecPtr M (a + BitVec.ofNat 64 Layouts.MerklePath.siblings) := vecPtr_keeps hk ha (by decide)
  obtain ⟨⟨p1, c1, v1, l1⟩, ⟨p2, c2, v2, l2⟩, h3⟩ := hp
  have hl1 := l1; have hl2 := l2
  unfold Env.Live at hl1 hl2
  have hA0 : (a + BitVec.ofNat 64 Layouts.MerklePath.leaf).toNat = a.toNat :=
    toNat_add_ofNat (by simp only [Layouts.MerklePath.leaf]; omega)
  have hA24 : (a + BitVec.ofNat 64 Layouts.MerklePath.siblings).toNat = a.toNat + 24 :=
    toNat_add_ofNat (by simp only [Layouts.MerklePath.siblings]; omega)
  refine ⟨⟨⟨p1, c1, v1.keep (by rw [hA0]; simp only [Layouts.Vec.byteSize]; omega)
      (hk.mono (by rw [hA0]) (by rw [hA0]; simp only [Layouts.Vec.byteSize]; omega)) fun hw' => hw'.keep ?_,
      by unfold Env.Live; have := h.1; omega⟩,
    ⟨p2, c2, v2.keep (by rw [hA24]; simp only [Layouts.Vec.byteSize]; omega)
      (hk.mono (by rw [hA24]; omega) (by rw [hA24]; simp only [Layouts.Vec.byteSize]; omega))
      fun hd => digests_keep hd ?_ (by simp only [Layouts.Digest.byteSize] at hl2; omega) ?_,
      by unfold Env.Live; have := h.1; omega⟩,
    by rw [keeps_get hk ha (by decide)]; exact h3⟩, ?_, ?_⟩
  · rcases hlo.1 with he | ⟨hl, -⟩
    · simp only [Model.MerklePathRust.ofOpening, he, List.map_nil, List.length_nil, Nat.mul_zero]
      exact keeps_zero
    · rw [v1.ptr_eq] at hl
      exact h.keeps hl l1
  · rcases hlo.2 with he | ⟨-, hal'⟩
    · left; simp [Model.MerklePathRust.ofOpening, he]
    · right; rw [v2.ptr_eq] at hal'; exact hal'
  · rcases hlo.2 with he | ⟨hl, -⟩
    · simp only [Model.MerklePathRust.ofOpening, he, List.map_nil, List.length_nil, Nat.mul_zero]
      exact keeps_zero
    · rw [v2.ptr_eq] at hl
      simpa [Layouts.Digest.byteSize] using h.keeps hl l2
  · unfold LeafAl; rw [eL]; exact hal
  · unfold PathLo; rw [eL, eS]; exact hlo

/-- **A phase kept** by a memory that keeps its `24` header bytes and every word in `[lo, NEXT)`. -/
theorem PhaseAt.keepAbove {a : Word} {ph : List Opening} (hp : PhaseAt env M a ph) (hal : PhaseAl M a ph)
    (hlo : PhaseLo M a lo ph) (h : KeepAbove env lo M X) (hk : Keeps M X a 24) (ha : a.toNat + 24 < 2 ^ 64) :
    PhaseAt env X a ph ∧ PhaseAl X a ph ∧ PhaseLo X a lo ph := by
  have hw := (env.next M).isLt
  have e : vecPtr X a = vecPtr M a := by
    unfold vecPtr; exact keeps_get hk ha (by decide)
  obtain ⟨ptr, cap, hv, hl⟩ := hp
  have hl' := hl
  unfold Env.Live at hl'
  simp only [Layouts.MerklePath.byteSize] at hl'
  have hpk : Keeps M X ptr (56 * ph.length) := by
    rcases hlo.1 with he | ⟨hlo', -⟩
    · subst he; exact keeps_zero
    · rw [hv.ptr_eq] at hlo'; exact h.keeps hlo' hl
  have hel : ∀ k (hk' : k < ph.length), PathAt env X (ptr + BitVec.ofNat 64 (Layouts.MerklePath.byteSize * k)) ph[k] ∧
      LeafAl X (ptr + BitVec.ofNat 64 (Layouts.MerklePath.byteSize * k)) ph[k] ∧
      PathLo X (ptr + BitVec.ofNat 64 (Layouts.MerklePath.byteSize * k)) lo ph[k] := by
    intro k hk'
    have hkk : 56 * k + 56 ≤ 56 * ph.length := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hk'
    have hpt : (ptr + BitVec.ofNat 64 (Layouts.MerklePath.byteSize * k)).toNat = ptr.toNat + 56 * k :=
      toNat_add_ofNat (by simp only [Layouts.MerklePath.byteSize]; omega)
    have hal1 := hal k hk'
    have hlo1 := hlo.2 k hk'
    rw [hv.ptr_eq] at hal1 hlo1
    exact PathAt.keepAbove (hv.elems k hk') hal1 hlo1 h
      (hpk.mono (by rw [hpt]; omega) (by rw [hpt]; simp only [Layouts.MerklePath.byteSize]; omega))
      (by rw [hpt]; simp only [Layouts.MerklePath.byteSize]; omega)
  refine ⟨⟨ptr, cap, hv.keep (by simp only [Layouts.Vec.byteSize]; omega) (by simpa using hk)
      fun _ k hk' => (hel k hk').1, by unfold Env.Live; have := h.1; simp only [Layouts.MerklePath.byteSize]; omega⟩,
    ?_, ?_⟩
  · intro k hk'; rw [e, hv.ptr_eq]; exact (hel k hk').2.1
  · refine ⟨by rw [e]; exact hlo.1, fun k hk' => ?_⟩
    rw [e, hv.ptr_eq]; exact (hel k hk').2.2

/-- **The paths built kept** by a memory that keeps their headers at `Q` and every word in `[lo, NEXT)`. -/
theorem PaW.keep {Q : Word} {ps : List Opening} (h : PaW env M Q lo ps) (hk : KeepAbove env lo M X)
    (hq : Keeps M X Q (56 * ps.length)) (hQ : Q.toNat + 56 * ps.length < 2 ^ 64) : PaW env X Q lo ps := by
  intro j hj
  have hjj : 56 * j + 56 ≤ 56 * ps.length := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
  have hpt : (Q + BitVec.ofNat 64 (56 * j)).toNat = Q.toNat + 56 * j := toNat_add_ofNat (by omega)
  obtain ⟨h1, h2, h3⟩ := h j hj
  exact PathAt.keepAbove h1 h2 h3 hk
    (hq.mono (by rw [hpt]; omega) (by rw [hpt]; simp only [Layouts.MerklePath.byteSize]; omega))
    (by rw [hpt]; simp only [Layouts.MerklePath.byteSize]; omega)

/-- **The phases built kept** by a memory that keeps their headers at `P` and every word in `[lo, NEXT)`. -/
theorem PhW.keep {P : Word} {accs : List (List Opening)} (h : PhW env M P lo accs) (hk : KeepAbove env lo M X)
    (hp : Keeps M X P (24 * accs.length)) (hP : P.toNat + 24 * accs.length < 2 ^ 64) : PhW env X P lo accs := by
  intro j hj
  have hjj : 24 * j + 24 ≤ 24 * accs.length := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
  have hpt : (P + BitVec.ofNat 64 (24 * j)).toNat = P.toNat + 24 * j := toNat_add_ofNat (by omega)
  obtain ⟨h1, h2, h3⟩ := h j hj
  exact PhaseAt.keepAbove h1 h2 h3 hk (hp.mono (by rw [hpt]; omega) (by rw [hpt]; omega)) (by rw [hpt]; omega)

/-- The paths built kept by a memory that grew, their headers allocated. -/
theorem PaW.grow {Q : Word} {ps : List Opening} (h : PaW env M Q lo ps)
    (hl : Q.toNat + 56 * ps.length ≤ (env.next M).toNat) (hg : MainT.Grow env M X) : PaW env X Q lo ps :=
  h.keep (KeepAbove.of_grow hg) (keeps_of_grow hg hl) (by have := (env.next M).isLt; omega)

/-- The phases built kept by a memory that grew, their headers allocated. -/
theorem PhW.grow {P : Word} {accs : List (List Opening)} (h : PhW env M P lo accs)
    (hl : P.toNat + 24 * accs.length ≤ (env.next M).toNat) (hg : MainT.Grow env M X) : PhW env X P lo accs :=
  h.keep (KeepAbove.of_grow hg) (keeps_of_grow hg hl) (by have := (env.next M).isLt; omega)

theorem PathLo.mono {a : Word} {o : Opening} (h : PathLo M a lo o) (hl : lo' ≤ lo) : PathLo M a lo' o :=
  ⟨h.1.imp_right fun h => ⟨by omega, h.2⟩, h.2.imp_right fun h => ⟨by omega, h.2⟩⟩

theorem PaW.mono {Q : Word} {ps : List Opening} (h : PaW env M Q lo ps) (hl : lo' ≤ lo) : PaW env M Q lo' ps :=
  fun j hj => ⟨(h j hj).1, (h j hj).2.1, (h j hj).2.2.mono hl⟩

theorem PhW.mono {P : Word} {accs : List (List Opening)} (h : PhW env M P lo accs) (hl : lo' ≤ lo) :
    PhW env M P lo' accs :=
  fun j hj => ⟨(h j hj).1, (h j hj).2.1, (h j hj).2.2.1.imp_right fun h => ⟨by omega, h.2⟩,
    fun k hk => ((h j hj).2.2.2 k hk).mono hl⟩

end Rv64mc.Proof.MainW

/-- info: 'Rv64mc.Proof.MainW.KeepAbove.of_grow' does not depend on any axioms -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.KeepAbove.of_grow

/-- info: 'Rv64mc.Proof.MainW.KeepAbove.refl' does not depend on any axioms -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.KeepAbove.refl

/-- info: 'Rv64mc.Proof.MainW.KeepAbove.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.KeepAbove.trans

/-- info: 'Rv64mc.Proof.MainW.KeepAbove.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.KeepAbove.mono

/-- info: 'Rv64mc.Proof.MainW.KeepAbove.setMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.KeepAbove.setMem

/-- info: 'Rv64mc.Proof.MainW.KeepAbove.keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.KeepAbove.keeps

/-- info: 'Rv64mc.Proof.MainW.keeps_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.keeps_zero

/-- info: 'Rv64mc.Proof.MainW.keeps_of_grow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.keeps_of_grow

/-- info: 'Rv64mc.Proof.MainW.StW.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.StW.keep

/-- info: 'Rv64mc.Proof.MainW.StW.grow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.StW.grow

/-- info: 'Rv64mc.Proof.MainW.WBufW.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.WBufW.keep

/-- info: 'Rv64mc.Proof.MainW.WBufW.grow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.WBufW.grow

/-- info: 'Rv64mc.Proof.MainW.digests_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.digests_keep

/-- info: 'Rv64mc.Proof.MainW.DBufW.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.DBufW.keep

/-- info: 'Rv64mc.Proof.MainW.DBufW.grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.DBufW.grow

/-- info: 'Rv64mc.Proof.MainW.vecPtr_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.vecPtr_keeps

/-- info: 'Rv64mc.Proof.MainW.PathAt.keepAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.PathAt.keepAbove

/-- info: 'Rv64mc.Proof.MainW.PhaseAt.keepAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.PhaseAt.keepAbove

/-- info: 'Rv64mc.Proof.MainW.PaW.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.PaW.keep

/-- info: 'Rv64mc.Proof.MainW.PhW.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.PhW.keep

/-- info: 'Rv64mc.Proof.MainW.PaW.grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.PaW.grow

/-- info: 'Rv64mc.Proof.MainW.PhW.grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.PhW.grow

/-- info: 'Rv64mc.Proof.MainW.PathLo.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.PathLo.mono

/-- info: 'Rv64mc.Proof.MainW.PaW.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.PaW.mono

/-- info: 'Rv64mc.Proof.MainW.PhW.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.PhW.mono
