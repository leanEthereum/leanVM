module

public import ProverAsm.Contract.Commit.MerkleAdmissible
public import ProverAsm.Contract.Commit.TransformJobs

/-!
# The Merkle sink's model composes

`merkle_composes`: the Merkle sink's job (`merkleJob`, its effect the claims' `merkleEff` with the model's flags
at `a`, `G0` bytes of `Arena`, and `MerklePre`) meets `SinkJob.Composes` for its bytes `merkleJ` (the builder's
own memory and the header words the claims write), its heap `merkleHeap` (the flags' block once allocated) and
the bytes `a`'s `G0` where its effect allocates:

- `eff_agreeB`: a claim's effect on memories that agree on a set holding the header and the nodes and counters,
  and on the first one's flags' block, agrees there and on its result's flags' block (`eff_agree` without
  `Arena` in the set);
- `merkle_step`: the renaming composes with a call's frame, from a call memory whose flags are in `Arena`
  (`MerklePre`'s representation gives it): a byte of a block the call allocated is in `Arena`, which
  `MerkleSame` renames, since the flags of the call's result are in `Arena` (`eff_flagsIn`);
- `merklePre_congr`: `Pre` reads only the sink's bytes and the flags' block; the representation's start memory
  takes the new memory's bytes off them (`patch`).
-/

namespace ProverAsm.Contract.Commit.Merkle

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle
  ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.TransformJobs

@[expose] public section

/-! ## Memory patched on a set -/

open Classical in
/-- `a`, but `b` on `S`. -/
noncomputable def patch (a b : DataMem) (S : BitVec 64 → Prop) : DataMem :=
  a.filter (fun q _ ↦ !decide (S q)) ∪ b.filter (fun q _ ↦ decide (S q))

open Classical in
theorem get?_patch (a b : DataMem) (S : BitVec 64 → Prop) (q : BitVec 64) :
    (patch a b S).get? q = if S q then b.get? q else a.get? q := by
  unfold patch
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_filter']
  rcases ha : a[q]? with _ | x <;> rcases hb : b[q]? with _ | y <;> by_cases h : S q <;>
    simp [h, Option.filter]

/-! ## The sink's bytes and heap -/

/-- **The Merkle sink's bytes**: the builder's own memory and the header words its claims write. -/
def merkleJ (p base units : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (tabs : List (BitVec 64 × List UInt8)) (q : BitVec 64) : Prop :=
  MerkleOwn p base units uptr N cut tabs q ∨ HdrW p q

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
  {lh : LeafHasher} {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop}
  {a : BitVec 64}

theorem mem_merkleHeap_iff {d : DataMem} {b : BitVec 64 × Nat} :
    b ∈ merkleHeap p d ↔ OnceDone p d ∧ b = (flagsPtr p d, flagsLen p d) := by
  unfold merkleHeap OnceDone
  split <;> simp_all

theorem heapAt_merkleHeap {d : DataMem} {q : BitVec 64} : HeapAt (merkleHeap p) d q ↔ FlagsBlk p d q :=
  ⟨fun ⟨b, hb, hin⟩ ↦ by obtain ⟨ho, rfl⟩ := mem_merkleHeap_iff.mp hb; exact ⟨ho, hin⟩,
    fun ⟨ho, hin⟩ ↦ ⟨_, mem_merkleHeap_iff.mpr ⟨ho, rfl⟩, hin⟩⟩

theorem flagsBlk_of_newHeap {m m' : DataMem} {q : BitVec 64} (h : NewHeap (merkleHeap p) m m' q) :
    FlagsBlk p m' q :=
  let ⟨b, hb, _, hin⟩ := h
  heapAt_merkleHeap.mp ⟨b, hb, hin⟩

theorem newHeap_of {m m' : DataMem} {q : BitVec 64} (h' : FlagsBlk p m' q) (h : ¬ FlagsBlk p m q) :
    NewHeap (merkleHeap p) m m' q :=
  ⟨_, mem_merkleHeap_iff.mpr ⟨h'.1, rfl⟩, fun hb ↦ h (heapAt_merkleHeap.mp ⟨_, hb, h'.2⟩), h'.2⟩

/-- A header word a claim writes is a header byte. -/
theorem hdr_of_hdrW' {q : BitVec 64} (h : HdrW p q) : Hdr p q :=
  h.elim hdr_of_ptrWord fun h ↦ hdr_of_sub (o := mbFlagsLen) (n := 12) (by decide) h

/-- A header byte is the sink's. -/
theorem merkleJ_hdr {q : BitVec 64} (h : Hdr p q) : merkleJ p base units uptr N cut tabs q := by
  obtain ⟨i, hi, rfl⟩ := h
  by_cases hp : PtrWord p (p + BitVec.ofNat 64 i)
  · exact .inr (.inl hp)
  · exact .inl (.inl ⟨inRange_add hi, hp⟩)

/-- A node or counter is the sink's. -/
theorem merkleJ_builder {q : BitVec 64} (h : InBuilder base uptr N cut q) :
    merkleJ p base units uptr N cut tabs q :=
  .inl (.inr (.inr (.inr (.inl h))))

/-- A byte of the flags' pointer is the sink's. -/
theorem merkleJ_ptr {i : Nat} (hi : i < 8) :
    merkleJ p base units uptr N cut tabs (p + BitVec.ofNat 64 (mbFlagsPtr + i)) :=
  .inr (.inl (by rw [← add_ofNat_add]; exact inRange_add hi))

/-- A byte of the flags' block in `Arena`, the flags in `Arena`. -/
theorem arena_of_flagsIn {d : DataMem} {q : BitVec 64} (hf : FlagsIn p Arena d)
    (hin : InRange (flagsPtr p d) (flagsLen p d) q) : Arena q := by
  rw [eq_add_of_inRange hin]; exact hf.2 _ hin

/-! ## Agreement off `Arena` -/

/-- **A claim's step on memories that agree on `X` (the header, the nodes and counters) and on the first
one's flags' block agrees on `X` and on its result's flags' block**, the same claim state after. -/
theorem cstep_agreeB {X : BitVec 64 → Prop} (hL : Layout p base uptr N cut Arena Free)
    (hfa : ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (hXh : ∀ q, Hdr p q → X q) (hXb : ∀ q, InBuilder base uptr N cut q → X q) (c : Claim) (t : Nat)
    {d d' : DataMem} (l : MLoc) (h : ∀ q, X q ∨ FlagsBlk p d q → d.get? q = d'.get? q) :
    (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d, l)).2 =
        (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d', l)).2 ∧
      ∀ q, X q ∨ FlagsBlk p (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d, l)).1 q →
        (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d, l)).1.get? q =
          (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d', l)).1.get? q := by
  have hhdr : ∀ i < mbBytes, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) :=
    fun i hi ↦ (h _ (.inl (hXh _ ⟨i, hi, rfl⟩))).symm
  obtain ⟨o1, p1, l1, i1, -⟩ := hdr_words (cx := cx) (Arena := Arena) hhdr
  -- an absorb's step keeps the agreement, and the first memory's flags' block
  have hmem : ∀ (pc : AbsorbPc) {e e' : DataMem}, (∀ q, X q ∨ FlagsBlk p e q → e.get? q = e'.get? q) →
      (memStep cx base uptr N cut pc e).2 = (memStep cx base uptr N cut pc e').2 ∧
      ∀ q, X q ∨ FlagsBlk p (memStep cx base uptr N cut pc e).1 q →
        (memStep cx base uptr N cut pc e).1.get? q = (memStep cx base uptr N cut pc e').1.get? q := by
    intro pc e e' he
    obtain ⟨e1, e2⟩ := memStep_agree (X := fun q ↦ X q ∨ FlagsBlk p e q) (cx := cx) (base := base)
      (uptr := uptr) (N := N) (cut := cut) (fun q hq ↦ .inl (hXb q hq)) pc he
    refine ⟨e1, ?_⟩
    rw [flagsBlk_congr (memStep_hdr hL pc e)]
    exact e2
  unfold cstep
  simp only
  cases hl : l t with
  | some pc =>
    obtain ⟨e, hs⟩ := hmem pc h
    simp only [e, true_and]
    exact hs
  | none =>
    simp only
    have hskip : Skip cx p Arena d t ↔ Skip cx p Arena d' t := by
      unfold Skip
      by_cases hG : cx.G0 ≤ t
      · simp [hG]
      · by_cases ho : OnceDone p d
        · by_cases hgd : FlagsIn p Arena d ∧ flagsLen p d = cx.G0
          · have hb : flagByte p d t = flagByte p d' t := by
              unfold flagByte
              rw [h _ (.inr ⟨ho, inRange_add (by rw [hgd.2]; omega)⟩), p1]
            rw [o1, i1, l1, hb]
          · rw [o1, i1, l1]; simp [hgd]
        · rw [o1]; simp [ho]
    by_cases hs : Skip cx p Arena d t
    · rw [ite_eq_left hs, ite_eq_left (hskip.mp hs)]
      exact ⟨rfl, h⟩
    · rw [ite_eq_right hs, ite_eq_right fun h' ↦ hs (hskip.mpr h')]
      have ht : t < cx.G0 := Nat.lt_of_not_le fun h' ↦ hs (.inl h')
      -- the memory before the flag's `xchg` agrees on `X` and on its flags' block
      have hpre : ∀ q, X q ∨ FlagsBlk p (preClaim cx p (fun _ ↦ a) d) q →
          (preClaim cx p (fun _ ↦ a) d).get? q = (preClaim cx p (fun _ ↦ a) d').get? q := by
        unfold preClaim
        by_cases ho : OnceDone p d
        · rw [ite_eq_left ho, ite_eq_left (o1.mpr ho)]; exact h
        · rw [ite_eq_right ho, ite_eq_right fun h' ↦ ho (o1.mp h')]
          intro q hq
          rw [initFlags_get, initFlags_get]
          split_ifs with c1 c2 c3 c4 <;> try rfl
          · rcases hq with hx | ⟨-, hr⟩
            · exact h q (.inl hx)
            · rw [initFlags_ptr, initFlags_len] at hr; exact absurd hr c4
      have hph : ∀ i < mbBytes, (preClaim cx p (fun _ ↦ a) d').get? (p + BitVec.ofNat 64 i) =
          (preClaim cx p (fun _ ↦ a) d).get? (p + BitVec.ofNat 64 i) :=
        fun i hi ↦ (hpre _ (.inl (hXh _ ⟨i, hi, rfl⟩))).symm
      have hptr := (hdr_words (cx := cx) (Arena := Arena) hph).2.1
      -- flag `t` is in `Arena`, off the header
      have ha : Arena (flagsPtr p (preClaim cx p (fun _ ↦ a) d) + BitVec.ofNat 64 t) := by
        unfold preClaim
        by_cases ho : OnceDone p d
        · rw [ite_eq_left ho]
          have hgd : FlagsIn p Arena d ∧ flagsLen p d = cx.G0 :=
            Classical.byContradiction fun h' ↦ hs (.inr ⟨ho, .inr h'⟩)
          exact hgd.1.2 t (by rw [hgd.2]; exact ht)
        · rw [ite_eq_right ho, initFlags_ptr]; exact hfa t ht
      have hc : ∀ q, X q ∨ FlagsBlk p (claimMem cx p (fun _ ↦ a) d t) q →
          (claimMem cx p (fun _ ↦ a) d t).get? q = (claimMem cx p (fun _ ↦ a) d' t).get? q := by
        rw [claimMem_eq, claimMem_eq, flagsBlk_congr (fun i hi ↦ setFlag_hdr hL ha hi)]
        intro q hq
        rw [setFlag_get, setFlag_get, hptr]
        split_ifs
        · rfl
        · exact hpre q hq
      obtain ⟨e, hs'⟩ := hmem (.start (t * 2 ^ cx.sh.b) (cx.rows t)) hc
      simp only [e, true_and]
      exact hs'

/-- A claim's steps on memories that agree on `X` and on the first one's flags' block. -/
theorem steps_agreeB {X : BitVec 64 → Prop} (hL : Layout p base uptr N cut Arena Free)
    (hfa : ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (hXh : ∀ q, Hdr p q → X q) (hXb : ∀ q, InBuilder base uptr N cut q → X q) (c : Claim) :
    ∀ (ts : List Nat) {d d' : DataMem} (l : MLoc), (∀ q, X q ∨ FlagsBlk p d q → d.get? q = d'.get? q) →
      (runSteps (ts.map (cstep cx p base uptr N cut Arena (fun _ ↦ a) c)) (d, l)).2 =
          (runSteps (ts.map (cstep cx p base uptr N cut Arena (fun _ ↦ a) c)) (d', l)).2 ∧
        ∀ q, X q ∨ FlagsBlk p (runSteps (ts.map (cstep cx p base uptr N cut Arena (fun _ ↦ a) c)) (d, l)).1 q →
          (runSteps (ts.map (cstep cx p base uptr N cut Arena (fun _ ↦ a) c)) (d, l)).1.get? q =
            (runSteps (ts.map (cstep cx p base uptr N cut Arena (fun _ ↦ a) c)) (d', l)).1.get? q
  | [], _, _, _, h => ⟨rfl, h⟩
  | t :: ts, d, d', l, h => by
    obtain ⟨e, hs⟩ := cstep_agreeB hL hfa hXh hXb c t l h
    simp only [List.map_cons, runSteps]
    have hp : cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d', l) =
        ((cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d', l)).1,
          (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d, l)).2) := by rw [e]
    rw [hp]
    exact steps_agreeB hL hfa hXh hXb c ts _ hs

/-- **A claim's effect on memories that agree on `X` (the header, the nodes and counters) and on the first
one's flags' block agrees on `X` and on its result's flags' block.** -/
theorem eff_agreeB {X : BitVec 64 → Prop} (hL : Layout p base uptr N cut Arena Free)
    (hfa : ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (hXh : ∀ q, Hdr p q → X q) (hXb : ∀ q, InBuilder base uptr N cut q → X q) (first : Nat) (c : Claim)
    {d d' : DataMem} (h : ∀ q, X q ∨ FlagsBlk p d q → d.get? q = d'.get? q) :
    ∀ q, X q ∨ FlagsBlk p (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first c)
        (d, l0 c)).1 q →
      (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first c) (d, l0 c)).1.get? q =
        (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first c) (d', l0 c)).1.get? q :=
  (steps_agreeB hL hfa hXh hXb c (claimLabels first c) (l0 c) h).2

/-! ## The flags stay in `Arena` -/

/-- A claim's steps keep `Good`. -/
theorem steps_good (hL : Layout p base uptr N cut Arena Free) (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (c : Claim) :
    ∀ (ts : List Nat) (s : DataMem × MLoc), Good cx p Arena s.1 →
      Good cx p Arena (runSteps (ts.map (cstep cx p base uptr N cut Arena (fun _ ↦ a) c)) s).1
  | [], _, h => h
  | t :: ts, (d, l), h => by
    simp only [List.map_cons, runSteps]
    exact steps_good hL hF hfa c ts _
      (cstep_same hL hF hfa c t l (MerkleSame.refl (Arena := Arena) (Free := Free) d) h).2.2

/-- **A claim's effect leaves its flags in `Arena`** when they are there before it. -/
theorem eff_flagsIn (hL : Layout p base uptr N cut Arena Free) (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (first : Nat) (c : Claim)
    {d : DataMem} (hd : OnceDone p d → FlagsIn p Arena d)
    (ho : OnceDone p (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first c)
      (d, l0 c)).1) :
    FlagsIn p Arena (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first c)
      (d, l0 c)).1 := by
  by_cases hg : Good cx p Arena d
  · exact (steps_good hL hF hfa c (claimLabels first c) (d, l0 c) hg ho).1
  · have e : runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first c) (d, l0 c) =
        (d, l0 c) := steps_bad hg c (claimLabels first c)
    rw [e] at ho ⊢
    exact hd ho

/-- The flags of memory `MerklePre` holds of are in `Arena`. -/
theorem flagsIn_of_pre {wt : Nat} {blk : Nat → List K} {f : Nat} {xs : List K} {d : DataMem}
    (h : MerklePre cx p base uptr N cut Arena Free wt blk f xs d) (ho : OnceDone p d) : FlagsIn p Arena d := by
  obtain ⟨-, d0, x, hR, -⟩ := h
  exact ⟨(hR.2.2.2.1 ho).1, (hR.2.2.2.1 ho).2.1⟩

/-! ## The renaming composes with a call's frame -/

/-- **A call's renaming composes with its frame**: from `m`, the effects `e` up to `MerkleSame` but for `G`
(off the sink's bytes and `m`'s flags' block), a call that leaves `m'` its effect on `m` up to `MerkleSame` but
for `Fr` (off the sink's bytes and `m'`'s flags' block) leaves `m'` its effect on `e` up to `MerkleSame`, but
for `Fr` and the bytes of `G` off the flags' block it allocated, `m`'s flags in `Arena`. The bytes of that block
are in `Arena`: the call's result has its flags there, and `MerkleSame` keeps that. -/
theorem merkle_step (hL : Layout p base uptr N cut Arena Free) (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) {J : BitVec 64 → Prop}
    (hJh : ∀ q, Hdr p q → J q) (hJb : ∀ q, InBuilder base uptr N cut q → J q)
    (G Fr : BitVec 64 → Prop) (first : Nat) (c : Claim) (m e m' : DataMem)
    (hpre : OnceDone p m → FlagsIn p Arena m)
    (hG : ∀ q, G q → ¬ J q ∧ ¬ FlagsBlk p m q) (hFr : ∀ q, Fr q → ¬ J q ∧ ¬ FlagsBlk p m' q)
    (h1 : ∃ d, MerkleSame p Arena Free d e ∧ SameOutside d m G)
    (h2 : ∃ d', MerkleSame p Arena Free d'
      (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first c) (m, l0 c)).1 ∧
      SameOutside d' m' Fr) :
    ∃ d'', MerkleSame p Arena Free d''
        (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first c) (e, l0 c)).1 ∧
      SameOutside d'' m' fun q ↦ (G q ∧ ¬ NewHeap (merkleHeap p) m m' q) ∨ Fr q := by
  obtain ⟨d, hde, hdm⟩ := h1
  obtain ⟨d', hdE, hdm'⟩ := h2
  -- the call's effects on `m` and `d` agree off `G` and on the first's flags' block
  have hEmd := eff_agreeB (X := fun q ↦ ¬ G q) hL hfa.2 (fun q hq hg ↦ (hG q hg).1 (hJh q hq))
    (fun q hq hg ↦ (hG q hg).1 (hJb q hq)) first c (d := m) (d' := d)
    fun q hq ↦ hdm q (hq.elim id fun hb hg ↦ (hG q hg).2 hb)
  have hJhdr : ∀ i < mbBytes, J (p + BitVec.ofNat 64 i) := fun i hi ↦ hJh _ ⟨i, hi, rfl⟩
  have hhEm : ∀ i < mbBytes,
      (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first c) (d, l0 c)).1.get?
        (p + BitVec.ofNat 64 i) =
      (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first c) (m, l0 c)).1.get?
        (p + BitVec.ofNat 64 i) :=
    fun i hi ↦ (hEmd _ (.inl fun hg ↦ (hG _ hg).1 (hJhdr i hi))).symm
  have hhm' : ∀ i < mbBytes, m'.get? (p + BitVec.ofNat 64 i) = d'.get? (p + BitVec.ofNat 64 i) :=
    fun i hi ↦ hdm' _ fun hf ↦ (hFr _ hf).1 (hJhdr i hi)
  -- the bytes the call leaves unstated: off the sink's bytes and `m'`'s flags' block
  let X : BitVec 64 → Prop := fun q ↦ (G q ∧ ¬ NewHeap (merkleHeap p) m m' q) ∨ Fr q
  have hXJ : ∀ q, X q → ¬ J q := by
    rintro q (⟨hg, -⟩ | hf)
    · exact (hG q hg).1
    · exact (hFr q hf).1
  have hXB : ∀ q, X q → ¬ FlagsBlk p m' q := by
    rintro q (⟨hg, hnh⟩ | hf) hb
    · exact hnh (newHeap_of hb (hG q hg).2)
    · exact (hFr q hf).2 hb
  -- `m'`, with the effect on `d` on those bytes
  let P := patch m'
    (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first c) (d, l0 c)).1 X
  have hPm' : ∀ q, ¬ X q → P.get? q = m'.get? q := fun q hq ↦ by
    simp only [P]; rw [get?_patch, ite_eq_right (show ¬ X q from hq)]
  have hhP : ∀ i < mbBytes, P.get? (p + BitVec.ofNat 64 i) = m'.get? (p + BitVec.ofNat 64 i) :=
    fun i hi ↦ hPm' _ fun hx ↦ hXJ _ hx (hJhdr i hi)
  obtain ⟨oP, pP, lP, iP, -⟩ := hdr_words (cx := cx) (Arena := Arena) hhP
  obtain ⟨om, pm, lm, im, -⟩ := hdr_words (cx := cx) (Arena := Arena) hhm'
  obtain ⟨-, pE, -, iE, -⟩ := hdr_words (cx := cx) (Arena := Arena) hhEm
  have hEF := eff_flagsIn hL hF hfa first c hpre
  have hm'F : OnceDone p m' → FlagsIn p Arena m' := fun ho ↦
    im.mpr ((hdE.flagsIn (om.mp ho)).mpr (hEF (hdE.once_iff.mp (om.mp ho))))
  have hPE : MerkleSame p Arena Free P
      (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first c) (d, l0 c)).1 := by
    refine ⟨fun q hA hFq hPtr ↦ ?_, fun i hi hp' ↦ ?_, fun i hi ↦ ?_, fun ho i hi ↦ ?_, fun ho ↦ ?_,
      fun ho hn ↦ absurd (iP.mpr (hm'F (oP.mp ho))) hn⟩
    · by_cases hx : X q
      · simp only [P]; rw [get?_patch, ite_eq_left (show X q from hx)]
      · rw [hPm' q hx]
        by_cases hg : G q
        · -- a byte of the block the call allocated: in `Arena`
          have hnh : NewHeap (merkleHeap p) m m' q :=
            Classical.byContradiction fun h' ↦ hx (.inl ⟨hg, h'⟩)
          obtain ⟨ho, hin⟩ := flagsBlk_of_newHeap hnh
          exact absurd (arena_of_flagsIn (hm'F ho) hin) hA
        · rw [hdm' q fun hf ↦ hx (.inr hf), hdE.outside q hA hFq hPtr]
          exact hEmd q (.inl hg)
    · rw [hhP i hi, hhm' i hi, hdE.header i hi hp']
      exact (hhEm i hi).symm
    · have h' : mbFlagsPtr + i < mbBytes := by unfold mbFlagsPtr mbBytes; omega
      rw [hhP _ h', hhm' _ h', hdE.ptrMapped i hi, ← hhEm _ h']
    · have ho' : OnceDone p m' := oP.mp ho
      have hi' : i < flagsLen p m' := by rw [← lP]; exact hi
      have hq : ¬ X (flagsPtr p m' + BitVec.ofNat 64 i) := fun hx ↦ hXB _ hx ⟨ho', inRange_add hi'⟩
      have hod' : OnceDone p d' := om.mp ho'
      rw [pP, hPm' _ hq, hdm' _ fun hf ↦ hq (.inr hf), pm, hdE.flags hod' i (by rw [← lm]; exact hi'), pE]
      exact hEmd _ (.inr ⟨hdE.once_iff.mp hod', inRange_add (by rw [← hdE.len_eq, ← lm]; exact hi')⟩)
    · rw [iP, im, hdE.flagsIn (om.mp (oP.mp ho)), iE]
  exact ⟨P, hPE.trans (eff_same hL hF hfa first c hde), fun q hq ↦ (hPm' q hq).symm⟩

/-! ## What the job reads -/

/-- **The invariant reads only the sink's bytes.** -/
theorem merkleInv_congr {d d' : DataMem}
    (h : ∀ q, merkleJ p base units uptr N cut tabs q → d.get? q = d'.get? q)
    (hi : MerkleInv p base units uptr N cut lh tabs Arena Free d) :
    MerkleInv p base units uptr N cut lh tabs Arena Free d' := by
  obtain ⟨hown, hat, hptr, htab, hnw, hap⟩ := hi
  refine ⟨fun q hq ↦ ?_, hat.congr fun q hq ↦ h q (.inl (merkleRead_own hq)), fun i hi ↦ ?_,
    fun t ht ↦ by
      intro i hi
      rw [← h _ (.inl (.inr (.inr (.inr (.inr ⟨t, ht, inRange_add hi⟩)))))]
      exact htab t ht i hi, hnw, hap⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hown q hq
    exact ⟨h1, h2, h3, by rw [← h q (.inl hq)]; exact h4⟩
  · rw [← h _ (merkleJ_ptr hi)]; exact hptr i hi

/-- **A block is done in memories that agree on the header and the first one's flags' block alike.** -/
theorem merkleDone_congr {d d' : DataMem} (f : Nat)
    (hh : ∀ i < mbBytes, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i))
    (hfl : ∀ q, FlagsBlk p d q → d.get? q = d'.get? q) : MerkleDone p d f ↔ MerkleDone p d' f := by
  have hw : ∀ o n, o + n ≤ mbBytes → wordOf d' (p + BitVec.ofNat 64 o) n = wordOf d (p + BitVec.ofNat 64 o) n :=
    fun o n ho ↦ wordOf_congr fun i hi ↦ by rw [add_ofNat_add]; exact hh _ (by omega)
  have o1 : OnceDone p d' ↔ OnceDone p d := by unfold OnceDone; rw [hw mbOnce 4 (by decide)]
  have p1 : flagsPtr p d' = flagsPtr p d := by unfold flagsPtr; rw [hw mbFlagsPtr 8 (by decide)]
  have l1 : flagsLen p d' = flagsLen p d := hw mbFlagsLen 8 (by decide)
  have hlv : mbLeaves p d' = mbLeaves p d := hw mbProgLeaves 8 (by decide)
  have hix : flagIndex p d' f = flagIndex p d f := by unfold flagIndex; rw [hlv, l1]
  unfold MerkleDone
  rw [o1, hix, l1, p1]
  constructor <;> rintro ⟨ho, hlt, hne⟩ <;> refine ⟨ho, hlt, ?_⟩
  · rwa [← hfl _ ⟨ho, inRange_add hlt⟩]
  · rwa [hfl _ ⟨ho, inRange_add hlt⟩]

/-- **A block fits alike in memories that agree on the header.** -/
theorem merkleFits_congr {d d' : DataMem} (k f words : Nat)
    (hh : ∀ i < mbBytes, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    MerkleFits p k f words d' ↔ MerkleFits p k f words d := by
  have hw : ∀ o n, o + n ≤ mbBytes → wordOf d' (p + BitVec.ofNat 64 o) n = wordOf d (p + BitVec.ofNat 64 o) n :=
    fun o n ho ↦ wordOf_congr fun i hi ↦ by rw [add_ofNat_add]; exact hh _ (by omega)
  have o1 : OnceDone p d' ↔ OnceDone p d := by unfold OnceDone; rw [hw mbOnce 4 (by decide)]
  have l1 : flagsLen p d' = flagsLen p d := hw mbFlagsLen 8 (by decide)
  have hrow : mbRows p d' = mbRows p d := hw mbRowBytes 8 (by decide)
  have hlv : mbLeaves p d' = mbLeaves p d := hw mbProgLeaves 8 (by decide)
  have hcut : mbCutW p d' = mbCutW p d := hw mbProgCut 8 (by decide)
  unfold MerkleFits
  rw [hrow, hlv, hcut, l1, o1]

/-- **`Pre` reads only the sink's bytes and the flags' block**: the representation's start memory takes the
new memory's bytes off them. -/
theorem merklePre_congr {wt : Nat} {blk : Nat → List K} {f : Nat} {xs : List K} {d d' : DataMem}
    (h : ∀ q, merkleJ p base units uptr N cut tabs q ∨ FlagsBlk p d q → d.get? q = d'.get? q)
    (hp : MerklePre cx p base uptr N cut Arena Free wt blk f xs d) :
    MerklePre cx p base uptr N cut Arena Free wt blk f xs d' := by
  obtain ⟨hxs, d0, x, hR, h1, h2⟩ := hp
  obtain ⟨hm, hout, hptr, hfl, hloc, hrun⟩ := hR
  have hm' : RepMem base uptr N cut d0 d x.1 := hm
  have hout' : ∀ q, ¬ InBuilder base uptr N cut q → ¬ Arena q → ¬ Free q → ¬ PtrWord p q →
      d.get? q = Out cx p d0 x.2 q := hout
  have hptr' : ∀ i < 8, (d.get? (p + BitVec.ofNat 64 (mbFlagsPtr + i))).isSome := hptr
  have hfl' : OnceDone p d → NoWrap (flagsPtr p d) (flagsLen p d) ∧
      (∀ i < flagsLen p d, Arena (flagsPtr p d + BitVec.ofNat 64 i)) ∧
      ∀ i < flagsLen p d, d.get? (flagsPtr p d + BitVec.ofNat 64 i) = OutFlags x.2 i := hfl
  let S : BitVec 64 → Prop := fun q ↦ ¬ (merkleJ p base units uptr N cut tabs q ∨ FlagsBlk p d q)
  have hS : ∀ q, merkleJ p base units uptr N cut tabs q ∨ FlagsBlk p d q → (patch d0 d' S).get? q = d0.get? q :=
    fun q hq ↦ by rw [get?_patch, ite_eq_right (show ¬ S q from not_not_intro hq)]
  have hh : ∀ i < mbBytes, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) :=
    fun i hi ↦ (h _ (.inl (merkleJ_hdr ⟨i, hi, rfl⟩))).symm
  obtain ⟨o1, p1, l1, -, -⟩ := hdr_words (cx := cx) (Arena := Arena) hh
  refine ⟨hxs, patch d0 d' S, x, ⟨⟨hm.numLeaves_eq, hm.cut_eq, ?_, ?_⟩, ?_, ?_, ?_, hloc, hrun⟩, h1, h2⟩
  · intro j i hin k hk
    dsimp only
    have hb : merkleJ p base units uptr N cut tabs (nodeAddr base N cut j i + BitVec.ofNat 64 k) :=
      merkleJ_builder (.inl ⟨j, i, hin, inRange_add hk⟩)
    rw [← h _ (.inl hb), hm'.nodes_eq j i hin k hk, hS _ (.inl hb)]
  · intro j u hin k hk
    dsimp only
    rw [← h _ (.inl (merkleJ_builder (.inr ⟨j, u, hin, inRange_add hk⟩)))]
    exact hm'.units_eq j u hin k hk
  · intro q h1' h2' h3' h4'
    dsimp only
    by_cases hq : merkleJ p base units uptr N cut tabs q ∨ FlagsBlk p d q
    · rw [← h q hq, hout' q h1' h2' h3' h4']
      unfold Out
      rw [hS q hq]
    · rw [out_off_F (fun hf ↦ hq (.inl (.inr (.inr hf)))) x.2, get?_patch, ite_eq_left (show S q from hq)]
  · intro i hi
    dsimp only
    rw [← h _ (.inl (merkleJ_ptr hi))]; exact hptr' i hi
  · intro ho
    dsimp only at ho ⊢
    obtain ⟨hnw, har, hby⟩ := hfl' (o1.mp ho)
    rw [p1, l1]
    exact ⟨hnw, har, fun i hi ↦ by rw [← h _ (.inr ⟨o1.mp ho, inRange_add hi⟩)]; exact hby i hi⟩

/-! ## The job composes -/

/-- **`MerkleSame` survives one write of both sides** off the builder's header and the flags' blocks: the header
words, so the flags' address, count and `Once`, are kept, and with them the flags' blocks' bytes. -/
theorem _root_.ProverAsm.Runtime.MerkleSame.writeOff {R : BitVec 64 → Prop} {d e d' e' : DataMem} (h : MerkleSame p Arena Free d e)
    (hd : SameOutside d d' R) (he : SameOutside e e' R) (hag : ∀ q, R q → d'.get? q = e'.get? q)
    (hhdr : ∀ i < mbBytes, ¬ R (p + BitVec.ofNat 64 i)) (hfd : ∀ q, FlagsBlk p d q → ¬ R q)
    (hfe : ∀ q, FlagsBlk p e q → ¬ R q) : MerkleSame p Arena Free d' e' := by
  have wd : ∀ {o n : Nat}, o + n ≤ mbBytes →
      wordOf d' (p + BitVec.ofNat 64 o) n = wordOf d (p + BitVec.ofNat 64 o) n := fun ho ↦
    wordOf_congr fun i hi ↦ by rw [add_ofNat_add]; exact hd _ (hhdr _ (by omega))
  have we : ∀ {o n : Nat}, o + n ≤ mbBytes →
      wordOf e' (p + BitVec.ofNat 64 o) n = wordOf e (p + BitVec.ofNat 64 o) n := fun ho ↦
    wordOf_congr fun i hi ↦ by rw [add_ofNat_add]; exact he _ (hhdr _ (by omega))
  have od : OnceDone p d' ↔ OnceDone p d := by
    simp only [OnceDone]; rw [wd (o := mbOnce) (n := 4) (by decide)]
  have pd : flagsPtr p d' = flagsPtr p d := by
    simp only [flagsPtr]; rw [wd (o := mbFlagsPtr) (n := 8) (by decide)]
  have pe : flagsPtr p e' = flagsPtr p e := by
    simp only [flagsPtr]; rw [we (o := mbFlagsPtr) (n := 8) (by decide)]
  have ld : flagsLen p d' = flagsLen p d := by
    simp only [flagsLen]; rw [wd (o := mbFlagsLen) (n := 8) (by decide)]
  have le : flagsLen p e' = flagsLen p e := by
    simp only [flagsLen]; rw [we (o := mbFlagsLen) (n := 8) (by decide)]
  have fin : ∀ {x : DataMem} {i : Nat}, i < flagsLen p x →
      InRange (flagsPtr p x) (flagsLen p x) (flagsPtr p x + BitVec.ofNat 64 i) := fun hi ↦ inRange_add hi
  refine ⟨fun q h1 h2 h3 ↦ ?_, fun i hi hp ↦ ?_, fun i hi ↦ ?_, fun ho i hi ↦ ?_, fun ho ↦ ?_, fun ho hn ↦ ?_⟩
  · by_cases hR : R q
    · exact hag q hR
    · rw [hd q hR, he q hR]; exact h.outside q h1 h2 h3
  · rw [hd _ (hhdr i hi), he _ (hhdr i hi)]; exact h.header i hi hp
  · have hb : mbFlagsPtr + i < mbBytes := by simp only [mbFlagsPtr, mbBytes]; omega
    rw [hd _ (hhdr _ hb), he _ (hhdr _ hb)]
    exact h.ptrMapped i hi
  · have ho0 := od.mp ho
    rw [ld] at hi
    have hie : i < flagsLen p e := by rw [← h.len_eq]; exact hi
    rw [pd, pe, hd _ (hfd _ ⟨ho0, fin hi⟩), he _ (hfe _ ⟨h.once_iff.mp ho0, fin hie⟩)]
    exact h.flags ho0 i hi
  · simp only [FlagsIn, pd, pe, ld, le]
    exact h.flagsIn (od.mp ho)
  · rw [pd, pe]
    exact h.ptrKept (od.mp ho) fun hin ↦ hn (by simpa only [FlagsIn, pd, ld] using hin)

/-- **The Merkle sink's model composes** (`SinkJob.Composes`), for a builder laid out as the steps need
(`Layout`), its nodes and counters off the scratch cells `Free`, the model's flags placed at `a`, `G0` bytes of
`Arena` that do not wrap around: its bytes the builder's own memory and the header words the claims write
(`merkleJ`), its heap the flags' block once allocated (`merkleHeap`), and the bytes it allocates the `G0` at
`a`, inside `Arena`, the job's `Fresh`. -/
theorem merkle_composes (hL : Layout p base uptr N cut Arena Free)
    (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (wt : Nat) (blk : Nat → List K) :
    (merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a)
      (MerklePre cx p base uptr N cut Arena Free wt blk)).Composes (merkleJ p base units uptr N cut tabs)
      (merkleHeap p) := by
  have hhdr : ∀ {d d' : DataMem}, AgreeJH (merkleJ p base units uptr N cut tabs) (merkleHeap p) d d' →
      ∀ i < mbBytes, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) :=
    fun h i hi ↦ (h _ (.inl (merkleJ_hdr ⟨i, hi, rfl⟩))).symm
  have hfl : ∀ {d d' : DataMem}, AgreeJH (merkleJ p base units uptr N cut tabs) (merkleHeap p) d d' →
      ∀ q, FlagsBlk p d q → d.get? q = d'.get? q :=
    fun h q hq ↦ h q (.inr (heapAt_merkleHeap.mpr hq))
  exact {
    refl := MerkleSame.refl
    symm := fun _ _ h ↦ h.symm
    writes := fun f _ d q hq ↦ eff_footB hL hfa.2 0 (blockClaim (f / 2 ^ cx.sh.b)) d q fun h ↦ hq
      (h.elim (fun h ↦ .inl (.inr h)) fun h ↦ h.elim (fun h ↦ .inl (merkleJ_builder h))
        fun h ↦ .inr (heapAt_merkleHeap.mpr h))
    heap := fun f _ d q hq ↦ by
      rcases eff_flagsBlk_cases hL hfa.2 0 (blockClaim (f / 2 ^ cx.sh.b)) d (heapAt_merkleHeap.mp hq)
        with h | ⟨i, hi, rfl⟩
      · exact .inl (heapAt_merkleHeap.mpr h)
      · exact .inr (hfa.2 i hi)
    mapped := fun d q hi hq ↦ by
      rcases hq with hq | hq
      · exact (hi.1 q hq).2.2.2
      · by_cases hp : PtrWord p q
        · rw [eq_add_of_inRange hp, add_ofNat_add]
          exact hi.2.2.1 _ hp
        · obtain ⟨i, hi', rfl⟩ := hdr_of_hdrW' hq
          exact (hi.1 _ (.inl ⟨inRange_add hi', hp⟩)).2.2.2
    inv := fun d d' h hi ↦ merkleInv_congr (fun q hq ↦ h q (.inl hq)) hi
    invSame := merkle_invSame base units uptr N cut lh tabs
    notDone := fun d d' h f hn hd ↦ hn ((merkleDone_congr f (hhdr h) (hfl h)).mpr hd)
    notDoneSame := fun _ _ h f hn hd ↦ hn ((h.done_iff f).mpr hd)
    fits := fun d d' h k f n hf ↦ (merkleFits_congr k f n (hhdr h)).mpr hf
    fitsSame := fun _ _ h k f n hf ↦ (h.fits_iff k f n).mp hf
    pre := fun d d' h f xs hp ↦ merklePre_congr (fun q hq ↦ h q (hq.imp id heapAt_merkleHeap.mpr)) hp
    preSame := fun _ _ h f xs hp ↦ merklePre_same hL hF h hp
    sameWrite := fun R d e d' e' h hd he hag hR ↦ h.writeOff hd he hag
      (fun i hi hr ↦ (hR _ hr).1 (merkleJ_hdr ⟨i, hi, rfl⟩))
      (fun q hq hr ↦ (hR q hr).2.1 (heapAt_merkleHeap.mpr hq))
      (fun q hq hr ↦ (hR q hr).2.2 (heapAt_merkleHeap.mpr hq))
    step := fun G Fr f xs m e m' hp hG hFr h1 h2 ↦
      merkle_step hL hF hfa (J := merkleJ p base units uptr N cut tabs) (fun q hq ↦ merkleJ_hdr hq)
        (fun q hq ↦ merkleJ_builder hq) G Fr 0 (blockClaim (f / 2 ^ cx.sh.b)) m e m' (flagsIn_of_pre hp)
        (fun q hg ↦ ⟨(hG q hg).1, fun hb ↦ (hG q hg).2 (heapAt_merkleHeap.mpr hb)⟩)
        (fun q hf ↦ ⟨(hFr q hf).1, fun hb ↦ (hFr q hf).2 (heapAt_merkleHeap.mpr hb)⟩) h1 h2 }

end

end

#guard_axioms ProverAsm.Contract.Commit.Merkle.merkle_composes

end ProverAsm.Contract.Commit.Merkle
