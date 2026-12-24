module

public import ProverAsm.Runtime.MerkleInst.Foot

/-!
# A claim's effect respects the site's `Same` and agreement, on any memory

The pool's contract takes, of the claims' effects on every memory (not only on the memories the
representation reaches): that the site's renaming of the flags' block is a congruence (`UpToBlocks`'s
`congr`), that what a claim writes depends only on the bytes it may read (`ConfinedB`'s second clause),
and that it does not depend on the workers' scratch cells (`FreeFrame`'s `eff`). The flags placed at one
address `a` of `Arena` (`fa` constant):

- `eff_same`: `MerkleSame` memories, the same claim's effects are `MerkleSame`;
- `eff_agree`: memories that agree on a set `X` holding the header, the nodes and counters and `Arena`, the
  claim's effects agree on `X`.

A claim's step reads the header, a counter, and a flag only when the flags are `G0` bytes of `Arena`
(`Good`); with flags allocated that are not (`¬ Good`), every claim skips every task (`eff_bad`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder LeanVM.Parameters
  LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash ProverAsm.Statement.Commit.X64

@[expose] public section

namespace MerkleInst

open Classical

/-- A byte of the builder's header. -/
def Hdr (p q : BitVec 64) : Prop := ∃ i < mbBytes, q = p + BitVec.ofNat 64 i

/-- **The flags, once allocated, are `G0` bytes of `Arena`**: the claims read and write a flag only then. -/
def Good (cx : Ctx) (p : BitVec 64) (Arena : BitVec 64 → Prop) (d : DataMem) : Prop :=
  OnceDone p d → FlagsIn p Arena d ∧ flagsLen p d = cx.G0

section Congr

variable {cx : Ctx} {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
  {Arena Free : BitVec 64 → Prop} {a : BitVec 64}

/-- A byte the `n` bytes from header offset `o` hold, `o + n ≤ mbBytes`, is a header byte. -/
theorem hdr_of_sub {q : BitVec 64} {o n : Nat} (hon : o + n ≤ mbBytes)
    (h : (q - (p + BitVec.ofNat 64 o)).toNat < n) : Hdr p q :=
  ⟨_, by omega, eq_hdr h⟩

theorem hdr_of_ptrWord {q : BitVec 64} (h : PtrWord p q) : Hdr p q :=
  hdr_of_sub (o := mbFlagsPtr) (n := 8) (by decide) h

/-- Memory that agrees on the header has the same `Once`, flags' pointer and count, and `Good`. -/
theorem hdr_words {d d' : DataMem}
    (h : ∀ i < mbBytes, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    (OnceDone p d' ↔ OnceDone p d) ∧ flagsPtr p d' = flagsPtr p d ∧ flagsLen p d' = flagsLen p d ∧
      (FlagsIn p Arena d' ↔ FlagsIn p Arena d) ∧ (Good cx p Arena d' ↔ Good cx p Arena d) := by
  have hw : ∀ o n, o + n ≤ mbBytes → wordOf d' (p + BitVec.ofNat 64 o) n = wordOf d (p + BitVec.ofNat 64 o) n :=
    fun o n ho ↦ wordOf_congr fun i hi ↦ by rw [add_ofNat_add]; exact h _ (by omega)
  have e1 : OnceDone p d' ↔ OnceDone p d := by unfold OnceDone; rw [hw mbOnce 4 (by decide)]
  have e2 : flagsPtr p d' = flagsPtr p d := by unfold flagsPtr; rw [hw mbFlagsPtr 8 (by decide)]
  have e3 : flagsLen p d' = flagsLen p d := hw mbFlagsLen 8 (by decide)
  have e4 : FlagsIn p Arena d' ↔ FlagsIn p Arena d := by unfold FlagsIn; rw [e2, e3]
  exact ⟨e1, e2, e3, e4, by unfold Good; rw [e1, e4, e3]⟩

/-- Writing bytes off a set `X` of addresses: the header kept when `X` holds no header byte. -/
theorem write_hdr {d : DataMem} {b : BitVec 64} {f : Nat → UInt8} {n : Nat} (hn : n ≤ 2 ^ 64)
    (hw : ∀ q, InRange b n q → ¬ Hdr p q) :
    ∀ i < mbBytes, (writeBytes d b f n).get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) :=
  fun i hi ↦ by
    rw [get?_writeBytes _ _ _ _ n hn]
    exact ite_eq_right fun h ↦ hw _ h ⟨i, hi, rfl⟩

/-! ## The renaming -/

/-- **Identical writes off `Arena` and the header keep the renaming**, the flags in `Arena`. -/
theorem _root_.ProverAsm.Runtime.MerkleSame.write {d d' : DataMem} (h : MerkleSame p Arena Free d d') (hg : Good cx p Arena d)
    {b : BitVec 64} {f : Nat → UInt8} {n : Nat} (hn : n ≤ 2 ^ 64)
    (hw : ∀ q, InRange b n q → ¬ Arena q ∧ ¬ Hdr p q) :
    MerkleSame p Arena Free (writeBytes d b f n) (writeBytes d' b f n) := by
  have hh := write_hdr (d := d) (f := f) hn fun q hq ↦ (hw q hq).2
  have hh' := write_hdr (d := d') (f := f) hn fun q hq ↦ (hw q hq).2
  obtain ⟨o1, p1, l1, -, -⟩ := hdr_words (cx := cx) (Arena := Arena) hh
  obtain ⟨o1', p1', l1', -, -⟩ := hdr_words (cx := cx) (Arena := Arena) hh'
  have hget : ∀ (e : DataMem) q, ¬ InRange b n q → (writeBytes e b f n).get? q = e.get? q := fun e q hq ↦ by
    rw [get?_writeBytes _ _ _ _ n hn]; exact ite_eq_right hq
  refine ⟨fun q h1 h2 h3 ↦ ?_, fun i hi hp ↦ by rw [hh i hi, hh' i hi]; exact h.header i hi hp,
    fun i hi ↦ by rw [hh _ (by unfold mbFlagsPtr mbBytes; omega), hh' _ (by unfold mbFlagsPtr mbBytes; omega)]
                  exact h.ptrMapped i hi, fun ho i hi ↦ ?_, fun ho ↦ ?_, fun ho hn ↦ ?_⟩
  · by_cases hq : InRange b n q
    · have hq' : (q - b).toNat < n := hq
      rw [get?_writeBytes _ _ _ _ n hn, get?_writeBytes _ _ _ _ n hn, ite_eq_left hq', ite_eq_left hq']
    · rw [hget _ _ hq, hget _ _ hq]; exact h.outside q h1 h2 h3
  · rw [o1] at ho
    rw [l1] at hi
    have hin := (hg ho).1
    have hin' := (h.flagsIn ho).mp hin
    have hl : flagsLen p d' = flagsLen p d := h.len_eq.symm
    rw [p1, p1', hget _ _ fun hq ↦ (hw _ hq).1 (hin.2 i hi),
      hget _ _ fun hq ↦ (hw _ hq).1 (hin'.2 i (by rw [hl]; exact hi))]
    exact h.flags ho i hi
  · rw [o1] at ho
    rw [(hdr_words (cx := cx) (Arena := Arena) hh).2.2.2.1, (hdr_words (cx := cx) (Arena := Arena) hh').2.2.2.1]
    exact h.flagsIn ho
  · rw [o1] at ho
    exact absurd ((hdr_words (cx := cx) (Arena := Arena) hh).2.2.2.1.mpr (hg ho).1) hn

/-- `MerkleSame` memories, one `Good`, the other is. -/
theorem _root_.ProverAsm.Runtime.MerkleSame.good {d d' : DataMem} (h : MerkleSame p Arena Free d d') (hg : Good cx p Arena d) :
    Good cx p Arena d' := fun ho ↦ by
  have ho' := h.once_iff.mpr ho
  exact ⟨(h.flagsIn ho').mp (hg ho').1, by rw [← h.len_eq]; exact (hg ho').2⟩

theorem _root_.ProverAsm.Runtime.MerkleSame.good_iff {d d' : DataMem} (h : MerkleSame p Arena Free d d') :
    Good cx p Arena d ↔ Good cx p Arena d' := ⟨h.good, h.symm.good⟩

/-- A node or counter is off `Arena` and the header. -/
theorem builder_off (hL : Layout p base uptr N cut Arena Free) {q : BitVec 64}
    (hq : InBuilder base uptr N cut q) : ¬ Arena q ∧ ¬ Hdr p q :=
  ⟨fun h ↦ hL.arena q h hq, fun ⟨i, hi, e⟩ ↦ (hL.hdr i hi).1 (e ▸ hq)⟩

theorem putNodes_same (hL : Layout p base uptr N cut Arena Free) :
    ∀ (l : List (Nat × Nat)) {d d' : DataMem}, MerkleSame p Arena Free d d' → Good cx p Arena d →
      MerkleSame p Arena Free (putNodes cx base N cut d l) (putNodes cx base N cut d' l) ∧
        Good cx p Arena (putNodes cx base N cut d l)
  | [], _, _, h, hg => ⟨h, hg⟩
  | x :: l, d, d', h, hg => by
    rw [putNodes_cons, putNodes_cons]
    have hx : MerkleSame p Arena Free (putNode cx base N cut d x) (putNode cx base N cut d' x) ∧
        Good cx p Arena (putNode cx base N cut d x) := by
      unfold putNode
      split
      · rename_i hin
        have hw : ∀ q, InRange (nodeAddr base N cut x.1 x.2) 32 q → ¬ Arena q ∧ ¬ Hdr p q :=
          fun q hq ↦ builder_off hL (.inl ⟨x.1, x.2, hin, hq⟩)
        exact ⟨h.write hg (by decide) hw, ((hdr_words (cx := cx) (Arena := Arena)
          (write_hdr (d := d) (f := nodeByte cx x.1 x.2) (by decide) fun q hq ↦ (hw q hq).2)).2.2.2.2).mpr hg⟩
      · exact ⟨h, hg⟩
    exact putNodes_same hL l hx.1 hx.2

/-- **An absorb's step respects the renaming**: the same place after, `MerkleSame` memories. -/
theorem memStep_same (hL : Layout p base uptr N cut Arena Free)
    (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q) (pc : AbsorbPc) {d d' : DataMem}
    (h : MerkleSame p Arena Free d d') (hg : Good cx p Arena d) :
    (memStep cx base uptr N cut pc d).2 = (memStep cx base uptr N cut pc d').2 ∧
      MerkleSame p Arena Free (memStep cx base uptr N cut pc d).1 (memStep cx base uptr N cut pc d').1 ∧
        Good cx p Arena (memStep cx base uptr N cut pc d).1 := by
  match pc with
  | .start _ _ => exact ⟨rfl, h, hg⟩
  | .claimed _ _ => exact ⟨rfl, putNodes_same hL _ h hg⟩
  | .node 0 _ _ _ => exact ⟨rfl, h, hg⟩
  | .node (_ + 1) _ _ _ => exact ⟨rfl, putNodes_same hL _ h hg⟩
  | .arrive fuel level first n =>
    by_cases hin : InUnits N level (first / min unitNodes (N >>> level))
    · have hb : ∀ k < 8, InBuilder base uptr N cut
          (unitAddr uptr level (first / min unitNodes (N >>> level)) + BitVec.ofNat 64 k) :=
        fun k hk ↦ .inr ⟨_, _, hin, inRange_add hk⟩
      have hword : wordOf d (unitAddr uptr level (first / min unitNodes (N >>> level))) 8 =
          wordOf d' (unitAddr uptr level (first / min unitNodes (N >>> level))) 8 :=
        wordOf_congr fun k hk ↦ h.outside _ (builder_off hL (hb k hk)).1 (hF _ (hb k hk))
          fun hp ↦ (builder_off hL (hb k hk)).2 (hdr_of_ptrWord hp)
      have hw : ∀ q, InRange (unitAddr uptr level (first / min unitNodes (N >>> level))) 8 q →
          ¬ Arena q ∧ ¬ Hdr p q := fun q hq ↦ builder_off hL (.inr ⟨_, _, hin, hq⟩)
      simp only [memStep, hin, true_and, ↓reduceIte, hword]
      exact ⟨h.write hg (by decide) hw, ((hdr_words (cx := cx) (Arena := Arena)
        (write_hdr (d := d) (by decide) fun q hq ↦ (hw q hq).2)).2.2.2.2).mpr hg⟩
    · simp only [memStep, hin, false_and, ↓reduceIte, true_and]
      exact ⟨h, hg⟩
  | .done => exact ⟨rfl, h, hg⟩

/-- `Skip` reads the same in `MerkleSame` memories. -/
theorem skip_iff {d d' : DataMem} (h : MerkleSame p Arena Free d d') (t : Nat) :
    Skip cx p Arena d t ↔ Skip cx p Arena d' t := by
  unfold Skip
  by_cases hG : cx.G0 ≤ t
  · simp [hG]
  by_cases ho : OnceDone p d
  · have ho' := h.once_iff.mp ho
    have hl := h.len_eq
    have hi := h.flagsIn ho
    by_cases hgd : FlagsIn p Arena d ∧ flagsLen p d = cx.G0
    · have hgd' : FlagsIn p Arena d' ∧ flagsLen p d' = cx.G0 := ⟨hi.mp hgd.1, by rw [← hl]; exact hgd.2⟩
      have hb : flagByte p d t = flagByte p d' t := by
        unfold flagByte; rw [h.flags ho t (by rw [hgd.2]; omega)]
      simp [hG, ho, ho', hgd, hgd', hb]
    · have hgd' : ¬ (FlagsIn p Arena d' ∧ flagsLen p d' = cx.G0) := fun h' ↦
        hgd ⟨hi.mpr h'.1, by rw [hl]; exact h'.2⟩
      simp [hG, ho, ho', hgd, hgd']
  · have ho' : ¬ OnceDone p d' := fun h' ↦ ho (h.once_iff.mpr h')
    simp [hG, ho, ho']

/-- **The flag's `xchg` respects the renaming**, the flags `G0` bytes of `Arena` in both. -/
theorem setFlag_same (hL : Layout p base uptr N cut Arena Free) {d d' : DataMem}
    (h : MerkleSame p Arena Free d d') (ho : OnceDone p d) (hg : FlagsIn p Arena d ∧ flagsLen p d = cx.G0)
    {t : Nat} (ht : t < cx.G0) :
    MerkleSame p Arena Free (setFlag p d t) (setFlag p d' t) ∧ Good cx p Arena (setFlag p d t) := by
  have ho' := h.once_iff.mp ho
  have hg' : FlagsIn p Arena d' ∧ flagsLen p d' = cx.G0 :=
    ⟨(h.flagsIn ho).mp hg.1, by rw [← h.len_eq]; exact hg.2⟩
  have ha : Arena (flagsPtr p d + BitVec.ofNat 64 t) := hg.1.2 t (by rw [hg.2]; exact ht)
  have ha' : Arena (flagsPtr p d' + BitVec.ofNat 64 t) := hg'.1.2 t (by rw [hg'.2]; exact ht)
  have hh : ∀ i < mbBytes, (setFlag p d t).get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) :=
    fun i hi ↦ setFlag_hdr hL ha hi
  have hh' : ∀ i < mbBytes, (setFlag p d' t).get? (p + BitVec.ofNat 64 i) = d'.get? (p + BitVec.ofNat 64 i) :=
    fun i hi ↦ setFlag_hdr hL ha' hi
  obtain ⟨o1, p1, l1, i1, g1⟩ := hdr_words (cx := cx) (Arena := Arena) hh
  obtain ⟨o1', p1', l1', i1', -⟩ := hdr_words (cx := cx) (Arena := Arena) hh'
  have hG := G0_le cx
  refine ⟨⟨fun q h1 h2 h3 ↦ ?_, fun i hi hp ↦ by rw [hh i hi, hh' i hi]; exact h.header i hi hp,
    fun i hi ↦ by rw [hh _ (by unfold mbFlagsPtr mbBytes; omega), hh' _ (by unfold mbFlagsPtr mbBytes; omega)]
                  exact h.ptrMapped i hi, fun _ i hi ↦ ?_, fun _ ↦ by rw [i1, i1']; exact h.flagsIn ho,
                  fun _ hn ↦ absurd (i1.mpr hg.1) hn⟩,
    g1.mpr fun _ ↦ hg⟩
  · have hne : ∀ e : DataMem, Arena (flagsPtr p e + BitVec.ofNat 64 t) →
        ¬ (q - (flagsPtr p e + BitVec.ofNat 64 t)).toNat < 1 := fun e he h' ↦ h1 (by rw [eq_of_sub_lt_one h']; exact he)
    rw [setFlag_get, setFlag_get, ite_eq_right (hne d ha), ite_eq_right (hne d' ha')]
    exact h.outside q h1 h2 h3
  · rw [l1, hg.2] at hi
    rw [p1, p1', setFlag_get, setFlag_get]
    by_cases e : i = t
    · subst e; simp
    · have hne := fun (e' : DataMem) (h' : (flagsPtr p e' + BitVec.ofNat 64 i -
          (flagsPtr p e' + BitVec.ofNat 64 t)).toNat < 1) ↦
        e ((off_off_sub (flagsPtr p e') (g := i) (t := t) (by omega) (by omega)).mp h')
      rw [ite_eq_right (hne d), ite_eq_right (hne d')]
      exact h.flags ho i (by rw [hg.2]; exact hi)

/-- **The flags' allocation at `a` respects the renaming**, in memories whose `Once` is not complete. -/
theorem initFlags_same (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) {d d' : DataMem}
    (h : MerkleSame p Arena Free d d') :
    MerkleSame p Arena Free (initFlags cx p (fun _ ↦ a) d) (initFlags cx p (fun _ ↦ a) d') := by
  have hA : ∀ q, (q - a).toNat < cx.G0 → Arena q := fun q hq ↦ by rw [eq_add_of_inRange hq]; exact hfa.2 _ hq
  have hAH : ∀ q, Arena q → ¬ Hdr p q := fun q hq ⟨i, hi, e⟩ ↦ (hL.hdr i hi).2.1 (e ▸ hq)
  have hon := initFlags_once (cx := cx) (p := p) (fa := fun _ ↦ a) d
  have hon' := initFlags_once (cx := cx) (p := p) (fa := fun _ ↦ a) d'
  have hlen := initFlags_len (cx := cx) (p := p) (fa := fun _ ↦ a) d
  have hlen' := initFlags_len (cx := cx) (p := p) (fa := fun _ ↦ a) d'
  have hptr := initFlags_ptr (cx := cx) (p := p) (fa := fun _ ↦ a) d
  have hptr' := initFlags_ptr (cx := cx) (p := p) (fa := fun _ ↦ a) d'
  refine ⟨fun q h1 h2 h3 ↦ ?_, fun i hi hp ↦ ?_, fun i hi ↦ ?_, fun _ i hi ↦ ?_, fun _ ↦ ?_,
    fun _ _ ↦ hptr.trans hptr'.symm⟩
  · rw [initFlags_get, initFlags_get]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rw [ite_eq_right fun hq ↦ h1 (hA q hq), ite_eq_right fun hq ↦ h1 (hA q hq)]
          exact h.outside q h1 h2 h3
  · rw [initFlags_get, initFlags_get]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · have hn : ¬ (p + BitVec.ofNat 64 i - a).toNat < cx.G0 := fun hq ↦ hAH _ (hA _ hq) ⟨i, hi, rfl⟩
          rw [ite_eq_right hn, ite_eq_right hn]
          exact h.header i hi hp
  · rw [initFlags_ptr_mapped d hi, initFlags_ptr_mapped d' hi]
  · rw [hlen] at hi
    have hq : Arena (a + BitVec.ofNat 64 i) := hfa.2 i hi
    have hnh := hAH _ hq
    rw [hptr, hptr', initFlags_get, initFlags_get]
    simp only [show ¬ (a + BitVec.ofNat 64 i - (p + BitVec.ofNat 64 mbOnce)).toNat < 4 from
        fun h' ↦ hnh (hdr_of_sub (by decide) h'),
      show ¬ (a + BitVec.ofNat 64 i - (p + BitVec.ofNat 64 mbFlagsLen)).toNat < 8 from
        fun h' ↦ hnh (hdr_of_sub (by decide) h'),
      show ¬ (a + BitVec.ofNat 64 i - (p + BitVec.ofNat 64 mbFlagsPtr)).toNat < 8 from
        fun h' ↦ hnh (hdr_of_sub (by decide) h'), ↓reduceIte,
      show (a + BitVec.ofNat 64 i - a).toNat < cx.G0 by
        rw [off_sub _ (by have := G0_le cx; omega)]; exact hi]
  · unfold FlagsIn; rw [hptr, hptr', hlen, hlen']

/-- **A claim's step respects the renaming**, the flags placed at `a` in `Arena`: the same claim state
after, `MerkleSame` and `Good` memories. -/
theorem cstep_same (hL : Layout p base uptr N cut Arena Free)
    (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (c : Claim) (t : Nat)
    {d d' : DataMem} (l : MLoc) (h : MerkleSame p Arena Free d d') (hg : Good cx p Arena d) :
    (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d, l)).2 =
        (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d', l)).2 ∧
      MerkleSame p Arena Free (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d, l)).1
        (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d', l)).1 ∧
      Good cx p Arena (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d, l)).1 := by
  unfold cstep
  simp only
  cases hl : l t with
  | some pc =>
    obtain ⟨e, hs, hg'⟩ := memStep_same hL hF pc h hg
    simp only [e, true_and]
    exact ⟨hs, hg'⟩
  | none =>
    simp only
    by_cases hs : Skip cx p Arena d t
    · rw [ite_eq_left hs, ite_eq_left ((skip_iff h t).mp hs)]
      exact ⟨rfl, h, hg⟩
    · rw [ite_eq_right hs, ite_eq_right fun h' ↦ hs ((skip_iff h t).mpr h')]
      have ht : t < cx.G0 := Nat.lt_of_not_le fun h' ↦ hs (.inl h')
      -- the claim: the flags allocated if needed, the flag set
      have hc : MerkleSame p Arena Free (claimMem cx p (fun _ ↦ a) d t) (claimMem cx p (fun _ ↦ a) d' t) ∧
          Good cx p Arena (claimMem cx p (fun _ ↦ a) d t) := by
        unfold claimMem
        by_cases ho : OnceDone p d
        · have ho' := h.once_iff.mp ho
          rw [ite_eq_left ho, ite_eq_left ho']
          exact setFlag_same hL h ho (Classical.byContradiction fun h' ↦ hs (.inr ⟨ho, .inr h'⟩)) ht
        · have ho' : ¬ OnceDone p d' := fun h' ↦ ho (h.once_iff.mpr h')
          rw [ite_eq_right ho, ite_eq_right ho']
          refine setFlag_same hL (initFlags_same hL hfa h) (initFlags_once d) ⟨?_, initFlags_len d⟩ ht
          rw [FlagsIn, initFlags_ptr, initFlags_len]; exact hfa
      obtain ⟨e, hs', hg'⟩ := memStep_same hL hF (.start (t * 2 ^ cx.sh.b) (cx.rows t)) hc.1 hc.2
      simp only [e, true_and]
      exact ⟨hs', hg'⟩

/-- A claim's steps from `MerkleSame` memories, `Good`, with the same claim state. -/
theorem steps_same (hL : Layout p base uptr N cut Arena Free)
    (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (c : Claim) :
    ∀ (ts : List Nat) {d d' : DataMem} (l : MLoc), MerkleSame p Arena Free d d' → Good cx p Arena d →
      (runSteps (ts.map (cstep cx p base uptr N cut Arena (fun _ ↦ a) c)) (d, l)).2 =
          (runSteps (ts.map (cstep cx p base uptr N cut Arena (fun _ ↦ a) c)) (d', l)).2 ∧
        MerkleSame p Arena Free (runSteps (ts.map (cstep cx p base uptr N cut Arena (fun _ ↦ a) c)) (d, l)).1
          (runSteps (ts.map (cstep cx p base uptr N cut Arena (fun _ ↦ a) c)) (d', l)).1
  | [], _, _, _, h, _ => ⟨rfl, h⟩
  | t :: ts, d, d', l, h, hg => by
    obtain ⟨e, hs, hg'⟩ := cstep_same hL hF hfa c t l h hg
    simp only [List.map_cons, runSteps]
    have hp : cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d', l) =
        ((cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d', l)).1,
          (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d, l)).2) := by rw [e]
    rw [hp]
    exact steps_same hL hF hfa c ts _ hs hg'

/-- **With flags allocated that are not `G0` bytes of `Arena`, a claim does nothing**: each of its
tasks skips. -/
theorem steps_bad {d : DataMem} (hb : ¬ Good cx p Arena d) {fa : DataMem → BitVec 64} (c : Claim) :
    ∀ ts : List Nat, runSteps (ts.map (cstep cx p base uptr N cut Arena fa c)) (d, fun _ ↦ none) =
      (d, fun _ ↦ none)
  | [] => rfl
  | t :: ts => by
    have hs : Skip cx p Arena d t := by
      unfold Good at hb
      obtain ⟨ho, hn⟩ := Classical.not_imp.mp hb
      exact .inr ⟨ho, .inr hn⟩
    have e : cstep cx p base uptr N cut Arena fa c t (d, fun _ ↦ none) = (d, fun _ ↦ none) := by
      unfold cstep; simp only; rw [ite_eq_left hs]
    simp only [List.map_cons, runSteps, e]
    exact steps_bad hb c ts

/-- **A claim's effect respects the renaming** (`UpToBlocks`'s `congr`), on any memory, the flags placed at
`a` in `Arena`. -/
theorem eff_same (hL : Layout p base uptr N cut Arena Free)
    (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (first : Nat) (c : Claim)
    {d d' : DataMem} (h : MerkleSame p Arena Free d d') :
    MerkleSame p Arena Free
      (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first c) (d, l0 c)).1
      (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first c) (d', l0 c)).1 := by
  by_cases hg : Good cx p Arena d
  · exact (steps_same hL hF hfa c (claimLabels first c) (l0 c) h hg).2
  · have hg' : ¬ Good cx p Arena d' := fun h' ↦ hg (h.symm.good h')
    show MerkleSame p Arena Free
      (runSteps ((claimLabels first c).map (cstep cx p base uptr N cut Arena (fun _ ↦ a) c)) (d, fun _ ↦ none)).1
      (runSteps ((claimLabels first c).map (cstep cx p base uptr N cut Arena (fun _ ↦ a) c)) (d', fun _ ↦ none)).1
    rw [steps_bad hg c, steps_bad hg' c]
    exact h

/-! ## Agreement -/

/-- Identical writes keep agreement on any set. -/
theorem write_agree {X : BitVec 64 → Prop} {d d' : DataMem} (h : ∀ q, X q → d.get? q = d'.get? q)
    {b : BitVec 64} {f : Nat → UInt8} {n : Nat} (hn : n ≤ 2 ^ 64) :
    ∀ q, X q → (writeBytes d b f n).get? q = (writeBytes d' b f n).get? q := fun q hq ↦ by
  rw [get?_writeBytes _ _ _ _ n hn, get?_writeBytes _ _ _ _ n hn]
  split
  · rfl
  · exact h q hq

variable {X : BitVec 64 → Prop}

theorem putNodes_agree : ∀ (l : List (Nat × Nat)) {d d' : DataMem}, (∀ q, X q → d.get? q = d'.get? q) →
    ∀ q, X q → (putNodes cx base N cut d l).get? q = (putNodes cx base N cut d' l).get? q
  | [], _, _, h => h
  | x :: l, d, d', h => by
    rw [putNodes_cons, putNodes_cons]
    refine putNodes_agree l ?_
    unfold putNode
    split
    · exact write_agree h (by decide)
    · exact h

/-- **An absorb's step, on memories that agree on `X` (holding the nodes and counters), the same place
after and memories that agree on `X`.** -/
theorem memStep_agree (hXb : ∀ q, InBuilder base uptr N cut q → X q) (pc : AbsorbPc) {d d' : DataMem}
    (h : ∀ q, X q → d.get? q = d'.get? q) :
    (memStep cx base uptr N cut pc d).2 = (memStep cx base uptr N cut pc d').2 ∧
      ∀ q, X q → (memStep cx base uptr N cut pc d).1.get? q = (memStep cx base uptr N cut pc d').1.get? q := by
  match pc with
  | .start _ _ => exact ⟨rfl, h⟩
  | .claimed _ _ => exact ⟨rfl, putNodes_agree _ h⟩
  | .node 0 _ _ _ => exact ⟨rfl, h⟩
  | .node (_ + 1) _ _ _ => exact ⟨rfl, putNodes_agree _ h⟩
  | .arrive fuel level first n =>
    by_cases hin : InUnits N level (first / min unitNodes (N >>> level))
    · have hword : wordOf d (unitAddr uptr level (first / min unitNodes (N >>> level))) 8 =
          wordOf d' (unitAddr uptr level (first / min unitNodes (N >>> level))) 8 :=
        wordOf_congr fun k hk ↦ h _ (hXb _ (.inr ⟨_, _, hin, inRange_add hk⟩))
      simp only [memStep, hin, true_and, ↓reduceIte, hword]
      exact write_agree h (by decide)
    · simp only [memStep, hin, false_and, ↓reduceIte, true_and]
      exact h
  | .done => exact ⟨rfl, h⟩

/-- **A claim's step, on memories that agree on `X` (holding the header, the nodes and counters and
`Arena`), the same claim state after and memories that agree on `X`**, the flags placed at `a`. -/
theorem cstep_agree (hXh : ∀ q, Hdr p q → X q) (hXb : ∀ q, InBuilder base uptr N cut q → X q)
    (hXa : ∀ q, Arena q → X q) (c : Claim) (t : Nat) {d d' : DataMem} (l : MLoc)
    (h : ∀ q, X q → d.get? q = d'.get? q) :
    (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d, l)).2 =
        (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d', l)).2 ∧
      ∀ q, X q → (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d, l)).1.get? q =
        (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d', l)).1.get? q := by
  have hhdr : ∀ i < mbBytes, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) :=
    fun i hi ↦ (h _ (hXh _ ⟨i, hi, rfl⟩)).symm
  obtain ⟨o1, p1, l1, i1, -⟩ := hdr_words (cx := cx) (Arena := Arena) hhdr
  unfold cstep
  simp only
  cases hl : l t with
  | some pc =>
    obtain ⟨e, hs⟩ := memStep_agree (cx := cx) (base := base) (uptr := uptr) (N := N) (cut := cut) hXb pc h
    simp only [e, true_and]
    exact hs
  | none =>
    simp only
    have hskip : Skip cx p Arena d t ↔ Skip cx p Arena d' t := by
      unfold Skip
      by_cases hgd : FlagsIn p Arena d ∧ flagsLen p d = cx.G0
      · by_cases hG : cx.G0 ≤ t
        · simp [hG]
        · have hb : flagByte p d t = flagByte p d' t := by
            unfold flagByte
            rw [h _ (hXa _ (hgd.1.2 t (by rw [hgd.2]; omega))), p1]
          rw [o1, i1, l1, hb]
      · rw [o1, i1, l1]; simp [hgd]
    by_cases hs : Skip cx p Arena d t
    · rw [ite_eq_left hs, ite_eq_left (hskip.mp hs)]
      exact ⟨rfl, h⟩
    · rw [ite_eq_right hs, ite_eq_right fun h' ↦ hs (hskip.mpr h')]
      have hc : ∀ q, X q → (claimMem cx p (fun _ ↦ a) d t).get? q = (claimMem cx p (fun _ ↦ a) d' t).get? q := by
        have hpre : ∀ q, X q → (preClaim cx p (fun _ ↦ a) d).get? q = (preClaim cx p (fun _ ↦ a) d').get? q := by
          unfold preClaim
          by_cases ho : OnceDone p d
          · rw [ite_eq_left ho, ite_eq_left (o1.mpr ho)]; exact h
          · rw [ite_eq_right ho, ite_eq_right fun h' ↦ ho (o1.mp h')]
            unfold initFlags
            exact write_agree (write_agree (write_agree (write_agree h
              (Nat.le_trans (G0_le cx) (by decide))) (by decide)) (by decide)) (by decide)
        have hph : ∀ i < mbBytes, (preClaim cx p (fun _ ↦ a) d').get? (p + BitVec.ofNat 64 i) =
            (preClaim cx p (fun _ ↦ a) d).get? (p + BitVec.ofNat 64 i) :=
          fun i hi ↦ (hpre _ (hXh _ ⟨i, hi, rfl⟩)).symm
        rw [claimMem_eq, claimMem_eq]
        unfold setFlag
        rw [(hdr_words (cx := cx) (Arena := Arena) hph).2.1]
        exact write_agree hpre (by decide)
      obtain ⟨e, hs'⟩ := memStep_agree (cx := cx) (base := base) (uptr := uptr) (N := N) (cut := cut) hXb
        (.start (t * 2 ^ cx.sh.b) (cx.rows t)) hc
      simp only [e, true_and]
      exact hs'

/-- A claim's steps on memories that agree on `X`, with the same claim state. -/
theorem steps_agree (hXh : ∀ q, Hdr p q → X q) (hXb : ∀ q, InBuilder base uptr N cut q → X q)
    (hXa : ∀ q, Arena q → X q) (c : Claim) :
    ∀ (ts : List Nat) {d d' : DataMem} (l : MLoc), (∀ q, X q → d.get? q = d'.get? q) →
      (runSteps (ts.map (cstep cx p base uptr N cut Arena (fun _ ↦ a) c)) (d, l)).2 =
          (runSteps (ts.map (cstep cx p base uptr N cut Arena (fun _ ↦ a) c)) (d', l)).2 ∧
        ∀ q, X q → (runSteps (ts.map (cstep cx p base uptr N cut Arena (fun _ ↦ a) c)) (d, l)).1.get? q =
          (runSteps (ts.map (cstep cx p base uptr N cut Arena (fun _ ↦ a) c)) (d', l)).1.get? q
  | [], _, _, _, h => ⟨rfl, h⟩
  | t :: ts, d, d', l, h => by
    obtain ⟨e, hs⟩ := cstep_agree (cx := cx) (base := base) (uptr := uptr) (N := N) (cut := cut) (a := a)
      hXh hXb hXa c t l h
    simp only [List.map_cons, runSteps]
    have hp : cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d', l) =
        ((cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d', l)).1,
          (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d, l)).2) := by rw [e]
    rw [hp]
    exact steps_agree hXh hXb hXa c ts _ hs

/-- **A claim's effect on memories that agree on `X`** (holding the header, the nodes and counters and
`Arena`) **agrees on `X`** (`ConfinedB`'s and `FreeFrame`'s determinism), the flags placed at `a`. -/
theorem eff_agree (hXh : ∀ q, Hdr p q → X q) (hXb : ∀ q, InBuilder base uptr N cut q → X q)
    (hXa : ∀ q, Arena q → X q) (first : Nat) (c : Claim) {d d' : DataMem}
    (h : ∀ q, X q → d.get? q = d'.get? q) :
    ∀ q, X q → (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first c) (d, l0 c)).1.get? q =
      (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first c) (d', l0 c)).1.get? q :=
  (steps_agree hXh hXb hXa c (claimLabels first c) (l0 c) h).2

end Congr

end MerkleInst

end

#guard_axioms MerkleInst.eff_same
#guard_axioms MerkleInst.eff_agree

end ProverAsm.Runtime
