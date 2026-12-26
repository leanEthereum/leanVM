module

public import ProverAsm.Runtime.Realize

/-! # What the machine's END gives

`Since` is what any run of the dispatch's workers does to the runtime's state and their scratches, from `drain`'s entry
on: a client keeps it in its invariant (`Since.step`, one segment). At the END it gives the runtime's step (`RtStep`),
the bound on the new live blocks (`NewLiveIn`) and the hole (`HoleKept`): `end_runtime`. With a linearizable model it
gives the post of the older contract: `drainPostAnyOrder_of_end`. Nothing here is trusted. -/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- The memory from which blocks can come after `γ` on `d`: the runtime's, the unmapped, the workers' blocks. -/
def Src (T : Nat) (γ : Ghost) (d : DataMem) (q : BitVec 64) : Prop :=
  γ.rt.own q ∨ (d.get? q).isNone ∨ ∃ w < T, InWords (γ.tok w) q

/-- **What the workers did since `γ` on `d`**, `K` the new blocks that no worker holds. -/
structure Since (T : Nat) (γ γ' : Ghost) (K : List (BitVec 64 × Nat)) (d d' : DataMem) : Prop where
  kept : KeptOff (Src T γ d) d d'
  live : ∀ b ∈ γ.rt.live, b ∈ γ'.rt.live ∨ ∃ w < T, b ∈ γ.tok w
  own : ∀ q, γ'.rt.own q → Src T γ d q
  born : ∀ b ∈ γ'.rt.live, b ∉ γ.rt.live → ∀ q, InRange b.1 b.2 q → Src T γ d q
  held : ∀ w < T, ∀ b ∈ γ'.tok w, (∃ v < T, b ∈ γ.tok v) ∨ b ∉ γ.rt.live
  extra : ∀ b ∈ γ'.rt.live, (b ∉ γ.rt.live ∨ ∃ w < T, b ∈ γ.tok w) → b ∈ K ∨ ∃ w < T, b ∈ γ'.tok w
  hole : ∀ p, InHole p → (d.get? p).isNone → (d'.get? p).isNone
  tls : SameThreads γ.rt γ'.rt

theorem Since.refl (T : Nat) (γ : Ghost) (d : DataMem) :
    Since T γ γ [] d d where
  kept := fun _ _ h ↦ h
  live := fun _ h ↦ .inl h
  own := fun _ h ↦ .inl h
  born := fun _ h hn ↦ absurd h hn
  held := fun w hw _ h ↦ .inl ⟨w, hw, h⟩
  extra := fun _ h h' ↦ .inr (h'.resolve_left fun hn ↦ hn h)
  hole := fun _ _ h ↦ h
  tls := ⟨rfl, rfl⟩

/-- Another view of the memory. -/
theorem Since.view {T : Nat} {γ γ' : Ghost} {K : List (BitVec 64 × Nat)} {d e e' : DataMem} (h : Since T γ γ' K d e)
    (he : ∀ q, (e'.get? q).isSome = (e.get? q).isSome) : Since T γ γ' K d e' where
  kept := fun p hp hs ↦ (he p).trans (h.kept p hp hs)
  live := h.live
  own := h.own
  born := h.born
  held := h.held
  extra := h.extra
  hole := fun p hp hn ↦ by
    have := h.hole p hp hn
    rw [← Option.not_isSome] at this ⊢
    rw [he]; exact this
  tls := h.tls

/-- **One segment** of worker `w`: the new blocks that it lets go of are in `K'`. -/
theorem Since.step {T w : Nat} {γ₀ γ γ' : Ghost} {K K' : List (BitVec 64 × Nat)} {d₀ d d' : DataMem}
    (h : Since T γ₀ γ K d₀ d) (hw : w < T) (hl : ∀ v < T, ∀ b ∈ γ.tok v, b ∈ γ.rt.live) (hs : GhostStep w γ γ' d d')
    (hK : ∀ b ∈ K, b ∈ K') (hnew : ∀ b ∈ γ'.rt.live, b ∉ γ.rt.live ∨ b ∈ γ.tok w → b ∈ K' ∨ b ∈ γ'.tok w)
    (hh : ∀ p, InHole p → (d.get? p).isNone → (d'.get? p).isNone) : Since T γ₀ γ' K' d₀ d' := by
  obtain ⟨s1, s2, s3, s4, s5, s6, -, s8⟩ := hs
  have tok : ∀ q, InWords (γ.tok w) q → Src T γ₀ d₀ q := by
    rintro q ⟨b, hb, hq⟩
    rcases h.held w hw b hb with ⟨v, hv, h1⟩ | h1
    · exact .inr (.inr ⟨v, hv, b, h1, hq⟩)
    · exact h.born b (hl w hw b hb) h1 q hq
  have back : ∀ q, (γ.rt.own q ∨ (d.get? q).isNone ∨ InWords (γ.tok w) q) → Src T γ₀ d₀ q := by
    rintro q (h1 | h1 | h1)
    · exact h.own q h1
    · by_cases hq : Src T γ₀ d₀ q
      · exact hq
      · cases e : (d₀.get? q).isSome with
        | false => exact .inr (.inl (by rw [← Option.not_isSome, e]; rfl))
        | true =>
          have := h.kept q hq e
          rw [← Option.not_isSome, this] at h1
          cases h1
    · exact tok q h1
  constructor
  · exact fun p hp hm ↦ s1 p (fun h1 ↦ hp (back p (h1.imp id .inr))) (h.kept p hp hm)
  · intro b hb
    rcases h.live b hb with h1 | h1
    · refine (s3 b h1).imp id fun h2 ↦ ?_
      exact (h.held w hw b h2).resolve_right fun hn ↦ hn hb
    · exact .inr h1
  · exact fun q hq ↦ back q (s4 q hq)
  · intro b hb hn q hq
    by_cases h1 : b ∈ γ.rt.live
    · exact h.born b h1 hn q hq
    · exact back q (s5 b hb h1 q hq)
  · intro v hv b hb
    by_cases e : v = w
    · subst e
      rcases s6 b hb with h1 | h1
      · exact h.held v hv b h1
      · by_cases h2 : b ∈ γ₀.rt.live
        · exact .inl ((h.live b h2).resolve_left h1)
        · exact .inr h2
    · exact h.held v hv b (s2 v e ▸ hb)
  · intro b hb h0
    by_cases h1 : b ∈ γ.rt.live
    · rcases h.extra b h1 h0 with h2 | ⟨v, hv, h2⟩
      · exact .inl (hK b h2)
      · by_cases e : v = w
        · subst e; exact (hnew b hb (.inr h2)).imp id fun h3 ↦ ⟨v, hv, h3⟩
        · exact .inr ⟨v, hv, by rw [s2 v e]; exact h2⟩
    · exact (hnew b hb (.inl h1)).imp id fun h3 ↦ ⟨w, hw, h3⟩
  · exact fun p hp hn ↦ hh p hp (h.hole p hp hn)
  · exact ⟨s8.1.trans h.tls.1, s8.2.trans h.tls.2⟩

theorem apart_off {a b q : BitVec 64} {n k : Nat} (h : Apart a n b k) (ha : NoWrap a n) (hb : NoWrap b k)
    (hq : InRange a n q) : ¬ InRange b k q := by
  unfold Apart at h; unfold NoWrap at ha hb; unfold InRange at hq ⊢
  have := q.isLt; have := a.isLt; have := b.isLt
  simp only [BitVec.toNat_sub] at hq ⊢
  omega

theorem live_apart {l : List (BitVec 64 × Nat)} (h : l.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) :
    ∀ b ∈ l, ∀ b' ∈ l, b ≠ b' → Apart b.1 b.2 b'.1 b'.2 := by
  induction h with
  | nil => intro b hb; simp at hb
  | cons hx _ ih =>
    intro b hb b' hb' hne
    rcases List.mem_cons.1 hb with e | hb <;> rcases List.mem_cons.1 hb' with e' | hb'
    · exact absurd (e.trans e'.symm) hne
    · exact e ▸ hx _ hb'
    · exact e' ▸ (hx _ hb).elim .inr .inl
    · exact ih b hb b' hb' hne

/-- Two live blocks that share a byte are one. -/
theorem live_eq [Kraken.Labels] {rt : Runtime} {T : Nat} {γ : Ghost} {d : DataMem} (h : GhostOk rt T γ d)
    {b b' : BitVec 64 × Nat} (hb : b ∈ γ.rt.live) (hb' : b' ∈ γ.rt.live) {q : BitVec 64} (hq : InRange b.1 b.2 q)
    (hq' : InRange b'.1 b'.2 q) : b = b' :=
  Classical.byContradiction fun hne ↦ apart_off (live_apart h.1.2.1.2.1 b hb b' hb' hne) (h.1.2.1.2.2 b hb).2.1
    (h.1.2.1.2.2 b' hb').2.1 hq hq'

theorem mem_lineTok {line b : BitVec 64 × Nat} : b ∈ lineTok line ↔ b = lineBlock line ∧ 0 < line.2 := by
  unfold lineTok
  split <;> simp_all

theorem line_pos {line : BitVec 64 × Nat} {q : BitVec 64} (h : InRange (lineBlock line).1 (lineBlock line).2 q) :
    0 < line.2 := by
  unfold InRange lineBlock lineBytes at h
  simp only at h
  omega

section
variable [Kraken.Labels] {rt : Runtime} {T off : Nat} {tbs : Nat → BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {m : MachineData} {γ : Ghost} {K : List (BitVec 64 × Nat)} {M : DataMem}
  {g : BitVec 64 → Prop} {d : DataMem}

omit [Kraken.Labels] in
/-- Where blocks come from in a dispatch is what the older contract calls the runtime's memory. -/
theorem src_iff {q : BitVec 64} : Src T ⟨σ, fun w ↦ lineTok (lines w), g⟩ d q ↔ RtMem σ T lines d q := by
  unfold Src RtMem
  refine or_congr_right (or_congr_right ⟨?_, ?_⟩)
  · rintro ⟨w, hw, b, hb, hq⟩
    obtain ⟨rfl, -⟩ := mem_lineTok.1 hb
    exact ⟨w, hw, hq⟩
  · rintro ⟨w, hw, hq⟩
    exact ⟨w, hw, _, mem_lineTok.2 ⟨rfl, line_pos hq⟩, hq⟩

/-- No block of a dispatch comes from a scratch's cell. -/
theorem cell_off (htls : TlsScratch σ T tbs off lines d) {i : Nat} (hi : i < T) {p : BitVec 64}
    (hp : InRange (scratchCell (tbs i) off) scratchCellBytes p) :
    ¬ Src T ⟨σ, fun w ↦ lineTok (lines w), g⟩ d p := by
  obtain ⟨hs, -, hd, h4, -⟩ := htls i hi
  rw [src_iff]
  rintro (h | h | ⟨j, hj, h⟩)
  · exact (h4 p hp).1 h
  · have hm := hs.2.2.2.2.2.2.2.2.1 (p - scratchCell (tbs i) off).toNat hp
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at hm
    rw [← Option.not_isSome, hm] at h
    cases h
  · by_cases e : i = j
    · subst e; exact (h4 p hp).2 h
    · exact hd j hj e p (.inl hp) (.inr h)

/-- No block of a dispatch comes from a thread's words. -/
theorem word_off (htls : TlsScratch σ T tbs off lines d) {i : Nat} (hi : i < T) {p : BitVec 64}
    (hp : ThreadWord tbs i p) :
    ¬ Src T ⟨σ, fun w ↦ lineTok (lines w), g⟩ d p := by
  obtain ⟨n1, n2, -⟩ := (htls i hi).2.2.2.2.2.1 p hp
  rintro (h1 | h1 | ⟨w, hw, b, h1, h2⟩)
  · exact n2 h1
  · rw [← Option.not_isSome, n1] at h1
    cases h1
  · obtain ⟨rfl, h3⟩ := mem_lineTok.1 h1
    exact (htls i hi).2.2.2.2.2.2 p (.inr hp) _ ((htls w hw).2.1 h3) h2

/-- **The runtime at the END**: with every worker at rest, the runtime's step since `drain`'s entry, the new live
blocks (`K` and the scratches' lines), and the hole. -/
theorem end_runtime (htls : TlsScratch σ T tbs off lines m.dmem)
    (h : Since T ⟨σ, fun w ↦ lineTok (lines w), g⟩ γ K m.dmem M) (hg : GhostOk rt T γ M)
    (hr : ∀ w < T, AtRest tbs off γ M w) :
    ∃ lines', (∀ w < T, γ.tok w = lineTok (lines' w)) ∧
      RtStep rt T tbs off σ lines γ.rt lines' m { m with dmem := M } ∧ NewLiveIn σ γ.rt T lines lines' K ∧
      HoleKept m { m with dmem := M } ∧ KeptOff (RtMem σ T lines m.dmem) m.dmem M := by
  have hc : ∀ w, ∃ line, w < T → ScratchAt M (scratchCell (tbs w) off) line ∧ γ.tok w = lineTok line := fun w ↦ by
    by_cases hw : w < T
    · obtain ⟨l, hl⟩ := hr w hw
      exact ⟨l, fun _ ↦ hl⟩
    · exact ⟨(0, 0), fun h ↦ absurd h hw⟩
  let lines' := fun w ↦ Classical.choose (hc w)
  have hl : ∀ w, w < T → ScratchAt M (scratchCell (tbs w) off) (lines' w) ∧ γ.tok w = lineTok (lines' w) :=
    fun w ↦ Classical.choose_spec (hc w)
  have htok : ∀ w < T, γ.tok w = lineTok (lines' w) := fun w hw ↦ (hl w hw).2
  have hmem : ∀ w < T, 0 < (lines' w).2 → lineBlock (lines' w) ∈ γ.tok w := fun w hw hp ↦ by
    rw [htok w hw]; exact mem_lineTok.2 ⟨rfl, hp⟩
  have hsrc : ∀ w < T, ∀ p, InRange (lineBlock (lines' w)).1 (lineBlock (lines' w)).2 p →
      Src T ⟨σ, fun w ↦ lineTok (lines w), g⟩ m.dmem p := by
    intro w hw p hp
    have hb := hmem w hw (line_pos hp)
    rcases h.held w hw _ hb with ⟨v, hv, h1⟩ | h1
    · exact .inr (.inr ⟨v, hv, _, h1, hp⟩)
    · exact h.born _ (hg.2.1 w hw _ hb) h1 p hp
  refine ⟨lines', htok, ⟨hg.1, fun i hi ↦ ⟨(hl i hi).1, fun hp ↦ hg.2.1 i hi _ (hmem i hi hp), ?_, ?_,
      (congrFun h.tls.1 i).trans (htls i hi).2.2.2.2.1, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩,
    ?_, h.hole, fun p hp hs ↦ h.kept p (fun hn ↦ hp (src_iff.1 hn)) hs⟩
  · rintro j hj hne p (h1 | h1) (h2 | h2)
    · exact (htls i hi).2.2.1 j hj hne p (.inl h1) (.inl h2)
    · exact cell_off htls hi h1 (hsrc j hj p h2)
    · exact cell_off htls hj h2 (hsrc i hi p h1)
    · have b1 := hmem i hi (line_pos h1)
      have b2 := hmem j hj (line_pos h2)
      have e := live_eq hg (hg.2.1 i hi _ b1) (hg.2.1 j hj _ b2) h1 h2
      exact hg.2.2.1 i hi j hj hne _ b1 (e ▸ b2)
  · exact fun p hp ↦ ⟨fun ho ↦ cell_off htls hi hp (h.own p ho),
      fun h1 ↦ cell_off htls hi hp (hsrc i hi p h1)⟩
  · intro p hp
    obtain ⟨n1, n2, n5⟩ := (htls i hi).2.2.2.2.2.1 p hp
    have hn := word_off (g := g) htls hi hp
    exact ⟨h.kept p hn n1, fun ho ↦ hn (h.own p ho), n5⟩
  · intro p hp b hb hq
    have hn : ¬ Src T ⟨σ, fun w ↦ lineTok (lines w), g⟩ m.dmem p :=
      hp.elim (cell_off (g := g) htls hi) (word_off (g := g) htls hi)
    by_cases h0 : b ∈ σ.live
    · exact (htls i hi).2.2.2.2.2.2 p hp b h0 hq
    · exact hn (h.born b hb h0 p hq)
  · exact fun i hi p hp ↦ src_iff.1 (hsrc i hi p hp)
  · intro b hb hn
    refine (h.live b hb).resolve_right ?_
    rintro ⟨w, hw, h1⟩
    exact hn w hw (mem_lineTok.1 h1).1
  · exact fun p hp ↦ src_iff.1 (h.own p hp)
  · exact ⟨fun b hb hn p hp ↦ src_iff.1 (h.born b hb hn p hp), h.tls⟩
  · intro b hb h0
    have hpos := (hg.1.2.1.2.2 b hb).2.2.2.2.1
    refine (h.extra b hb (h0.imp id ?_)).imp id ?_
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i, hi, mem_lineTok.2 ⟨rfl, ?_⟩⟩
      unfold lineBlock at hpos
      exact Nat.pos_of_mul_pos_left hpos
    · rintro ⟨w, hw, h1⟩
      rw [htok w hw] at h1
      exact ⟨w, hw, (mem_lineTok.1 h1).1⟩

end

/-- **The older contract's post from the machine's END**, for a linearizable model: `Rep` keeps `Since` and says that the
memory is the model's up to `Same`, but for `Local`, `Free` and the runtime's memory outside the new blocks `K`; the job's
heap's blocks are live and in no worker's hands, and `K` is in the heap. -/
theorem drainPostAnyOrder_of_end [Kraken.Labels] {D : Disp} {Loc : Type}
    {steps : Claim → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc} {eff : Claim → DataMem → DataMem}
    {Same : DataMem → DataMem → Prop} {Pre : DataMem → Prop} {Free : BitVec 64 → Prop}
    {H : DataMem → List (BitVec 64 × Nat)} {K : List (BitVec 64 × Nat)} {γ : Ghost} {g : BitVec 64 → Prop}
    {s : DataMem × (Claim → Loc)} {cs : List Claim} {m' : MachineData}
    (hlin : Linearizable Pre Same steps l0 eff D.T) (hpre : Pre D.m.dmem)
    (htrans : ∀ a b c, Same a b → Same b c → Same a c)
    (htls : TlsScratch D.σ D.T D.tbs D.off D.lines D.m.dmem)
    (hheap : JobHeap D.σ D.T D.tbs D.off D.lines H D.m.dmem)
    (hsince : Since D.T ⟨D.σ, fun w ↦ lineTok (D.lines w), g⟩ γ K D.m.dmem m'.dmem) (hg : GhostOk D.rt D.T γ m'.dmem)
    (hrest : ∀ w < D.T, AtRest D.tbs D.off γ m'.dmem w) (hran : RanTo D.T steps l0 D.m.dmem cs s)
    (htiles : Tiles D.T D.first D.job.tasks cs)
    (hsame : ∃ d, Same d s.1 ∧ SameOutside d m'.dmem (fun q ↦ scratch D.m (D.S + drainFrame) q ∨ (InRange (reg D.m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts (reg D.m .rdi) q) ∨ Free q ∨
      (RtMem D.σ D.T D.lines D.m.dmem q ∧ ¬ InWords K q)))
    (hK : ∀ b ∈ K, b ∈ H m'.dmem)
    (hH : ∀ b ∈ H m'.dmem, b ∈ γ.rt.live ∧ (∀ w < D.T, b ∉ γ.tok w) ∧
      (b ∈ H D.m.dmem ∨ b ∉ D.σ.live ∨ ∃ w < D.T, b ∈ lineTok (D.lines w)))
    (hregs : ∀ r, calleeSaved r = true → m'.regs.get64 r = D.m.regs.get64 r) (hdf : m'.df = false) :
    DrainPostAnyOrder D.S D.T D.job D.first eff Same Free D.rt D.σ D.tbs D.off D.lines H D.m m' := by
  obtain ⟨lines', htok, hstep, hnew, hhole, hkept⟩ := end_runtime htls hsince hg hrest
  obtain ⟨ι, hι, rfl⟩ := hran
  obtain ⟨π, hπ, hs⟩ := hlin.2 _ _ _ htiles ι hι _ hpre
  obtain ⟨d, hd, hso⟩ := hsame
  refine ⟨⟨cs, π, d, γ.rt, lines', htiles, hπ, htrans _ _ _ hd hs, fun q hq ↦ hso q fun h ↦ hq ?_, hstep, ?_, ?_,
    hhole⟩, ⟨hregs, hkept⟩, hdf⟩
  · refine h.imp id (Or.imp id (Or.imp id fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩))
    rintro ⟨b, hb, h3, h4, h5⟩
    exact h2 ⟨b, (hnew b hb h3).resolve_right fun ⟨i, hi, e⟩ ↦ h4 i hi e, h5⟩
  · intro b hb
    obtain ⟨h1, h2, h3⟩ := hH b hb
    refine ⟨h1, fun p hp ↦ ⟨?_, ?_, ?_⟩⟩
    · intro ho
      have := hg.1.2.1.1 b h1 (p - b.1).toNat hp
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
      exact this ho
    · intro l hl i hi hin
      have e : gotAddr l + BitVec.ofNat 64 i = p := by
        unfold InRange at hin
        bv_omega
      exact hg.1.2.2.2.1 b h1 l hl i hi (e ▸ hp)
    · rintro w hw (h4 | h4)
      · rcases h3 with h3 | h3
        · exact ((hheap b h3).2 p hp).2.2 w hw (.inl h4)
        · refine cell_off (g := g) htls hw h4 ?_
          rcases h3 with h3 | ⟨v, hv, h3⟩
          · exact hsince.born b h1 h3 p hp
          · exact .inr (.inr ⟨v, hv, b, h3, hp⟩)
      · have hb' : lineBlock (lines' w) ∈ γ.tok w := by rw [htok w hw]; exact mem_lineTok.2 ⟨rfl, line_pos h4⟩
        exact h2 w hw (live_eq hg h1 (hg.2.1 w hw _ hb') hp h4 ▸ hb')
  · exact fun b hb h ↦ (hnew b hb h).imp (hK b) id

end

end ProverAsm.Runtime
