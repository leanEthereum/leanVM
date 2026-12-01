module

public import X86.Auto.VecMovV
public import X86.Auto.HintsVMov
public import X86.Pilot.ProverTr

/-!
# The prover's Fiat-Shamir state as views

`fiat_shamir_prover::ProverState` at `s` (256 bytes): its first word zero (no challenge held), the transcript's lanes
and pending count (`ProverTr.TAt`: a model value `T`), the output stream `Vec<F128>` with its header at `s + 232`.
`PSAt d s t xs`: the state holds `t` (at most four scalars pending) and the stream the items `xs`.
`PSV d own ro s t xs`: `PSAt` with the owned cells (the state's 256 bytes among them), the stream's block
(`blkCells`: a dynamic owned cell, moved by every push) and the read-only cells separated.

Rules, each giving every cell it misses unchanged (`SameOn`):
- `PSV.leaf`: a change inside owned cells missing the state (a frame write, a callee's window);
- `PSV.call`: a callee that writes the state and pushes onto the stream (`VecMov`, its block reallocated): the callee's
  `PSAt` at the return and its move give the caller's views back;
- `PSV.sub`: a callee's views from the caller's (owned by index, read-only into read-only).

`PSV.outX`: no other cell holds a byte of the state or the block (`At2H.erase`'s side conditions). `PSV.inJ`: at a
call from cuts over an erased entry, those bytes are not data memory or in the outer ranges `J` (`At2H.callOJ`).
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit X86.Pilot.ProverTr

@[expose] public section

/-- The stream's header. -/
abbrev vS (s : BitVec 64) : BitVec 64 := s + BitVec.ofNat 64 232

/-- **The state at `s`**: no challenge held, the transcript `t`, the stream a vector of `F128`s holding `xs`. -/
structure PSAt [AllocModel] (d : DataMem) (s : BitVec 64) (t : T) (xs : List (List (BitVec 64))) : Prop where
  ground : word d s = 0
  tr : TAt d s t
  n4 : t.n ≤ 4
  vec : VecAt d (vS s) 16
  it : RustStd.items (RustStd.Dec.words 2) d (vS s) = xs

/-- **The state as views**: `PSAt` with the owned cells, the stream's block and the read-only cells separated. -/
structure PSV [AllocModel] (d : DataMem) (own ro : List Rng) (s : BitVec 64) (t : T) (xs : List (List (BitVec 64))) :
    Prop where
  sep : Sep d (own ++ blkCells d (vS s) 16) ro
  ps : PSAt d s t xs

section
variable [AllocModel] {d d' : DataMem} {own ro F : List Rng} {s : BitVec 64} {t t' : T}
  {xs xs' : List (List (BitVec 64))}

theorem PSAt.len (h : PSAt d s t xs) : lenAt d (vS s) = xs.length := by
  rw [← h.it]
  unfold RustStd.items
  rw [RustStd.itemsAt_length]

/-- The stream's elements as `PushKit.elems`. -/
theorem PSAt.elems (h : PSAt d s t xs) : elems d (ptrAt d (vS s)) 2 xs.length = xs := by
  rw [← h.len, ← RustStd.itemsAt_words]
  exact h.it

/-- **The stream through a change** that keeps its header's bytes, the block's bytes, data memory and the registry. -/
theorem PSAt.stream (h : PSAt d s t xs) (hv : SameOn d d' (vS s, 24)) (hB : ∀ c ∈ blkCells d (vS s) 16, SameOn d d' c)
    (hl : ∀ q, AllocModel.live d' q = AllocModel.live d q) (hk : Kept d d') :
    VecAt d' (vS s) 16 ∧ RustStd.items (RustStd.Dec.words 2) d' (vS s) = xs := by
  obtain ⟨hc, hp, hn⟩ := hdr_same hv
  have h0 : word d' (vS s) = word d (vS s) := word_congr fun i hi => hv _ (in_off _ (by omega))
  refine ⟨h.vec.keep h0 hp hn hl hk, ?_⟩
  rw [← h.it]
  unfold RustStd.items
  rw [hp, hn]
  refine RustStd.itemsAt_keep (X := fun a => d'.get? a ≠ d.get? a) (fun a ha => Classical.byContradiction ha)
    fun i hi hne => hne ?_
  have hl0 := h.vec.le
  have hi' : i < 16 * lenAt d (vS s) := hi
  have hc0 : capAt d (vS s) ≠ 0 := by omega
  exact hB (ptrAt d (vS s), capAt d (vS s) * 16) (by unfold blkCells; simp [hc0]) _ (in_off _ (by omega))

/-- **The state through a change** that keeps its 256 bytes, the block's bytes, data memory and the registry. -/
theorem PSAt.keep (h : PSAt d s t xs) (hS : SameOn d d' (s, 256)) (hB : ∀ c ∈ blkCells d (vS s) 16, SameOn d d' c)
    (hl : ∀ q, AllocModel.live d' q = AllocModel.live d q) (hk : Kept d d') : PSAt d' s t xs := by
  have hw : ∀ o, o + 8 ≤ 256 → word d' (s + BitVec.ofNat 64 o) = word d (s + BitVec.ofNat 64 o) := fun o ho =>
    word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hS _ (in_off s (by omega))
  have hv : SameOn d d' (vS s, 24) := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := in_off_eq ha
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hS _ (in_off s (by dsimp only at hi; omega))
  have h0 := hw 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  obtain ⟨hvec, hit⟩ := h.stream hv hB hl hk
  exact ⟨h0.trans h.ground, ⟨fun j hj => (hw _ (by omega)).trans (h.tr.1 j hj), (hw 224 (by decide)).trans h.tr.2⟩,
    h.n4, hvec, hit⟩

/-- **A change inside owned cells `I`** missing the state's cell `iS`, data memory kept: the views at the new memory,
the stream's move, every other owned cell and every read-only cell unchanged. -/
theorem PSV.leaf (hV : PSV d own ro s t xs) (hs : SameOutside d d' fun a => ∃ c ∈ F, In c a) (hk : Kept d d')
    {I : List Nat} (hF : All2 (WIn own) I F) {iS : Nat} (hT : own[iS]? = some (s, 256)) (hiS : iS ∉ I) :
    PSV d' own ro s t xs ∧ VecMov d d' (vS s) 16 F ∧ (∀ i c, own[i]? = some c → i ∉ I → SameOn d d' c) ∧
      ∀ c ∈ ro, SameOn d d' c := by
  have hnw : NoWrap s 256 :=
    hV.sep.nw _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getElem? hT)))
  obtain ⟨hm, hS', hown, hro, hblk⟩ :=
    hV.sep.vecLeaf hs hk hF (iH := iS) ⟨_, hT, wi_off hnw (by decide) (by decide)⟩ hiS
  have hfoot := hV.sep.foot (All2.wInApp hF)
  have hl := MallocKit.live_eq hs fun i hi ⟨c, hc, h⟩ =>
    not_in_apart (hfoot c hc).1 base_nw (hfoot c hc).2 h (DispatchKit.inRange_self base_nw hi)
  exact ⟨⟨hS', hV.ps.keep (hown iS _ hT hiS) hblk hl hk⟩, hm, hown, hro⟩

/-- **Across a callee writing the state and pushing onto the stream**: its `PSAt` at the return and the stream's move
(written cells `F` matched into the owned cells `I`). -/
theorem PSV.call (hV : PSV d own ro s t xs) (hat : PSAt d' s t' xs') (hm : VecMov d d' (vS s) 16 F) {I : List Nat}
    (hF : All2 (WIn own) I F) :
    PSV d' own ro s t' xs' ∧ (∀ i c, own[i]? = some c → i ∉ I → SameOn d d' c) ∧ ∀ c ∈ ro, SameOn d d' c := by
  obtain ⟨hS, h1, h2⟩ := hV.sep.vecMov hm hat.vec hF
  exact ⟨⟨hS, hat⟩, h1, h2⟩

/-- **A callee's views from the caller's**: its owned cells matched into the caller's owned cells (`I`,
injectively), its read-only cells into the caller's read-only cells (`J`). -/
theorem PSV.sub (hV : PSV d own ro s t xs) {own' ro' : List Rng} {I J : List Nat} (hI : I.Nodup)
    (ho : All2 (WIn own) I own') (hr : All2 (WIn ro) J ro') : PSV d own' ro' s t xs := by
  have hlt := All2.idx_lt ho
  let B := blkCells d (vS s) 16
  refine ⟨hV.sep.sub (I := I ++ (List.range B.length).map (own.length + ·))
    (J := J.map ((own ++ B).length + ·)) ?_ (All2.append (All2.wInApp ho) (all2_suffix _ _))
    (All2.shift hr) ?_, hV.ps⟩
  · refine List.nodup_append.mpr ⟨hI, List.pairwise_map.mpr (List.nodup_range.imp fun h e =>
      h (Nat.add_left_cancel e)), fun a ha b hb e => ?_⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hb
    have := hlt a ha
    omega
  · intro j hj hI'
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hj
    rcases List.mem_append.mp hI' with h | h
    · have := hlt _ h
      simp only [List.length_append] at this
      omega
    · obtain ⟨k', hk', e⟩ := List.mem_map.mp h
      have := List.mem_range.mp hk'
      simp only [List.length_append] at e
      omega

/-- **No other cell holds a byte of the state or the block**: a byte of an owned cell other than the state's (index
`iS`) or of a read-only cell. -/
theorem PSV.outX (hV : PSV d own ro s t xs) {iS : Nat} (hT : own[iS]? = some (s, 256)) {c : Rng}
    (hc : (∃ i, own[i]? = some c ∧ i ≠ iS) ∨ c ∈ ro) {a : BitVec 64} (ha : In c a) :
    ¬ In (s, 256) a ∧ ¬ InBlk d (vS s) 16 a := by
  have hS := hV.sep
  have hc' : c ∈ own ++ ro := by
    rcases hc with ⟨i, hi, -⟩ | hc
    · exact List.mem_append_left _ (List.mem_of_getElem? hi)
    · exact List.mem_append_right _ hc
  refine ⟨fun h => ?_, hS.notBlk hc' ha⟩
  have hT' : (own ++ blkCells d (vS s) 16)[iS]? = some (s, 256) :=
    (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hT).1).trans hT
  have hcm : c ∈ own ++ blkCells d (vS s) 16 ++ ro := by
    rcases List.mem_append.mp hc' with h | h <;> simp [h]
  have hap : Ap c (s, 256) := by
    rcases hc with ⟨i, hi, hne⟩ | hc
    · exact hS.ap_own ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1).trans hi) hT' hne
    · exact ap_symm (hS.ro _ (List.mem_of_getElem? hT') c hc)
  exact not_in_ap hap (hS.nw c hcm) (hS.nw _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_of_getElem? hT)))) ha h

/-- The owned and read-only cells without the block. -/
theorem PSV.sepO (hV : PSV d own ro s t xs) : Sep d own ro := by
  have hm : ∀ c ∈ own ++ ro, c ∈ own ++ blkCells d (vS s) 16 ++ ro := fun c hc => by
    rcases List.mem_append.mp hc with h | h <;> simp [h]
  exact ⟨fun c hc => hV.sep.map c (hm c hc), fun c hc => hV.sep.nw c (hm c hc), fun c hc => hV.sep.reg c (hm c hc),
    (List.pairwise_append.mp hV.sep.pw).1, fun x hx y hy => hV.sep.ro x (List.mem_append_left _ hx) y hy⟩

/-- The state's cell and every owned or read-only cell: data memory, not wrapping, apart from the registry. -/
theorem PSV.cell (hV : PSV d own ro s t xs) {c : Rng} (hc : c ∈ own ++ ro) :
    Mapped d c.1 c.2 ∧ NoWrap c.1 c.2 ∧ Apart c.1 c.2 base size := by
  have hcm : c ∈ own ++ blkCells d (vS s) 16 ++ ro := by
    rcases List.mem_append.mp hc with h | h <;> simp [h]
  exact ⟨hV.sep.map c hcm, hV.sep.nw c hcm, hV.sep.reg c hcm⟩

/-- The block, when it holds bytes, apart from every owned or read-only cell. -/
theorem PSV.blkAp (hV : PSV d own ro s t xs) {c : Rng} (hc : c ∈ own ++ ro) (h0 : capAt d (vS s) ≠ 0) :
    Ap c (ptrAt d (vS s), capAt d (vS s) * 16) := by
  have hb : (ptrAt d (vS s), capAt d (vS s) * 16) ∈ blkCells d (vS s) 16 := by unfold blkCells; simp [h0]
  rcases List.mem_append.mp hc with hc | hc
  · exact (List.pairwise_append.mp hV.sep.pw).2.2 c hc _ hb
  · exact ap_symm (hV.sep.ro _ (List.mem_append_right _ hb) c hc)

/-- **A byte of the state's last 232 bytes or of the block at a call is not data memory or in `J`** (`At2H.callOJ`'s
outer ranges), for cuts over the entry `m0` erased by `X` (which holds those bytes and the entry's block): the cut's
frame `R` and its outer ranges `O` lie in other cells or the registry, the leaf before the call writes other owned
cells `G`. -/
theorem PSV.inJ {m0 : MachineData} {X R : BitVec 64 → Prop} {O J : List (BitVec 64 × Nat)} {d0 : DataMem}
    {iS : Nat} {Fm G : List Rng} (hV : PSV d own ro s t xs) (hT : own[iS]? = some (s, 256))
    (hm : VecMov m0.dmem d (vS s) 16 Fm)
    (hX : ∀ a, In (s + BitVec.ofNat 64 24, 232) a ∨ InBlk m0.dmem (vS s) 16 a → X a)
    (hf : SameOutside (eraseM m0 X).dmem d0 fun a => R a ∨ InOuter (O ++ J) a)
    (hs : SameOutside d0 d fun a => ∃ c ∈ G, In c a) {I : List Nat} (hG : All2 (WIn own) I G) (hI : iS ∉ I)
    (hRO : ∀ a, R a ∨ InOuter O a →
      (∃ c, ((∃ i, own[i]? = some c ∧ i ≠ iS) ∨ c ∈ ro) ∧ In c a) ∨ InRange base size a)
    {a : BitVec 64} (ha : InBlk d (vS s) 16 a ∨ ∃ c ∈ [(s + BitVec.ofNat 64 24, 232)], In c a) :
    d.get? a = none ∨ InOuter J a := by
  have cS := hV.cell (c := (s, 256)) (List.mem_append_left _ (List.mem_of_getElem? hT))
  have hs0 : NoWrap s 256 := cS.2.1
  have h24 : In (s + BitVec.ofNat 64 24, 232) a → In (s, 256) a := in_wi (wi_off hs0 (by decide) (by decide)) hs0
  have hout : ∀ {c}, ((∃ i, own[i]? = some c ∧ i ≠ iS) ∨ c ∈ ro) → ¬In c a := fun hc hin => by
    have := hV.outX hT hc hin
    rcases ha with h | ⟨c', hc', h⟩
    · exact this.2 h
    · rw [List.mem_singleton.mp hc'] at h
      exact this.1 (h24 h)
  have hg : ¬InRange base size a := by
    rcases ha with ⟨b, hb, h⟩ | ⟨c', hc', h⟩
    · unfold blkCells at hb
      split at hb
      · cases hb
      · rename_i h0
        rw [List.mem_singleton.mp hb] at h
        obtain ⟨-, -, -, o4, o5, -⟩ := hV.ps.vec.own h0
        exact not_in_apart o4 base_nw o5 h
    · rw [List.mem_singleton.mp hc'] at h
      exact not_in_apart hs0 base_nw cS.2.2 (h24 h)
  have he : X a ∨ m0.dmem.get? a = none := by
    rcases ha with h | ⟨c', hc', h⟩
    · exact (hm.new a h).imp_left fun h => hX a (.inr h)
    · rw [List.mem_singleton.mp hc'] at h
      exact .inl (hX a (.inl h))
  rw [hs a fun ⟨c, hc, h⟩ => by
    obtain ⟨i, hi, ⟨Y, hY, hw⟩⟩ := forall₂_mem hG hc
    have hYn := (hV.cell (c := Y) (List.mem_append_left _ (List.mem_of_getElem? hY))).2.1
    exact hout (.inl ⟨i, hY, fun e => hI (e ▸ hi)⟩) (in_wi hw hYn h)]
  by_cases h : (d0.get? a).isSome
  · refine .inr (inJ_of_frame hf he h (fun hR => ?_) fun hO => ?_)
    all_goals
      rcases hRO a (by first | exact .inl hR | exact .inr hO) with ⟨c, hc, h'⟩ | h'
      · exact hout hc h'
      · exact hg h'
  · exact .inl (by simpa using h)

end

end

end X86.Auto.V
