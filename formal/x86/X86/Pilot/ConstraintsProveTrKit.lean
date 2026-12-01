module

public import X86.Pilot.ConstraintsProveAccumKit

/-!
# `constraints::prove`: through a transcript move

A call that writes the transcript (`add_round_poly`, `sample`, `add_scalars`) writes below the saves, the registry,
bytes that were not data memory, the prover state's 280 bytes and the stream's block (`TrX`); it keeps data memory and
the registry outside that block. Through it: what every cut keeps (`tr_body`, given the new transcript's facts), the
owned blocks (`tr_heap`, `tr_keepB`), and the frame words its stack writes, below the frame, miss (`tr_word`).
-/

namespace X86.Pilot.ConstraintsProveKit

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProvePs
open X86.Pilot.StackOpenDefs (PSOk PsBytes psOf at')
open X86.Pilot.StackOpenHead (MkBytes)

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- What a transcript move may write: below the saves, the registry, bytes not data memory at `d`, the prover state's
280 bytes, the stream's block. -/
def TrX (K : Nat) (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  Lo K m q ∨ InRange base size q ∨ d.get? q = none ∨ InRange (psP m) 280 q ∨ SBk d (psP m) q

/-- The stack below the frame. -/
def Bel (K : Nat) (m : MachineData) (q : BitVec 64) : Prop := (W K m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat

/-- **A byte of the stack**: data memory at the entry, off the prover state's old blocks, the registry, the prover
state and the slot. -/
theorem stk_facts (hpre : Pre K Kc D m) {q : BitVec 64} (hq : (W K m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat + 56) :
    (m.dmem.get? q).isSome ∧ ¬PsBlocks m q ∧ ¬InRange base size q ∧ ¬InRange (psP m) 280 q ∧
      ¬InRange (outP m) 48 q := by
  obtain ⟨h1, h2, h3, hw, hs, -⟩ := geo hpre
  have h4 := hpre.stk.wNw
  unfold NoWrap at h4
  have hin : InRange (W K m) (stack + K + 8) q := by rw [inRange_iff (by omega)]; omega
  obtain ⟨pA, pN⟩ := ps_stack hpre
  have oA : Apart (outP m) 48 (W K m) (stack + K + 8) :=
    Sep.ap hpre.wSep (i := 0) (j := 1) (by decide) (by simp [wrL]) (by simp [wrL]) (by
      show stack + K + 8 ≠ 0; omega)
  have oN : NoWrap (outP m) 48 := (hpre.wMap (outP m, 48) (by simp)).2
  have wG := hpre.stk.wG
  have bnw := AllocModel.base_nw
  unfold Apart at pA oA wG
  unfold NoWrap at pN oN bnw
  refine ⟨?_, fun hp => (hpre.psBlk q hp).1 (Stack K m) (by simp [wrL]) hin, fun hr => ?_, fun hr => ?_,
    fun hr => ?_⟩
  · have e : W K m + BitVec.ofNat 64 (q.toNat - (W K m).toNat) = q := by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega
    have := hpre.stk.wMap (q.toNat - (W K m).toNat) (by omega)
    rwa [e] at this
  · rw [inRange_iff (by omega)] at hr; omega
  · rw [inRange_iff (by omega)] at hr; omega
  · rw [inRange_iff (by omega)] at hr; omega

omit [XHostV] [AllocModel] in
theorem oldFree_not {q : BitVec 64} (h1 : (m.dmem.get? q).isSome) (h2 : ¬PsBlocks m q) : ¬OldFree m q := fun h =>
  h.elim (fun h => by rw [h] at h1; exact absurd h1 (by simp)) h2

omit [XHostV] in
/-- A byte not data memory at a cut was not, or was of the prover state's old blocks. -/
theorem none_old {st : MachineState} (hB : Body K m st) {q : BitVec 64} (h : st.data.dmem.get? q = none) :
    OldFree m q := by
  refine Classical.byContradiction fun hn => ?_
  have h1 : (m.dmem.get? q).isSome := by
    cases hq : m.dmem.get? q with
    | none => exact absurd (.inl hq) hn
    | some _ => rfl
  have := hB.ko q (fun hp => hn (.inr hp)) h1
  rw [h] at this
  exact absurd this (by simp)

/-- The prover state's 280 bytes: data memory at the entry, off its old blocks, the stack, the slot. -/
theorem ps280_facts (hpre : Pre K Kc D m) {q : BitVec 64} (hq : InRange (psP m) 280 q) :
    (m.dmem.get? q).isSome ∧ ¬PsBlocks m q ∧ ¬Lo K m q ∧ ¬InRange (outP m) 48 q := by
  obtain ⟨h1, h2, h3, hw, hs, -⟩ := geo hpre
  have pM : Mapped m.dmem (psP m) 280 := (hpre.wMap (psP m, 280) (by simp)).1
  have pN : NoWrap (psP m) 280 := (hpre.wMap (psP m, 280) (by simp)).2
  obtain ⟨pA, -⟩ := ps_stack hpre
  have pO : Apart (outP m) 48 (psP m) 280 :=
    Sep.ap hpre.wSep (i := 0) (j := 2) (by decide) (by simp [wrL]) (by simp [wrL]) (by simp [wrL])
  have oN : NoWrap (outP m) 48 := (hpre.wMap (outP m, 48) (by simp)).2
  have pN' := pN
  unfold NoWrap at pN' oN
  unfold Apart at pA pO
  refine ⟨mapped_in pM hq, fun hp => (hpre.psBlk q hp).1 (psP m, 280) (by simp [wrL]) hq, fun ⟨a, b⟩ => ?_,
    fun hr => ?_⟩
  · rw [inRange_iff pN] at hq; omega
  · rw [inRange_iff pN] at hq; rw [inRange_iff (by omega)] at hr; omega

/-- The slot's bytes: data memory at the entry, off the prover state's old blocks. -/
theorem out_facts (hpre : Pre K Kc D m) {q : BitVec 64} (hq : InRange (outP m) 48 q) :
    (m.dmem.get? q).isSome ∧ ¬PsBlocks m q :=
  ⟨mapped_in (hpre.wMap (outP m, 48) (by simp)).1 hq,
    fun hp => (hpre.psBlk q hp).1 (outP m, 48) (by simp [wrL]) hq⟩

omit [XHostV] [AllocModel] in
/-- The transcript's bytes: its 280, the stream's elements, the hints'. -/
theorem ps_split {d : DataMem} {p q : BitVec 64} (h : PsBytes d p q) :
    InRange p 280 q ∨ InRange (ptrAt d (at' p 232)) (16 * lenAt d (at' p 232)) q ∨ MkBytes d p q := by
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

omit [XHostV] [AllocModel] in
theorem len_cap {d : DataMem} {v a q : BitVec 64} (hle : lenAt d v ≤ capAt d v)
    (h : InRange a (16 * lenAt d v) q) : InRange a (16 * capAt d v) q := by
  unfold InRange at *; omega

omit [XHostV] in
/-- A byte of the stream's elements: data memory, off the registry. -/
theorem stream_data {d : DataMem} {p q : BitVec 64} (hv : VecAt d (at' p 232) 16)
    (h : InRange (ptrAt d (at' p 232)) (16 * lenAt d (at' p 232)) q) :
    (d.get? q).isSome ∧ ¬InRange base size q := by
  have hc : capAt d (at' p 232) ≠ 0 := by
    intro h0; have := hv.le; unfold InRange at h; omega
  obtain ⟨-, -, hM, hN, hG, -⟩ := hv.own hc
  have hq : InRange (ptrAt d (at' p 232)) (capAt d (at' p 232) * 16) q := by
    have := hv.le; unfold InRange at *; omega
  exact ⟨mapped_in hM hq, notIn_of_apart hG hN AllocModel.base_nw hq⟩

/-- **What every cut keeps, through a transcript move** (`TrX`), given the new transcript's facts: its vectors well
formed, nothing held, at most four pending, its blocks the old ones or fresh, its hints as before and off the stream's
block. -/
theorem tr_body (hpre : Pre K Kc D m) {st : MachineState} (hB : Body K m st) {d2 : MachineData} {pc : Int64}
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d2.dmem X) (hX : ∀ q, X q → TrX K m st.data.dmem q)
    (hko : KeptOut st.data.dmem d2.dmem (SBk st.data.dmem (psP m)))
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → ¬SBk st.data.dmem (psP m) q → live d2.dmem q = live st.data.dmem q)
    (hdf : d2.df = st.data.df) (hsp : rspOf d2 = G m) (hbp : reg d2 .rbp = SA m + 40#64)
    (hok : PSOk d2.dmem (psP m)) (hgw : word d2.dmem (psP m) = 0) (hn4 : (psOf d2.dmem (psP m)).t.n ≤ 4)
    (hnew : ∀ q, PsCap d2.dmem (psP m) q → PsCap st.data.dmem (psP m) q ∨ st.data.dmem.get? q = none)
    (hmk : ∀ q, MkBytes d2.dmem (psP m) q → MkBytes st.data.dmem (psP m) q)
    (hsm : ∀ q, SBk d2.dmem (psP m) q → ¬MkBytes d2.dmem (psP m) q ∧ ¬MBk d2.dmem (psP m) q) :
    Body K m ⟨d2, pc⟩ := by
  obtain ⟨h1, h2, h3, hw, hs, -⟩ := geo hpre
  have hold : ∀ q, PsCap d2.dmem (psP m) q → OldFree m q := fun q h =>
    (hnew q h).elim (hB.pcO q) (none_old hB)
  have notX : ∀ q, (m.dmem.get? q).isSome → ¬PsBlocks m q → ¬Lo K m q → ¬InRange base size q →
      ¬InRange (psP m) 280 q → ¬X q := fun q a b c e f hx => by
    rcases hX q hx with h | h | h | h | h
    · exact c h
    · exact e h
    · exact oldFree_not a b (none_old hB h)
    · exact f h
    · exact oldFree_not a b (hB.pcO q (.inl h))
  have kd : ∀ q, (m.dmem.get? q).isSome → ¬PsBlocks m q → (d2.dmem.get? q).isSome := fun q a b =>
    hko q (fun h => oldFree_not a b (hB.pcO q (.inl h))) (hB.ko q b a)
  refine ⟨hsp, hbp, hB.saves.keep hf fun p hp i hi hx => ?_, hdf.trans hB.df, ?_, fun q hq h => kd q h hq, ?_, hok,
    fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, hgw, hn4, hold, hsm, fun q h => hB.mkO q (hmk q h)⟩
  · have hp1 : p.1 ≤ 48 := by
      simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have e : (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (SA m).toNat + p.1 + i := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    obtain ⟨a, b, c, f, -⟩ := stk_facts hpre (q := SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i)
      ⟨by rw [e]; omega, by rw [e]; omega⟩
    exact notX _ a b (fun ⟨_, y⟩ => by rw [e] at y; omega) c f hx
  · refine (hB.fr.trans hf).mono fun q h => h.elim id fun hx => ?_
    rcases hX q hx with h | h | h | h | h
    · refine .inl ⟨Stack K m, by simp [wrL], ?_⟩
      obtain ⟨a, b⟩ := h
      show InRange (W K m) (stack + K + 8) q
      rw [inRange_iff (by omega)]
      omega
    · exact .inl ⟨(base, size), by simp [wrL], h⟩
    · exact Classical.byContradiction fun hw => hw (.inr (.inl ((hB.fr q hw).symm.trans h)))
    · exact .inl ⟨(psP m, 280), by simp [wrL], h⟩
    · exact .inr (hB.pcO q (.inl h))
  · intro q hq hn
    rw [hlv q (hB.ko q hn hq) (fun h => oldFree_not hq hn (hB.pcO q (.inl h)))]
    exact hB.lv q hq hn
  · rcases ps_split hq with h | h | h
    · exact (ps280_facts hpre h).2.2.1
    · intro ⟨a, b⟩
      obtain ⟨x, y, -⟩ := stk_facts hpre (q := q) ⟨a, by omega⟩
      exact oldFree_not x y (hold q (.inl (len_cap hok.stream.le h)))
    · exact hB.psSt q (mk_ps (hmk q h))
  · rcases ps_split hq with h | h | h
    · exact ⟨kd q (ps280_facts hpre h).1 (ps280_facts hpre h).2.1, (hB.psD q (.inl h)).2⟩
    · exact stream_data hok.stream h
    · have h' := hmk q h
      exact ⟨hko q (fun hs => (hB.sm q hs).1 h') (hB.psD q (mk_ps h')).1, (hB.psD q (mk_ps h')).2⟩
  · rcases ps_split hq with h | h | h
    · exact (ps280_facts hpre h).2.2.2
    · exact fun ho => oldFree_not (out_facts hpre ho).1 (out_facts hpre ho).2
        (hold q (.inl (len_cap hok.stream.le h)))
    · exact hB.psO q (mk_ps (hmk q h))

omit [XHostV] in
/-- **The owned blocks, through a transcript move.** -/
theorem tr_heap {st : MachineState} {d2 : DataMem} {bs : List (BitVec 64 × Nat)}
    (hH : Heap K m st.data.dmem bs) (hko : KeptOut st.data.dmem d2 (SBk st.data.dmem (psP m)))
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → ¬SBk st.data.dmem (psP m) q → live d2 q = live st.data.dmem q)
    (hok : PSOk d2 (psP m))
    (hnew : ∀ q, PsCap d2 (psP m) q → PsCap st.data.dmem (psP m) q ∨ st.data.dmem.get? q = none)
    (hmk : ∀ q, MkBytes d2 (psP m) q → MkBytes st.data.dmem (psP m) q) : Heap K m d2 bs := by
  have hin : ∀ r ∈ bs, ∀ q, InRange r.1 r.2 q → (st.data.dmem.get? q).isSome ∧ ¬SBk st.data.dmem (psP m) q :=
    fun r hr q hq => ⟨mapped_in (hH.map r hr).1 hq, fun hs => hH.pc r hr q (.inl hs) hq⟩
  have hnc : ∀ r ∈ bs, ∀ q, PsCap d2 (psP m) q → ¬InRange r.1 r.2 q := fun r hr q hq hin' =>
    (hnew q hq).elim (fun h => hH.pc r hr q h hin') fun h => by
      have := (hin r hr q hin').1; rw [h] at this; exact absurd this (by simp)
  refine ⟨hH.sep, hH.new, fun r hr => ⟨fun i hi => ?_, (hH.map r hr).2⟩, fun r hr hn => ?_, fun r hr q hq => ?_,
    hnc, hH.rg⟩
  · have hq : InRange r.1 r.2 (r.1 + BitVec.ofNat 64 i) := by
      have := (hH.map r hr).2; unfold NoWrap at this
      rw [inRange_iff this, toNat_add_ofNat _ _ (by omega)]; omega
    exact hko _ (hin r hr _ hq).2 (hin r hr _ hq).1
  · have hq : InRange r.1 r.2 r.1 := by unfold InRange; simp; omega
    rw [hlv _ (hin r hr _ hq).1 (hin r hr _ hq).2]
    exact hH.live r hr hn
  · rcases ps_split hq with h | h | h
    · exact hH.ps r hr q (.inl h)
    · exact hnc r hr q (.inl (len_cap hok.stream.le h))
    · exact hH.ps r hr q (mk_ps (hmk q h))

/-- **An owned block kept** by a transcript move. -/
theorem tr_keepB (hpre : Pre K Kc D m) {st : MachineState} {d2 : DataMem}
    {bs : List (BitVec 64 × Nat)} (hH : Heap K m st.data.dmem bs) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem d2 X) (hX : ∀ q, X q → TrX K m st.data.dmem q) {r : BitVec 64 × Nat}
    (hr : r ∈ bs) : KeepB st.data.dmem d2 r := fun q hq => hf q fun hx => by
  have hd := mapped_in (hH.map r hr).1 hq
  have hr0 : r.2 ≠ 0 := by intro h0; unfold InRange at hq; omega
  rcases hX q hx with h | h | h | h | h
  · obtain ⟨h1, h2, h3, hw, hs, -⟩ := geo hpre
    have hnw := (hH.map r hr).2
    unfold NoWrap at hnw
    have hA := blk_wr hH hr (w := Stack K m) (by simp [wrL]) hr0 (by show stack + K + 8 ≠ 0; omega)
    unfold Apart at hA
    obtain ⟨a, b⟩ := h
    rw [inRange_iff hnw] at hq
    simp only [Stack] at hA
    omega
  · exact notIn_of_apart (hH.rg r hr hr0) (hH.map r hr).2 AllocModel.base_nw hq h
  · rw [h] at hd; exact absurd hd (by simp)
  · exact hH.ps r hr q (.inl h) hq
  · exact hH.pc r hr q (.inl h) hq

/-- **A frame word kept** by a move writing below the frame, the registry, bytes not data memory, the prover state's
280 bytes and the stream's block. -/
theorem tr_word (hpre : Pre K Kc D m) {st : MachineState} (hB : Body K m st) {d1 d2 : DataMem}
    {X : BitVec 64 → Prop} (hf : SameOutside d1 d2 X)
    (hX : ∀ q, X q → Bel K m q ∨ InRange base size q ∨ st.data.dmem.get? q = none ∨ InRange (psP m) 280 q ∨
      SBk st.data.dmem (psP m) q) {o : Nat} (ho : o + 8 ≤ 800) : word d2 (fa m o) = word d1 (fa m o) := by
  obtain ⟨h1, h2, h3, hw, hs, hg, -⟩ := geo hpre
  refine word_congr fun i hi => hf _ fun hx => ?_
  have e : (fa m o + BitVec.ofNat 64 i).toNat = (G m).toNat + o + i := by
    rw [toNat_add_ofNat _ _ (by rw [fa_nat hpre (by omega)]; omega), fa_nat hpre (by omega)]
  obtain ⟨a, b, c, f, -⟩ := stk_facts hpre (q := fa m o + BitVec.ofNat 64 i) ⟨by rw [e]; omega, by rw [e]; omega⟩
  rcases hX _ hx with h | h | h | h | h
  · obtain ⟨-, y⟩ := h; rw [e] at y; omega
  · exact c h
  · exact oldFree_not a b (none_old hB h)
  · exact f h
  · exact oldFree_not a b (hB.pcO _ (.inl h))

end

end

end X86.Pilot.ConstraintsProveKit
