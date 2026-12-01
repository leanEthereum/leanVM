module

public import X86.Pilot.PSumFreeKit

/-!
# `sumcheck::product_sumcheck`: what a cut keeps through a call that makes a block

A callee (`grow_one`, `fold`, `add_round_poly`) writes below the body's RSP, a range `H` inside the written ranges
(a header, the prover state's tail), the blocks `olds` of the vectors `ol` it may free or move, a block `nw` made of
those and of bytes not data memory, the registry and bytes not data memory (`Xn`). The kept vectors `ks`, the frame
and the contract's frame survive (`afterNew`); the new block is apart from them (`NewOut.apN`), so `Mem` holds with
the vector that owns it appended (`memNew`).
-/

namespace X86.Pilot.PSumNewKit

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.PSum X86.Pilot.PSumDefs X86.Pilot.PSumCuts X86.Pilot.PSumKit X86.Pilot.PSumKeep
  X86.Pilot.PSumStep X86.Pilot.PSumSmp X86.Pilot.PSumFreeKit
open X86.Pilot.StackOpenDefs (psOf PSOk at')
open X86.Pilot.ADCallees (InAny blkR)

@[expose] public section

theorem inOff {a q : BitVec 64} {n : Nat} (h : InRange a n q) : ∃ i < n, q = a + BitVec.ofNat 64 i :=
  ⟨(q - a).toNat, by unfold InRange at h; exact h, inRange_back.symm⟩

section
variable [AllocModel]

/-- What such a callee writes. -/
def Xn (m : MachineData) (H : BitVec 64 × Nat) (olds : List (BitVec 64 × Nat)) (nw : BitVec 64 × Nat) (d : DataMem)
    (q : BitVec 64) : Prop :=
  Blw m q ∨ InRange H.1 H.2 q ∨ InAny olds q ∨ InRange nw.1 nw.2 q ∨ InRange base size q ∨ d.get? q = none

/-- What the cut keeps through it. -/
structure NewOut (m : MachineData) (H : BitVec 64 × Nat) (d d' : DataMem) (ks : List (BitVec 64))
    (nw : BitVec 64 × Nat) : Prop where
  fr : SameOutside m.dmem d' (Wr m)
  ko : KeptOut m.dmem d' (Blk0 m)
  lv : LiveK m d'
  ws : WordsAt d' (B m) (svWs m ++ rWs m)
  lp : (∀ i < 8, ¬InRange H.1 H.2 (B m + BitVec.ofNat 64 i)) → word d' (B m) = word d (B m)
  hdr : ∀ v ∈ ks, word d' v = word d v ∧ ptrAt d' v = ptrAt d v ∧ lenAt d' v = lenAt d v
  vec : ∀ v ∈ ks, VecAt d' v 16 ∧ vecP d' v = vecP d v ∧ blkR d' v 16 = blkR d v 16
  nbK : ∀ v ∈ ks, NewB m (blkR d' v 16)
  nb : NewB m nw
  sepK : X86.Pilot.ADCallees.Sep (wrL m ++ ks.map fun v => blkR d' v 16)
  apN : ∀ r ∈ wrL m ++ ks.map (fun v => blkR d' v 16), r.2 ≠ 0 → nw.2 ≠ 0 → Apart r.1 r.2 nw.1 nw.2
  mkv : VecAt d' (at' (psP m) 256) 24
  blkB : ∀ v ∈ ks, ∀ q, InRange (blkR d v 16).1 (blkR d v 16).2 q → d'.get? q = d.get? q
  psB : ∀ i < 256, ¬InRange H.1 H.2 (psP m + BitVec.ofNat 64 i) →
    d'.get? (psP m + BitVec.ofNat 64 i) = d.get? (psP m + BitVec.ofNat 64 i)

variable [XHostV]

/-- The written ranges before the registry are data memory at a state the contract's frame keeps. -/
theorem wr5_some {m : MachineData} (hpre : Pre m) {d : DataMem} (hkod : KeptOut m.dmem d (Blk0 m)) {j : Nat}
    (hj : j < 5) {r : BitVec 64 × Nat} (hr : (wrL m)[j]? = some r) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    (d.get? q).isSome := by
  have hrm : r ∈ wrL m := List.mem_of_getElem? hr
  refine hkod _ (notBlk0 hpre hrm hq) ?_
  have hnw := wr_nw hpre r hrm
  have hw := hpre.wMap
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hw
  obtain ⟨⟨m1, -⟩, ⟨m2, -⟩, ⟨m3, -⟩, ⟨m4, -⟩⟩ := hw
  have hM : Mapped m.dmem r.1 r.2 := by
    match j, hj with
    | 0, _ => cases hr; exact hpre.sM
    | 1, _ => cases hr; exact m1
    | 2, _ => cases hr; exact m2.mono (show 256 ≤ 280 by decide)
    | 3, _ => cases hr; exact m3
    | 4, _ => cases hr; exact m4
  obtain ⟨i, hi, rfl⟩ := inOff hq
  exact hM i hi

/-- **Through a walk's writes below the body's RSP**: the contract's frame, the frame's words, the length copy. -/
theorem blwOut {m : MachineData} (hpre : Pre m) {st : MachineState} (bd : Body m st) {d : DataMem}
    (hf : SameOutside st.data.dmem d (Blw m)) (hk : Kept st.data.dmem d) :
    SameOutside m.dmem d (Wr m) ∧ KeptOut m.dmem d (Blk0 m) ∧ LiveK m d ∧ WordsAt d (B m) (svWs m ++ rWs m) ∧
      word d (B m) = word st.data.dmem (B m) := by
  refine ⟨(bd.fr.trans hf).mono fun q h => h.elim id fun h => .inl ⟨Stack m, by simp [wrL], scr_stack hpre (.inl h)⟩,
    bd.ko.trans hk, fun q h1 h2 => ((inStk_blw hpre).live hpre hf q).trans (bd.lv q h1 h2),
    bd.ws.keep hf fun p hp i hi => ?_, hf.word fun i hi => blw_fa hpre (by omega)⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine blw_fa hpre ?_
  simp only [svWs, rWs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only <;> omega

/-- **Through a walk's writes inside the stack**: the contract's frame, the frame's words, the length copy. -/
theorem stkOut {m : MachineData} (hpre : Pre m) {st : MachineState} (bd : Body m st) {X : BitVec 64 → Prop}
    (hX : InStk m X 0) {d : DataMem} (hf : SameOutside st.data.dmem d X) (hk : Kept st.data.dmem d) :
    SameOutside m.dmem d (Wr m) ∧ KeptOut m.dmem d (Blk0 m) ∧ LiveK m d ∧ WordsAt d (B m) (svWs m ++ rWs m) ∧
      word d (B m) = word st.data.dmem (B m) := by
  refine ⟨(bd.fr.trans hf).mono fun q h => h.elim id fun h => .inl ⟨Stack m, by simp [wrL], ?_⟩,
    bd.ko.trans hk, fun q h1 h2 => (hX.live hpre hf q).trans (bd.lv q h1 h2),
    bd.ws.keep hf fun p hp i hi => ?_, hf.word fun i hi => hX.fr _ (by omega)⟩
  · rcases hX.stk q h with h | h
    · exact h
    · unfold InRange at h; omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine hX.fr _ ?_
  simp only [svWs, rWs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only <;> omega

omit [AllocModel] [XHostV] in
/-- Elements read through copied bytes. -/
theorem elP_moved {d d' : DataMem} {p p' : BitVec 64} {n : Nat}
    (h : ∀ i < 16 * n, d'.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    elP d' p' n = elP d p n := by
  unfold elP
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  have hw : ∀ o, o + 8 ≤ 16 → word d' (p' + BitVec.ofNat 64 (16 * i + o)) = word d (p + BitVec.ofNat 64 (16 * i + o)) :=
    fun o ho => word_shift fun j hj => by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact h _ (by omega)
  have h0 := hw 0 (by decide)
  rw [Nat.add_zero] at h0
  rw [h0, hw 8 (by decide)]

omit [AllocModel] [XHostV] in
theorem vecP_len (d : DataMem) (v : BitVec 64) : (vecP d v).length = lenAt d v := by
  simp only [vecP, elP, List.length_map, List.length_range]

section
variable {m : MachineData} {H : BitVec 64 × Nat} {ks ol : List (BitVec 64)} {nw : BitVec 64 × Nat} {d d' : DataMem}

/-- **Through such a callee.** -/
theorem afterNew (hpre : Pre m) (hfr : SameOutside m.dmem d (Wr m)) (hkod : KeptOut m.dmem d (Blk0 m))
    (hlvd : LiveK m d) (hws : WordsAt d (B m) (svWs m ++ rWs m)) (hmem : Mem m d (ks ++ ol))
    (hks : ∀ v ∈ ks, v ∈ hd5 m)
    (hf : SameOutside d d' (Xn m H (ol.map fun v => blkR d v 16) nw d))
    (hH : ∀ q, InRange H.1 H.2 q → ∃ j < 5, ∃ r, (wrL m)[j]? = some r ∧ InRange r.1 r.2 q)
    (hHw : ∀ o, 32 ≤ o ∧ o < 96 ∨ 152 ≤ o ∧ o < 216 → ¬InRange H.1 H.2 (B m + BitVec.ofNat 64 o))
    (hHk : ∀ v ∈ ks, ∀ i < 24, ¬InRange H.1 H.2 (v + BitVec.ofNat 64 i))
    (hlv : ∀ q, (d.get? q).isSome → ¬InAny (ol.map fun v => blkR d v 16) q → (nw.2 ≠ 0 → q ≠ nw.1) →
      live d' q = live d q)
    (hko : KeptOut d d' (InAny (ol.map fun v => blkR d v 16)))
    (hnew : ∀ i < nw.2, ¬InAny (ol.map fun v => blkR d v 16) (nw.1 + BitVec.ofNat 64 i) →
      d.get? (nw.1 + BitVec.ofNat 64 i) = none)
    (hnN : nw.2 ≠ 0 → NoWrap nw.1 nw.2 ∧ Apart nw.1 nw.2 base size) : NewOut m H d d' ks nw := by
  let OB := InAny (ol.map fun v => blkR d v 16)
  have hsep := hmem.sep
  rw [List.map_append] at hsep
  -- the old blocks: the entry's blocks' bytes or not data memory, apart from the written ranges and the kept blocks
  have nbO : ∀ q, OB q → Blk0 m q ∨ m.dmem.get? q = none := by
    rintro q ⟨r, hr, hq⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    have h := hmem.nb v (List.mem_append_right _ hv) (q - (blkR d v 16).1).toNat (by unfold InRange at hq; exact hq)
    rwa [inRange_back] at h
  have outO : ∀ q, (m.dmem.get? q).isSome → ¬Blk0 m q → ¬OB q := fun q hs hn ho => by
    rcases nbO q ho with h | h
    · exact hn h
    · rw [h] at hs; exact absurd hs (by simp)
  have dO : ∀ q, (d.get? q).isSome → ¬OB q → ¬InRange nw.1 nw.2 q := fun q hs ho hq => by
    have h := hnew (q - nw.1).toNat (by unfold InRange at hq; exact hq)
    rw [inRange_back] at h
    rw [h ho] at hs
    exact absurd hs (by simp)
  have wrO : ∀ q, (d.get? q = none ∨ OB q) → Wr m q := by
    rintro q (h | h)
    · by_cases hb : Blk0 m q
      · exact .inr (.inl hb)
      · refine .inr (.inr ?_)
        cases e : m.dmem.get? q with
        | none => rfl
        | some x => have := hkod q hb (by rw [e]; rfl); rw [h] at this; exact absurd this (by simp)
    · rcases nbO q h with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
  have wrOut : ∀ {r}, r ∈ wrL m → ∀ {q}, InRange r.1 r.2 q → ¬OB q := by
    rintro r hr q hq ⟨b, hb, hqb⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    exact wrL_out hpre hmem hr hq (List.mem_append_right _ hv) hqb
  have kO : ∀ v ∈ ks, ∀ q, InRange (blkR d v 16).1 (blkR d v 16).2 q → ¬OB q := by
    rintro v hv q hq ⟨b, hb, hqb⟩
    obtain ⟨v', hv', rfl⟩ := List.mem_map.mp hb
    have hp := (List.pairwise_append.mp (List.pairwise_append.mp hsep).2.1).2.2 _ (List.mem_map_of_mem hv) _
      (List.mem_map_of_mem hv')
    exact notIn_of_apart hp (blk_nw (hmem.vec v (List.mem_append_left _ hv)))
      (blk_nw (hmem.vec v' (List.mem_append_right _ hv'))) hq hqb
  have kS : ∀ v ∈ ks, ∀ q, InRange (blkR d v 16).1 (blkR d v 16).2 q → (d.get? q).isSome := fun v hv q hq => by
    have hV := hmem.vec v (List.mem_append_left _ hv)
    have hc : capAt d v ≠ 0 := by
      intro h0; simp only [blkR, blkAt, h0, ↓reduceIte] at hq; unfold InRange at hq; omega
    simp only [blkR, blkAt, hc, ↓reduceIte] at hq
    obtain ⟨i, hi, rfl⟩ := inOff hq
    exact (hV.own hc).2.2.1 i hi
  -- a byte of a written range before the registry, outside `Blw` and `H`, misses the change
  have w5 : ∀ {j}, j < 5 → ∀ {r}, (wrL m)[j]? = some r → ∀ {q}, InRange r.1 r.2 q → ¬Blw m q →
      ¬InRange H.1 H.2 q → ¬Xn m H (ol.map fun v => blkR d v 16) nw d q := by
    intro j hj r hr q hq hb hh hx
    have hs := wr5_some hpre hkod hj hr hq
    have ho := wrOut (List.mem_of_getElem? hr) hq
    rcases hx with h | h | h | h | h | h
    · exact hb h
    · exact hh h
    · exact ho h
    · exact dO q hs ho h
    · exact wrL_reg hpre hj hr hq h
    · rw [h] at hs; exact absurd hs (by simp)
  have kX : ∀ v ∈ ks, ∀ q, InRange (blkR d v 16).1 (blkR d v 16).2 q →
      ¬Xn m H (ol.map fun v => blkR d v 16) nw d q := fun v hv q hq hx => by
    have hs := kS v hv q hq
    have ho := kO v hv q hq
    have hv' : v ∈ ks ++ ol := List.mem_append_left _ hv
    rcases hx with h | h | h | h | h | h
    · exact (inStk_blw hpre).blk hpre hmem hv' q hq h
    · obtain ⟨j, -, r, hr, hq'⟩ := hH q h
      exact wrL_out hpre hmem (List.mem_of_getElem? hr) hq' hv' hq
    · exact ho h
    · exact dO q hs ho h
    · exact wrL_out hpre hmem (r := (base, size)) (by simp [wrL]) h hv' hq
    · rw [h] at hs; exact absurd hs (by simp)
  have hX : ∀ v ∈ ks, ∀ i < 24, ¬Xn m H (ol.map fun v => blkR d v 16) nw d (v + BitVec.ofNat 64 i) :=
    fun v hv i hi => by
      obtain ⟨j, hj, r, hr, hq⟩ := hdr_wrL hpre (hks v hv) hi
      exact w5 hj hr hq (hdr_blw hpre (hks v hv) hi) (hHk v hv i hi)
  have fX : ∀ o, o < 216 → ¬InRange H.1 H.2 (B m + BitVec.ofNat 64 o) →
      ¬Xn m H (ol.map fun v => blkR d v 16) nw d (B m + BitVec.ofNat 64 o) := fun o ho hh =>
    w5 (j := 0) (by decide) rfl (fa_stack hpre ho) (blw_fa hpre ho) hh
  -- the contract's frame
  have hfr' : SameOutside m.dmem d' (Wr m) := (hfr.trans hf).mono fun q h => by
    rcases h with h | h | h | h | h | h | h
    · exact h
    · exact .inl ⟨Stack m, by simp [wrL], scr_stack hpre (.inl h)⟩
    · obtain ⟨j, -, r, hr, hq⟩ := hH q h
      exact .inl ⟨r, List.mem_of_getElem? hr, hq⟩
    · exact wrO q (.inr h)
    · by_cases ho : OB q
      · exact wrO q (.inr ho)
      · have := hnew (q - nw.1).toNat (by unfold InRange at h; exact h)
        rw [inRange_back] at this
        exact wrO q (.inl (this ho))
    · exact .inl ⟨(base, size), by simp [wrL], h⟩
    · exact wrO q (.inl h)
  have hko' : KeptOut m.dmem d' (Blk0 m) := fun q hn hs => hko q (outO q hs hn) (hkod q hn hs)
  have hlv' : LiveK m d' := fun q hs hn => by
    have hd := hkod q hn hs
    have ho := outO q hs hn
    refine (hlv q hd ho fun hn0 he => dO q hd ho ?_).trans (hlvd q hs hn)
    · have := inRange_add (n := nw.2) (hnN hn0).1 (i := 0) (by omega)
      rw [BitVec.add_zero] at this
      rw [he]; exact this
  -- the kept vectors
  have hlk : ∀ v ∈ ks, capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v) := fun v hv hc => by
    have hV := hmem.vec v (List.mem_append_left _ hv)
    have hq : InRange (blkR d v 16).1 (blkR d v 16).2 (ptrAt d v) := by
      have := inRange_add (blk_nw hV) (i := 0) (by simp only [blkR, blkAt, hc, ↓reduceIte]; have := hV.capOk; omega)
      rwa [BitVec.add_zero] at this
    have ho := kO v hv _ hq
    refine hlv _ (kS v hv _ hq) ho fun hn0 he => ?_
    · have := inRange_add (n := nw.2) (hnN hn0).1 (i := 0) (by omega)
      rw [BitVec.add_zero] at this
      exact dO _ (kS v hv _ hq) ho (by rw [he]; exact this)
  have vk : ∀ v ∈ ks, VecAt d' v 16 ∧ vecP d' v = vecP d v ∧ blkR d' v 16 = blkR d v 16 := fun v hv => by
    have hV := hmem.vec v (List.mem_append_left _ hv)
    obtain ⟨e0, e8, e16⟩ := hdr_keep hf (hX v hv)
    refine ⟨vec_keep' hV e0 e8 e16 (hlk v hv) fun hc i hi => ?_, vecP_keep hf hV (hX v hv) (kX v hv),
      blkR_keep hf (hX v hv) 16⟩
    obtain ⟨-, -, o3, o4, -, -⟩ := hV.own hc
    have hq : InRange (blkR d v 16).1 (blkR d v 16).2 (ptrAt d v + BitVec.ofNat 64 i) := by
      simp only [blkR, blkAt, hc, ↓reduceIte]; exact inRange_add o4 hi
    rw [show (d'.get? _).isSome = (d.get? _).isSome by rw [hf _ (kX v hv _ hq)]]
    exact o3 i hi
  have hbl : ks.map (fun v => blkR d' v 16) = ks.map (fun v => blkR d v 16) :=
    List.map_congr_left fun v hv => (vk v hv).2.2
  refine ⟨hfr', hko', hlv', hws.keep hf fun p hp i hi => ?_, fun hl => hf.word fun i hi => fX i (by omega) (hl i hi),
    fun v hv => hdr_keep hf (hX v hv), vk, fun v hv => (vk v hv).2.2 ▸ hmem.nb v (List.mem_append_left _ hv),
    fun i hi => ?_, ?_, ?_, mk_vec hpre hfr' hko' hlv', fun v hv q hq => hf q (kX v hv q hq),
    fun i hi hH => hf _ (w5 (j := 2) (by decide) rfl (inRange_add (ps_nw hpre) hi)
      (fun h => ps_out hpre hi (scr_stack hpre (.inl h))) hH)⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have ho : 32 ≤ p.1 + i ∧ p.1 + i < 96 ∨ 152 ≤ p.1 + i ∧ p.1 + i < 216 := by
      simp only [svWs, rWs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only <;> omega
    exact fX _ (by omega) (hHw _ ho)
  · by_cases ho : OB (nw.1 + BitVec.ofNat 64 i)
    · exact nbO _ ho
    · have h := hnew i hi ho
      by_cases hb : Blk0 m (nw.1 + BitVec.ofNat 64 i)
      · exact .inl hb
      · refine .inr ?_
        cases e : m.dmem.get? (nw.1 + BitVec.ofNat 64 i) with
        | none => rfl
        | some x => have := hkod _ hb (by rw [e]; rfl); rw [h] at this; exact absurd this (by simp)
  · rw [hbl]
    exact hsep.sublist ((List.sublist_append_left _ _).append_left _)
  · intro r hr h1 h2
    obtain ⟨hnN', hnG⟩ := hnN h2
    rw [hbl] at hr
    rcases List.mem_append.mp hr with hr | hr
    · by_cases hb : r = (base, size)
      · subst hb; exact hnG.symm
      · obtain ⟨j, hj⟩ := List.getElem?_of_mem hr
        have hj5 : j < 5 := by
          have hl : j < 6 := by have := (List.getElem?_eq_some_iff.mp hj).1; simpa [wrL] using this
          refine Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hl) fun he => hb ?_
          subst he; simp only [wrL, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hj
          exact hj.symm
        refine (apart_of_out hnN' (by omega) (by omega) fun i hi hq => ?_).symm
        have hq' := inRange_add (wr_nw hpre r hr) hi
        exact dO _ (wr5_some hpre hkod hj5 hj hq') (wrOut hr hq') hq
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
      refine (apart_of_out hnN' (by omega) (by omega) fun i hi hq => ?_).symm
      have hq' := inRange_add (blk_nw (hmem.vec v (List.mem_append_left _ hv))) hi
      exact dO _ (kS v hv _ hq') (kO v hv _ hq') hq

/-- **The prover state as before** when `H` misses it. -/
theorem NewOut.psKeep (hpre : Pre m) (o : NewOut m H d d' ks nw) (hfr : SameOutside m.dmem d (Wr m))
    (hH : ∀ i < 256, ¬InRange H.1 H.2 (psP m + BitVec.ofNat 64 i)) (hsv : sV m ∈ ks) (hV : VecAt d (sV m) 16) :
    psAt m d' = psAt m d ∧ word d' (psP m) = word d (psP m) ∧
      (ProverTr.tOf d' (psP m)).n = (ProverTr.tOf d (psP m)).n := by
  have hb : ∀ i < 256, d'.get? (psP m + BitVec.ofNat 64 i) = d.get? (psP m + BitVec.ofNat 64 i) :=
    fun i hi => o.psB i hi (hH i hi)
  have hw : ∀ off, off + 8 ≤ 256 → word d' (psP m + BitVec.ofNat 64 off) = word d (psP m + BitVec.ofNat 64 off) :=
    fun off ho => word_shift fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hb _ (by omega)
  have hl : lenAt d' (sV m) = lenAt d (sV m) := (o.hdr _ hsv).2.2
  have e := (o.hdr _ hsv).2.1
  refine ⟨StackOpenHead.psOf_eq (fun q hq => ?_) ?_ ((mk_fr hpre o.fr).trans (mk_fr hpre hfr).symm), ?_, ?_⟩
  · have h := hb (q - psP m).toNat (by unfold InRange at hq; omega)
    rwa [inRange_back] at h
  · show elems d' (ptrAt d' (sV m)) 2 (lenAt d' (sV m)) = elems d (ptrAt d (sV m)) 2 (lenAt d (sV m))
    rw [hl, e]
    refine elems_moved fun i hi => o.blkB _ hsv _ ?_
    have := hV.le
    have hc' : capAt d (sV m) ≠ 0 := by omega
    obtain ⟨-, -, -, o4, -, -⟩ := hV.own hc'
    simp only [blkR, blkAt, hc', ↓reduceIte]
    exact inRange_add o4 (by omega)
  · rw [← BitVec.add_zero (psP m), hw 0 (by decide)]
  · show (word d' (psP m + BitVec.ofNat 64 224)).toNat = (word d (psP m + BitVec.ofNat 64 224)).toNat
    rw [hw 224 (by decide)]

omit [XHostV] in
/-- `Mem` of the kept vectors. -/
theorem memKeep (o : NewOut m H d d' ks nw) (hps : PSOk d' (psP m)) (hg : word d' (psP m) = 0)
    (hn4 : (ProverTr.tOf d' (psP m)).n ≤ 4) : Mem m d' ks :=
  ⟨fun v hv => (o.vec v hv).1, hps, o.sepK, o.nbK, hg, hn4⟩

omit [XHostV] in
/-- **`Mem` with the new block's vector appended.** -/
theorem memNew (o : NewOut m H d d' ks nw) {vn : BitVec 64} (hv : VecAt d' vn 16) (hb : blkR d' vn 16 = nw)
    (hps : PSOk d' (psP m)) (hg : word d' (psP m) = 0) (hn4 : (ProverTr.tOf d' (psP m)).n ≤ 4) :
    Mem m d' (ks ++ [vn]) := by
  refine ⟨fun v hv' => ?_, hps, ?_, fun v hv' => ?_, hg, hn4⟩
  · rcases List.mem_append.mp hv' with h | h
    · exact (o.vec v h).1
    · rw [List.mem_singleton.mp h]; exact hv
  · unfold X86.Pilot.ADCallees.Sep
    rw [List.map_append, ← List.append_assoc, List.pairwise_append]
    refine ⟨o.sepK, List.pairwise_singleton _ _, fun r hr r' hr' => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hr'
    subst hr'
    rw [hb]
    exact o.apN r hr
  · rcases List.mem_append.mp hv' with h | h
    · exact o.nbK v h
    · rw [List.mem_singleton.mp h, hb]; exact o.nb

end

end

end

end X86.Pilot.PSumNewKit
