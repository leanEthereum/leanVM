module

public import X86.Pilot.WitPHFree

/-!
# `Witness::prove`'s head: what `free` of a block the call owns keeps

Back from `free` (`hfCall`'s frame): the transcript (`hfTr`), bytes off the stack, the registry and the block
(`hfSame`), the frame words above the walk's bytes (`hfWord`, `hfFw`), a vector whose block lies apart from the freed
one (`hfOwn`).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' vecE psOf PSOk PsBytes)
open X86.Pilot.ConstraintsProveCuts (PsCap)
open X86.Pilot.StackOpenModel (Mv)
open X86.Pilot.Prove2Model (Openings)
open X86.Pilot.WitPChal (G geo stackPart stack_in bd_stk aG mapped_get none_of_kept)

@[expose] public section

/-- A vector through a change keeping its header, its block data memory and its registry entry. -/
theorem vecAt_keepO [AllocModel] {d d' : DataMem} {v : BitVec 64} {e : Nat} (h : VecAt d v e)
    (hw : word d' v = word d v) (hp : ptrAt d' v = ptrAt d v) (hlen : lenAt d' v = lenAt d v)
    (hmap : capAt d v ≠ 0 → Mapped d' (ptrAt d v) (capAt d v * e))
    (hlive : capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v)) : VecAt d' v e := by
  have hc' : capAt d' v = capAt d v := by unfold capAt; rw [hw]
  refine ⟨by rw [hlen, hc']; exact h.le, by rw [hc']; exact h.capOk, fun h0 => ?_⟩
  rw [hc'] at h0 ⊢
  rw [hp]
  obtain ⟨o1, o2, -, o4, o5, o6⟩ := h.own h0
  exact ⟨o1, by rw [hlive h0]; exact o2, hmap h0, o4, o5, o6⟩

/-- `vecAt_keepO` with the header's bytes kept. -/
theorem vecAt_keepO24 [AllocModel] {d d' : DataMem} {v : BitVec 64} {e : Nat} (h : VecAt d v e)
    (h24 : ∀ q, InRange v 24 q → d'.get? q = d.get? q)
    (hmap : capAt d v ≠ 0 → Mapped d' (ptrAt d v) (capAt d v * e))
    (hlive : capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v)) : VecAt d' v e := by
  obtain ⟨hp, hlen⟩ := StackOpenPs.hdr_in (a := v) (o := 0) (by decide) h24
  have hw := StackOpenPs.word_in (a := v) (o := 0) (by decide) h24
  rw [show at' v 0 = v from BitVec.add_zero _] at hp hlen hw
  exact vecAt_keepO h hw hp hlen hmap hlive

section
variable [XHostV] [AllocModel]

/-- **The transcript**, back from `free` of a block apart from it. -/
theorem hfTr {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} {L : Nat} (h : CS m L st st1) {p : BitVec 64} {n : Nat} (hn : 0 < n)
    (hP : NPs m st.data.dmem p n)
    (hps : ∀ q, PsBytes st.data.dmem (psP m) q → st2.data.dmem.get? q = st.data.dmem.get? q)
    (hko : ∀ q, ¬InRange p n q → (st1.data.dmem.get? q).isSome → (st2.data.dmem.get? q).isSome)
    (hlvO : ∀ q, q ≠ p → live st2.data.dmem q = live st1.data.dmem q) {rest : Mv Openings}
    (tr : TrW C R m rest st) : TrW C R m rest st2 := by
  have e : psOf st2.data.dmem (psP m) = psOf st.data.dmem (psP m) := StackOpenPs.psOf_congr hps
  have nb : ∀ q, PsCap st.data.dmem (psP m) q → ¬InRange p n q := fun q hq hx => by
    obtain ⟨j, hj, rfl⟩ := PushSiteKit.of_inRange hx
    exact (hP j hj).2 hq
  have hne : ∀ q, PsCap st.data.dmem (psP m) q → q ≠ p := fun q hq he => by
    subst he
    exact (hP 0 hn).2 (by rw [BitVec.add_zero]; exact hq)
  have h24 : ∀ o, o = 232 ∨ o = 256 → ∀ q, InRange (at' (psP m) o) 24 q →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun o ho q hq =>
    hps q (.inl (StackOpenPs.inR_shift (o := o) hq (by rcases ho with rfl | rfl <;> decide)))
  obtain ⟨sV, mV⟩ := tr.2
  refine ⟨by rw [e]; exact tr.1, vecAt_keepO24 sV (h24 232 (.inl rfl)) (fun h0 i hi => ?_) (fun h0 => ?_),
    vecAt_keepO24 mV (h24 256 (.inr rfl)) (fun h0 i hi => ?_) (fun h0 => ?_)⟩
  · have hc : PsCap st.data.dmem (psP m) (ptrAt st.data.dmem (at' (psP m) 232) + BitVec.ofNat 64 i) :=
      .inl (StackOpenPs.inR (by omega))
    obtain ⟨-, -, oM, -, -, -⟩ := sV.own h0
    exact hko _ (nb _ hc) (h.k1 _ (oM i hi))
  · have hc : PsCap st.data.dmem (psP m) (ptrAt st.data.dmem (at' (psP m) 232)) := .inl (by
      have := StackOpenPs.inR (a := ptrAt st.data.dmem (at' (psP m) 232)) (o := 0)
        (n := 16 * capAt st.data.dmem (at' (psP m) 232)) (by omega)
      rwa [BitVec.add_zero] at this)
    rw [hlvO _ (hne _ hc), hcWalkLive hK hpre h]
  · have hc : PsCap st.data.dmem (psP m) (ptrAt st.data.dmem (at' (psP m) 256) + BitVec.ofNat 64 i) :=
      .inr (StackOpenPs.inR (by omega))
    obtain ⟨-, -, oM, -, -, -⟩ := mV.own h0
    exact hko _ (nb _ hc) (h.k1 _ (oM i hi))
  · have hc : PsCap st.data.dmem (psP m) (ptrAt st.data.dmem (at' (psP m) 256)) := .inr (by
      have := StackOpenPs.inR (a := ptrAt st.data.dmem (at' (psP m) 256)) (o := 0)
        (n := 24 * capAt st.data.dmem (at' (psP m) 256)) (by omega)
      rwa [BitVec.add_zero] at this)
    rw [hlvO _ (hne _ hc), hcWalkLive hK hpre h]

/-- **A byte off the stack, the registry and the freed block**, data memory at the cut: kept through the walk and
`free`. -/
theorem hfSame {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} {L : Nat} (h : CS m L st st1) {p : BitVec 64} {n : Nat}
    (hf : SameOutside st1.data.dmem st2.data.dmem (FX p n st1.data)) {q : BitVec 64}
    (hq : (st.data.dmem.get? q).isSome) (hp : ¬InRange p n q) (hs : ¬InRange (Stack K m).1 (Stack K m).2 q)
    (hb : ¬InRange base size q) : st2.data.dmem.get? q = st.data.dmem.get? q := by
  have hx : CXOk K 32 0 stack := ⟨by decide, by decide, by omega⟩
  refine (h.f1.trans hf) q fun hc => ?_
  have hc' : InRange (G m + BitVec.ofNat 64 24) L q ∨ CX m 32 0 stack st1.data q := by
    rcases hc with h' | h'
    · exact .inl h'
    · rcases fx_cx h h' with h'' | h''
      · exact absurd h'' hp
      · exact .inr h''
  rcases hcCls hK hpre h hx q hc' with h' | h' | h'
  · exact hs h'
  · exact hb h'
  · have := h.k1 q hq; rw [h'] at this; exact absurd this (by decide)

/-- **A frame word** above the walk's bytes, through the walk and `free`. -/
theorem hfWord {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} (bd : Body K m st) {L : Nat} (h : CS m L st st1) {p : BitVec 64} {n : Nat}
    (hF : FreshB m p n) (hf : SameOutside st1.data.dmem st2.data.dmem (FX p n st1.data)) {x : Nat}
    (h1 : 24 + L ≤ x) (h2 : x + 8 ≤ 87936) :
    word st2.data.dmem (G m + BitVec.ofNat 64 x) = word st.data.dmem (G m + BitVec.ofNat 64 x) := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have hL := h.L2
  have eW := cx_w hK hpre (w := stack) (by omega)
  have e24 : (G m + BitVec.ofNat 64 24).toNat = (G m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  obtain ⟨gM, -, gA⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  refine (h.f1.trans hf).word fun j hj hc => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hc
  have ex : (G m + BitVec.ofNat 64 (x + j)).toNat = (G m).toNat + (x + j) := toNat_add_ofNat _ _ (by omega)
  rcases hc with h' | h'
  · rw [inRange_iff (by rw [e24]; omega), e24, ex] at h'
    omega
  rcases fx_cx h h' with h' | h' | h' | h' | h'
  · refine WitPHead.fresh_stk hK hpre (fresh_in hF h') (stack_in hpre (by omega) (n := 1) (by rw [ex]; omega)
      (by rw [ex]; omega) ?_)
    have := StackOpenPs.inR (a := G m + BitVec.ofNat 64 (x + j)) (o := 0) (n := 1) (by decide)
    rwa [BitVec.add_zero] at this
  · exact inRange_zero h'
  · have := (gM.of_kept h.k1) (x + j) (by omega)
    rw [h'] at this
    exact absurd this (by decide)
  · rw [inRange_iff base_nw, ex] at h'
    unfold Apart at gA
    omega
  · rw [inRange_iff (by omega), eW, ex] at h'
    omega

/-- **A frame word** above the return address, through `free` alone. -/
theorem hfWord1 {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} (bd : Body K m st) {L : Nat} (h : CS m L st st1) {p : BitVec 64} {n : Nat}
    (hF : FreshB m p n) (hf : SameOutside st1.data.dmem st2.data.dmem (FX p n st1.data)) {x : Nat}
    (h1 : 24 ≤ x) (h2 : x + 8 ≤ 87936) :
    word st2.data.dmem (G m + BitVec.ofNat 64 x) = word st1.data.dmem (G m + BitVec.ofNat 64 x) := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have eW := cx_w hK hpre (w := stack) (by omega)
  obtain ⟨gM, -, gA⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  refine hf.word fun j hj hc => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hc
  have ex : (G m + BitVec.ofNat 64 (x + j)).toNat = (G m).toNat + (x + j) := toNat_add_ofNat _ _ (by omega)
  rcases fx_cx h hc with h' | h' | h' | h' | h'
  · refine WitPHead.fresh_stk hK hpre (fresh_in hF h') (stack_in hpre (by omega) (n := 1) (by rw [ex]; omega)
      (by rw [ex]; omega) ?_)
    have := StackOpenPs.inR (a := G m + BitVec.ofNat 64 (x + j)) (o := 0) (n := 1) (by decide)
    rwa [BitVec.add_zero] at this
  · exact inRange_zero h'
  · have := (gM.of_kept h.k1) (x + j) (by omega)
    rw [h'] at this
    exact absurd this (by decide)
  · rw [inRange_iff base_nw, ex] at h'
    unfold Apart at gA
    omega
  · rw [inRange_iff (by omega), eW, ex] at h'
    omega

/-- **A frame word** by its offset from the body's RSP. -/
theorem hfFw {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} (bd : Body K m st) {L : Nat} (h : CS m L st st1) {p : BitVec 64} {n : Nat}
    (hF : FreshB m p n) (hf : SameOutside st1.data.dmem st2.data.dmem (FX p n st1.data)) {x : Nat}
    (h1 : 24 + L ≤ 32 + x) (h2 : 32 + x + 8 ≤ 87936) : fw m st2.data.dmem x = fw m st.data.dmem x := by
  unfold fw
  rw [aG]
  exact hfWord hK hpre bd h hF hf h1 h2

/-- **A frame vector whose block lies apart from the freed one**, through the walk and `free`. -/
theorem hfOwn {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} {L : Nat} (h : CS m L st st1) {p : BitVec 64} {n : Nat}
    (hn : 0 < n) (hN : NoWrap p n) (hf : SameOutside st1.data.dmem st2.data.dmem (FX p n st1.data))
    (hlvO : ∀ q, q ≠ p → live st2.data.dmem q = live st1.data.dmem q)
    {v : Nat} {xs : List V} (hO : OwnV m st.data.dmem (G m + BitVec.ofNat 64 v) xs)
    (hw : ∀ x, x = 0 ∨ x = 8 ∨ x = 16 →
      word st2.data.dmem (G m + BitVec.ofNat 64 (v + x)) = word st.data.dmem (G m + BitVec.ofNat 64 (v + x)))
    (hap : capAt st.data.dmem (G m + BitVec.ofNat 64 v) ≠ 0 →
      Apart (ptrAt st.data.dmem (G m + BitVec.ofNat 64 v)) (capAt st.data.dmem (G m + BitVec.ofNat 64 v) * 16) p n) :
    OwnV m st2.data.dmem (G m + BitVec.ofNat 64 v) xs := by
  obtain ⟨hV, hE, hFv⟩ := hO
  have hc : word st2.data.dmem (G m + BitVec.ofNat 64 v) = word st.data.dmem (G m + BitVec.ofNat 64 v) := by
    have := hw 0 (by simp)
    rwa [Nat.add_zero] at this
  have hcap : capAt st2.data.dmem (G m + BitVec.ofNat 64 v) = capAt st.data.dmem (G m + BitVec.ofNat 64 v) := by
    unfold capAt; rw [hc]
  have hp : ptrAt st2.data.dmem (G m + BitVec.ofNat 64 v) = ptrAt st.data.dmem (G m + BitVec.ofNat 64 v) := by
    unfold ptrAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hw 8 (by simp)
  have hl : lenAt st2.data.dmem (G m + BitVec.ofNat 64 v) = lenAt st.data.dmem (G m + BitVec.ofNat 64 v) := by
    unfold lenAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add, hw 16 (by simp)]
  have hb : ∀ i < capAt st.data.dmem (G m + BitVec.ofNat 64 v) * 16,
      st2.data.dmem.get? (ptrAt st.data.dmem (G m + BitVec.ofNat 64 v) + BitVec.ofNat 64 i) =
        st.data.dmem.get? (ptrAt st.data.dmem (G m + BitVec.ofNat 64 v) + BitVec.ofNat 64 i) := fun i hi => by
    have hc0 : capAt st.data.dmem (G m + BitVec.ofNat 64 v) ≠ 0 := fun h0 => by rw [h0] at hi; omega
    obtain ⟨-, -, oM, oN, oG, -⟩ := hV.own hc0
    exact hfSame hK hpre h hf (oM i hi) (not_inRange_of_apart (hap hc0) oN hN hi)
      (WitPHead.fresh_stk hK hpre (hFv hc0 i hi)) (not_inRange_of_apart oG oN base_nw hi)
  have hne : capAt st.data.dmem (G m + BitVec.ofNat 64 v) ≠ 0 → ptrAt st.data.dmem (G m + BitVec.ofNat 64 v) ≠ p :=
    fun hc0 he => by
      have ha := hap hc0
      rw [he] at ha
      unfold Apart at ha
      omega
  refine ⟨vecAt_keepO hV hc hp hl (fun hc0 i hi => ?_) (fun hc0 => ?_), ?_, fun hc0 i hi => ?_⟩
  · rw [hb i hi]
    obtain ⟨-, -, oM, -, -, -⟩ := hV.own hc0
    exact oM i hi
  · rw [hlvO _ (hne hc0), hcWalkLive hK hpre h]
  · rw [← hE]
    unfold vecE
    rw [hp, hl]
    refine StackOpenHead.esAt_congr fun x hx' => word_congr fun j hj => ?_
    have hle := hV.le
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hb (x + j) (by omega)
  · rw [hcap] at hc0 hi
    rw [hp]
    exact hFv hc0 i hi

end

end

end X86.Pilot.WitPHead
