module

public import X86.Pilot.WitPHCall
public import X86.Pilot.WitPGrK
public import X86.Pilot.Prove2BodyKit

/-!
# `Witness::prove`'s head: what a call that writes only its slot, its stack and fresh bytes keeps

From a call site (`CS`) and a callee frame `CX`: the transcript (`hcTr`), the frame words outside the walk's bytes
and the slot (`hcWord`, `hcFw`), the bytes the call allocated (`hcFresh`), the vectors whose blocks it allocated
(`hcOwn`).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' vecE psOf PSOk PsBytes)
open X86.Pilot.StackOpenHead (MkBytes StBytes)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_ps bd_gone cfo_then aG mapped_get none_of_kept
  stkR nb2)
open X86.Pilot.StackOpenModel (Mv)
open X86.Pilot.Prove2Model (Openings)

@[expose] public section

section
variable [XHost] [AllocModel]

omit [XHost] [AllocModel] in
/-- The state's bytes: its 280, the stream's, the hints'. -/
theorem ps_cases {d : DataMem} {p q : BitVec 64} (h : PsBytes d p q) :
    InRange p 280 q ∨ StBytes d p q ∨ MkBytes d p q := by
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (.inl (.inr h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

/-- **The bytes the call changes** were not the state's at the cut. -/
theorem hcPs {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} (bd : Body K m st) (sep : ∃ dg, Sep K m dg st.data.dmem) {L : Nat} (h : CS m L st st1)
    {o n w : Nat} (hx : CXOk K o n w) {q : BitVec 64} (hq : PsBytes st.data.dmem (psP m) q)
    (hc : InRange (G m + BitVec.ofNat 64 24) L q ∨ CX m o n w st1.data q) : False := by
  obtain ⟨dg, hs⟩ := sep
  have hsd : StBytes st.data.dmem (psP m) q ∨ MkBytes st.data.dmem (psP m) q →
      MkBytes dg (psP m) q ∨ StBytes dg (psP m) q := fun h1 => h1.elim
    (fun h2 => .inr ((Prove2BodyKit.st_congr (fun q h => (hs q (.inr h)).1) q).mp h2))
    (fun h2 => .inl ((Prove2BodyKit.mk_congr (fun q h => (hs q (.inl h)).1) q).mp h2))
  rcases hcCls hK hpre h hx q hc with h' | h' | h'
  · rcases ps_cases hq with h1 | h1
    · exact nb2 hpre.psS hpre.psN (stkR hpre (by omega)).2.1 h1 h'
    · exact (hs q (hsd h1)).2.2.1 h'
  · rcases ps_cases hq with h1 | h1
    · exact nb2 hpre.psG hpre.psN base_nw h1 h'
    · exact (hs q (hsd h1)).2.2.2.1 h'
  · have hm : (st.data.dmem.get? q).isSome := by
      rcases ps_cases hq with h1 | h1
      · exact mapped_get (bd_ps hpre bd) h1
      · obtain ⟨e, s, -⟩ := hs q (hsd h1)
        rw [e]; exact s
    have := h.k1 q hm
    rw [h'] at this
    exact absurd this (by decide)

/-- **The transcript**, back from the call: the state's bytes and its vectors kept. -/
theorem hcTr {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} (bd : Body K m st) (sep : ∃ dg, Sep K m dg st.data.dmem) {L : Nat}
    (h : CS m L st st1) {o n w : Nat} (hx : CXOk K o n w)
    (hf : SameOutside st1.data.dmem st2.data.dmem (CX m o n w st1.data)) (hk : Kept st1.data.dmem st2.data.dmem)
    (hlv : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q)
    {rest : Mv Openings} (tr : TrW C R m rest st) : TrW C R m rest st2 := by
  have hps : ∀ q, PsBytes st.data.dmem (psP m) q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    (h.f1.trans hf) q fun hc => hcPs hK hpre bd sep h hx hq hc
  have e : psOf st2.data.dmem (psP m) = psOf st.data.dmem (psP m) := StackOpenPs.psOf_congr hps
  refine ⟨by rw [e]; exact tr.1, StackOpenHead.psOk_keep2 tr.2
    (fun q hq => hps q (.inl (StackOpenPs.inR_shift (o := 232) hq (by decide)))) (h.k1.trans hk) fun q hq => ?_⟩
  rw [hlv q (h.k1 q hq), hcWalkLive hK hpre h q]

/-- **A frame word** above the walk's bytes and outside the slot, through the walk and the call. -/
theorem hcWord {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} (bd : Body K m st) {L : Nat} (h : CS m L st st1) {o n w : Nat} (hx : CXOk K o n w)
    (hf : SameOutside st1.data.dmem st2.data.dmem (CX m o n w st1.data)) {x : Nat} (h1 : 24 + L ≤ x)
    (h2 : x + 8 ≤ 87936) (h3 : x + 8 ≤ o ∨ o + n ≤ x) :
    word st2.data.dmem (G m + BitVec.ofNat 64 x) = word st.data.dmem (G m + BitVec.ofNat 64 x) := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have ho := hx.on
  have hw := hx.w24
  have hL := h.L2
  have eW := cx_w hK hpre hw
  have eo : (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := toNat_add_ofNat _ _ (by omega)
  have e24 : (G m + BitVec.ofNat 64 24).toNat = (G m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  obtain ⟨gM, -, gA⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  refine (h.f1.trans hf).word fun j hj hc => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hc
  have ex : (G m + BitVec.ofNat 64 (x + j)).toNat = (G m).toNat + (x + j) := toNat_add_ofNat _ _ (by omega)
  rcases hc with h' | h' | h' | h' | h'
  · rw [inRange_iff (by rw [e24]; omega), e24, ex] at h'
    omega
  · rw [inRange_iff (by rw [eo]; omega), eo, ex] at h'
    omega
  · have := (gM.of_kept h.k1) (x + j) (by omega)
    rw [h'] at this
    exact absurd this (by decide)
  · rw [inRange_iff base_nw, ex] at h'
    unfold Apart at gA
    omega
  · rw [inRange_iff (by omega), eW, ex] at h'
    omega

/-- **A frame word** by its offset from the body's RSP. -/
theorem hcFw {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} (bd : Body K m st) {L : Nat} (h : CS m L st st1) {o n w : Nat} (hx : CXOk K o n w)
    (hf : SameOutside st1.data.dmem st2.data.dmem (CX m o n w st1.data)) {x : Nat} (h1 : 24 + L ≤ 32 + x)
    (h2 : 32 + x + 8 ≤ 87936) (h3 : 32 + x + 8 ≤ o ∨ o + n ≤ 32 + x) :
    fw m st2.data.dmem x = fw m st.data.dmem x := by
  unfold fw
  rw [aG]
  exact hcWord hK hpre bd h hx hf h1 h2 h3

/-- **A byte the call allocated** (data memory at the call, not the registry), through the walk and the call. -/
theorem hcFresh {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} {L : Nat} (h : CS m L st st1) {o n w : Nat} (hx : CXOk K o n w)
    (hf : SameOutside st1.data.dmem st2.data.dmem (CX m o n w st1.data)) {q : BitVec 64}
    (hq1 : (st1.data.dmem.get? q).isSome) (hm : m.dmem.get? q = none ∨ PsBlocks m q) (hb : ¬InRange base size q) :
    st2.data.dmem.get? q = st.data.dmem.get? q := by
  have sM := (stkR hpre (by omega)).1
  have noS : InRange (Stack K m).1 (Stack K m).2 q → False := fun hs => hm.elim
    (fun h' => by have := mapped_get sM hs; rw [h'] at this; exact absurd this (by decide)) (hpre.stkB q hs)
  refine (h.f1.trans hf) q fun hc => ?_
  rcases hcCls hK hpre h hx q hc with h' | h' | h'
  · exact noS h'
  · exact hb h'
  · rw [h'] at hq1; exact absurd hq1 (by decide)

/-- **A frame vector whose block the call allocated** (header above the walk's bytes, outside the slot), through
the walk and the call. -/
theorem hcOwn {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} (bd : Body K m st) {L : Nat} (h : CS m L st st1) {o n w : Nat} (hx : CXOk K o n w)
    (hf : SameOutside st1.data.dmem st2.data.dmem (CX m o n w st1.data)) (hk : Kept st1.data.dmem st2.data.dmem)
    (hlv : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q)
    {v : Nat} (hv1 : 24 + L ≤ v) (hv2 : v + 24 ≤ 87936) (hv3 : v + 24 ≤ o ∨ o + n ≤ v) {xs : List V}
    (hO : WitPHead.OwnV m st.data.dmem (G m + BitVec.ofNat 64 v) xs) :
    WitPHead.OwnV m st2.data.dmem (G m + BitVec.ofNat 64 v) xs := by
  obtain ⟨hV, hE, hF⟩ := hO
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have hL8 := h.L8
  have hk02 : Kept st.data.dmem st2.data.dmem := h.k1.trans hk
  have hw : ∀ x, x ≤ 16 → word st2.data.dmem (G m + BitVec.ofNat 64 v + BitVec.ofNat 64 x) =
      word st.data.dmem (G m + BitVec.ofNat 64 v + BitVec.ofNat 64 x) := fun x hx' => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hcWord hK hpre bd h hx hf (by omega) (by omega) (by omega)
  have hc : word st2.data.dmem (G m + BitVec.ofNat 64 v) = word st.data.dmem (G m + BitVec.ofNat 64 v) := by
    have := hw 0 (by decide)
    rwa [BitVec.add_zero] at this
  have hcap : capAt st2.data.dmem (G m + BitVec.ofNat 64 v) = capAt st.data.dmem (G m + BitVec.ofNat 64 v) := by
    unfold capAt; rw [hc]
  have hp : ptrAt st2.data.dmem (G m + BitVec.ofNat 64 v) = ptrAt st.data.dmem (G m + BitVec.ofNat 64 v) :=
    hw 8 (by decide)
  have hl : lenAt st2.data.dmem (G m + BitVec.ofNat 64 v) = lenAt st.data.dmem (G m + BitVec.ofNat 64 v) := by
    unfold lenAt; rw [hw 16 (by decide)]
  have hb : ∀ i < capAt st.data.dmem (G m + BitVec.ofNat 64 v) * 16,
      st2.data.dmem.get? (ptrAt st.data.dmem (G m + BitVec.ofNat 64 v) + BitVec.ofNat 64 i) =
        st.data.dmem.get? (ptrAt st.data.dmem (G m + BitVec.ofNat 64 v) + BitVec.ofNat 64 i) := fun i hi => by
    have hc0 : capAt st.data.dmem (G m + BitVec.ofNat 64 v) ≠ 0 := fun h0 => by rw [h0] at hi; omega
    obtain ⟨-, -, oM, -, oG, -⟩ := hV.own hc0
    exact hcFresh hK hpre h hx hf (h.k1 _ (oM i hi)) (hF hc0 i hi)
      (not_inRange_of_apart oG (hV.own hc0).2.2.2.1 base_nw hi)
  refine ⟨StackOpenHead.vecAt_keep hV hc hp hl (fun hc0 => ?_) hk02, ?_, fun hc0 i hi => ?_⟩
  · obtain ⟨-, -, oM, -, -, -⟩ := hV.own hc0
    have hs := oM 0 (Nat.mul_pos (Nat.pos_of_ne_zero hc0) (by decide))
    rw [BitVec.add_zero] at hs
    rw [hlv _ (h.k1 _ hs), hcWalkLive hK hpre h]
  · rw [← hE]
    unfold vecE
    rw [hp, hl]
    refine StackOpenHead.esAt_congr fun x hx' => word_congr fun j hj => ?_
    have hle := hV.le
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hb (x + j) (by omega)
  · rw [hcap] at hc0 hi
    rw [hp]
    exact hF hc0 i hi

end

end

end X86.Pilot.WitPHead
