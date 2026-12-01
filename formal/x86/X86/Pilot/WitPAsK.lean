module

public import X86.Pilot.WitPAsX

/-!
# `Witness::prove`'s `add_scalar` call: the objects it keeps

Through the walk to the call site and `add_scalar`: the frame from region 0's offset 32 (`as_fb`, `as_word`), a
byte the call allocated outside the stream's block (`as_heap`), a frame vector (`as_own`) or a vector by its words
(`as_ownS`) whose block misses the stream's, the hints' bytes (`as_mk`), a block apart from the transcript
(`nps_as`).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' psOf PSOk PsBytes vecE esAt)
open X86.Pilot.StackOpenHead (MkBytes StBytes)
open X86.Pilot.ConstraintsProveCuts (SBk MBk PsCap)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_ps bd_gone aG stkR nb2 mapped_get none_of_kept)

@[expose] public section

/-- A block apart from the transcript misses the stream's block. -/
theorem nps_sbk {m : MachineData} {d : DataMem} {p : BitVec 64} {n : Nat} (hn : NPs m d p n)
    {q : BitVec 64} (hq : InRange p n q) : ¬SBk d (psP m) q := fun hs => by
  have := (hn (q - p).toNat hq).2
  rw [add_sq] at this
  exact this (.inl hs)

section
variable [XHostV] [AllocModel]

/-- The walk's bytes and `add_scalar`'s window lie on the stack. -/
theorem as_stk {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {q : BitVec 64} (hx : InRange (G m + BitVec.ofNat 64 24) 8 q ∨
      InRange (G m + BitVec.ofNat 64 24 - BitVec.ofNat 64 (stack + 384)) (stack + 384) q) :
    InRange (Stack K m).1 (Stack K m).2 q := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have eW := cx_w hK hpre (w := stack + 384) (by omega_only [hK])
  have e24 : (G m + BitVec.ofNat 64 24).toNat = (G m).toNat + 24 :=
    toNat_add_ofNat _ _ (by omega_only [hg, h0, h8, a1, a2])
  rcases hx with hx | hx
  · exact stack_in hpre (by omega_only [hK]) (by rw [e24]; omega_only [hg, h0, a1, a2, hK])
      (by rw [e24]; omega_only [hg, h0, a1, a2, hK]) hx
  · exact stack_in hpre (by omega_only [hK]) (by rw [eW]; omega_only [hg, h0, a1, a2, hK])
      (by rw [eW]; omega_only [hg, h0, a1, a2, hK]) hx

/-- **The frame from offset 32** through the walk and `add_scalar`. -/
theorem as_fb {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {d2 : MachineData} (bd : Body K m st) (fz : FsZ m st.data.dmem) (h : AsC m st st1 d2)
    {i : Nat} (h1 : 32 ≤ i) (h2 : i < 87936) :
    d2.dmem.get? (G m + BitVec.ofNat 64 i) = st.data.dmem.get? (G m + BitVec.ofNat 64 i) := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have eW := cx_w hK hpre (w := stack + 384) (by omega_only [hK])
  have e24 : (G m + BitVec.ofNat 64 24).toNat = (G m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  obtain ⟨gM, gN, gA⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  have ex : (G m + BitVec.ofNat 64 i).toNat = (G m).toNat + i := toNat_add_ofNat _ _ (by omega)
  have hsq : InRange (Stack K m).1 (Stack K m).2 (G m + BitVec.ofNat 64 i) :=
    stack_in hpre (by omega) (b := G m) (n := 87936) (by omega) (by omega) (StackOpenPs.inR h2)
  refine as_keep hK hpre h (gM i h2) (fun hx => ?_) (fun hx => ?_) (fun hx => ?_) (fun hx => ?_)
    (stk_notS (by omega) hpre fz.2.2.1 hsq)
  · rw [inRange_iff base_nw, ex] at hx
    unfold Apart at gA
    omega
  · rw [inRange_iff (by rw [e24]; omega_only [hg, h0, h8, a1, a2]), e24, ex] at hx
    omega_only [hx, h1]
  · rw [inRange_iff (by rw [eW]; omega_only [hg, h0, h8, a1, a2, hK]), eW, ex] at hx
    omega_only [hx, h1, hg, h0, a1, a2, hK]
  · exact nb2 hpre.psS hpre.psN (stkR hpre (by omega)).2.1 (StackOpenPs.inR_shift (o := 24) hx (by decide)) hsq

/-- **A frame word from offset 32.** -/
theorem as_word {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {d2 : MachineData} (bd : Body K m st) (fz : FsZ m st.data.dmem) (h : AsC m st st1 d2)
    {x : Nat} (h1 : 32 ≤ x) (h2 : x + 8 ≤ 87936) :
    word d2.dmem (G m + BitVec.ofNat 64 x) = word st.data.dmem (G m + BitVec.ofNat 64 x) :=
  word_congr fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact as_fb hK hpre bd fz h (by omega) (by omega)

/-- **A frame word** by its offset from the body's RSP. -/
theorem as_fw {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {d2 : MachineData} (bd : Body K m st) (fz : FsZ m st.data.dmem) (h : AsC m st st1 d2)
    {x : Nat} (h2 : 32 + x + 8 ≤ 87936) : fw m d2.dmem x = fw m st.data.dmem x := by
  unfold fw
  rw [aG]
  exact as_word hK hpre bd fz h (by omega) h2

/-- **A byte the call allocated** outside the stream's block. -/
theorem as_heap {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {d2 : MachineData} (h : AsC m st st1 d2) {q : BitVec 64} (hd : (st.data.dmem.get? q).isSome)
    (hf : m.dmem.get? q = none ∨ PsBlocks m q) (hb : ¬InRange base size q) (hS : ¬SBk st.data.dmem (psP m) q) :
    d2.dmem.get? q = st.data.dmem.get? q := by
  have hns : ¬InRange (Stack K m).1 (Stack K m).2 q := fun hs => hf.elim (fun h0 => by
      have := mapped_get (stkR hpre (by omega)).1 hs; rw [h0] at this; exact absurd this (by decide))
    (hpre.stkB q hs)
  refine as_keep hK hpre h hd hb (fun hx => hns (as_stk hK hpre (.inl hx)))
    (fun hx => hns (as_stk hK hpre (.inr hx))) (fun hx => ?_) hS
  have hp := StackOpenPs.inR_shift (o := 24) hx (show 24 + 232 ≤ 280 by decide)
  exact hf.elim (fun h0 => by have := mapped_get hpre.psM hp; rw [h0] at this; exact absurd this (by decide))
    (hpre.psB q hp)

/-- **A frame vector** whose block misses the stream's, through the walk and `add_scalar`. -/
theorem as_own {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {d2 : MachineData} (bd : Body K m st) (fz : FsZ m st.data.dmem) (h : AsC m st st1 d2)
    {v : Nat}
    (hv1 : 32 ≤ v) (hv2 : v + 24 ≤ 87936) {xs : List V} (hO : OwnV m st.data.dmem (G m + BitVec.ofNat 64 v) xs)
    (hn : ∀ q, InRange (ptrAt st.data.dmem (G m + BitVec.ofNat 64 v))
      (capAt st.data.dmem (G m + BitVec.ofNat 64 v) * 16) q → ¬SBk st.data.dmem (psP m) q) :
    OwnV m d2.dmem (G m + BitVec.ofNat 64 v) xs := by
  obtain ⟨hV, hE, hF⟩ := hO
  have h24 : ∀ q, InRange (G m + BitVec.ofNat 64 v) 24 q → d2.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => by
      rw [← add_sq (G m + BitVec.ofNat 64 v) q, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact as_fb hK hpre bd fz h (by omega) (by unfold InRange at hq; omega)
  obtain ⟨hp, hl⟩ := StackOpenPs.hdr_in (a := G m + BitVec.ofNat 64 v) (o := 0) (by decide) h24
  have hw := StackOpenPs.word_in (a := G m + BitVec.ofNat 64 v) (o := 0) (by decide) h24
  simp only [at', BitVec.add_zero] at hp hl hw
  have hcap : capAt d2.dmem (G m + BitVec.ofNat 64 v) = capAt st.data.dmem (G m + BitVec.ofNat 64 v) := by
    unfold capAt; rw [hw]
  have hb : ∀ i < capAt st.data.dmem (G m + BitVec.ofNat 64 v) * 16,
      d2.dmem.get? (ptrAt st.data.dmem (G m + BitVec.ofNat 64 v) + BitVec.ofNat 64 i) =
        st.data.dmem.get? (ptrAt st.data.dmem (G m + BitVec.ofNat 64 v) + BitVec.ofNat 64 i) := fun i hi => by
    have hc0 : capAt st.data.dmem (G m + BitVec.ofNat 64 v) ≠ 0 := fun h0 => by rw [h0] at hi; omega
    obtain ⟨-, -, oM, oN, oG, -⟩ := hV.own hc0
    exact as_heap hK hpre h (oM i hi) (hF hc0 i hi) (not_inRange_of_apart oG oN base_nw hi)
      (hn _ (StackOpenPs.inR hi))
  refine ⟨WitPChal.vec_keepR hV h24 (fun hc0 => ?_) (fun hc0 i hi => by
    rw [hb i hi]; exact (hV.own hc0).2.2.1 i hi), ?_, fun hc0 i hi => ?_⟩
  · obtain ⟨-, -, oM, -, -, -⟩ := hV.own hc0
    have hs := oM 0 (Nat.mul_pos (Nat.pos_of_ne_zero hc0) (by decide))
    rw [BitVec.add_zero] at hs
    exact as_live hK hpre h hs (hn _ (inR_self (Nat.mul_pos (Nat.pos_of_ne_zero hc0) (by decide))))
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

/-- **A vector by its words** whose block misses the stream's, through the walk and `add_scalar`. -/
theorem as_ownS {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {d2 : MachineData} (h : AsC m st st1 d2) {c p n : BitVec 64} {xs : List V}
    (hO : OwnS m st.data.dmem c p n xs) (hn : ∀ q, InRange p (c.toNat * 16) q → ¬SBk st.data.dmem (psP m) q) :
    OwnS m d2.dmem c p n xs := by
  obtain ⟨hV, hF⟩ := hO
  have hb : ∀ i < c.toNat * 16,
      d2.dmem.get? (p + BitVec.ofNat 64 i) = st.data.dmem.get? (p + BitVec.ofNat 64 i) := fun i hi => by
      have hc0 : c.toNat ≠ 0 := fun h0 => by rw [h0] at hi; omega
      obtain ⟨-, -, oM, oN, oG⟩ := hV.own hc0
      exact as_heap hK hpre h (oM i hi) (hF hc0 i hi) (not_inRange_of_apart oG oN base_nw hi)
        (hn _ (StackOpenPs.inR hi))
  refine ⟨⟨hV.le, hV.capOk, fun hc0 => ?_, ?_⟩, hF⟩
  · obtain ⟨o1, o2, oM, oN, oG⟩ := hV.own hc0
    have hs := oM 0 (Nat.mul_pos (Nat.pos_of_ne_zero hc0) (by decide))
    rw [BitVec.add_zero] at hs
    refine ⟨o1, ?_, fun i hi => by rw [hb i hi]; exact oM i hi, oN, oG⟩
    rw [as_live hK hpre h hs (hn _ (inR_self (Nat.mul_pos (Nat.pos_of_ne_zero hc0) (by decide))))]
    exact o2
  · rw [← hV.els]
    refine StackOpenHead.esAt_congr fun x hx' => word_congr fun j hj => ?_
    have hle := hV.le
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hb (x + j) (by omega)

/-- **The hints' bytes** through the walk and `add_scalar`. -/
theorem as_mk {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {d2 : MachineData} (sep : ∃ dg, Sep K m dg st.data.dmem) (fz : FsZ m st.data.dmem)
    (h : AsC m st st1 d2) {q : BitVec 64} (hq : MkBytes st.data.dmem (psP m) q) :
    d2.dmem.get? q = st.data.dmem.get? q := by
  obtain ⟨dg, hs⟩ := sep
  have hg : MkBytes dg (psP m) q ∨ StBytes dg (psP m) q :=
    .inl ((Prove2BodyKit.mk_congr (fun q h => (hs q (.inl h)).1) q).mp hq)
  obtain ⟨e, s1, s2, s3, -⟩ := hs q hg
  have hmk := fz.2.2.2.2
  refine as_keep hK hpre h (by rw [e]; exact s1) s3 (fun hx => s2 (as_stk hK hpre (.inl hx)))
    (fun hx => s2 (as_stk hK hpre (.inr hx))) (fun hx => ?_) fun hx => (hmk.1 q hx).1 hq
  exact hmk.2 q hq (StackOpenPs.inR_shift (o := 24) hx (show 24 + 232 ≤ 256 by decide))

/-- **The prover state's bytes outside 24 to 256** through the walk and `add_scalar`. -/
theorem as_ps {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {d2 : MachineData} (bd : Body K m st) (fz : FsZ m st.data.dmem) (h : AsC m st st1 d2)
    {q : BitVec 64} (hq : InRange (psP m) 280 q) (hn : ¬InRange (psP m + BitVec.ofNat 64 24) 232 q) :
    d2.dmem.get? q = st.data.dmem.get? q := by
  have hns : ¬InRange (Stack K m).1 (Stack K m).2 q := nb2 hpre.psS hpre.psN (stkR hpre (by omega)).2.1 hq
  exact as_keep hK hpre h (mapped_get (bd_ps hpre bd) hq) (nb2 hpre.psG hpre.psN base_nw hq)
    (fun hx => hns (as_stk hK hpre (.inl hx))) (fun hx => hns (as_stk hK hpre (.inr hx))) hn
    (ps_notS hpre fz.2.2.1 hq)

end

end

end X86.Pilot.WitPHead
