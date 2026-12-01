module

public import X86.Pilot.ConstraintsProveSteps
public import X86.Cfg.TacKit
public import X86.Spec.EnvKit
public import X86.Pilot.ConstraintsProvePs

/-!
# `constraints::prove`: the steps' kit

The frame's numbers (`geo`: the pushes at `SA`, the body's RSP `G` aligned down to 32 bytes, region 0 of the walks
at `R0 = G - 32`), the stack below the saves (`Lo`), what every cut keeps carried through writes there (`body_lo`,
`heap_lo`), and the bytes the entry had kept (`mapped_ko`, `ro_keep`).
-/

namespace X86.Pilot.ConstraintsProveKit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.ConstraintsProveDefs X86.Pilot.ConstraintsProveCuts
open X86.Pilot.StackOpenDefs (PSOk PsBytes at')
open X86.Pilot.ConstraintsProvePs (psBytes_congr)

@[expose] public section

/-- Two ranges of a separated list. -/
theorem Sep.ap {l : List (BitVec 64 × Nat)} (h : Sep l) {i j : Nat} (hij : i < j) (hj : j < l.length) :
    l[i].2 ≠ 0 → l[j].2 ≠ 0 → Apart l[i].1 l[i].2 l[j].1 l[j].2 :=
  List.pairwise_iff_getElem.mp h i j (by omega) hj hij

/-- Bytes kept as data memory outside `R`, mapped. -/
theorem mapped_ko {d d' : DataMem} {R : BitVec 64 → Prop} (hko : KeptOut d d' R) {a : BitVec 64} {n : Nat}
    (hm : Mapped d a n) (hR : ∀ i < n, ¬R (a + BitVec.ofNat 64 i)) : Mapped d' a n :=
  fun i hi => hko _ (hR i hi) (hm i hi)

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- Region 0's base: 32 bytes below the body's RSP. -/
def R0 (m : MachineData) : BitVec 64 := G m - 32#64

/-- **The frame's numbers.** -/
theorem geo (hpre : Pre K Kc D m) :
    stack + K ≤ (rspOf m).toNat ∧ 1000 + Kc ≤ K ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧
    (W K m).toNat = (rspOf m).toNat - (stack + K) ∧ (SA m).toNat = (rspOf m).toNat - 48 ∧
    (G m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 800 ∧ (R0 m).toNat = (G m).toNat - 32 ∧
    (R0 m).toNat % 32 = 0 := by
  have h1 := hpre.stk.sp
  have h2 := hpre.kLo
  have h3 := hpre.stk.wNw
  unfold NoWrap at h3
  have hw : (W K m).toNat = (rspOf m).toNat - (stack + K) := toNat_below h1
  have hs : (SA m).toNat = (rspOf m).toNat - 48 := toNat_below (by omega)
  have ha := and_m32 (SA m)
  rw [hs] at ha
  have hg : (G m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 800 := by
    unfold G
    rw [show (800#64 : BitVec 64) = BitVec.ofNat 64 800 from rfl, toNat_below (by omega), ha]
  have hr : (R0 m).toNat = (G m).toNat - 32 := by
    unfold R0
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, toNat_below (by omega)]
  refine ⟨h1, h2, by omega, hw, hs, hg, hr, by omega⟩

/-- Region 0 lies in the stack, below the saves. -/
theorem r0_in (hpre : Pre K Kc D m) :
    (W K m).toNat ≤ (R0 m).toNat ∧ (R0 m).toNat + 832 ≤ (SA m).toNat := by
  obtain ⟨h1, h2, h3, hw, hs, hg, hr, -⟩ := geo hpre
  omega

theorem fa_nat (hpre : Pre K Kc D m) {o : Nat} (ho : o ≤ 800) : (fa m o).toNat = (G m).toNat + o := by
  obtain ⟨-, -, h3, -, -, hg, -⟩ := geo hpre
  exact toNat_add_ofNat _ _ (by omega)

omit [XHostV] [AllocModel] in
theorem r0_add (m : MachineData) (o : Nat) : R0 m + BitVec.ofNat 64 (o + 32) = fa m o := by
  unfold R0 fa
  rw [show o + 32 = 32 + o from Nat.add_comm _ _, BitVec.ofNat_add, ← BitVec.add_assoc,
    show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, BitVec.sub_add_cancel]

omit [XHostV] [AllocModel] in
theorem r0_32 (m : MachineData) : R0 m + BitVec.ofNat 64 32 = G m := by
  unfold R0
  exact BitVec.sub_add_cancel _ _

/-- Region 0 mapped at a cut. -/
theorem r0_map (hpre : Pre K Kc D m) {d : DataMem} (hko : KeptOut m.dmem d (PsBlocks m)) :
    Mapped d (R0 m) 832 ∧ NoWrap (R0 m) 832 := by
  obtain ⟨h1, h2, h3, hw, hs, hg, hr, -⟩ := geo hpre
  have h := part_ok (b := R0 m) (n := 832) hpre.stk.wMap hpre.stk.wNw (Kept.refl m.dmem) (by omega) (by omega)
  refine ⟨mapped_ko hko h.1 fun i hi hq => ?_, h.2⟩
  have := ((hpre.psBlk _ hq).1 (Stack K m) (by simp [wrL]))
  refine this ?_
  show InRange (W K m) (stack + K + 8) _
  have h4 := hpre.stk.wNw
  unfold NoWrap at h4
  rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- The stack below the saves. -/
def Lo (K : Nat) (m : MachineData) (q : BitVec 64) : Prop := (W K m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat

/-- A byte of the stack misses the registry. -/
theorem lo_reg (hpre : Pre K Kc D m) {q : BitVec 64} (hq : Lo K m q) : ∀ i < size, base + BitVec.ofNat 64 i ≠ q := by
  obtain ⟨h1, -, h3, hw, hs, -⟩ := geo hpre
  have wG := hpre.stk.wG
  have bnw := AllocModel.base_nw
  unfold Apart at wG
  unfold NoWrap at bnw
  intro i hi he
  obtain ⟨a, b⟩ := hq
  rw [← he, toNat_add_ofNat _ _ (by omega)] at a b
  omega

/-- A range apart from the stack misses every byte below the saves. -/
theorem lo_apart (hpre : Pre K Kc D m) {a : BitVec 64} {n : Nat} (hA : Apart a n (W K m) (stack + K + 8))
    (hn : NoWrap a n) {q : BitVec 64} (hq : Lo K m q) : ∀ i < n, a + BitVec.ofNat 64 i ≠ q := by
  obtain ⟨h1, -, h3, hw, hs, -⟩ := geo hpre
  unfold Apart at hA
  unfold NoWrap at hn
  intro i hi he
  obtain ⟨x, y⟩ := hq
  rw [← he, toNat_add_ofNat _ _ (by omega)] at x y
  omega

/-- The prover state's 280 bytes apart from the stack. -/
theorem ps_stack (hpre : Pre K Kc D m) : Apart (psP m) 280 (W K m) (stack + K + 8) ∧ NoWrap (psP m) 280 := by
  obtain ⟨h1, -, h3, -⟩ := geo hpre
  refine ⟨Apart.symm (Sep.ap hpre.wSep (i := 1) (j := 2) (by decide) (by simp [wrL])
    (by show stack + K + 8 ≠ 0; omega) (by simp [wrL])), (hpre.wMap (psP m, 280) (by simp)).2⟩

omit [XHostV] in
/-- **The transcript, through writes below the saves.** -/
theorem ps_lo {st : MachineState} (hB : Body K m st) {d' : DataMem} {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem d' X) (hX : ∀ q, X q → Lo K m q) : psAt m d' = psAt m st.data.dmem :=
  X86.Pilot.StackOpenPs.psOf_congr fun q hq => hf q fun hx => hB.psSt q hq (hX q hx)

omit [XHostV] [AllocModel] in
/-- **The transcript's vectors' blocks, the memories agreeing on the transcript's bytes.** -/
theorem psCap_congr {d d' : DataMem} {p : BitVec 64} (h : ∀ q, PsBytes d p q → d'.get? q = d.get? q)
    (q : BitVec 64) : PsCap d' p q ↔ PsCap d p q := by
  have h280 : ∀ q, InRange p 280 q → d'.get? q = d.get? q := fun q hq => h q (.inl hq)
  obtain ⟨sp, -⟩ := StackOpenPs.hdr_in (o := 232) (by decide) h280
  obtain ⟨mp, -⟩ := StackOpenPs.hdr_in (o := 256) (by decide) h280
  have sc : capAt d' (at' p 232) = capAt d (at' p 232) := by
    unfold capAt; rw [StackOpenPs.word_in (o := 232) (by decide) h280]
  have mc : capAt d' (at' p 256) = capAt d (at' p 256) := by
    unfold capAt; rw [StackOpenPs.word_in (o := 256) (by decide) h280]
  unfold PsCap
  rw [sp, mp, sc, mc]

omit [XHostV] [AllocModel] in
/-- **Nothing held, the pending count, the blocks, the stream's block off the hints, the hints off the state's first
256 bytes**, the memories agreeing on the transcript's bytes. -/
theorem ps_facts {d d' : DataMem} (hps : ∀ q, PsBytes d (psP m) q → d'.get? q = d.get? q)
    (hg : word d (psP m) = 0) (hn : (StackOpenDefs.psOf d (psP m)).t.n ≤ 4)
    (hc : ∀ q, PsCap d (psP m) q → OldFree m q)
    (hs : ∀ q, SBk d (psP m) q → ¬StackOpenHead.MkBytes d (psP m) q ∧ ¬MBk d (psP m) q)
    (hk : ∀ q, StackOpenHead.MkBytes d (psP m) q → ¬InRange (psP m) 256 q) :
    word d' (psP m) = 0 ∧ (StackOpenDefs.psOf d' (psP m)).t.n ≤ 4 ∧ (∀ q, PsCap d' (psP m) q → OldFree m q) ∧
      (∀ q, SBk d' (psP m) q → ¬StackOpenHead.MkBytes d' (psP m) q ∧ ¬MBk d' (psP m) q) ∧
      ∀ q, StackOpenHead.MkBytes d' (psP m) q → ¬InRange (psP m) 256 q := by
  have h280 : ∀ q, InRange (psP m) 280 q → d'.get? q = d.get? q := fun q hq => hps q (.inl hq)
  obtain ⟨sp, -⟩ := StackOpenPs.hdr_in (o := 232) (by decide) h280
  obtain ⟨mp, -⟩ := StackOpenPs.hdr_in (o := 256) (by decide) h280
  have sc : capAt d' (at' (psP m) 232) = capAt d (at' (psP m) 232) := by
    unfold capAt; rw [StackOpenPs.word_in (o := 232) (by decide) h280]
  have mc : capAt d' (at' (psP m) 256) = capAt d (at' (psP m) 256) := by
    unfold capAt; rw [StackOpenPs.word_in (o := 256) (by decide) h280]
  refine ⟨(word_congr fun i hi => hps _ (.inl (StackOpenPs.inR (by omega)))).trans hg, ?_,
    fun q hq => hc q ((psCap_congr hps q).mp hq), fun q hq => ?_,
    fun q h => hk q ((ConstraintsProvePs.mkBytes_congr hps q).mp h)⟩
  · rw [StackOpenPs.psOf_congr hps]; exact hn
  · have := hs q (by show InRange (ptrAt d _) (16 * capAt d _) q; rw [← sp, ← sc]; exact hq)
    refine ⟨fun h => this.1 ((ConstraintsProvePs.mkBytes_congr hps q).mp h), fun h => this.2 ?_⟩
    show InRange (ptrAt d _) (24 * capAt d _) q
    rw [← mp, ← mc]
    exact h

/-- **What every cut keeps, through writes below the saves.** -/
theorem body_lo (hpre : Pre K Kc D m) {st : MachineState} (hB : Body K m st) {d' : MachineData} {pc : Int64}
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d'.dmem X) (hX : ∀ q, X q → Lo K m q)
    (hk : Kept st.data.dmem d'.dmem) (hdf : d'.df = st.data.df) (hsp : rspOf d' = G m)
    (hbp : reg d' .rbp = SA m + 40#64) : Body K m ⟨d', pc⟩ := by
  obtain ⟨h1, -, h3, hw, hs, -⟩ := geo hpre
  obtain ⟨pA, pN⟩ := ps_stack hpre
  have hlv : ∀ q, live d'.dmem q = live st.data.dmem q :=
    live_eq hf fun i hi hx => lo_reg hpre (hX _ hx) i hi rfl
  have hpw : ∀ o, o + 8 ≤ 280 → word d'.dmem (psP m + BitVec.ofNat 64 o) =
      word st.data.dmem (psP m + BitVec.ofNat 64 o) := fun o ho => hf.word fun i hi hx => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    exact lo_apart hpre pA pN (hX _ hx) (o + i) (by omega) rfl
  have hv : ∀ o e, o + 24 ≤ 280 → VecAt st.data.dmem (at' (psP m) o) e → VecAt d'.dmem (at' (psP m) o) e :=
    fun o _ ho h => h.keep (hpw o (by omega))
      (by unfold ptrAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hpw (o + 8) (by omega))
      (by unfold lenAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add, hpw (o + 16) (by omega)]) hlv hk
  have hps : ∀ q, PsBytes st.data.dmem (psP m) q → d'.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => hf q fun hx => hB.psSt q hq (hX q hx)
  refine ⟨hsp, hbp, hB.saves.keep hf fun p hp i hi hx => ?_, hdf.trans hB.df, ?_, hB.ko.trans hk, ?_,
    ⟨hv 232 16 (by decide) hB.psOk.stream, hv 256 24 (by decide) hB.psOk.merkle⟩,
    fun q hq => hB.psSt q ((psBytes_congr hps q).mp hq), fun q hq => by
      have hq' := (psBytes_congr hps q).mp hq
      exact ⟨by rw [hps q hq']; exact (hB.psD q hq').1, (hB.psD q hq').2⟩,
    fun q hq => hB.psO q ((psBytes_congr hps q).mp hq), (ps_facts hps hB.gw hB.n4 hB.pcO hB.sm hB.mkO).1,
    (ps_facts hps hB.gw hB.n4 hB.pcO hB.sm hB.mkO).2.1, (ps_facts hps hB.gw hB.n4 hB.pcO hB.sm hB.mkO).2.2.1,
    (ps_facts hps hB.gw hB.n4 hB.pcO hB.sm hB.mkO).2.2.2.1, (ps_facts hps hB.gw hB.n4 hB.pcO hB.sm hB.mkO).2.2.2.2⟩
  · have hp1 : p.1 ≤ 48 := by
      simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have := (hX _ hx).2
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at this
    omega
  · refine (hB.fr.trans hf).mono fun q h => h.elim id fun hx => .inl ⟨Stack K m, by simp [wrL], ?_⟩
    obtain ⟨a, b⟩ := hX q hx
    show InRange (W K m) (stack + K + 8) q
    rw [inRange_iff (by omega)]
    omega
  · intro q hq hn
    rw [hlv q]
    exact hB.lv q hq hn

/-- **The owned blocks, through writes below the saves.** -/
theorem heap_lo (hpre : Pre K Kc D m) {d d' : DataMem} {bs : List (BitVec 64 × Nat)} (hH : Heap K m d bs)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ q, X q → Lo K m q) (hk : Kept d d')
    (hp : ∀ q, PsBytes d (psP m) q → ¬Lo K m q) : Heap K m d' bs := by
  have hlv : ∀ q, live d' q = live d q := live_eq hf fun i hi hx => lo_reg hpre (hX _ hx) i hi rfl
  have hps : ∀ q, PsBytes d (psP m) q → d'.get? q = d.get? q := fun q hq => hf q fun hx => hp q hq (hX q hx)
  exact ⟨hH.sep, hH.new, fun r hr => ⟨(hH.map r hr).1.of_kept hk, (hH.map r hr).2⟩,
    fun r hr hn => (hlv _).trans (hH.live r hr hn), fun r hr q hq => hH.ps r hr q ((psBytes_congr hps q).mp hq),
    fun r hr q hq => hH.pc r hr q ((psCap_congr hps q).mp hq), hH.rg⟩

/-- **A read-only byte keeps the entry's value** at a cut. -/
theorem ro_keep (hpre : Pre K Kc D m) {d : DataMem} (hfr : SameOutside m.dmem d (Wr K m)) {r : BitVec 64 × Nat}
    (hr : r ∈ roL m) {q : BitVec 64} (hq : InRange r.1 r.2 q) : d.get? q = m.dmem.get? q := by
  have hn := (hpre.roMap r hr).2
  have hm := (hpre.roMap r hr).1
  unfold NoWrap at hn
  refine hfr q fun hw => ?_
  rcases hw with ⟨w, hw, hq'⟩ | hn' | hb
  · have hA := hpre.roSep r hr w hw
    by_cases h0 : r.2 = 0
    · rw [inRange_iff (by omega)] at hq; omega
    by_cases h1 : w.2 = 0
    · unfold InRange at hq'; omega
    have hA := hA h0 h1
    have hwn : w.1.toNat + w.2 ≤ 2 ^ 64 := by
      simp only [wrL, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact (hpre.wMap _ (by simp)).2
      · exact (hpre.wMap _ (by simp)).2
      · exact (hpre.wMap _ (by simp)).2
      · exact AllocModel.base_nw
    unfold Apart at hA
    rw [inRange_iff (by omega)] at hq hq'
    omega
  · rw [inRange_iff (by omega)] at hq
    have := hm (q.toNat - r.1.toNat) (by omega)
    rw [show r.1 + BitVec.ofNat 64 (q.toNat - r.1.toNat) = q by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega, hn'] at this
    exact absurd this (by simp)
  · exact (hpre.psBlk q hb).2 r hr hq

/-- A read-only word keeps the entry's value at a cut. -/
theorem ro_word (hpre : Pre K Kc D m) {d : DataMem} (hfr : SameOutside m.dmem d (Wr K m)) {r : BitVec 64 × Nat}
    (hr : r ∈ roL m) {o : Nat} (ho : o + 8 ≤ r.2) :
    word d (r.1 + BitVec.ofNat 64 o) = word m.dmem (r.1 + BitVec.ofNat 64 o) := by
  have hn := (hpre.roMap r hr).2
  unfold NoWrap at hn
  refine word_congr fun i hi => ro_keep hpre hfr hr ?_
  rw [inRange_iff (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  omega

/-- A part of a read-only range, mapped at a cut. -/
theorem ro_map (hpre : Pre K Kc D m) {d : DataMem} (hko : KeptOut m.dmem d (PsBlocks m)) {r : BitVec 64 × Nat}
    (hr : r ∈ roL m) {o n : Nat} (hn0 : 0 < n) (ho : o + n ≤ r.2) :
    Mapped d (r.1 + BitVec.ofNat 64 o) n ∧ NoWrap (r.1 + BitVec.ofNat 64 o) n := by
  have hn := (hpre.roMap r hr).2
  unfold NoWrap at hn
  have e := toNat_add_ofNat r.1 o (by omega)
  have h := part_ok (b := r.1 + BitVec.ofNat 64 o) (n := n) (hpre.roMap r hr).1 hn (Kept.refl m.dmem)
    (by omega) (by omega)
  refine ⟨mapped_ko hko h.1 fun i hi hq => (hpre.psBlk _ hq).2 r hr ?_, h.2⟩
  rw [inRange_iff (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  omega

end

end

end X86.Pilot.ConstraintsProveKit
