module

public import X86.Pilot.WitPHOwnKit
public import X86.Pilot.WitPHEqtPre

/-!
# `Witness::prove`'s head: a walk from cut to cut that writes one range of the frame

`WS`: the walk wrote only `n` bytes from region 0's `lo` (above the return address), RSP back at `B`. What every cut
keeps survives it: `Body` (`hwBody`), `Sep` (`hwSep`), the transcript (`hwTr`), the bytes off the stack (`hwHeap`),
the frame words outside the range (`hwWord`), a frame vector whose header lies outside it (`hwOwn`).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' vecE psOf PSOk PsBytes)
open X86.Pilot.WitPChal (G geo stackPart stack_in bd_stk bd_ps mapped_get none_of_kept Sep.keep stkR nb2)

@[expose] public section

section
variable [XHostV] [AllocModel]

omit [XHostV] in
/-- **A walk between cuts** that wrote only `n` bytes from region 0's `lo`. -/
structure WS (m : MachineData) (lo n : Nat) (st st1 : MachineState) : Prop where
  sp : rspOf st1.data = B m
  k1 : Kept st.data.dmem st1.data.dmem
  f1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 lo) n)
  df : st1.data.df = st.data.df
  l24 : 24 ≤ lo
  lhi : lo + n ≤ 87936

/-- The walk's bytes are on the stack. -/
theorem ws_stk {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {lo n : Nat} (h : WS m lo n st st1) {q : BitVec 64}
    (hq : InRange (G m + BitVec.ofNat 64 lo) n q) : InRange (Stack K m).1 (Stack K m).2 q := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have hl := h.l24
  have hh := h.lhi
  exact stack_in hpre (by omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
    (by rw [toNat_add_ofNat _ _ (by omega)]; omega) hq

/-- The registry kept. -/
theorem hwLive {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {lo n : Nat} (h : WS m lo n st st1) :
    ∀ q, live st1.data.dmem q = live st.data.dmem q := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have hl := h.l24
  have hh := h.lhi
  have gA := (stackPart hpre (b := G m) (n := 87936) (by omega) (by omega)).2.2
  unfold Apart at gA
  have bn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at bn
  have eL : (G m + BitVec.ofNat 64 lo).toNat = (G m).toNat + lo := toNat_add_ofNat _ _ (by omega)
  refine live_eq h.f1 fun i hi hx => ?_
  rw [inRange_iff (by rw [eL]; omega), eL, toNat_add_ofNat _ _ (by omega)] at hx
  omega

/-- **`Body`** through the walk. -/
theorem hwBody {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} (bd : Body K m st) {lo n : Nat} (h : WS m lo n st st1) : Body K m st1 := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have pb := gm.pb
  have hl := h.l24
  have hh := h.lhi
  refine ⟨h.sp, ⟨bd.cf.words.keep h.f1 fun p hp j hj hx => ?_, h.df.trans bd.cf.df,
    fun q hq hm => h.k1 q (bd.cf.kept q hq hm)⟩, (bd.fr.trans h.f1).mono fun q hc =>
      hc.elim id fun hc => .inr (.inr (.inl (ws_stk hK hpre h hc))), fun q hq1 hb => ?_⟩
  · simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    have hp48 : p.1 ≤ 48 := by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
      toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at hx
    omega
  · rw [hwLive hK hpre h q]; exact bd.lv q hq1 hb

/-- **`Sep`** through the walk. -/
theorem hwSep {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {lo n : Nat} (h : WS m lo n st st1) (sep : ∃ dg, Sep K m dg st.data.dmem) :
    ∃ dg, Sep K m dg st1.data.dmem := by
  obtain ⟨dg, hs⟩ := sep
  exact ⟨dg, Sep.keep hs h.f1 fun q hq => .inl (ws_stk hK hpre h hq)⟩

/-- **A byte off the stack** kept. -/
theorem hwHeap {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {lo n : Nat} (h : WS m lo n st st1) {q : BitVec 64}
    (hq : ¬InRange (Stack K m).1 (Stack K m).2 q) : st1.data.dmem.get? q = st.data.dmem.get? q :=
  h.f1 q fun hx => hq (ws_stk hK hpre h hx)

/-- **The transcript's bytes** kept. -/
theorem hwPs {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} (sep : ∃ dg, Sep K m dg st.data.dmem) {lo n : Nat}
    (h : WS m lo n st st1) :
    ∀ q, PsBytes st.data.dmem (psP m) q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
  refine h.f1 q fun hx => ?_
  have hs := ws_stk hK hpre h hx
  obtain ⟨dg, hsg⟩ := sep
  rcases ps_cases hq with h1 | h1
  · exact nb2 hpre.psS hpre.psN (stkR hpre (by omega)).2.1 h1 hs
  · have h2 : StackOpenHead.MkBytes dg (psP m) q ∨ StackOpenHead.StBytes dg (psP m) q := h1.elim
      (fun h2 => .inr ((Prove2BodyKit.st_congr (fun q h => (hsg q (.inr h)).1) q).mp h2))
      (fun h2 => .inl ((Prove2BodyKit.mk_congr (fun q h => (hsg q (.inl h)).1) q).mp h2))
    exact (hsg q h2).2.2.1 hs

/-- **The transcript** through the walk. -/
theorem hwTr {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} (sep : ∃ dg, Sep K m dg st.data.dmem) {lo n : Nat}
    (h : WS m lo n st st1) {rest : StackOpenModel.Mv Prove2Model.Openings} (tr : TrW C R m rest st) :
    TrW C R m rest st1 := by
  have hps := hwPs hK hpre sep h
  have e : psOf st1.data.dmem (psP m) = psOf st.data.dmem (psP m) := StackOpenPs.psOf_congr hps
  refine ⟨by rw [e]; exact tr.1, StackOpenHead.psOk_keep2 tr.2
    (fun q hq => hps q (.inl (StackOpenPs.inR_shift (o := 232) hq (by decide)))) h.k1 fun q _ => ?_⟩
  exact hwLive hK hpre h q

/-- **A frame word** outside the walk's range. -/
theorem hwWord {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {lo n : Nat} (h : WS m lo n st st1) {x : Nat} (h2 : x + 8 ≤ 87936)
    (h3 : x + 8 ≤ lo ∨ lo + n ≤ x) :
    word st1.data.dmem (G m + BitVec.ofNat 64 x) = word st.data.dmem (G m + BitVec.ofNat 64 x) := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have hh := h.lhi
  refine h.f1.word fun j hj hc => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at hc
  omega

/-- **A frame word** by its offset from the body's RSP. -/
theorem hwFw {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {lo n : Nat} (h : WS m lo n st st1) {x : Nat} (h2 : 32 + x + 8 ≤ 87936)
    (h3 : 32 + x + 8 ≤ lo ∨ lo + n ≤ 32 + x) : fw m st1.data.dmem x = fw m st.data.dmem x := by
  unfold fw
  rw [WitPChal.aG]
  exact hwWord hK hpre h h2 h3

/-- **A frame vector** whose header lies outside the walk's range. -/
theorem hwOwn {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {lo n : Nat} (h : WS m lo n st st1) {v : Nat} (hv2 : v + 24 ≤ 87936)
    (hv3 : v + 24 ≤ lo ∨ lo + n ≤ v) {xs : List V} (hO : OwnV m st.data.dmem (G m + BitVec.ofNat 64 v) xs) :
    OwnV m st1.data.dmem (G m + BitVec.ofNat 64 v) xs := by
  obtain ⟨hV, hE, hF⟩ := hO
  have hw : ∀ x, x ≤ 16 → word st1.data.dmem (G m + BitVec.ofNat 64 v + BitVec.ofNat 64 x) =
      word st.data.dmem (G m + BitVec.ofNat 64 v + BitVec.ofNat 64 x) := fun x hx' => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hwWord hK hpre h (by omega) (by omega)
  have hc : word st1.data.dmem (G m + BitVec.ofNat 64 v) = word st.data.dmem (G m + BitVec.ofNat 64 v) := by
    have := hw 0 (by decide)
    rwa [BitVec.add_zero] at this
  have hcap : capAt st1.data.dmem (G m + BitVec.ofNat 64 v) = capAt st.data.dmem (G m + BitVec.ofNat 64 v) := by
    unfold capAt; rw [hc]
  have hp : ptrAt st1.data.dmem (G m + BitVec.ofNat 64 v) = ptrAt st.data.dmem (G m + BitVec.ofNat 64 v) :=
    hw 8 (by decide)
  have hl : lenAt st1.data.dmem (G m + BitVec.ofNat 64 v) = lenAt st.data.dmem (G m + BitVec.ofNat 64 v) := by
    unfold lenAt; rw [hw 16 (by decide)]
  have hb : ∀ i < capAt st.data.dmem (G m + BitVec.ofNat 64 v) * 16,
      st1.data.dmem.get? (ptrAt st.data.dmem (G m + BitVec.ofNat 64 v) + BitVec.ofNat 64 i) =
        st.data.dmem.get? (ptrAt st.data.dmem (G m + BitVec.ofNat 64 v) + BitVec.ofNat 64 i) := fun i hi => by
    have hc0 : capAt st.data.dmem (G m + BitVec.ofNat 64 v) ≠ 0 := fun h0 => by rw [h0] at hi; omega
    exact hwHeap hK hpre h (fresh_stk hK hpre (hF hc0 i hi))
  refine ⟨StackOpenHead.vecAt_keep hV hc hp hl (fun _ => hwLive hK hpre h _) h.k1, ?_, fun hc0 i hi => ?_⟩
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
