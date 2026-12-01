module

public import X86.Pilot.WitPHKeep

/-!
# `Witness::prove`'s head: a walk that writes only an owned block

`BW m p n st st1`: between cuts, only `n` bytes at `p` changed, a block the call allocated, apart from the registry
and from the transcript (`NPs`). Through it: the registry (`bwLive`), `Body`, `Sep`, the transcript's bytes and the
transcript, the stack's bytes and frame words, the vectors whose blocks are apart from it.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt PsBytes psOf)
open X86.Pilot.WitPChal (G geo stkR nb2 aG)

@[expose] public section

section
variable [XHostV] [AllocModel]

omit [XHostV] in
/-- **A walk between cuts writing only an owned block's bytes.** -/
structure BW (m : MachineData) (p : BitVec 64) (n : Nat) (st st1 : MachineState) : Prop where
  sp : rspOf st1.data = rspOf st.data
  k1 : Kept st.data.dmem st1.data.dmem
  f1 : SameOutside st.data.dmem st1.data.dmem (InRange p n)
  df : st1.data.df = st.data.df
  fr : FreshB m p n
  nw : NoWrap p n
  g : Apart p n base size
  nps : NPs m st.data.dmem p n

/-- The block is off the stack. -/
theorem bwStk {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {p : BitVec 64} {n : Nat} {st st1 : MachineState} (h : BW m p n st st1) {q : BitVec 64} (hq : InRange p n q) :
    ¬InRange (Stack K m).1 (Stack K m).2 q :=
  fresh_stk hK hpre (fresh_in h.fr hq)

omit [XHostV] in
/-- The registry kept. -/
theorem bwLive {m : MachineData} {p : BitVec 64} {n : Nat} {st st1 : MachineState} (h : BW m p n st st1) :
    ∀ q, live st1.data.dmem q = live st.data.dmem q :=
  live_eq h.f1 fun _ hi => not_inRange_of_apart h.g.symm base_nw h.nw hi

omit [XHostV] in
/-- **A byte off the block** kept. -/
theorem bwOut {m : MachineData} {p : BitVec 64} {n : Nat} {st st1 : MachineState} (h : BW m p n st st1)
    {q : BitVec 64} (hq : ¬InRange p n q) : st1.data.dmem.get? q = st.data.dmem.get? q :=
  h.f1 q hq

/-- **A stack byte** kept. -/
theorem bwStkSame {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {p : BitVec 64} {n : Nat} {st st1 : MachineState} (h : BW m p n st st1) {q : BitVec 64}
    (hq : InRange (Stack K m).1 (Stack K m).2 q) : st1.data.dmem.get? q = st.data.dmem.get? q :=
  h.f1 q fun hx => bwStk hK hpre h hx hq

/-- **A frame word** kept. -/
theorem bwWord {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {p : BitVec 64} {n : Nat} {st st1 : MachineState} (h : BW m p n st st1) {x : Nat} (hx : x + 8 ≤ 87936) :
    word st1.data.dmem (G m + BitVec.ofNat 64 x) = word st.data.dmem (G m + BitVec.ofNat 64 x) := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  refine word_congr fun j hj => bwStkSame hK hpre h ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have e : (G m + BitVec.ofNat 64 (x + j)).toNat = (G m).toNat + (x + j) := toNat_add_ofNat _ _ (by omega)
  exact WitPChal.stack_in hpre (by omega) (b := G m + BitVec.ofNat 64 (x + j)) (n := 1) (by rw [e]; omega)
    (by rw [e]; omega) (by have := StackOpenPs.inR (a := G m + BitVec.ofNat 64 (x + j)) (o := 0) (n := 1) (by decide)
                           rwa [BitVec.add_zero] at this)

/-- **A frame word** by its offset from the body's RSP. -/
theorem bwFw {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {p : BitVec 64} {n : Nat} {st st1 : MachineState} (h : BW m p n st st1) {x : Nat} (hx : 32 + x + 8 ≤ 87936) :
    fw m st1.data.dmem x = fw m st.data.dmem x := by
  unfold fw; rw [aG]; exact bwWord hK hpre h hx

omit [XHostV] in
/-- **The transcript's bytes** kept. -/
theorem bwPs {m : MachineData} {p : BitVec 64} {n : Nat} {st st1 : MachineState} (h : BW m p n st st1) :
    ∀ q, PsBytes st.data.dmem (psP m) q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
  h.f1 q fun hx => by
    obtain ⟨i, hi, rfl⟩ := PushSiteKit.of_inRange hx
    exact (h.nps i hi).1 hq

/-- **`Body`** through the write. -/
theorem bwBody {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {p : BitVec 64} {n : Nat} {st st1 : MachineState} (bd : Body K m st) (h : BW m p n st st1) : Body K m st1 := by
  refine ⟨h.sp.trans bd.rsp, ⟨bd.cf.words.keep h.f1 fun w hw j hj hx => ?_, h.df.trans bd.cf.df,
    fun q hq hm => h.k1 q (bd.cf.kept q hq hm)⟩, (bd.fr.trans h.f1).mono fun q hc =>
      hc.elim id fun hc => ?_, fun q hq1 hb => ?_⟩
  · have gm := geo hpre (by omega)
    have hg := gm.g
    have h0 := gm.h0
    have h8 := gm.h8
    have a1 := gm.al1
    have a2 := gm.al2
    have pb := gm.pb
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hw
    have hp48 : w.1 ≤ 48 := by rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    have e : (PB m + BitVec.ofNat 64 (w.1 + j)).toNat = (PB m).toNat + (w.1 + j) := toNat_add_ofNat _ _ (by omega)
    exact bwStk hK hpre h hx (WitPChal.stack_in hpre (by omega) (b := PB m + BitVec.ofNat 64 (w.1 + j)) (n := 1)
      (by rw [e]; omega) (by rw [e]; omega)
      (by have := StackOpenPs.inR (a := PB m + BitVec.ofNat 64 (w.1 + j)) (o := 0) (n := 1) (by decide)
          rwa [BitVec.add_zero] at this))
  · rcases fresh_in h.fr hc with h' | h'
    · exact .inr (.inr (.inr (.inr (.inl h'))))
    · exact .inr (.inr (.inr (.inr (.inr h'))))
  · rw [bwLive h q]; exact bd.lv q hq1 hb

omit [XHostV] in
/-- **`Sep`** through the write. -/
theorem bwSep {K : Nat} {m : MachineData} {p : BitVec 64} {n : Nat} {st st1 : MachineState} (h : BW m p n st st1)
    (sep : ∃ dg, Sep K m dg st.data.dmem) : ∃ dg, Sep K m dg st1.data.dmem := by
  obtain ⟨dg, hs⟩ := sep
  refine ⟨dg, fun q hq => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs q hq
  exact ⟨(bwPs h q (sep_ps hs hq)).trans h1, h2, h3, h4, h5⟩

omit [XHostV] in
/-- **The transcript** through the write. -/
theorem bwTr {C : Callees} {R : Rep C} {m : MachineData} {p : BitVec 64} {n : Nat} {st st1 : MachineState}
    (h : BW m p n st st1) {rest : StackOpenModel.Mv Prove2Model.Openings} (tr : TrW C R m rest st) :
    TrW C R m rest st1 := by
  have hps := bwPs h
  have e : psOf st1.data.dmem (psP m) = psOf st.data.dmem (psP m) := StackOpenPs.psOf_congr hps
  refine ⟨by rw [e]; exact tr.1, StackOpenHead.psOk_keep2 tr.2
    (fun q hq => hps q (.inl (StackOpenPs.inR_shift (o := 232) hq (by decide)))) h.k1 fun q _ => bwLive h q⟩

/-- **A frame vector** whose block is apart from the written one. -/
theorem bwOwn {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {p : BitVec 64} {n : Nat} {st st1 : MachineState} (h : BW m p n st st1) {v : Nat} (hv : v + 24 ≤ 87936)
    {xs : List V} (hO : OwnV m st.data.dmem (G m + BitVec.ofNat 64 v) xs)
    (hA : capAt st.data.dmem (G m + BitVec.ofNat 64 v) ≠ 0 → n ≠ 0 →
      Apart (ptrAt st.data.dmem (G m + BitVec.ofNat 64 v)) (capAt st.data.dmem (G m + BitVec.ofNat 64 v) * 16) p n) :
    OwnV m st1.data.dmem (G m + BitVec.ofNat 64 v) xs := by
  obtain ⟨hV, hE, hF⟩ := hO
  have hw : ∀ x, x ≤ 16 → word st1.data.dmem (G m + BitVec.ofNat 64 v + BitVec.ofNat 64 x) =
      word st.data.dmem (G m + BitVec.ofNat 64 v + BitVec.ofNat 64 x) := fun x hx' => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact bwWord hK hpre h (by omega)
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
    refine h.f1 _ fun hx => ?_
    have hn : n ≠ 0 := fun h0 => by subst h0; exact WitPHead.inRange_zero hx
    exact not_inRange_of_apart (hA hc0 hn) (hV.own hc0).2.2.2.1 h.nw hi hx
  refine ⟨StackOpenHead.vecAt_keep hV hc hp hl (fun _ => bwLive h _) h.k1, ?_, fun hc0 i hi => ?_⟩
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

/-- **`HK`** through the write. -/
theorem bwHK {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {p : BitVec 64} {n : Nat} {st st1 : MachineState} (a : HK K m seg rl st) (h : BW m p n st st1)
    (hA : ∀ o ∈ old m st.data.dmem, n ≠ 0 → o.2 ≠ 0 → Apart o.1 o.2 p n)
    (hrbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp) : HK K m seg rl st1 := by
  have kf : ∀ x, x + 40 ≤ 87936 → fw m st1.data.dmem x = fw m st.data.dmem x := fun x hx => bwFw hK hpre h (by omega)
  have sg := a.seg
  have rlv := a.rl
  rw [aG] at sg rlv
  refine ⟨bwBody hK hpre a.bd h, bwSep h a.sep, a.sgL, a.rlL, ?_, ?_, ?_, ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hrbp.trans a.rbp, FsZ.keep (bwPs h) a.fz,
    onp_keep (bwPs h) (fun o ho => by rcases ho with rfl | rfl | rfl | rfl <;> exact kf _ (by decide)) a.onp⟩
  · rw [aG]
    exact bwOwn hK hpre h (by decide) sg fun hc hn =>
      hA (vb st.data.dmem (G m + BitVec.ofNat 64 (32 + 784))) (by simp [old, aG]) hn (by simp only [vb]; omega)
  · rw [aG]
    exact bwOwn hK hpre h (by decide) rlv fun hc hn =>
      hA (vb st.data.dmem (G m + BitVec.ofNat 64 (32 + 808))) (by simp [old, aG]) hn (by simp only [vb]; omega)
  · exact (kf 32 (by decide)).trans a.sg
  · exact (kf 552 (by decide)).trans a.sl
  · exact (kf 80 (by decide)).trans a.args.ps
  · exact (kf 336 (by decide)).trans a.args.self
  · exact (kf 184 (by decide)).trans a.args.depth
  · exact (kf 136 (by decide)).trans a.args.seg
  · exact (kf 160 (by decide)).trans a.args.inst
  · exact (kf 208 (by decide)).trans a.args.cmp
  · exact (kf 192 (by decide)).trans a.args.cmn

end

end

end X86.Pilot.WitPHead
