module

public import X86.Pilot.PairInv
public import X86.Pilot.PairWalksB
public import X86.Spec.EnvKit

/-!
# `keccak_gkr::table::Summand::pair`: the frame, the entry, a lane's head and the exit

The frame's geometry (`gp`), what the walks and the callees keep (`fix_keep`, `keepL`, `accKeep`), the frame's
environment (`envO`), the callees' preconditions over the frame (`mulPre`, `redPre`); the entry (`entry`: the pushes,
the prologue, to the lane loop's head), a lane's two calls of `along` (`lane`, to the turn loop's head) and the exit
(`exit`). The turn's walk reads `low`, `high` and `constant` as regions of their own: the contract asks them apart
(`Apt`), as `pair`'s callers pass two halves of one row buffer and the summand's own constant.
-/

namespace X86.Pilot.PairSteps

open X86.Sym X86.Code.F.Pair_5591b055 X86.Pilot.PairWalks X86.Pilot.PairWalksB X86.Pilot.PairModel X86.Pilot.PairInv
open X86.Pilot.Along (along)

@[expose] public section

/-! ## Helpers -/

/-- A word outside a frame keeps its value. -/
theorem keepW {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {a : BitVec 64}
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hX : ∀ p, X p → p.toNat < a.toNat ∨ a.toNat + 8 ≤ p.toNat) : word d' a = word d a :=
  hf.word fun i hi h => by
    have := hX _ h
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega

/-- A walk's writes in region `r`, as intervals. -/
theorem frR [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState}
    {st' : MachineState} (hm : Match (Env.ofMachine d R (fun _ => 0) ret) S st'.data)
    (hwf : (Env.ofMachine d R (fun _ => 0) ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    {r : Nat} {b : BitVec 64} {sz : Nat} (hr : R[r]? = some (b, sz)) (hl : ∀ p ∈ lim, p.1 = r) :
    SameOutside d.dmem st'.data.dmem (fun q => ∃ p ∈ lim, b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2) :=
  (hm.sameOutside_within hwf hw).mono fun q ⟨p, hp, b', sz', hbq, h1, h2⟩ => ⟨p, hp, by
    simp only [Env.ofMachine_regions] at hbq
    rw [hl p hp, hr] at hbq
    cases hbq
    exact ⟨h1, h2⟩⟩

theorem lt64 {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem ofN_eq {n : Nat} (hn : n < 2 ^ 64) (x : BitVec 64) : BitVec.ofNat 64 n = x ↔ n = x.toNat :=
  ⟨fun h => by rw [← h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn], fun h => by rw [h, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]⟩

theorem shl6 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 6) = BitVec.ofNat 64 (64 * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]

theorem add_lit (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

/-- A walk's frame writes missing `o..o + n`. -/
theorem outLim {g x : Nat} {lim : List (Nat × Nat × Nat)} {o n : Nat}
    (hl : lim.all (fun q => decide (q.2.2 ≤ o) || decide (o + n ≤ q.2.1)) = true)
    (h : ∃ q ∈ lim, g + q.2.1 ≤ x ∧ x < g + q.2.2) : x < g + o ∨ g + o + n ≤ x := by
  obtain ⟨q, hq, h1, h2⟩ := h
  have := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  omega

/-- The rows and the constant apart: the turn's walk reads them as regions of their own. -/
structure Apt (m : MachineData) : Prop where
  lh : Apart (lowP m) (16 * 1600) (highP m) (16 * 1600)
  cl : Apart (cP m) (16 * 1600) (lowP m) (16 * 1600)
  ch : Apart (cP m) (16 * 1600) (highP m) (16 * 1600)

/-! ## Geometry -/

theorem geo {m : MachineData} (h : 2400 ≤ (rspOf m).toNat) :
    (SA m).toNat = (rspOf m).toNat - 48 ∧ (G m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 2304 := by
  have hsa : (SA m).toNat = (rspOf m).toNat - 48 := by
    unfold SA; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨hsa, ?_⟩
  unfold G
  have ha := and_m32 (SA m)
  rw [hsa] at ha
  rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat]
  omega

theorem sa48 (m : MachineData) : SA m + BitVec.ofNat 64 48 = rspOf m := BitVec.sub_add_cancel _ _

section
variable [XHostV]

theorem gp {m : MachineData} (hpre : Pre m) :
    (G m).toNat % 32 = 0 ∧ (G m).toNat + 2304 ≤ (SA m).toNat ∧ (SA m).toNat + 48 = (rspOf m).toNat ∧
      (SA m).toNat + 56 ≤ (G m).toNat + 2400 ∧ (G m).toNat + 2400 ≤ 2 ^ 64 := by
  obtain ⟨hsa, hg⟩ := geo hpre.kLo
  have k0 := hpre.kNw
  have hl := hpre.kLo
  unfold NoWrap at k0
  omega

theorem g_add {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < 2400) :
    (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := by
  obtain ⟨_, _, _, _, g5⟩ := gp hpre
  exact toNat_add_ofNat _ _ (by omega)

theorem sa_add {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < 56) :
    (SA m + BitVec.ofNat 64 o).toNat = (SA m).toNat + o := by
  obtain ⟨_, _, _, g4, g5⟩ := gp hpre
  exact toNat_add_ofNat _ _ (by omega)

/-- A part of the frame, mapped and not wrapping. -/
theorem mapP {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {o n : Nat} (h : o + n ≤ 2400)
    (hn : 0 < n) : Mapped d (G m + BitVec.ofNat 64 o) n ∧ NoWrap (G m + BitVec.ofNat 64 o) n := by
  have e := g_add hpre (o := o) (by omega)
  exact part_ok hpre.kMap hpre.kNw hk (by omega) (by omega)

theorem mapG {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (G m) 2304 ∧ NoWrap (G m) 2304 := by
  have h := mapP hpre hk (o := 0) (n := 2304) (by decide) (by decide)
  rwa [BitVec.add_zero] at h

theorem mapS {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (SA m) 56 ∧ NoWrap (SA m) 56 := by
  obtain ⟨_, g2, _, g4, g5⟩ := gp hpre
  exact part_ok hpre.kMap hpre.kNw hk (by omega) (by omega)

/-! ## What the walks and the callees keep -/

/-- The frame bytes a walk or a callee may write: all but the argument words at 80 and from 96 to 144. -/
def FW (m : MachineData) (p : BitVec 64) : Prop :=
  ((G m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat + 80) ∨ ((G m).toNat + 88 ≤ p.toNat ∧ p.toNat < (G m).toNat + 96) ∨
    ((G m).toNat + 144 ≤ p.toNat ∧ p.toNat < (G m).toNat + 2304)

omit [XHostV] in
theorem fwLim {m : MachineData} {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun q => decide (q.2.2 ≤ 80) || (decide (88 ≤ q.2.1) && decide (q.2.2 ≤ 96)) ||
      (decide (144 ≤ q.2.1) && decide (q.2.2 ≤ 2304))) = true)
    {p : BitVec 64} (h : ∃ q ∈ lim, (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) : FW m p := by
  obtain ⟨q, hq, h1, h2⟩ := h
  have := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  unfold FW
  omega

/-- A frame word outside a write keeps its value. -/
theorem keepG {m : MachineData} (hpre : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    {o : Nat} (ho : o + 8 ≤ 2400)
    (hX : ∀ p, X p → p.toNat < (G m).toNat + o ∨ (G m).toNat + o + 8 ≤ p.toNat) :
    word d' (G m + BitVec.ofNat 64 o) = word d (G m + BitVec.ofNat 64 o) := by
  obtain ⟨_, _, _, _, g5⟩ := gp hpre
  have hg := g_add hpre (o := o) (by omega)
  exact keepW hf (by omega) fun p hp => by rw [hg]; exact hX p hp

/-- A frame word outside a walk's decided writes keeps its value. -/
theorem keepL {m : MachineData} (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d' (fun q => ∃ p ∈ lim, (G m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + p.2.2))
    {o : Nat} (ho : o + 8 ≤ 2400) (hl : lim.all (fun q => decide (q.2.2 ≤ o) || decide (o + 8 ≤ q.2.1)) = true) :
    word d' (G m + BitVec.ofNat 64 o) = word d (G m + BitVec.ofNat 64 o) :=
  keepG hpre hf ho fun _ hp => outLim hl hp

/-- **What every point keeps, through a write of frame bytes.** -/
theorem fix_keep {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hF : Fix m st) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ p, X p → FW m p)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) : Fix m st' := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := gp hpre
  have hw : ∀ o, 80 ≤ o → o + 8 ≤ 144 → (o + 8 ≤ 88 ∨ 96 ≤ o) →
      word st'.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o h1 h2 h3 => keepG hpre hf (by omega) fun p hp => by have := hX p hp; unfold FW at this; omega
  have hs : ∀ o, o + 8 ≤ 56 → word st'.data.dmem (SA m + BitVec.ofNat 64 o) =
      word st.data.dmem (SA m + BitVec.ofNat 64 o) := fun o ho =>
    keepW hf (by rw [sa_add hpre (by omega)]; omega) fun p hp => by
      have := hX p hp; unfold FW at this; rw [sa_add hpre (by omega)]; omega
  refine ⟨hrbp.trans hF.rbp, fun o ho h8 => (hs o (by omega)).trans (hF.pushes o ho h8), ?_,
    (hw 80 (by decide) (by decide) (by decide)).trans hF.aOut, (hw 96 (by decide) (by decide) (by decide)).trans hF.aW,
    (hw 104 (by decide) (by decide) (by decide)).trans hF.aC, (hw 112 (by decide) (by decide) (by decide)).trans hF.aH,
    (hw 120 (by decide) (by decide) (by decide)).trans hF.aHN, (hw 128 (by decide) (by decide) (by decide)).trans hF.aL,
    (hw 136 (by decide) (by decide) (by decide)).trans hF.aWN,
    (hF.frame.trans hf).mono fun p hp => hp.elim id fun h => ?_, hF.kept.trans hk, hdf.trans hF.df⟩
  · have := hs 48 (by decide)
    rw [sa48] at this
    exact this.trans hF.ret
  · have := hX p h
    unfold FW at this
    exact (inRange_iff (by omega)).mpr (by omega)

/-- What a frame-only walk keeps: its writes miss the argument words. -/
theorem fix_walk {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hF : Fix m st) {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside st.data.dmem st'.data.dmem
      (fun q => ∃ p ∈ lim, (G m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + p.2.2))
    (hl : lim.all (fun q => decide (q.2.2 ≤ 80) || (decide (88 ≤ q.2.1) && decide (q.2.2 ≤ 96)) ||
      (decide (144 ≤ q.2.1) && decide (q.2.2 ≤ 2304))) = true)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) : Fix m st' :=
  fix_keep hpre hF hf (fun _ hp => fwLim hl hp) hrbp hdf hk

/-- The accumulators outside a write keep their values. -/
theorem accKeep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ p, X p → p.toNat < (G m).toNat + 992 ∨ (G m).toNat + 1504 ≤ p.toNat) {n : Nat} (h : AccD m d n) :
    AccD m d' n := fun k hk e he c hc q hq => by
  have := accOff_lt he hc hq
  rw [keepG hpre hf (o := 992 + 256 * k + accOff e c q) (by omega) fun p hp => by have := hX p hp; omega]
  exact h k hk e he c hc q hq

/-! ## The frame's environment -/

theorem envO {m : MachineData} (hpre : Pre m) {st : MachineState} (hk : Kept m.dmem st.data.dmem) (ret : BitVec 64) :
    (Env.ofMachine st.data [(G m, 2304)] (fun _ => 0) ret).WF ∧
      ∀ o, o + 8 ≤ 2304 → (Sym.load 0 o 8).eval (Env.ofMachine st.data [(G m, 2304)] (fun _ => 0) ret) =
        word st.data.dmem (G m + BitVec.ofNat 64 o) := by
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  exact ⟨Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (List.pairwise_singleton _ _), fun o ho => load_eq (r := 0) rfl hmG ho⟩

theorem matchO {m : MachineData} (hpre : Pre m) {st : MachineState} (hsp : rspOf st.data = G m + BitVec.ofNat 64 64)
    (ret : BitVec 64) : Match (Env.ofMachine st.data [(G m, 2304)] (fun _ => 0) ret) SO st.data := by
  obtain ⟨g1, _, _, _, _⟩ := gp hpre
  have h0 : Match (Env.ofMachine st.data [(G m, 2304)] (fun _ => 0) ret) (init [2304] [(.rsp, .ptr 0 64)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 64).symm, trivial⟩ trivial trivial trivial
  exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2304) rfl]; omega)

/-! ## The callees over the frame -/

theorem mulPre {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) {oS oR : Nat}
    (hs : MulUnreduced.selfOf d = G m + BitVec.ofNat 64 oS) (hr : MulUnreduced.rhsOf d = G m + BitVec.ofNat 64 oR)
    (ho : MulUnreduced.outOf d = G m + BitVec.ofNat 64 1760) (hsp : rspOf d = G m + BitVec.ofNat 64 56)
    (h1 : oS % 32 = 0) (h2 : oR % 32 = 0) (h3 : 64 ≤ oS) (h4 : 64 ≤ oR) (h5 : oS + 128 ≤ 1760) (h6 : oR + 128 ≤ 1760)
    (h7 : oS + 128 ≤ oR ∨ oR + 128 ≤ oS) : MulUnreduced.Pre d := by
  obtain ⟨hga, g1, g2, g3, g4⟩ := gp hpre
  have eS := g_add hpre (o := oS) (by omega)
  have eR := g_add hpre (o := oR) (by omega)
  have eO := g_add hpre (o := 1760) (by decide)
  have eK := g_add hpre (o := 56) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]; exact (mapP hpre hk (by omega) (by decide)).1
  · rw [hs]; exact (mapP hpre hk (by omega) (by decide)).2
  · rw [hr]; exact (mapP hpre hk (by omega) (by decide)).1
  · rw [hr]; exact (mapP hpre hk (by omega) (by decide)).2
  · rw [ho]; exact (mapP hpre hk (by decide) (by decide)).1
  · rw [ho]; exact (mapP hpre hk (by decide) (by decide)).2
  · rw [hsp]; exact (mapP hpre hk (by decide) (by decide)).1
  · rw [hsp]; exact (mapP hpre hk (by decide) (by decide)).2
  · rw [hs, eS]; omega
  · rw [hr, eR]; omega
  · rw [ho, eO]; omega
  · rw [hs, hr]; unfold Apart; rw [eS, eR]; omega
  · rw [hs, ho]; unfold Apart; rw [eS, eO]; omega
  · rw [hs, hsp]; unfold Apart; rw [eS, eK]; omega
  · rw [hr, ho]; unfold Apart; rw [eR, eO]; omega
  · rw [hr, hsp]; unfold Apart; rw [eR, eK]; omega
  · rw [ho, hsp]; unfold Apart; rw [eO, eK]; omega

/-- `G_SPILL` keeps its words: it is apart from the frame, the only bytes written. -/
theorem tabKeep {m : MachineData} (hpre : Pre m) {d : DataMem}
    (hf : SameOutside m.dmem d (fun p => InRange (G m) 2400 p)) {o : Nat} (ho : o + 8 ≤ 16) :
    word d (T + BitVec.ofNat 64 o) = word m.dmem (T + BitVec.ofNat 64 o) := by
  have tK := hpre.tK
  have t0 := hpre.tNw
  have k0 := hpre.kNw
  unfold Apart at tK
  unfold NoWrap at t0 k0
  refine keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => ?_
  rw [inRange_iff k0] at hp
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

theorem redPre {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hfr : SameOutside m.dmem d.dmem (fun p => InRange (G m) 2400 p))
    (ha : AccReduce.accOf d = G m + BitVec.ofNat 64 1760) (ho : AccReduce.outOf d = G m + BitVec.ofNat 64 224)
    (hsp : rspOf d = G m + BitVec.ofNat 64 56) : AccReduce.Pre d := by
  obtain ⟨hga, g1, g2, g3, g4⟩ := gp hpre
  have eA := g_add hpre (o := 1760) (by decide)
  have eO := g_add hpre (o := 224) (by decide)
  have eK := g_add hpre (o := 56) (by decide)
  have tK : Apart AccReduce.T 16 (G m) 2400 := hpre.tK
  have t0' : NoWrap AccReduce.T 16 := hpre.tNw
  unfold Apart at tK
  unfold NoWrap at t0'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hpre.tMap.of_kept hk, hpre.tNw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha]; exact (mapP hpre hk (by decide) (by decide)).1
  · rw [ha]; exact (mapP hpre hk (by decide) (by decide)).2
  · rw [ho]; exact (mapP hpre hk (by decide) (by decide)).1
  · rw [ho]; exact (mapP hpre hk (by decide) (by decide)).2
  · rw [hsp]; exact (mapP hpre hk (by decide) (by decide)).1
  · rw [hsp]; exact (mapP hpre hk (by decide) (by decide)).2
  · have := tabKeep hpre hfr (o := 0) (by decide)
    rw [BitVec.add_zero] at this
    rw [show AccReduce.T = T from rfl, this]; exact hpre.t0
  · rw [show AccReduce.T = T from rfl, tabKeep hpre hfr (o := 8) (by decide)]; exact hpre.t1
  · rw [ha, eA]; omega
  · rw [ho, eO]; omega
  · rw [ha, ho]; unfold Apart; rw [eA, eO]; omega
  · rw [ha, hsp]; unfold Apart; rw [eA, eK]; omega
  · rw [ha]; unfold Apart; rw [eA]; omega
  · rw [ho, hsp]; unfold Apart; rw [eO, eK]; omega
  · rw [ho]; unfold Apart; rw [eO]; omega
  · rw [hsp]; unfold Apart; rw [eK]; omega

end

end

end X86.Pilot.PairSteps
