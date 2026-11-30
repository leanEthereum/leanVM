module

public import X86.Pilot.LeafBalanceRoundDefs
public import X86.Pilot.LeafBalanceLayerKit
public import X86.Pilot.LeafBalanceLayerChi

/-!
# `prove_balance`: what a round's points keep through writes

`vec16_keep`: a vector of 16-byte elements through writes missing its header and block. `RC.keep`: `RC` through
writes to the stack, the prover state, the registry and fresh bytes that miss the frame's words it reads (8, 24 to 40,
64, 80 to 120, 128 to 144, `chi` and the rows at 376 to 544, the levels' headers at 1728, the trees' fields at 2080).
`RC.ofCS`, `own_cs`: a round's cut as `RC` and its blocks as `rcBlks ++ spBlks`.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceCallees X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (esAt vecE at' psOf PsBytes)

@[expose] public section

/-! ## The blocks of `rcBlks` -/

section
variable {d : DataMem} {m : MachineData} {Z : List (BitVec 64 × Nat)} {r : BitVec 64 × Nat}

theorem mem_rc_tree (h : r ∈ treeBlks d (fa m 2080)) : r ∈ rcBlks d m ++ Z :=
  List.mem_append_left _ (List.mem_append_left _ h)

theorem mem_rc_pt : (word d (fa m 88), 16 * (word d (fa m 128)).toNat) ∈ rcBlks d m ++ Z :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..))

theorem mem_rc_chi : blkR d (fa m 376) 16 ∈ rcBlks d m ++ Z :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

theorem mem_rc_lv {t : Nat} (ht : t < 3) (h : r ∈ lvBlks d (fa m (400 + 48 * t))) : r ∈ rcBlks d m ++ Z :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, List.mem_append_left _ h⟩))))

theorem mem_rc_lev {t : Nat} (ht : t < 3) (h : r ∈ levBlks d (fa m (1728 + 24 * t))) : r ∈ rcBlks d m ++ Z :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, List.mem_append_right _ h⟩))))

end

section
variable [XHost] [AllocModel]

omit [XHost] in
/-- **A vector of 16-byte elements in place**, its header and block kept. -/
theorem vec16_keep {d d' : DataMem} {v : BitVec 64} (h : VecAt d v 16) (hh : Ag d d' v 24)
    (hb : Ag d d' (blkR d v 16).1 (blkR d v 16).2) (hl : (blkR d v 16).2 ≠ 0 → live d' (blkR d v 16).1 =
      live d (blkR d v 16).1) :
    VecAt d' v 16 ∧ vecE d' v = vecE d v ∧ blkR d' v 16 = blkR d v 16 ∧ capAt d' v = capAt d v := by
  have w0 : word d' v = word d v := by have := hh.word (o := 0) (by decide); rwa [at_zero] at this
  have w8 : ptrAt d' v = ptrAt d v := hh.word (o := 8) (by decide)
  have w16 : lenAt d' v = lenAt d v := by
    unfold lenAt; rw [show v + BitVec.ofNat 64 16 = at' v 16 from rfl, hh.word (o := 16) (by decide)]
  have hc : capAt d' v = capAt d v := by unfold capAt; rw [w0]
  simp only [blkR, blkAt_eq] at hb hl
  refine ⟨vecAt_move h (by decide) w0 w8 (Nat.le_of_eq w16) (fun h0 => hl (Nat.mul_ne_zero h0 (by decide))) hb
    (fun h0 => (h.own h0).2.2.2.2.2), vecE_move h w8 w16 (ag_comm hb), ?_, hc⟩
  simp only [blkR, blkAt_eq, w8, hc]

omit [XHost] in
/-- **`RC` through writes** that keep its blocks and miss the frame's words `RC` reads, the transcript's state
kept. -/
theorem RC.keepAg {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}
    {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V}
    {L : LSt} {chi : List V} {st st' : MachineState} (h : RC C I K m al be point ls lam j r L chi st)
    (hb : Body K m st') {Z : List (BitVec 64 × Nat)}
    (hag : ∀ r ∈ rcBlks st.data.dmem m ++ Z, Ag st.data.dmem st'.data.dmem r.1 r.2)
    (hlB : ∀ r ∈ rcBlks st.data.dmem m ++ Z, r.2 ≠ 0 → live st'.data.dmem r.1 = live st.data.dmem r.1)
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hF : ∀ q, X q → ¬InRange (fa m 8) 8 q ∧ ¬InRange (fa m 24) 16 q ∧ ¬InRange (fa m 64) 8 q ∧
      ¬InRange (fa m 80) 40 q ∧ ¬InRange (fa m 128) 16 q ∧ ¬InRange (fa m 376) 168 q ∧ ¬InRange (fa m 1728) 72 q ∧
      ¬InRange (fa m 2080) 264 q)
    (hps : psOf st'.data.dmem (psR m) = psOf st.data.dmem (psR m)) :
    RC C I K m al be point ls lam j r L chi st' ∧ rcBlks st'.data.dmem m = rcBlks st.data.dmem m ∧
      ∀ r ∈ rcBlks st.data.dmem m ++ Z, Ag st.data.dmem st'.data.dmem r.1 r.2 ∧
        (r.2 ≠ 0 → live st'.data.dmem r.1 = live st.data.dmem r.1) := by
  have hR : ∀ {o n : Nat}, (∀ q, X q → ¬InRange (fa m o) n q) → Ag st.data.dmem st'.data.dmem (fa m o) n :=
    fun hn => Ag.of_same hf fun q hq hx => hn q hx hq
  have a8 := hR fun q hx => (hF q hx).1
  have a24 := hR fun q hx => (hF q hx).2.1
  have a64 := hR fun q hx => (hF q hx).2.2.1
  have a80 := hR fun q hx => (hF q hx).2.2.2.1
  have a128 := hR fun q hx => (hF q hx).2.2.2.2.1
  have a376 := hR fun q hx => (hF q hx).2.2.2.2.2.1
  have a1728 := hR fun q hx => (hF q hx).2.2.2.2.2.2.1
  have a2080 := hR fun q hx => (hF q hx).2.2.2.2.2.2.2
  have wF : ∀ {o n : Nat}, Ag st.data.dmem st'.data.dmem (fa m o) n → ∀ i, i + 8 ≤ n →
      word st'.data.dmem (fa m (o + i)) = word st.data.dmem (fa m (o + i)) := fun ha i hi => by
    have := ha.word (o := i) hi; rwa [at_fa] at this
  have w88 := wF a80 8 (by decide)
  have w128 := wF a128 0 (by decide)
  have hR' : ∀ t < 3, LvAt st'.data.dmem (fa m (400 + 48 * t)) (L.rows.getD t [], L.ones.getD t []) ∧
      lvBlks st'.data.dmem (fa m (400 + 48 * t)) = lvBlks st.data.dmem (fa m (400 + 48 * t)) := fun t ht => by
    refine LvAt.congr (h.rows t ht) ?_ (fun r hr => hag r (mem_rc_lv ht hr)) (fun r hr => hlB r (mem_rc_lv ht hr))
    have := a376.sub (o := 24 + 48 * t) (w := 48) (by omega)
    rwa [at_fa, show 376 + (24 + 48 * t) = 400 + 48 * t by omega] at this
  have hL : ∀ t < 3, LevelsAt st'.data.dmem (fa m (1728 + 24 * t)) ((ls.getD t []).dropLast) ∧
      levBlks st'.data.dmem (fa m (1728 + 24 * t)) = levBlks st.data.dmem (fa m (1728 + 24 * t)) := fun t ht => by
    refine LevelsAt.keep (h.lvs t ht) ?_ (fun r hr => hag r (mem_rc_lev ht hr))
      (fun r hr => hlB r (mem_rc_lev ht hr))
    have := a1728.sub (o := 24 * t) (w := 24) (by omega)
    rwa [at_fa] at this
  have hT := TreesAt.congr h.tr a2080 (fun r hr => hag r (mem_rc_tree hr)) (fun r hr => hlB r (mem_rc_tree hr))
  obtain ⟨c1, c2, c3, c4⟩ := h.chiV
  have hC := vec16_keep c1 (by have := a376.sub (o := 0) (w := 24) (by decide); rwa [at_zero] at this)
    (hag _ mem_rc_chi) (hlB _ mem_rc_chi)
  have hrc : rcBlks st'.data.dmem m = rcBlks st.data.dmem m := by
    unfold rcBlks
    rw [hT.2, w88, w128, hC.2.2.1]
    congr 3
    exact flatMap_congr' fun t ht => by
      have ht := List.mem_range.mp ht
      rw [(hR' t ht).2, (hL t ht).2]
  refine ⟨⟨hb, h.le, h.n3, h.ws.keep hf fun p hp i hi hx => ?_, ?_, ?_, ⟨hC.1, hC.2.1.trans c2, c3,
    by rw [hC.2.2.2]; exact c4⟩, fun t ht => (hR' t ht).1, hT.1, fun t ht => (hL t ht).1, ?_, h.pb,
    by rw [w88, w128]; exact h.pg⟩, hrc,
    fun r hr => ⟨hag r hr, hlB r hr⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rw [b_add] at hx
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hF _ hx).2.1 (inF m (by omega) (by omega))
    · exact (hF _ hx).2.2.2.1 (inF m (by omega) (by omega))
    · exact (hF _ hx).2.1 (inF m (by omega) (by omega))
    · exact (hF _ hx).2.2.2.1 (inF m (by omega) (by omega))
    · exact (hF _ hx).2.2.2.1 (inF m (by omega) (by omega))
    · exact (hF _ hx).2.2.2.2.1 (inF m (by omega) (by omega))
  · obtain ⟨v1, v2⟩ := h.rv
    have w8 := wF a8 0 (by decide)
    rw [Nat.add_zero] at w8
    refine ⟨by rw [w8]; exact v1, fun x hx => ?_⟩
    rw [wF a80 24 (by decide), wF a64 0 (by decide)]
    exact v2 x hx
  · obtain ⟨p1, p2, p3⟩ := h.pt
    rw [w88, w128]
    exact ⟨by rw [esAt_ag p2 (hag _ mem_rc_pt)]; exact p1, p2, p3⟩
  · obtain ⟨n, hn⟩ := h.cont
    refine ⟨n, ?_⟩
    unfold CT0 at hn ⊢
    rw [hps]
    exact hn

/-- **`RC` through writes** to the stack, the prover state, the registry and fresh bytes, missing the frame's words
`RC` reads; the registry's live entries and data memory kept, the transcript's state kept. -/
theorem RC.keep {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData} (hpre : Pre C I K m)
    {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V}
    {L : LSt} {chi : List V} {st st' : MachineState} (h : RC C I K m al be point ls lam j r L chi st)
    (hb : Body K m st') {Z : List (BitVec 64 × Nat)} (hown : Own K m st.data.dmem (rcBlks st.data.dmem m ++ Z))
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ q, X q → InRange (Stack K m).1 (Stack K m).2 q ∨ InRange (psR m) 280 q ∨ InRange base size q ∨
      st.data.dmem.get? q = none)
    (hF : ∀ q, X q → ¬InRange (fa m 8) 8 q ∧ ¬InRange (fa m 24) 16 q ∧ ¬InRange (fa m 64) 8 q ∧
      ¬InRange (fa m 80) 40 q ∧ ¬InRange (fa m 128) 16 q ∧ ¬InRange (fa m 376) 168 q ∧ ¬InRange (fa m 1728) 72 q ∧
      ¬InRange (fa m 2080) 264 q)
    (hl : LiveK st.data.dmem st'.data.dmem) (hps : psOf st'.data.dmem (psR m) = psOf st.data.dmem (psR m)) :
    RC C I K m al be point ls lam j r L chi st' ∧ rcBlks st'.data.dmem m = rcBlks st.data.dmem m ∧
      ∀ r ∈ rcBlks st.data.dmem m ++ Z, Ag st.data.dmem st'.data.dmem r.1 r.2 ∧
        (r.2 ≠ 0 → live st'.data.dmem r.1 = live st.data.dmem r.1) := by
  have hag := Own.ag hown hf hX (LeafBalanceStepKit.stack_ok hpre).1 hpre.psN
  exact RC.keepAg h hb hag (liveB hl hown hag) hf hF hps

/-- The offsets (from `b0`) a round's walk must not write: what `RC` reads. -/
def avoidR : List (Nat × Nat) :=
  [(40, 48), (56, 72), (96, 104), (112, 152), (160, 176), (408, 576), (1760, 1832), (2112, 2376)]

/-- A round's walk's write ranges in region 0 miss `avoidR`. -/
def limR (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun p => avoidR.all fun r => decide (p.2.2 ≤ r.1) || decide (r.2 ≤ p.2.1)

theorem fw_rc {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData} (hpre : Pre C I K m)
    (hK : 32 ≤ K) {lim : List (Nat × Nat × Nat)} (hlim : limOk lim = true) (hR : limR lim = true) {q : BitVec 64}
    (hq : FW m lim q) : ¬InRange (fa m 8) 8 q ∧ ¬InRange (fa m 24) 16 q ∧ ¬InRange (fa m 64) 8 q ∧
      ¬InRange (fa m 80) 40 q ∧ ¬InRange (fa m 128) 16 q ∧ ¬InRange (fa m 376) 168 q ∧ ¬InRange (fa m 1728) 72 q ∧
      ¬InRange (fa m 2080) 264 q := by
  obtain ⟨p, hp, h1, h2⟩ := hq
  obtain ⟨-, l2, -⟩ := limOk_mem hlim hp
  have l3 := List.all_eq_true.mp (List.all_eq_true.mp hR p hp)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at l3
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  have a1 := l3 (40, 48) (by simp [avoidR])
  have a2 := l3 (56, 72) (by simp [avoidR])
  have a3 := l3 (96, 104) (by simp [avoidR])
  have a4 := l3 (112, 152) (by simp [avoidR])
  have a5 := l3 (160, 176) (by simp [avoidR])
  have a6 := l3 (408, 576) (by simp [avoidR])
  have a7 := l3 (1760, 1832) (by simp [avoidR])
  have a8 := l3 (2112, 2376) (by simp [avoidR])
  simp only [] at a1 a2 a3 a4 a5 a6 a7 a8
  rw [inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide),
    inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega_only [h1, h2, e0, eB, a1]
  · omega_only [h1, h2, e0, eB, a2]
  · omega_only [h1, h2, e0, eB, a3]
  · omega_only [h1, h2, e0, eB, a4]
  · omega_only [h1, h2, e0, eB, a5]
  · omega_only [h1, h2, e0, eB, a6]
  · omega_only [h1, h2, e0, eB, a7]
  · omega_only [h1, h2, e0, eB, a8]

omit [XHost] [AllocModel] in
theorem flat3' {β : Type} (f : Nat → List β) : (List.range 3).flatMap f = f 0 ++ (f 1 ++ f 2) := by
  simp [List.range_succ]

omit [XHost] [AllocModel] in
theorem map3 {β : Type} (f : Nat → β) : (List.range 3).map f = [f 0, f 1, f 2] := by
  simp [List.range_succ]

omit [XHost] [AllocModel] in
theorem perm6 {α : Type} [BEq α] [LawfulBEq α] (T : List α) (P Ch s0 s1 s2 : α) (a0 b0 a1 b1 a2 b2 : List α) :
    (T ++ P :: Ch :: ((a0 ++ [s0] ++ b0) ++ ((a1 ++ [s1] ++ b1) ++ (a2 ++ [s2] ++ b2)))).Perm
      ((T ++ P :: Ch :: ((a0 ++ b0) ++ ((a1 ++ b1) ++ (a2 ++ b2)))) ++ [s0, s1, s2]) :=
  List.perm_iff_count.mpr fun x => by
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega

omit [XHost] in
/-- A round's cut's blocks as `rcBlks ++ spBlks`. -/
theorem own_cs {K : Nat} {m : MachineData} {d : DataMem} (h : Own K m d (treeBlks d (fa m 2080) ++
    (word d (fa m 88), 16 * (word d (fa m 128)).toNat) :: blkR d (fa m 376) 16 ::
    (List.range 3).flatMap (fun t => lvBlks d (fa m (400 + 48 * t)) ++
      [blkR d (fa m (544 + 24 * t)) 16] ++ levBlks d (fa m (1728 + 24 * t))))) :
    Own K m d (rcBlks d m ++ spBlks d m) := by
  refine Own.perm h (List.Perm.filter _ ?_)
  unfold rcBlks spBlks
  rw [flat3', flat3', map3]
  exact perm6 ..

/-- A round's cut as `RC`. -/
theorem RC.ofCS {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData} {al : List V} {be : V}
    {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt}
    {chi : List V} {st : MachineState} (h : CS C I k K m al be point ls lam j r L chi st) :
    RC C I K m al be point ls lam j r L chi st := by
  have hws : WordsAt st.data.dmem (B m) [(24, FieldPowers.lo lam), (112, FieldPowers.hi lam),
      (32, BitVec.ofNat 64 point.length), (80, BitVec.ofNat 64 (muP I al be)), (96, BitVec.ofNat 64 (2 ^ 59 - 128)),
      (136, BitVec.ofNat 64 (stepOf (muP I al be) point))] := fun p hp => h.ws p hp
  exact ⟨h.bd, h.le, h.n3, hws, h.rv, h.pt, h.chiV, h.rows, h.tr, h.lvs, h.cont, h.pb, h.pg⟩

end

end

end X86.Pilot.LeafBalanceRound
