module

public import X86.Pilot.LeafBalanceRoundKit
public import X86.Pilot.LeafBalanceSpKit

/-!
# `prove_balance`: a round's points after the pass's setup, frame 8 free

From the pass's `dispatch` (1088) to the next challenge's flag (1269) the binary keeps the partials' pointer, then the
Horner index, at frame 8, where `RC` reads `r`'s flag. `RN`: `RC` but that flag (`r`'s value at 104 and 64 kept);
`RC.toRN`, `RN.toRC`; `RN.keepAg`, `RN.keep`, `frameStepN` as `RC`'s, the writes free to hit frame 8.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceCallees X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (esAt vecE at' psOf PsBytes)

@[expose] public section

section
variable [XHost] [AllocModel]

variable (C : LeafBalanceModel.Callees) (I : In) (K : Nat)

/-- **`RC` but `r`'s flag at frame 8.** -/
structure RN (m : MachineData) (al : List V) (be : V) (point : List V) (ls : List (List (List V × Ones)))
    (lam : V) (j : Nat) (r : Option V) (L : LSt) (chi : List V) (st : MachineState) : Prop where
  bd : Body K m st
  le : j ≤ point.length
  n3 : ls.length = 3 ∧ L.rows.length = 3 ∧ L.ones.length = 3 ∧ RowsM L ∧ RM ls
  ws : WordsAt st.data.dmem (B m) [(24, FieldPowers.lo lam), (112, FieldPowers.hi lam),
    (32, BitVec.ofNat 64 point.length), (80, BitVec.ofNat 64 (muP I al be)), (96, BitVec.ofNat 64 (2 ^ 59 - 128)),
    (136, BitVec.ofNat 64 (stepOf (muP I al be) point))]
  rv : ∀ x, r = some x → word st.data.dmem (fa m 104) = FieldPowers.lo x ∧
      word st.data.dmem (fa m 64) = FieldPowers.hi x
  pt : esAt st.data.dmem (word st.data.dmem (fa m 88)) point.length = point ∧
    point.length ≤ (word st.data.dmem (fa m 128)).toNat ∧ 16 * (word st.data.dmem (fa m 128)).toNat < 2 ^ 63
  chiV : VecAt st.data.dmem (fa m 376) 16 ∧ vecE st.data.dmem (fa m 376) = chi ∧ chi.length = j ∧
    point.length ≤ capAt st.data.dmem (fa m 376)
  rows : ∀ t < 3, LvAt st.data.dmem (fa m (400 + 48 * t)) (L.rows.getD t [], L.ones.getD t [])
  tr : TreesAt st.data.dmem m I al be
  lvs : ∀ t < 3, LevelsAt st.data.dmem (fa m (1728 + 24 * t)) ((ls.getD t []).dropLast)
  cont : ∃ n, CT0 C I m (((roundsM point lam (point.length + 1 - j) j r L chi).bind
    (layerFin (stepOf (muP I al be) point))).bind fun p =>
      (gkrM (muP I al be) n p (ls.map List.dropLast)).bind (bdryM C I al be)) st.data.dmem
  pb : ls.getD 0 [] ≠ [] ∧ point.length + 2 * (ls.getD 0 []).length ≤ 61
  pg : (word st.data.dmem (fa m 128)).toNat ≠ 0 →
    Apart (word st.data.dmem (fa m 88)) (16 * (word st.data.dmem (fa m 128)).toNat) base size

variable {C I K}

omit [XHost] in
theorem RC.toRN {m : MachineData} {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))}
    {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V} {st : MachineState}
    (h : RC C I K m al be point ls lam j r L chi st) : RN C I K m al be point ls lam j r L chi st :=
  ⟨h.bd, h.le, h.n3, h.ws, h.rv.2, h.pt, h.chiV, h.rows, h.tr, h.lvs, h.cont, h.pb, h.pg⟩

omit [XHost] in
theorem RN.toRC {m : MachineData} {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))}
    {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V} {st : MachineState}
    (h : RN C I K m al be point ls lam j r L chi st)
    (h8 : (word st.data.dmem (fa m 8) &&& 1#64) = (if r.isSome then 1#64 else 0#64)) :
    RC C I K m al be point ls lam j r L chi st :=
  ⟨h.bd, h.le, h.n3, h.ws, ⟨h8, h.rv⟩, h.pt, h.chiV, h.rows, h.tr, h.lvs, h.cont, h.pb, h.pg⟩

omit [XHost] in
/-- **`RN` through writes** that keep its blocks and miss the frame's words `RN` reads, the transcript's state
kept. -/
theorem RN.keepAg {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}
    {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V}
    {L : LSt} {chi : List V} {st st' : MachineState} (h : RN C I K m al be point ls lam j r L chi st)
    (hb : Body K m st') {Z : List (BitVec 64 × Nat)}
    (hag : ∀ r ∈ rcBlks st.data.dmem m ++ Z, Ag st.data.dmem st'.data.dmem r.1 r.2)
    (hlB : ∀ r ∈ rcBlks st.data.dmem m ++ Z, r.2 ≠ 0 → live st'.data.dmem r.1 = live st.data.dmem r.1)
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hF : ∀ q, X q → ¬InRange (fa m 24) 16 q ∧ ¬InRange (fa m 64) 8 q ∧ ¬InRange (fa m 80) 40 q ∧
      ¬InRange (fa m 128) 16 q ∧ ¬InRange (fa m 376) 168 q ∧ ¬InRange (fa m 1728) 72 q ∧
      ¬InRange (fa m 2080) 264 q)
    (hps : psOf st'.data.dmem (psR m) = psOf st.data.dmem (psR m)) :
    RN C I K m al be point ls lam j r L chi st' ∧ rcBlks st'.data.dmem m = rcBlks st.data.dmem m ∧
      ∀ r ∈ rcBlks st.data.dmem m ++ Z, Ag st.data.dmem st'.data.dmem r.1 r.2 ∧
        (r.2 ≠ 0 → live st'.data.dmem r.1 = live st.data.dmem r.1) := by
  have hR : ∀ {o n : Nat}, (∀ q, X q → ¬InRange (fa m o) n q) → Ag st.data.dmem st'.data.dmem (fa m o) n :=
    fun hn => Ag.of_same hf fun q hq hx => hn q hx hq
  have a24 := hR fun q hx => (hF q hx).1
  have a64 := hR fun q hx => (hF q hx).2.1
  have a80 := hR fun q hx => (hF q hx).2.2.1
  have a128 := hR fun q hx => (hF q hx).2.2.2.1
  have a376 := hR fun q hx => (hF q hx).2.2.2.2.1
  have a1728 := hR fun q hx => (hF q hx).2.2.2.2.2.1
  have a2080 := hR fun q hx => (hF q hx).2.2.2.2.2.2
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
    · exact (hF _ hx).1 (inF m (by omega) (by omega))
    · exact (hF _ hx).2.2.1 (inF m (by omega) (by omega))
    · exact (hF _ hx).1 (inF m (by omega) (by omega))
    · exact (hF _ hx).2.2.1 (inF m (by omega) (by omega))
    · exact (hF _ hx).2.2.1 (inF m (by omega) (by omega))
    · exact (hF _ hx).2.2.2.1 (inF m (by omega) (by omega))
  · intro x hx
    rw [wF a80 24 (by decide), wF a64 0 (by decide)]
    exact h.rv x hx
  · obtain ⟨p1, p2, p3⟩ := h.pt
    rw [w88, w128]
    exact ⟨by rw [esAt_ag p2 (hag _ mem_rc_pt)]; exact p1, p2, p3⟩
  · obtain ⟨n, hn⟩ := h.cont
    refine ⟨n, ?_⟩
    unfold CT0 at hn ⊢
    rw [hps]
    exact hn

/-- **`RN` through writes** to the stack, the prover state, the registry and fresh bytes, missing the frame's words
`RN` reads. -/
theorem RN.keep {m : MachineData} (hpre : Pre C I K m)
    {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V}
    {L : LSt} {chi : List V} {st st' : MachineState} (h : RN C I K m al be point ls lam j r L chi st)
    (hb : Body K m st') {Z : List (BitVec 64 × Nat)} (hown : Own K m st.data.dmem (rcBlks st.data.dmem m ++ Z))
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ q, X q → InRange (Stack K m).1 (Stack K m).2 q ∨ InRange (psR m) 280 q ∨ InRange base size q ∨
      st.data.dmem.get? q = none)
    (hF : ∀ q, X q → ¬InRange (fa m 24) 16 q ∧ ¬InRange (fa m 64) 8 q ∧ ¬InRange (fa m 80) 40 q ∧
      ¬InRange (fa m 128) 16 q ∧ ¬InRange (fa m 376) 168 q ∧ ¬InRange (fa m 1728) 72 q ∧
      ¬InRange (fa m 2080) 264 q)
    (hl : LiveK st.data.dmem st'.data.dmem) (hps : psOf st'.data.dmem (psR m) = psOf st.data.dmem (psR m)) :
    RN C I K m al be point ls lam j r L chi st' ∧ rcBlks st'.data.dmem m = rcBlks st.data.dmem m ∧
      ∀ r ∈ rcBlks st.data.dmem m ++ Z, Ag st.data.dmem st'.data.dmem r.1 r.2 ∧
        (r.2 ≠ 0 → live st'.data.dmem r.1 = live st.data.dmem r.1) := by
  have hag := Own.ag hown hf hX (LeafBalanceStepKit.stack_ok hpre).1 hpre.psN
  exact RN.keepAg h hb hag (liveB hl hown hag) hf hF hps

/-- The offsets (from `b0`) a walk after the setup must not write: what `RN` reads. -/
def avoidRN : List (Nat × Nat) :=
  [(56, 72), (96, 104), (112, 152), (160, 176), (408, 576), (1760, 1832), (2112, 2376)]

def limRN (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun p => avoidRN.all fun r => decide (p.2.2 ≤ r.1) || decide (r.2 ≤ p.2.1)

theorem fw_rn {m : MachineData} (hpre : Pre C I K m)
    (hK : 32 ≤ K) {lim : List (Nat × Nat × Nat)} (hlim : limOk lim = true) (hR : limRN lim = true) {q : BitVec 64}
    (hq : FW m lim q) : ¬InRange (fa m 24) 16 q ∧ ¬InRange (fa m 64) 8 q ∧ ¬InRange (fa m 80) 40 q ∧
      ¬InRange (fa m 128) 16 q ∧ ¬InRange (fa m 376) 168 q ∧ ¬InRange (fa m 1728) 72 q ∧
      ¬InRange (fa m 2080) 264 q := by
  obtain ⟨p, hp, h1, h2⟩ := hq
  obtain ⟨-, l2, -⟩ := limOk_mem hlim hp
  have l3 := List.all_eq_true.mp (List.all_eq_true.mp hR p hp)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at l3
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  have a2 := l3 (56, 72) (by simp [avoidRN])
  have a3 := l3 (96, 104) (by simp [avoidRN])
  have a4 := l3 (112, 152) (by simp [avoidRN])
  have a5 := l3 (160, 176) (by simp [avoidRN])
  have a6 := l3 (408, 576) (by simp [avoidRN])
  have a7 := l3 (1760, 1832) (by simp [avoidRN])
  have a8 := l3 (2112, 2376) (by simp [avoidRN])
  simp only [] at a2 a3 a4 a5 a6 a7 a8
  rw [inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide),
    inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega_only [h1, h2, e0, eB, a2]
  · omega_only [h1, h2, e0, eB, a3]
  · omega_only [h1, h2, e0, eB, a4]
  · omega_only [h1, h2, e0, eB, a5]
  · omega_only [h1, h2, e0, eB, a6]
  · omega_only [h1, h2, e0, eB, a7]
  · omega_only [h1, h2, e0, eB, a8]

/-- **`RN` and the owned blocks through a frame walk** missing `RN`'s words. -/
theorem frameStepN (hK : 32 ≤ K) {m : MachineData} (hpre : Pre C I K m) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V}
    {st st1 : MachineState} (hrc : RN C I K m al be point ls lam j r L chi st) {Z : List (BitVec 64 × Nat)}
    (hown : Own K m st.data.dmem (rcBlks st.data.dmem m ++ Z)) {lim : List (Nat × Nat × Nat)}
    (hlim : limOk lim = true) (hlR : limRN lim = true) (hf1 : SameOutside st.data.dmem st1.data.dmem (FW m lim))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hrsp1 : rspOf st1.data = B m)
    (hrbp1 : reg st1.data .rbp = reg st.data .rbp) (hdf1 : st1.data.df = st.data.df) :
    RN C I K m al be point ls lam j r L chi st1 ∧ rcBlks st1.data.dmem m = rcBlks st.data.dmem m ∧
      Own K m st1.data.dmem (rcBlks st.data.dmem m ++ Z) ∧
      ∀ r ∈ rcBlks st.data.dmem m ++ Z, Ag st.data.dmem st1.data.dmem r.1 r.2 ∧
        (r.2 ≠ 0 → live st1.data.dmem r.1 = live st.data.dmem r.1) := by
  have hbd := hrc.bd
  have hX : ∀ q, FW m lim q → InRange (Stack K m).1 (Stack K m).2 q := fun q hq => fw_stack hpre hK hlim hq
  have hb1 : Body K m st1 := LeafBalanceStepKit.Body.stackOnly hpre hbd hX hf1 hk1 (fw_sv hpre hK hlim)
    (fw_fix hpre hK hlim) hrsp1 (hrbp1.trans hbd.rbp) (hdf1.trans hbd.df)
  have hpsA : ∀ q, PsBytes st.data.dmem (psR m) q → st1.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => hf1 q fun hx => (hbd.psS q hq).2.1 (hX q hx)
  have hl : ∀ q, live st1.data.dmem q = live st.data.dmem q :=
    live_eq hf1 fun i hi hx => LeafBalanceStepKit.stack_notBase hpre (hX _ hx) (inRange_add base_nw hi)
  have hh : ∀ q, InRange (at' (psR m) 232) 48 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    hf1 q fun hx => LeafBalanceStepKit.stack_notPs hpre (hX q hx) (StackOpenPs.inR_shift hq (by decide))
  obtain ⟨hrc1, hrcE, hagL⟩ := RN.keep hpre hrc hb1 hown hf1 (fun q hq => .inl (hX q hq))
    (fun q hq => fw_rn hpre hK hlim hlR hq) (LiveK.of_eq hl) (StackOpenPs.psOf_congr hpsA)
  exact ⟨hrc1, hrcE, Own.keep hown (fun r hr => (hagL r hr).2) (fun r hr => (hagL r hr).1)
    (fun q hq => (ConstraintsProvePs.psBytes_congr hpsA q).mp hq)
    (fun q hq => (LeafBalanceStepKit.psCap_congr hh q).mp hq), hagL⟩

end

end

end X86.Pilot.LeafBalanceRound
