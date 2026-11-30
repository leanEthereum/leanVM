module

public import X86.Pilot.LeafBalanceRootDefs
public import X86.Pilot.LeafBalanceDropKit

/-!
# `prove_balance`: a tree's root, the pieces between walks

`levKeep`: `Body`, the levels, the trees' fields and the owned blocks through a walk writing the frame away from what
they read. `pair_hi_lo`: a field element from its two words.
-/

namespace X86.Pilot.LeafBalanceRoot

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

theorem pair_hi_lo (x : V) : pair (FieldPowers.hi x) (FieldPowers.lo x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [FieldPowers.lo, FieldPowers.hi, pair, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h]
  · simp [h, show 64 + (i - 64) = i by omega, show i - 64 < 64 by omega]

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

/-- The levels' blocks of the three trees. -/
def levsBlks (d : DataMem) (m : MachineData) : List (BitVec 64 × Nat) :=
  (List.range 3).flatMap fun t' => levBlks d (fa m (1728 + 24 * t'))

omit [XHost] [AllocModel] in
theorem mem_levs {d : DataMem} {t : Nat} (ht : t < 3) {r : BitVec 64 × Nat}
    (hr : r ∈ levBlks d (fa m (1728 + 24 * t))) : r ∈ levsBlks d m :=
  List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, hr⟩

/-- **The levels, the trees' fields and the owned blocks through a walk** writing the frame away from them. -/
theorem levKeep (hpre : Pre C I K m) {al : List V} {be : V} {st st1 : MachineState}
    (hbd : Body K m st) {L : Nat → List (List V × Ones)}
    (hlv : ∀ t' < 3, LevelsAt st.data.dmem (fa m (1728 + 24 * t')) (L t')) (htr : TreesAt st.data.dmem m I al be)
    {X : List (BitVec 64 × Nat)}
    (hown : Own K m st.data.dmem (treeBlks st.data.dmem (fa m 2080) ++ levsBlks st.data.dmem m ++ X))
    {W : BitVec 64 → Prop} (hX : ∀ q, W q → InRange (Stack K m).1 (Stack K m).2 q)
    (hsv : ∀ p ∈ svWs m, ∀ i < 8, ¬W (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i))
    (hws : ∀ p ∈ fixW m, ∀ i < 8, ¬W (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i))
    (hav : ∀ q, W q → ¬InRange (fa m 1728) 72 q ∧ ¬InRange (fa m 2080) 264 q)
    (hf : SameOutside st.data.dmem st1.data.dmem W) (hk : Kept st.data.dmem st1.data.dmem)
    (hrsp : rspOf st1.data = B m) (hrbp : reg st1.data .rbp = reg st.data .rbp) (hdf : st1.data.df = st.data.df) :
    Body K m st1 ∧ (∀ t' < 3, LevelsAt st1.data.dmem (fa m (1728 + 24 * t')) (L t')) ∧
      TreesAt st1.data.dmem m I al be ∧
      Own K m st1.data.dmem (treeBlks st1.data.dmem (fa m 2080) ++ levsBlks st1.data.dmem m ++ X) ∧
      (∀ r ∈ X, Ag st.data.dmem st1.data.dmem r.1 r.2) ∧
      psOf st1.data.dmem (psR m) = psOf st.data.dmem (psR m) := by
  have hb' := LeafBalanceStepKit.Body.stackOnly hpre hbd hX hf hk hsv hws hrsp (hrbp.trans hbd.rbp) (hdf.trans hbd.df)
  have hl : LiveK st.data.dmem st1.data.dmem := LiveK.of_eq (live_eq hf fun i hi hx =>
    LeafBalanceStepKit.stack_notBase hpre (hX _ hx) (inRange_add base_nw hi))
  have hag := Own.ag hown hf (fun q hq => .inl (hX q hq)) (LeafBalanceStepKit.stack_ok hpre).1 hpre.psN
  have hlB := liveB hl hown hag
  have hpsA : ∀ q, PsBytes st.data.dmem (psR m) q → st1.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => hf q fun hx => (hbd.psS q hq).2.1 (hX q hx)
  have hh : ∀ q, InRange (at' (psR m) 232) 48 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    hf q fun hx => LeafBalanceStepKit.stack_notPs hpre (hX q hx) (StackOpenPs.inR_shift hq (by decide))
  have mT : ∀ r ∈ treeBlks st.data.dmem (fa m 2080),
      r ∈ treeBlks st.data.dmem (fa m 2080) ++ levsBlks st.data.dmem m ++ X :=
    fun r hr => List.mem_append_left _ (List.mem_append_left _ hr)
  have mL : ∀ t' < 3, ∀ r ∈ levBlks st.data.dmem (fa m (1728 + 24 * t')),
      r ∈ treeBlks st.data.dmem (fa m 2080) ++ levsBlks st.data.dmem m ++ X :=
    fun t' ht r hr => List.mem_append_left _ (List.mem_append_right _ (mem_levs ht hr))
  have hL : ∀ t' < 3, LevelsAt st1.data.dmem (fa m (1728 + 24 * t')) (L t') ∧
      levBlks st1.data.dmem (fa m (1728 + 24 * t')) = levBlks st.data.dmem (fa m (1728 + 24 * t')) := fun t' ht => by
    refine LevelsAt.keep (hlv t' ht) (fun q hq => hf q fun hx => (hav q hx).1 ?_) (fun r hr => hag r (mL t' ht r hr))
      (fun r hr => hlB r (mL t' ht r hr))
    refine StackOpenPs.inR_shift (o := 24 * t') (m := 24) ?_ (by omega)
    rwa [fa_add]
  have hT := TreesAt.congr htr (fun q hq => hf q fun hx => (hav q hx).2 hq) (fun r hr => hag r (mT r hr))
    (fun r hr => hlB r (mT r hr))
  have hls : levsBlks st1.data.dmem m = levsBlks st.data.dmem m :=
    flatMap_congr' fun t' ht => (hL t' (List.mem_range.mp ht)).2
  refine ⟨hb', fun t' ht => (hL t' ht).1, hT.1, ?_, fun r hr => hag r (List.mem_append_right _ hr),
    StackOpenPs.psOf_congr hpsA⟩
  rw [hT.2, hls]
  exact Own.keep hown hlB hag (fun q h => (ConstraintsProvePs.psBytes_congr hpsA q).mp h)
    fun q h => (LeafBalanceStepKit.psCap_congr hh q).mp h

/-- A frame word missing a walk's writes. -/
theorem fw_word (hpre : Pre C I K m) (hK : 32 ≤ K) {lim : List (Nat × Nat × Nat)} {o : Nat} (ho : o + 8 ≤ 2368)
    (hav : ∀ p ∈ lim, p.2.2 ≤ o + 32 ∨ o + 40 ≤ p.2.1) :
    ∀ i < 8, ¬FW m lim (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  intro i hi ⟨p, hp, h1, h2⟩
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  rw [b_add, fa_toNat hpre (by omega)] at h1 h2
  have := hav p hp
  omega

/-- **The next tree's head** from the store: the root written at `672 + 16 t`, the rest kept. -/
theorem storeAt (hpre : Pre C I K m) (hK : 32 ≤ K) {k : Nat} {al : List V} {be : V} {t : Nat}
    {st st1 : MachineState} (h : R745 C I k K m al be t st) (ht : t + 1 < 3)
    (hlim : LeafBalanceDrop.limD [(0, 704 + 16 * t, 720 + 16 * t)] = true)
    (hpc : st1.pc = Host.addrOf (k + 665))
    (hf : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 704 + 16 * t, 720 + 16 * t)]))
    (hk : Kept st.data.dmem st1.data.dmem) (hrsp : rspOf st1.data = B m) (hrbp : reg st1.data .rbp = reg st.data .rbp)
    (hdf : st1.data.df = st.data.df) (hrbx : reg st1.data .rbx = fa m (400 + 8 * (t + 1)))
    (hr13 : reg st1.data .r13 = BitVec.ofNat 64 (t + 1))
    (w0 : word st1.data.dmem (fa m (672 + 16 * t)) = reg st.data .r15)
    (w8 : word st1.data.dmem (fa m (680 + 16 * t)) = reg st.data .r12) :
    CR C I k K m al be (t + 1) st1 := by
  have hown : Own K m st.data.dmem (treeBlks st.data.dmem (fa m 2080) ++ levsBlks st.data.dmem m ++ []) := by
    rw [List.append_nil]; exact h.own
  have hlF := LeafBalanceDrop.limD_fix hlim
  obtain ⟨hb1, hL1, hT1, hO1, -, hps1⟩ := levKeep hpre h.bd h.lvs h.tr hown
    (fun q hq => fwF_stack hpre hK hlF hq) (fwF_sv hpre hK hlF) (fwF_fix hpre hK hlF) (fun q hq => by
      have := LeafBalanceDrop.fwD hpre hK hlim hq
      exact ⟨fun h' => this (.inr (.inl h')), fun h' => this (.inr (.inr h'))⟩) hf hk hrsp hrbp hdf
  have hfw : ∀ o, o + 8 ≤ 2368 → (o + 40 ≤ 704 + 16 * t ∨ 720 + 16 * t ≤ o + 32) →
      word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o h1 h2 => by
    have := hf.word (a := B m + BitVec.ofNat 64 o) fun i hi => fw_word hpre hK (o := o) h1 (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; simp only []; omega) i hi
    simpa only [fa] using this
  refine ⟨hpc, hb1, ht, hr13, hrbx, fun p hp => ?_, hT1, fun t' ht' => ?_, fun t' ht' => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (hfw 80 (by omega) (by omega)).trans (h.ws (80, BitVec.ofNat 64 (muP I al be)) (by simp))
    · exact (hfw 400 (by omega) (by omega)).trans (h.ws (400, fa m 1728) (by simp))
    · exact (hfw 408 (by omega) (by omega)).trans (h.ws (408, fa m 1752) (by simp))
    · exact (hfw 416 (by omega) (by omega)).trans (h.ws (416, fa m 1776) (by simp))
  · have := hL1 t' ht'
    simp only [pushLv] at this
    by_cases hc : t' < t + 1
    · simp only [hc, ite_true]; simp only [show t' ≤ t by omega, ite_true] at this; exact this
    · simp only [hc, ite_false]; simp only [show ¬t' ≤ t by omega, ite_false] at this; exact this
  · by_cases hc : t' < t
    · rw [hfw (680 + 16 * t') (by omega) (by omega), hfw (672 + 16 * t') (by omega) (by omega)]
      exact h.roots t' hc
    · obtain rfl : t' = t := by omega
      rw [w0, w8, h.r15, h.r12, pair_hi_lo]
  · rw [List.append_nil] at hO1; exact hO1
  · unfold CT0; rw [hps1]; exact h.cont

end

end

end X86.Pilot.LeafBalanceRoot
