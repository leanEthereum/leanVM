module

public import X86.Pilot.LeafBalanceTail
public import X86.Pilot.LeafBalanceDrop
public import X86.Pilot.LeafBalanceRootStore
public import X86.Pilot.LeafBalanceRootPushOdd
public import X86.Pilot.LeafBalanceMuBound
public import X86.Pilot.LeafBalanceRowsM

/-!
# `prove_balance`: the roots' tail, to the layers or the drop (769 to 779 or 1441); `StepStore`

`step769`: walk `w769` tests tree 0's levels' length: with levels left the first layer's cut (`CG` from the empty
point), else the drop's head (`CD 0`, `ζ` empty) and `dropLoop` to the boundary. `stepStore`: the root's store for
every tree (`store0`, `store1`, then `store2`, `send2`, `step769`).
-/

namespace X86.Pilot.LeafBalanceTail

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalanceRoot X86.Pilot.LeafBalanceRW
open X86.Pilot.LeafBalanceW4 X86.Pilot.LeafBalanceDrop X86.Code.F.Leaf_prove_balance
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

/-- A taken `je` against zero: the word is zero. -/
theorem eq0_of [Labels] {E : Env} {x : Sym} (h : (SBool.cmp .eq .W64 x (.lit 0)).eval E = true) :
    x.eval E = 0#64 := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, beq_iff_eq] at h
  exact h

/-- A levels' vector with no level owns its block alone. -/
theorem levBlks_nil {d : DataMem} {v : BitVec 64} (h : lenAt d v = 0) : levBlks d v = [blkR d v 48] := by
  simp only [levBlks, h, List.range_zero, List.flatMap_nil]

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K Kc Kg D : Nat} {m : MachineData}

omit [XHost] in
/-- The owned blocks with an empty block put after the trees'. -/
theorem own_zero {d : DataMem} {A L : List (BitVec 64 × Nat)} (h : Own K m d (A ++ L ++ [])) {z : BitVec 64 × Nat}
    (hz : z.2 = 0) : Own K m d (A ++ z :: L) := by
  refine Own.perm h (List.Perm.of_eq ?_)
  rw [List.append_nil, nz_append, nz_append, nz_cons z L, nz_zero hz, List.nil_append]

/-- **The tail's end**: the first layer's cut, or past the drop the boundary's. -/
theorem step769 (hK : 392 ≤ K) (hp : Placed code k) (hc : Calls C Kc Kg D) (hpre : Pre C I K m) {al : List V}
    {be : V} {st : MachineState} (h : T769 C I k K m al be st) :
    Eventually stepX (fun st' => CG C I k K m al be [] (stacksT I al be) st' ∨ CB C I k K m al be [] 0 [] st') st := by
  have hK32 : 32 ≤ K := by omega_only [hK]
  have hbd := h.rt.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK32
  obtain ⟨fM, fN⟩ := frame_ok hpre hK32 hbd
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega_only [g1, eB]
  let E := Env.ofMachine st.data [(b0 m, 2400)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hbd.rsp.trans (b0_add m).symm
  have hm : Match E S769 st.data := by match_with using [S769] [hrsp] [hal]
  have l1776 : E.load 0 1776 8 = BitVec.ofNat 64 (stackOf (muP I al be) (levelsT I al be 0)).length := by
    rw [load_eq (r := 0) rfl fM (by decide), b0_off m (by decide)]
    have h2 := (h.rt.lvs 0 (by decide)).2.1
    unfold lenAt at h2
    rw [fa_add] at h2
    rw [show 1776 - 32 = 1728 + 24 * 0 + 16 from rfl, ← h2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hLt : (stackOf (muP I al be) (levelsT I al be 0)).length < 2 ^ 64 := by
    have h2 := (h.rt.lvs 0 (by decide)).2.1
    unfold lenAt at h2
    rw [← h2]; exact BitVec.isLt _
  -- the memory through a walk writing low frame words
  have keep : ∀ {lim : List (Nat × Nat × Nat)}, limFix lim = true →
      (∀ p ∈ lim, (p.2.2 ≤ 112 ∨ 120 ≤ p.2.1) ∧ p.2.2 ≤ 1700) →
      ∀ {st1 : MachineState}, SameOutside st.data.dmem st1.data.dmem (FW m lim) → Kept st.data.dmem st1.data.dmem →
      rspOf st1.data = B m → reg st1.data .rbp = reg st.data .rbp → st1.data.df = st.data.df →
      Body K m st1 ∧ (∀ t' < 3, LevelsAt st1.data.dmem (fa m (1728 + 24 * t'))
        (stackOf (muP I al be) (levelsT I al be t'))) ∧ TreesAt st1.data.dmem m I al be ∧
      Own K m st1.data.dmem (treeBlks st1.data.dmem (fa m 2080) ++ levsBlks st1.data.dmem m ++ []) ∧
      psOf st1.data.dmem (psR m) = psOf st.data.dmem (psR m) ∧
      word st1.data.dmem (fa m 80) = BitVec.ofNat 64 (muP I al be) := fun {lim} hlF hlo {st1} hf hk hr hb hd => by
    have hown : Own K m st.data.dmem (treeBlks st.data.dmem (fa m 2080) ++ levsBlks st.data.dmem m ++ []) := by
      rw [List.append_nil]; exact h.rt.own
    have hav : ∀ q, FW m lim q → ¬InRange (fa m 1728) 72 q ∧ ¬InRange (fa m 2080) 264 q := fun q hq => by
      obtain ⟨p, hp', q1, q2⟩ := hq
      have := (hlo p hp').2
      rw [inF_iff hpre (by decide), inF_iff hpre (by decide)]
      omega_only [q1, q2, this, e0, eB]
    obtain ⟨hb1, hL1, hT1, hO1, -, hps1⟩ := levKeep hpre hbd h.rt.lvs h.rt.tr hown
      (fun q hq => fwF_stack hpre hK32 hlF hq) (fwF_sv hpre hK32 hlF) (fwF_fix hpre hK32 hlF) hav hf hk hr hb hd
    refine ⟨hb1, hL1, hT1, hO1, hps1, ?_⟩
    have := hf.word (a := B m + BitVec.ofNat 64 80) fun i hi => fw_word hpre hK32 (o := 80) (by decide)
      (fun p hp' => (hlo p hp').1) i hi
    exact this.trans (h.rt.ws _ (List.mem_singleton.mpr rfl))
  ok_split w769_ok with ak ax asp a12 a13 a14 a64 a96 a48 aw ar bk bx bsi bsp b12 b13 b14 b128 b48 bw br
  walk_open hp w769 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- no level left: the drop
    have h0 : (stackOf (muP I al be) (levelsT I al be 0)).length = 0 := by
      have := eq0_of hc1.1
      change E.load 0 1776 8 = 0#64 at this
      rw [l1776] at this
      have e := congrArg BitVec.toNat this
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt] at e
      exact e
    have hsp1 : rspOf st1.data = B m := by
      have : rspOf st1.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
      exact this.trans (b0_add m)
    obtain ⟨hb1, hL1, hT1, hO1, hps1, -⟩ := keep (lim := [(0, 48, 56), (0, 64, 72), (0, 96, 104)]) (by decide)
      (by decide) (frR hm1 hwf aw (r := 0) rfl rfl) (hm1.kept hwf) hsp1 (reg_all hm1 ak (q := .rbp) (by simp)) hm1.df
    have wR : ∀ o, 32 ≤ o → o + 8 ≤ 2400 →
        word st1.data.dmem (fa m (o - 32)) = (loadSym w769.S0.mem 0 o 8).eval E := fun o q1 q2 => by
      rw [← b0_off m q1]; exact hm1.word hwf (r := 0) (sz := 2400) (by rw [ar]; rfl) rfl q2
    have w16 : word st1.data.dmem (fa m 16) = 8#64 := by
      have := wR 48 (by decide) (by decide); rw [a48] at this; exact this
    have w32 : word st1.data.dmem (fa m 32) = 0#64 := by
      have := wR 64 (by decide) (by decide); rw [a64] at this; exact this
    have w64 : word st1.data.dmem (fa m 64) = 0#64 := by
      have := wR 96 (by decide) (by decide); rw [a96] at this; exact this
    have hl0 : ∀ t' < 3, lenAt st1.data.dmem (fa m (1728 + 24 * t')) = 0 := fun t' ht =>
      (hL1 t' ht).2.1.trans ((stack_len I al be t').trans h0)
    have hdrop : levsBlks st1.data.dmem m = dropBlks st1.data.dmem m 0 := by
      unfold levsBlks
      rw [flat3, levBlks_nil (hl0 0 (by decide)), levBlks_nil (hl0 1 (by decide)), levBlks_nil (hl0 2 (by decide))]
      rfl
    have hz : (ztBlk st1.data.dmem m).2 = 0 := by simp only [ztBlk, w64]; rfl
    have hgk : gkrM (muP I al be) (muP I al be + 1) [] (stacksT I al be) = .ret [] :=
      LeafBalanceKit.gkrM_done _ _ _ _ (by
        rw [stacksT_getD I al be (by decide)]; exact List.eq_nil_of_length_eq_zero h0)
    have hCD : CD C I k K m al be [] 0 st1 := by
      refine ⟨hpc1, hb1, by decide, ?_, ⟨⟨rfl, by rw [w32]; rfl, Nat.zero_le _, by rw [w64]; decide⟩,
        fun t' _ ht => ⟨(hL1 t' ht).1, hl0 t' ht⟩, hT1, ?_, ?_⟩⟩
      · show st1.data.regs.get64 .r14 = _; rw [reg_of hm1 a14]; rfl
      · rw [← hdrop]; exact own_zero hO1 hz
      · have hc := h.rt.cont
        unfold CT0 gkrRest at hc
        unfold CT0
        rw [hgk] at hc
        rw [hps1]
        exact hc
    exact (dropLoop hK32 hp hc hpre hCD).mono fun s hs => .inr hs
  · -- levels left: the first layer
    have hne : (stackOf (muP I al be) (levelsT I al be 0)).length ≠ 0 := fun h0 => by
      have := cmp0_false hc1.1
      change E.load 0 1776 8 ≠ 0#64 at this
      rw [l1776, h0] at this
      exact this rfl
    have hsp1 : rspOf st1.data = B m := by
      have : rspOf st1.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
      exact this.trans (b0_add m)
    obtain ⟨hb1, hL1, hT1, hO1, hps1, w80⟩ := keep (lim := [(0, 48, 56), (0, 128, 136)]) (by decide) (by decide)
      (frR hm1 hwf bw (r := 0) rfl rfl) (hm1.kept hwf) hsp1 (reg_all hm1 bk (q := .rbp) (by simp)) hm1.df
    have wR : ∀ o, 32 ≤ o → o + 8 ≤ 2400 →
        word st1.data.dmem (fa m (o - 32)) = (loadSym w769.S1.mem 0 o 8).eval E := fun o q1 q2 => by
      rw [← b0_off m q1]; exact hm1.word hwf (r := 0) (sz := 2400) (by rw [br]; rfl) rfl q2
    have w96 : word st1.data.dmem (fa m 96) = BitVec.ofNat 64 (2 ^ 59 - 128) := by
      have := wR 128 (by decide) (by decide); rw [b128] at this; exact this
    have h12 : reg st1.data .r12 = 0#64 := by show st1.data.regs.get64 .r12 = _; rw [reg_of hm1 b12]; rfl
    have h13 : reg st1.data .r13 = 0#64 := by show st1.data.regs.get64 .r13 = _; rw [reg_of hm1 b13]; rfl
    have h14 : reg st1.data .r14 = BitVec.ofNat 64 (2 ^ 59 - 128) := by
      show st1.data.regs.get64 .r14 = _; rw [reg_of hm1 b14]; rfl
    refine .done _ (.inl ⟨hpc1, hb1, ?_, ⟨by simp [stacksT], rm_stacks I al be⟩, fun t ht => ?_, ?_, ?_,
      fun p hp' => ?_, hT1, fun t ht => ?_, ?_, ⟨muP I al be + 1, ?_⟩, h14, ?_, fun h0 => absurd (by rw [h13]; rfl) h0⟩)
    · rw [stacksT_getD I al be (by decide)]
      exact fun h0 => hne (by rw [h0]; rfl)
    · rw [stacksT_getD I al be ht, stacksT_getD I al be (by decide)]; exact stack_len I al be t
    · rw [h12, h13]; exact ⟨rfl, rfl, Nat.le_refl _, by decide⟩
    · show st1.data.regs.get64 .rsi = _
      rw [reg_of hm1 bsi]
      exact (eval_ptr (env := E) (r := 0) rfl 704).trans (b0_off m (by decide))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · exact w80
      · exact w96
    · rw [stacksT_getD I al be ht]; exact hL1 t ht
    · rw [h13]; exact own_zero hO1 rfl
    · have hc := h.rt.cont
      unfold CT0 gkrRest at hc
      unfold CT0
      rw [hps1]
      exact hc
    · have hL := h.rt.lvs 0 (by decide)
      have h0 : 0 < (stackOf (muP I al be) (levelsT I al be 0)).length := Nat.pos_of_ne_zero hne
      have := LeafBalanceMuBound.stack_bound h0 (hL.2.2 0 h0)
      rw [stacksT_getD I al be (by decide)]
      simpa using this

/-- **The root's store**, every tree. -/
theorem stepStore (hK : 392 ≤ K) : StepStore C I k K Kc Kg D := by
  intro hp hc m hpre al be t st h
  have ht := h.lt
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
  · exact (store0 (by omega) hp hpre h).mono fun s hs => .inl hs
  · exact (store1 (by omega) hp hpre h).mono fun s hs => .inl hs
  · exact Eventually.bind (store2 hK hp hc hpre h) fun st1 h1 => Eventually.bind (send2 hK hp hc hpre h1)
      fun st2 h2 => (step769 hK hp hc hpre h2).mono fun s hs => .inr ⟨rfl, hs⟩

end

end

end X86.Pilot.LeafBalanceTail
