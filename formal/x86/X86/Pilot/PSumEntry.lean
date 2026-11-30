module

public import X86.Pilot.PSumTail
public import X86.Pilot.ADChild1
public import X86.Pilot.ADChild2
public meta import X86.Code.F.Sumcheck_product_sumcheck
public meta import X86.Sym

/-!
# `sumcheck::product_sumcheck`: the entry (0 to 32, or the return)

`w0`: the saves, the point `{0, 8, 0}` at frame 8, its length copy at 0, the rounds' words; while `width` is below
`a`'s length, the first round's head; else the slot gets `a`, `b` and the empty point and the call returns. Region 0
starts 216 below the entry's RSP (`r0`); the entry's vectors give `Mem` (`mem0`).
-/

namespace X86.Pilot.PSumEntry

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.PSum X86.Pilot.PSumDefs X86.Pilot.PSumCuts X86.Pilot.PSumKit X86.Pilot.PSumKeep
  X86.Pilot.PSumStep X86.Pilot.PSumSmp X86.Pilot.PSumFreeKit X86.Pilot.PSumTailKit X86.Pilot.PSumTail
  X86.Pilot.PSumWalks X86.Code.F.Sumcheck_product_sumcheck
open X86.Pilot.StackOpenDefs (psOf PSOk at')
open X86.Pilot.ADCallees (blkR InAny)

@[expose] public section

section
variable [AllocModel] [XHost]

omit [XHost] in
/-- An empty vector added to the live ones. -/
theorem _root_.X86.Pilot.PSumCuts.Mem.snocEmpty {m : MachineData} {d : DataMem} {vs : List (BitVec 64)}
    {v : BitVec 64} (h : Mem m d vs) (hv : capAt d v = 0) (hl : lenAt d v = 0) : Mem m d (vs ++ [v]) := by
  have hb : (blkR d v 16).2 = 0 := by simp [blkR, blkAt, hv]
  have hV : VecAt d v 16 := ⟨by omega, by omega, fun h0 => absurd hv h0⟩
  refine ⟨fun w hw => ?_, h.ps, ?_, fun w hw => ?_, h.ground, h.n4⟩
  · rcases List.mem_append.mp hw with hw | hw
    · exact h.vec w hw
    · simp only [List.mem_singleton] at hw; subst hw; exact hV
  · rw [List.map_append, ← List.append_assoc]
    refine List.pairwise_append.mpr ⟨h.sep, List.pairwise_singleton _ _, fun a _ b hb' _ h2 => ?_⟩
    have hb'' : b = blkR d v 16 := by simpa using hb'
    subst hb''
    exact absurd hb h2
  · rcases List.mem_append.mp hw with hw | hw
    · exact h.nb w hw
    · simp only [List.mem_singleton] at hw; subst hw; intro i hi; rw [hb] at hi; omega

/-- **The entry's vectors**: `a`, `b`, the stream. -/
theorem mem0 {m : MachineData} (hpre : Pre m) : Mem m m.dmem [aV m, bV m, sV m] := by
  have hv := hpre.vec
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hv
  refine ⟨fun v h => ?_, hpre.psOk, hpre.sep, fun v h i hi => ?_, hpre.ground, hpre.n4⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact hv.1
    · exact hv.2
    · exact hpre.psOk.stream
  · have hvv : VecAt m.dmem v 16 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact hv.1
      · exact hv.2
      · exact hpre.psOk.stream
    refine .inl ⟨blkR m.dmem v 16, ?_, inRange_add (blk_nw hvv) hi⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    simp only [blk0L, List.mem_cons, List.not_mem_nil, or_false]
    rcases h with rfl | rfl | rfl <;> simp

/-- The entry's environment. -/
abbrev EE (m : MachineData) : Env :=
  Env.ofMachine m [(r0 m, 232), (T280, 16), (aV m, 24), (outP m, 72), (bV m, 24)] (fun _ => 0) 0

omit [AllocModel] [XHost] in
theorem r0_rsp (m : MachineData) : r0 m + BitVec.ofNat 64 216 = rspOf m := by
  unfold r0; exact below_add _ _

theorem ee_wf {m : MachineData} (hpre : Pre m) : (EE m).WF := by
  obtain ⟨hsp, hhi, -, hr, hs, hsz, -⟩ := geo hpre
  have hk : KS = 856 := rfl
  have tM := (t280 hpre (SameOutside.refl _ _) fun _ _ h => h).1
  have r0M : Mapped m.dmem (r0 m) 232 :=
    stack_part hpre hpre.sM (by rw [hr, hs]; omega_only [hsp, hk]) (by rw [hr, hs, hsz]; omega_only [hsp, hhi, hk])
  have r0N : NoWrap (r0 m) 232 := by unfold NoWrap; rw [hr]; omega_only [hsp, hhi, hk]
  have hw := hpre.wMap
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hw
  obtain ⟨⟨oM, oN⟩, -, ⟨aM, aN⟩, ⟨bM, bN⟩⟩ := hw
  have tS := t280_wr hpre (j := 0) rfl (by simp [Stack])
  have tB := t280_wr hpre (j := 4) rfl (by simp)
  have tA := t280_wr hpre (j := 3) rfl (by simp)
  have tO := t280_wr hpre (j := 1) rfl (by simp)
  have hs0 := (List.pairwise_append.mp hpre.sep).1
  have sB : Apart (Stack m).1 (Stack m).2 (bV m) 24 := PSumHead.sep_at hs0 (i := 0) (j := 4) (by decide) rfl rfl
    (by simp [Stack]) (by simp)
  have sA : Apart (Stack m).1 (Stack m).2 (aV m) 24 := PSumHead.sep_at hs0 (i := 0) (j := 3) (by decide) rfl rfl
    (by simp [Stack]) (by simp)
  have sO : Apart (Stack m).1 (Stack m).2 (outP m) 72 := PSumHead.sep_at hs0 (i := 0) (j := 1) (by decide) rfl rfl
    (by simp [Stack]) (by simp)
  have aB : Apart (aV m) 24 (bV m) 24 := PSumHead.sep_at hs0 (i := 3) (j := 4) (by decide) rfl rfl (by simp) (by simp)
  have oB : Apart (outP m) 72 (bV m) 24 := PSumHead.sep_at hs0 (i := 1) (j := 4) (by decide) rfl rfl (by simp)
    (by simp)
  have oA : Apart (outP m) 72 (aV m) 24 := PSumHead.sep_at hs0 (i := 1) (j := 3) (by decide) rfl rfl (by simp)
    (by simp)
  have tN := (hpre.tbls PSumWalks.tL (by simp)).1
  unfold Apart at tS tB tA tO sB sA sO aB oB oA
  unfold NoWrap at tN
  rw [hs, hsz] at tS sB sA sO
  refine Env.wf_of ⟨⟨r0M, r0N⟩, ⟨tM, tN⟩, ⟨aM, aN⟩, ⟨oM, oN⟩, ⟨bM, bN⟩, trivial⟩ ?_
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
    (List.Pairwise.cons ?_ List.Pairwise.nil))))
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · show Apart (r0 m) 232 T280 16; unfold Apart; rw [hr]; omega_only [tS, hsp, hhi, hk]
    · show Apart (r0 m) 232 (aV m) 24; unfold Apart; rw [hr]; omega_only [sA, hsp, hhi, hk]
    · show Apart (r0 m) 232 (outP m) 72; unfold Apart; rw [hr]; omega_only [sO, hsp, hhi, hk]
    · show Apart (r0 m) 232 (bV m) 24; unfold Apart; rw [hr]; omega_only [sB, hsp, hhi, hk]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · show Apart T280 16 (aV m) 24; unfold Apart; omega_only [tA]
    · show Apart T280 16 (outP m) 72; unfold Apart; omega_only [tO]
    · show Apart T280 16 (bV m) 24; unfold Apart; omega_only [tB]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · show Apart (aV m) 24 (outP m) 72; unfold Apart; omega_only [oA]
    · show Apart (aV m) 24 (bV m) 24; unfold Apart; omega_only [aB]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    show Apart (outP m) 72 (bV m) 24; unfold Apart; omega_only [oB]
  · intro e he
    cases he

theorem ee_s0 {m : MachineData} (hpre : Pre m) : Match (EE m) S0 m := by
  have h0 : Match (EE m) (init [232, 16, 24, 72, 24] [(.rsp, .ptr 0 216)] [(tL, 1)]) m :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 216).trans (r0_rsp m)).symm, trivial⟩
      ⟨rfl, trivial⟩ trivial trivial
  obtain ⟨tM, t0, t1⟩ := t280 hpre (SameOutside.refl _ _) fun _ _ h => h
  have tal := (hpre.tbls PSumWalks.tL (by simp)).2.1
  refine ((((h0.withAlign (r := 0) (k := 4) (r0_al hpre)).withAlign (r := 1) (k := 4) ?_).withKnownWords ?_).withAlias
    (x := .reg .rdx) (r := 2) (o := 0) ?_ |>.withAlias (x := .reg .rdi) (r := 3) (o := 0) ?_).withAlias
    (x := .reg .rcx) (r := 4) (o := 0) ?_
  · rw [Env.base_eq (r := 1) rfl]; exact tal
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨rfl, T280, 16, rfl, tM.shift (by decide), by rw [BitVec.add_zero]; exact t0⟩
    · exact ⟨rfl, T280, 16, rfl, tM.shift (by decide), t1⟩
  · rw [Env.base_eq (r := 2) rfl]; simp; rfl
  · rw [Env.base_eq (r := 3) rfl]; simp; rfl
  · rw [Env.base_eq (r := 4) rfl]; simp; rfl

omit [AllocModel] [XHost] in
/-- A double, a shift by 4 and 5 of a width below `2 ^ 59`. -/
theorem w_vals (x : BitVec 64) :
    BinOp.apply .add .W64 x x = BitVec.ofNat 64 (2 * x.toNat) ∧
      BinOp.apply .shl .W64 x (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * x.toNat) ∧
      BinOp.apply .shl .W64 x (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * x.toNat) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [PSumHead.add_ev]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · have := ADChild.shl4 x.toNat
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  · have := ADChild.shl5 x.toNat
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- **The entry.** -/
theorem entryOk {k : Nat} (hp : Placed code k) : EntryOk k := by
  intro m hpre
  obtain ⟨hsp0, hhi, hb0, hr0, hs0, hsz0, -⟩ := geo hpre
  have hK : KS = 856 := rfl
  have hwf := ee_wf hpre
  have hm := ee_s0 hpre
  have hr0M : Mapped m.dmem (r0 m) 232 :=
    stack_part hpre hpre.sM (by rw [hr0, hs0]; omega_only [hsp0, hK])
      (by rw [hr0, hs0, hsz0]; omega_only [hsp0, hhi, hK])
  obtain ⟨v2, v16, v32⟩ := w_vals (reg m .r8)
  have hmA : Mem m m.dmem [aV m, bV m, sV m] := mem0 hpre
  have hlA : (EE m).load 2 16 8 = BitVec.ofNat 64 (aOf m).length := by
    rw [load_eq (r := 2) rfl (hpre.wMap (aV m, 24) (by simp)).1 (by simp)]
    show _ = BitVec.ofNat 64 (vecP m.dmem (aV m)).length
    simp only [vecP, elP, List.length_map, List.length_range, lenAt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hla : (aOf m).length < 2 ^ 64 := by
    simp only [aOf, vecP, elP, List.length_map, List.length_range, lenAt]; exact BitVec.isLt _
  have hcond : CmpOp.apply .ult .W64 (reg m .r8) ((EE m).load 2 16 8) = decide (wOf m < (aOf m).length) := by
    rw [hlA]
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hla, wOf]
    rfl
  -- what a walk writing the stack region and the slot keeps
  have r0S : ∀ q, InRange (r0 m) 232 q → InRange (Stack m).1 (Stack m).2 q := fun q h => by
    rw [inRange_iff (by rw [hr0]; omega_only [hsp0, hhi, hK]), hr0] at h
    rw [stack_iff hpre]; omega_only [h, hsp0, hhi, hK]
  have keep : ∀ (d : DataMem) (Y : BitVec 64 → Prop), (∀ q, Y q → ¬InRange (Stack m).1 (Stack m).2 q ∧
      ¬InRange (psP m) 256 q ∧ ¬InRange base size q ∧ ¬InRange (aV m) 24 q ∧ ¬InRange (bV m) 24 q ∧
      (∀ v ∈ [aV m, bV m, sV m], ¬InRange (blkR m.dmem v 16).1 (blkR m.dmem v 16).2 q) ∧ InAny (wrL m) q) →
      SameOutside m.dmem d (fun q => InRange (r0 m) 232 q ∨ Y q) → Kept m.dmem d →
      SameOutside m.dmem d (Wr m) ∧ KeptOut m.dmem d (Blk0 m) ∧ LiveK m d ∧ Mem m d [aV m, bV m, sV m] ∧
        (∀ v ∈ [aV m, bV m, sV m], vecP d v = vecP m.dmem v ∧
          ∀ o, o + 8 ≤ 24 → word d (v + BitVec.ofNat 64 o) = word m.dmem (v + BitVec.ofNat 64 o)) ∧
        psAt m d = s0 m := by
    intro d Y hY hf hk
    have regX : ∀ i < size, ¬(InRange (r0 m) 232 (base + BitVec.ofNat 64 i) ∨ Y (base + BitVec.ofNat 64 i)) :=
      fun i hi h => by
        rcases h with h | h
        · exact wrL_reg hpre (j := 0) (by decide) rfl (r0S _ h) (inRange_add base_nw hi)
        · exact (hY _ h).2.2.1 (inRange_add base_nw hi)
    have hl : ∀ q, live d q = live m.dmem q := live_eq hf regX
    have hfr : SameOutside m.dmem d (Wr m) := hf.mono fun q h => by
      rcases h with h | h
      · exact .inl ⟨Stack m, by simp [wrL], r0S q h⟩
      · exact .inl (hY q h).2.2.2.2.2.2
    have hko : KeptOut m.dmem d (Blk0 m) := KeptOut.of_kept hk _
    have hlv : LiveK m d := fun q _ _ => hl q
    have hh : ∀ v ∈ [aV m, bV m, sV m], ∀ i < 24, ¬(InRange (r0 m) 232 (v + BitVec.ofNat 64 i) ∨
        Y (v + BitVec.ofNat 64 i)) := fun v hv i hi h => by
      have hps := ps_nw hpre
      unfold NoWrap at hps
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · have hq := inRange_add (wr_nw hpre (aV m, 24) (by simp [wrL])) hi
        rcases h with h | h
        · exact wr_disj hpre (i := 3) (j := 0) (by omega) rfl rfl hq (r0S _ h)
        · exact (hY _ h).2.2.2.1 hq
      · have hq := inRange_add (wr_nw hpre (bV m, 24) (by simp [wrL])) hi
        rcases h with h | h
        · exact wr_disj hpre (i := 4) (j := 0) (by omega) rfl rfl hq (r0S _ h)
        · exact (hY _ h).2.2.2.2.1 hq
      · rw [sV, at_add] at h
        have hq := inRange_add (ps_nw hpre) (i := 232 + i) (by omega)
        rcases h with h | h
        · exact ps_out hpre (by omega) (r0S _ h)
        · exact (hY _ h).2.1 hq
    have hbk : ∀ v ∈ [aV m, bV m, sV m], ∀ q, InRange (blkR m.dmem v 16).1 (blkR m.dmem v 16).2 q →
        ¬(InRange (r0 m) 232 q ∨ Y q) := fun v hv q hq h => by
      rcases h with h | h
      · exact notStack hpre hmA.sep (List.mem_append_right _ (List.mem_map_of_mem hv)) (blk_nw (hmA.vec v hv)) hq
          (r0S q h)
      · exact (hY q h).2.2.2.2.2.1 v hv hq
    have psX : ∀ i < 256, ¬(InRange (r0 m) 232 (psP m + BitVec.ofNat 64 i) ∨ Y (psP m + BitVec.ofNat 64 i)) :=
      fun i hi h => by
        rcases h with h | h
        · exact ps_out hpre hi (r0S _ h)
        · exact (hY _ h).2.1 (inRange_add (ps_nw hpre) hi)
    have hmem := hmA.keepG (List.Sublist.refl _) hf hh hbk (fun _ _ _ => hl _) psX (by simp)
      (mk_vec hpre hfr hko hlv)
    refine ⟨hfr, hko, hlv, hmem, fun v hv => ⟨vecP_keep hf (hmA.vec v hv) (hh v hv) (hbk v hv), fun o ho =>
      hf.word fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hh v hv _ (by omega)⟩, ?_⟩
    refine StackOpenHead.psOf_eq (fun q hq => hf q ?_) ?_ (mk_fr hpre hfr)
    · have h := psX (q - psP m).toNat (by unfold InRange at hq; omega)
      rwa [inRange_back] at h
    · have hs3 : sV m ∈ [aV m, bV m, sV m] := by simp
      exact stream_keep hf (hmA.vec _ hs3) (hh _ hs3) (hbk _ hs3)
  have r0N : NoWrap (r0 m) 232 := by unfold NoWrap; rw [hr0]; omega_only [hsp0, hhi, hK]
  have inR0 : ∀ q (lo hi : Nat), hi ≤ 232 → (r0 m).toNat + lo ≤ q.toNat → q.toNat < (r0 m).toNat + hi →
      InRange (r0 m) 232 q := fun q lo hi h h1 h2 => by
    unfold NoWrap at r0N; rw [inRange_iff r0N]; omega
  have hW1 : ∀ (S : SState) (st' : MachineState), Match (EE m) S st'.data → S.regions = [232, 16, 24, 72, 24] →
      ∀ o, o + 8 ≤ 232 → word st'.data.dmem (r0 m + BitVec.ofNat 64 o) = (loadSym S.mem 0 o 8).eval (EE m) :=
    fun S st' hm' hr o ho => hm'.word hwf (r := 0) (sz := 232) (by rw [hr]; rfl) rfl ho
  have hl0 : ∀ o, o + 8 ≤ 232 → (EE m).load 0 o 8 = word m.dmem (r0 m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hr0M ho
  have h224 : r0 m + BitVec.ofNat 64 224 = rspOf m + BitVec.ofNat 64 8 := by
    rw [show (224 : Nat) = 216 + 8 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc, r0_rsp]
  ok_split w0_ok with c0 k0 ax0 cx0 sp0 sv0 o64 o56 o48 o40 o32 o24 o16 o8 o0 ra0 ww0 rg0 k1 ax1 bx1 cx1 sp1 r131
    r141 v71 sv1 l16 l24 l32 l40 l48 l56 l64 l72 l80 l88 l96 l104 l216 l224 ww1 rg1
  simp only [PSumWalks.keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at k0
  obtain ⟨kbx, -, -, -, kbp, -, -, -, -, k12, k13, k14, k15⟩ := k0
  simp only [PSumWalks.saves, Bool.and_eq_true, beq_iff_eq] at sv1
  obtain ⟨⟨⟨⟨⟨s168, s176⟩, s184⟩, s192⟩, s200⟩, s208⟩ := sv1
  refine walk_then hp w0 hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- no round: the slot gets `a`, `b` and the empty point
    have hle : (aOf m).length ≤ wOf m := by
      have h : (!CmpOp.apply .ult .W64 (reg m .r8) ((EE m).load 2 16 8)) = true := hc'.1
      rw [hcond] at h; simp at h; omega
    have hoN : NoWrap (outP m) 72 := wr_nw hpre (outP m, 72) (by simp [wrL])
    have hY : ∀ q, InRange (outP m) 72 q → ¬InRange (Stack m).1 (Stack m).2 q ∧ ¬InRange (psP m) 256 q ∧
        ¬InRange base size q ∧ ¬InRange (aV m) 24 q ∧ ¬InRange (bV m) 24 q ∧
        (∀ v ∈ [aV m, bV m, sV m], ¬InRange (blkR m.dmem v 16).1 (blkR m.dmem v 16).2 q) ∧ InAny (wrL m) q :=
      fun q h => ⟨wr_disj hpre (i := 1) (j := 0) (by omega) rfl rfl h,
        wr_disj hpre (i := 1) (j := 2) (by omega) rfl rfl h,
        wr_disj hpre (i := 1) (j := 5) (by omega) rfl rfl h, wr_disj hpre (i := 1) (j := 3) (by omega) rfl rfl h,
        wr_disj hpre (i := 1) (j := 4) (by omega) rfl rfl h,
        fun v hv => wrL_out hpre hmA (r := (outP m, 72)) (by simp [wrL]) h hv, ⟨(outP m, 72), by simp [wrL], h⟩⟩
    have hf : SameOutside m.dmem st'.data.dmem (fun q => InRange (r0 m) 232 q ∨ InRange (outP m) 72 q) :=
      (hm'.sameOutside_within hwf ww0).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · simp at hb; obtain ⟨rfl, rfl⟩ := hb; simp only at h1 h2; exact .inl (inR0 q 24 56 (by decide) h1 h2)
        · simp at hb; obtain ⟨rfl, rfl⟩ := hb; simp only at h1 h2; exact .inl (inR0 q 88 104 (by decide) h1 h2)
        · simp at hb; obtain ⟨rfl, rfl⟩ := hb; simp only at h1 h2; exact .inl (inR0 q 168 216 (by decide) h1 h2)
        · simp at hb; obtain ⟨rfl, rfl⟩ := hb; simp only at h1 h2
          unfold NoWrap at hoN; exact .inr (by rw [inRange_iff hoN]; omega)
    obtain ⟨hfr, hko, hlv, hmem3, hv3, hps⟩ := keep st'.data.dmem (InRange (outP m) 72) hY hf (hm'.kept hwf)
    have hW3 : ∀ o, o + 8 ≤ 72 →
        word st'.data.dmem (outP m + BitVec.ofNat 64 o) = (loadSym w0.S0.mem 3 o 8).eval (EE m) :=
      fun o ho => hm'.word hwf (r := 3) (sz := 72) (o := o) (by rw [rg0]; rfl) rfl ho
    have hl2 : ∀ j, j + 8 ≤ 24 → (EE m).load 2 j 8 = word st'.data.dmem (aV m + BitVec.ofNat 64 j) := fun j hj =>
      (load_eq (r := 2) rfl (hpre.wMap (aV m, 24) (by simp)).1 (by simpa using hj)).trans
        ((hv3 (aV m) (by simp)).2 j hj).symm
    have hl4 : ∀ j, j + 8 ≤ 24 → (EE m).load 4 j 8 = word st'.data.dmem (bV m + BitVec.ofNat 64 j) := fun j hj =>
      (load_eq (r := 4) rfl (hpre.wMap (bV m, 24) (by simp)).1 (by simpa using hj)).trans
        ((hv3 (bV m) (by simp)).2 j hj).symm
    have slot : ∀ (v : BitVec 64), v ∈ [aV m, bV m, sV m] → ∀ o, o + 24 ≤ 72 →
        (∀ j, j = 0 ∨ j = 8 ∨ j = 16 →
          word st'.data.dmem (outP m + BitVec.ofNat 64 (o + j)) = word st'.data.dmem (v + BitVec.ofNat 64 j)) →
        VecAt st'.data.dmem (at' (outP m) o) 16 ∧ vecP st'.data.dmem (at' (outP m) o) = vecP st'.data.dmem v ∧
          blkR st'.data.dmem (at' (outP m) o) 16 = blkR st'.data.dmem v 16 := by
      intro v hv o ho h
      obtain ⟨e0, e8, e16⟩ := hdr3 (v := v) (v' := at' (outP m) o) fun j hj => by
        rw [at_add]; exact h j hj
      have hc : capAt st'.data.dmem (at' (outP m) o) = capAt st'.data.dmem v := by unfold capAt; rw [e0]
      refine ⟨vec_copy (hmem3.vec v hv) e0 e8 e16 fun hc0 => ?_, vecP_hdr e8 e16, by simp only [blkR, blkAt, hc, e8]⟩
      have hs := (List.pairwise_append.mp hmem3.sep).2.2 (outP m, 72) (by simp [wrL]) (blkR st'.data.dmem v 16)
        (List.mem_map_of_mem hv)
      simp only [blkR, blkAt, hc0, ↓reduceIte] at hs
      have ha := hs (by simp) (by have := (hmem3.vec v hv).capOk; omega)
      unfold NoWrap at hoN
      unfold Apart at ha ⊢
      simp only [at']
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    obtain ⟨va, pa, ba⟩ := slot (aV m) (by simp) 0 (by decide) fun j hj => by
      rcases hj with rfl | rfl | rfl
      · rw [hW3 0 (by decide), o0]; exact hl2 0 (by decide)
      · rw [hW3 8 (by decide), o8]; exact hl2 8 (by decide)
      · rw [hW3 16 (by decide), o16]; exact hl2 16 (by decide)
    obtain ⟨vb, pb, bb⟩ := slot (bV m) (by simp) 24 (by decide) fun j hj => by
      rcases hj with rfl | rfl | rfl
      · rw [hW3 24 (by decide), o24]; exact hl4 0 (by decide)
      · rw [hW3 32 (by decide), o32]; exact hl4 8 (by decide)
      · rw [hW3 40 (by decide), o40]; exact hl4 16 (by decide)
    have e0 : at' (outP m) 0 = outP m := BitVec.add_zero _
    rw [e0] at va pa ba
    have hcP : capAt st'.data.dmem (at' (outP m) 48) = 0 := by
      unfold capAt; simp only [at']; rw [hW3 48 (by decide), o48]; rfl
    have hlP : lenAt st'.data.dmem (at' (outP m) 48) = 0 := by
      unfold lenAt; rw [at_add, hW3 64 (by decide), o64]; rfl
    have hP0 : (blkR st'.data.dmem (at' (outP m) 48) 16).2 = 0 := by simp [blkR, blkAt, hcP]
    have hwh : whole m = .ret (aOf m, bOf m, []) := by
      show roundsM (scaleOf m) (wOf m) (aOf m).length (aOf m) (bOf m) [] = _
      generalize (aOf m).length = n
      cases n with
      | zero => rfl
      | succ n => simp only [roundsM, hle, ite_true]
    refine ⟨exit_ret (r := 0) rfl hr0M (o := 216) (by decide) (by rw [r0_rsp]) hpc',
      exit_rsp hm' rfl sp0 (k := 224) h224, ⟨⟨(aOf m, bOf m, []), by rw [hwh, hps]; exact .ret,
      ⟨va, pa.trans (hv3 _ (by simp)).1, by rw [ba]; exact hmem3.nb _ (by simp)⟩,
      ⟨vb, pb.trans (hv3 _ (by simp)).1, by rw [bb]; exact hmem3.nb _ (by simp)⟩,
      ⟨⟨by omega, by rw [hcP]; omega, fun h => absurd hcP h⟩, by unfold vecP elP; rw [hlP]; rfl,
        fun i hi => by rw [hP0] at hi; omega⟩⟩, hmem3.ps, hmem3.nb _ (by simp), ?_, hfr,
      ⟨fun r hr => ?_, hko, hm'.df⟩, hlv⟩⟩
    · rw [ba, bb]
      have h := (List.pairwise_append.mp hmem3.sep).2.1
      have h1 := List.pairwise_cons.mp h
      have h2 := List.pairwise_cons.mp h1.2
      refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ .nil)))
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact h1.1 _ (by simp)
        · exact fun _ h => absurd hP0 h
        · exact h1.1 _ (by simp)
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact fun _ h => absurd hP0 h
        · exact h2.1 _ (by simp)
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        exact fun h _ => absurd hP0 h
      · intro x hx; cases hx
    · cases r <;> simp [calleeSaved] at hr
      · exact hm'.regs _ _ kbx
      · exact hm'.regs _ _ kbp
      · exact hm'.regs _ _ k12
      · exact hm'.regs _ _ k13
      · exact hm'.regs _ _ k14
      · exact hm'.regs _ _ k15
  · -- the first round
    have hgt : wOf m < (aOf m).length := by
      have h : (!CmpOp.apply .ult .W64 (reg m .r8) ((EE m).load 2 16 8)) = false := hc'.1
      rw [hcond] at h; simpa using h
    have hf : SameOutside m.dmem st'.data.dmem (fun q => InRange (r0 m) 232 q ∨ False) :=
      (hm'.sameOutside_within hwf ww1).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => .inl (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp at hb; obtain ⟨rfl, rfl⟩ := hb; simp only at h1 h2; exact inR0 q 16 112 (by decide) h1 h2
        · simp at hb; obtain ⟨rfl, rfl⟩ := hb; simp only at h1 h2; exact inR0 q 168 216 (by decide) h1 h2)
    obtain ⟨hfr, hko, hlv, hmem3, hv3, hps⟩ := keep st'.data.dmem (fun _ => False) (fun _ h => h.elim) hf (hm'.kept hwf)
    have hWB : ∀ o, o + 16 + 8 ≤ 232 →
        word st'.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym w0.S1.mem 0 (o + 16) 8).eval (EE m) := fun o ho => by
      rw [← r0_add]; exact hW1 _ st' hm' rg1 _ ho
    have hcap0 : capAt st'.data.dmem (pV m) = 0 := by
      unfold capAt; rw [pV, fa, hWB 8 (by decide), l24]; rfl
    have hlen0 : lenAt st'.data.dmem (pV m) = 0 := by
      unfold lenAt; rw [pV, fa, BitVec.add_assoc, ← BitVec.ofNat_add, hWB 24 (by decide), l40]; rfl
    have hws : WordsAt st'.data.dmem (B m) (svWs m ++ rWs m) := by
      intro p hp
      simp only [svWs, rWs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals dsimp only
      · rw [hWB _ (by decide), s168]; rfl
      · rw [hWB _ (by decide), s176]; rfl
      · rw [hWB _ (by decide), s184]; rfl
      · rw [hWB _ (by decide), s192]; rfl
      · rw [hWB _ (by decide), s200]; rfl
      · rw [hWB _ (by decide), s208]; rfl
      · rw [hWB _ (by decide), l216]; show (EE m).load 0 216 8 = _; rw [hl0 _ (by decide), r0_rsp]
      · rw [hWB _ (by decide), l48]; rfl
      · rw [hWB _ (by decide), l56]; exact v2
      · rw [hWB _ (by decide), l64]; show reg m .r8 = BitVec.ofNat 64 (reg m .r8).toNat; simp
      · rw [hWB _ (by decide), l72]; rfl
      · rw [hWB _ (by decide), l80]; rfl
      · rw [hWB _ (by decide), l88]; rfl
      · rw [hWB _ (by decide), l96]; rfl
      · rw [hWB _ (by decide), l104]; exact v32
      · rw [hWB _ (by decide), l224]; show (EE m).load 0 224 8 = _; rw [hl0 _ (by decide), h224]; rfl
    have hsv := hv3 (sV m) (by simp)
    refine ⟨hpc', ⟨⟨(hm'.regs .rsp _ sp1).trans ((eval_ptr rfl 16).trans (b_r0 m).symm), hws, hm'.df, hfr, hko, hlv⟩,
      hmem3.snocEmpty hcap0 hlen0, ⟨hgt, by simp [g0], Nat.le_refl _,
        by simp only [g0, bOf, aOf, vecP, elP, List.length_map, List.length_range]; exact hpre.bLen⟩,
      (hv3 _ (by simp)).1, (hv3 _ (by simp)).1,
      by unfold vecP elP; rw [hlen0]; rfl, by rw [← BitVec.add_zero (B m), hWB 0 (by decide), l16]; rfl,
      by rw [hcap0]; omega,
      (hm'.regs .r14 _ r141).trans v16⟩, ⟨by unfold lenAt; rw [hsv.2 16 (by decide)]; simp [g0],
      fun r s' h => by rw [hps] at h; exact h⟩, (hm'.regs .rax _ ax1).trans hlA, hm'.regs .r13 _ r131,
      hm'.regs .rbx _ bx1, (hm'.vregs .mm7 _ v71).trans (LayerMulAdd.tV_val _)⟩

end

end

end X86.Pilot.PSumEntry
