module

public import X86.Pilot.ConstraintsProveFreeKit
public import X86.Pilot.ConstraintsProveExit
public import X86.Pilot.ConstraintsProveEntry2
public import X86.Pilot.ConstraintsProveWalksT
import all X86.Pilot.ConstraintsProveWalksG
import all X86.Pilot.ConstraintsProveWalksT
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: the states and the tables freed (`FreeOk`)

From 819 at table `t`: walk `w819t` frees table `t`'s state when its capacity is positive (`free`, then `w824t`), and
goes on to table `t + 1` (819) or past the last (828); from 828, `w828` frees the tables, `w833` and the exit
(`ConstraintsProveExit.exit`).
-/

namespace X86.Pilot.ConstraintsProveFree

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProveWalksG X86.Pilot.ConstraintsProveWalksT X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveEntry (test_eq)
open X86.Pilot.ConstraintsProveMax (eqN)
open X86.Pilot.ConstraintsProveInit (addB)
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- The claims at the slot, the run done. -/
def OutOk (m : MachineData) (d : DataMem) : Prop :=
  ∃ chi evals, Runs (whole m) (s0 m) (chi, evals) (psAt m d) ∧ OutAt m d (outP m) chi evals

/-- A walk from a frame cut, no memory written: what every cut keeps. -/
theorem body_same (hpre : Pre K Kc D m) {st : MachineState} (hB : Body K m st) {d1 : MachineData} {pc : Int64}
    (hd : d1.dmem = st.data.dmem) (hdf : d1.df = st.data.df) (hsp : rspOf d1 = G m)
    (hbp : reg d1 .rbp = reg st.data .rbp) : Body K m ⟨d1, pc⟩ := by
  have hf : SameOutside st.data.dmem d1.dmem (fun _ => False) := by rw [hd]; exact fun _ _ => rfl
  exact body_lo hpre hB hf (fun _ h => h.elim) (by rw [hd]; exact Kept.refl _) hdf hsp (hbp.trans hB.rbp)

/-- **From 828 to the return** (`w828`, the tables' `free`, `w833`, the exit). -/
theorem from828 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc D m) {tp : BitVec 64}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 828)) (hB : Body K m st) (h13 : reg st.data .r13 = tp)
    (h15 : reg st.data .r15 = BitVec.ofNat 64 (nA m)) (hA : 0 < nA m) (hout : OutOk m st.data.dmem)
    (hH : Heap K m st.data.dmem
      [(tp, 72 * nA m), blkR st.data.dmem (outP m) 16, blkR st.data.dmem (at' (outP m) 24) 16]) :
    Eventually stepX (Done K m) st := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  have hn32 := hpre.n32
  obtain ⟨m0, n0⟩ := r0_map hpre hB.ko
  let E := Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) (Host.addrOf (k + 833)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_32 m).symm
  have hm : Match E S828 st.data := by
    have h0 : Match E (init [832] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlign (r := 0) (k := 5) ?_
    rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
  ok_split w828_ok with _sp0 _mem0 cs1 di1 sp1 _ra1 ww1 _rg1
  refine walk_then hp w828 hwf (by walk_ret) hpc hm ⟨fun ⟨d1, pc1⟩ ⟨_, hc1, _⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · have hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.reg .r15).eval E) ((Sym.reg .r15).eval E))
        (BitVec.ofNat 64 0) = true := hc1.1
    rw [show (Sym.reg .r15).eval E = BitVec.ofNat 64 (nA m) from h15, test_eq (by omega)] at hc
    exact absurd (of_decide_eq_true hc) (by omega)
  have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem d1.dmem (Xof m [(0, 24, 32)]) := frR hm1 hwf ww1 (r := 0) rfl (by decide)
  have hX : ∀ q, Xof m [(0, 24, 32)] q → Lo K m q := fun q hq => xof_lo hpre (by decide) hq
  have hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 24)
  have hrdi : reg d1 .rdi = (tp, 72 * nA m).1 := (hm1.regs .rdi _ di1).trans h13
  have hcs1 : ∀ q, calleeSaved q = true → reg d1 q = reg st.data q := fun q hq => hm1.calleeSaved cs1 q hq
  have hr0 : (tp, 72 * nA m).2 ≠ 0 := by show 72 * nA m ≠ 0; omega
  have hFP := free_pre hpre hB hH List.mem_cons_self hr0 hf1 hX hk1 hsp1 hrdi hm1.df
  refine call_leaf (env := E) hpc1 hc.fr hFP fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hB2, -, hKB, hS2, hps2, -, hlv2, -⟩ := free_post hpre hB hH hr0 hf1 hX hk1 hsp1 hrdi hm1.df hcs1 hsp2 hq
  obtain ⟨chi, ev, hrun, hO⟩ := hout
  have hin : ∀ v ∈ [outP m, at' (outP m) 24], blkR st.data.dmem v 16 ∈
      [blkR st.data.dmem (outP m) 16, blkR st.data.dmem (at' (outP m) 24) 16] := fun v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp
  have hO2 := (outAt_keep hO (hpre.wMap (outP m, 48) (by simp)).2 hS2 (fun v hv => hKB _ (hin v hv))
    fun v hv h0 => hlv2 _ (heap_ne hH hr0 (hin v hv) h0)).1
  -- Walk `w833` to the exit.
  obtain ⟨m3, n3⟩ := r0_map hpre hB2.ko
  let E3 := Env.ofMachine st2.data [(R0 m, 832)] (fun _ => 0) 0
  have hwf3 : E3.WF := Env.wf_of ⟨⟨m3, n3⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm3 : Match E3 S833 st2.data := by
    have h0 : Match E3 (init [832] [(.rsp, .ptr 0 32)]) st2.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hB2.rsp.trans (r0_32 m).symm).trans (eval_ptr rfl 32).symm, trivial⟩
        trivial trivial trivial
    refine h0.withAlign (r := 0) (k := 5) ?_
    rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
  ok_split w833_ok with cs3 _kp3 sp3 mem3 _rg3
  refine walk_then hp w833 hwf3 (by walk_ret) hpc2 hm3 ⟨fun ⟨d3, pc3⟩ ⟨hm3', _, hpc3⟩ => ?_, trivial⟩
  simp only [Stop.Ok] at hpc3
  have hd : d3.dmem = st2.data.dmem := Match.dmem_eq hm3' hwf3 mem3
  have hsp3 : rspOf d3 = G m := (hm3'.regs .rsp _ sp3).trans ((eval_ptr rfl 32).trans (r0_32 m))
  have hbd : Body K m ⟨d3, pc3⟩ := body_same hpre hB2 hd hm3'.df hsp3 (hm3'.calleeSaved cs3 .rbp rfl)
  refine ConstraintsProveExit.exit hp hpre hpc3 hbd ⟨chi, ev, ?_, ?_⟩
  · show Runs (whole m) (s0 m) (chi, ev) (psAt m d3.dmem)
    rw [hd, hps2]; exact hrun
  · show OutAt m d3.dmem (outP m) chi ev
    rw [hd]; exact hO2

/-- **Past table `t`'s state** (at 819 or 828, R14 the next offset): the next cut or the return. -/
theorem advance {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc D m) {tp : BitVec 64} {t : Nat}
    {d1 : MachineData} {pc1 : Int64} (hB : Body K m ⟨d1, pc1⟩) (h13 : reg d1 .r13 = tp)
    (h14 : reg d1 .r14 = BitVec.ofNat 64 (72 * (t + 1))) (hbx : reg d1 .rbx = BitVec.ofNat 64 (72 * nA m))
    (h15 : reg d1 .r15 = BitVec.ofNat 64 (nA m)) (hout : OutOk m d1.dmem)
    (hH : Heap K m d1.dmem ((tp, 72 * nA m) :: blkR d1.dmem (outP m) 16 :: blkR d1.dmem (at' (outP m) 24) 16 ::
      stBlksIn d1.dmem tp (t + 1) (nA m)))
    (hcase : (pc1 = Host.addrOf (k + 819) ∧ t + 1 < nA m) ∨ (pc1 = Host.addrOf (k + 828) ∧ t + 1 = nA m)) :
    Eventually stepX (fun st' => C819 k K m tp (t + 1) st' ∨ Done K m st') ⟨d1, pc1⟩ := by
  rcases hcase with ⟨hpc, hl⟩ | ⟨hpc, hl⟩
  · exact .done _ (.inl ⟨hpc, hB, hl, h14, hbx, h13, h15, hout, hH⟩)
  · rw [hl, stBlksIn_end] at hH
    exact Eventually.mono (from828 hp hc hpre hpc hB h13 h15 (by omega) hout hH) fun _ h => .inr h

/-- **A state freed** (819 to 819 or the return). -/
theorem freeOk {k : Nat} : FreeOk k K Kc D := by
  intro hp hc m hpre tp t st h
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  have hB := h.bd
  have hn32 := hpre.n32
  have htl := h.tl
  have hT : (tp, 72 * nA m) ∈ (tp, 72 * nA m) :: blkR st.data.dmem (outP m) 16 ::
      blkR st.data.dmem (at' (outP m) 24) 16 :: stBlksIn st.data.dmem tp t (nA m) := List.mem_cons_self
  have htn : tp.toNat + 72 * nA m ≤ 2 ^ 64 := (h.hp.map _ hT).2
  have e2 : (tabA tp t).toNat = tp.toNat + 72 * t := toNat_add_ofNat _ _ (by omega)
  obtain ⟨m0, n0⟩ := r0_map hpre hB.ko
  obtain ⟨m1, n1⟩ := part_ok (B := tp) (N := 72 * nA m) (b := tabA tp t) (n := 16) (h.hp.map _ hT).1 htn
    (Kept.refl _) (by omega) (by omega)
  have hS2 : Apart tp (72 * nA m) (W K m) (stack + K + 8) :=
    blk_wr h.hp hT (w := Stack K m) (by simp [wrL]) (by show 72 * nA m ≠ 0; omega)
      (by show stack + K + 8 ≠ 0; omega)
  have a01 : Apart (R0 m) 832 (tabA tp t) 16 := by unfold Apart at hS2 ⊢; rw [e2]; omega
  let E := Env.ofMachine st.data [(R0 m, 832), (tabA tp t, 16)] (fun _ => 0) (Host.addrOf (k + 824)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, ⟨m1, n1⟩, trivial⟩
    (List.Pairwise.cons (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact a01)
      (List.pairwise_singleton _ _))
  have hm : Match E S819 st.data := by
    have h0 : Match E (init [832, 16] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans ((eval_ptr rfl 32).trans (r0_32 m)).symm, trivial⟩
        trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
    · rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
    · rw [Env.base_eq (b := tabA tp t) (n := 16) rfl]
      show BinOp.apply .add .W64 (reg st.data .r13) (reg st.data .r14) = _
      rw [h.r13, h.r14, addB]
      exact (BitVec.add_zero _).symm
  have hld : ∀ o, o + 8 ≤ 16 → (Sym.load 1 o 8).eval E = word st.data.dmem (tabA tp t + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (m := st.data) (r := 1) (off := o) (vars := fun _ => 0)
      (ret := (Host.addrOf (k + 824)).toBitVec) (R := [(R0 m, 832), (tabA tp t, 16)]) rfl m1 ho
  have hcmp : ∀ x, x = reg st.data .r14 → ∀ y, y = BitVec.ofNat 64 (72 * nA m) →
      CmpOp.apply .eq .W64 y (BinOp.apply .add .W64 (BitVec.ofNat 64 72) x) = decide (nA m = t + 1) := by
    rintro x rfl y rfl
    rw [h.r14, X86.Cfg.addN, eqN (a := 72 * nA m) (b := 72 + 72 * t) (by omega) (by omega)]
    exact decide_eq_decide.mpr ⟨fun _ => by omega, fun _ => by omega⟩
  have h14 : ∀ x, x = reg st.data .r14 → BinOp.apply .add .W64 (BitVec.ofNat 64 72) x =
      BitVec.ofNat 64 (72 * (t + 1)) := by
    rintro x rfl
    rw [h.r14, X86.Cfg.addN]
    exact congrArg _ (by omega)
  ok_split w819t_ok with kp0 sp0 r140 mem0 _rg0 cs1 di1 sp1 _ra1 ww1 _rg1
  -- Table `t`'s state not freed: on to 819 or 828.
  have leaf0 : ∀ (d1 : MachineData) (pc1 : Int64), Match E w819t.S0 d1 →
      ((pc1 = Host.addrOf (k + 819) ∧ t + 1 < nA m) ∨ (pc1 = Host.addrOf (k + 828) ∧ t + 1 = nA m)) →
      Eventually stepX (fun st' => C819 k K m tp (t + 1) st' ∨ Done K m st') ⟨d1, pc1⟩ := by
    intro d1 pc1 hm1 hcase
    have hd : d1.dmem = st.data.dmem := Match.dmem_eq hm1 hwf mem0
    have kp : ∀ q ∈ [Reg64.rbx, .r13, .r15, .rbp], d1.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp0 q (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> simp)))
    have hsp1 : rspOf d1 = G m := (hm1.regs .rsp _ sp0).trans ((eval_ptr rfl 32).trans (r0_32 m))
    have hB1 := body_same (pc := pc1) hpre hB hd hm1.df hsp1 (kp .rbp (by simp))
    refine advance hp hc hpre hB1 ((kp .r13 (by simp)).trans h.r13) ((hm1.regs .r14 _ r140).trans (h14 _ rfl))
      ((kp .rbx (by simp)).trans h.rbx) ((kp .r15 (by simp)).trans h.r15) (by rw [hd]; exact h.out) ?_ hcase
    rw [hd]
    refine heap_sublist h.hp (.cons_cons _ (.cons_cons _ (.cons_cons _ ?_)))
    rw [stBlksIn_split htl]
    exact List.sublist_append_right _ _
  refine walk_then hp w819t hwf (by walk_ret) h.pc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · simp only [Stop.Ok] at hpc1
    have hcd : (!CmpOp.apply .eq .W64 (reg st.data .rbx)
        (BinOp.apply .add .W64 (BitVec.ofNat 64 72) (reg st.data .r14))) = true := hc1.1
    rw [hcmp _ rfl _ h.rbx] at hcd
    exact leaf0 d1 pc1 hm1 (.inl ⟨hpc1, by simp at hcd; omega⟩)
  · simp only [Stop.Ok] at hpc1
    have hcd : (!CmpOp.apply .eq .W64 (reg st.data .rbx)
        (BinOp.apply .add .W64 (BitVec.ofNat 64 72) (reg st.data .r14))) = false := hc1.1
    rw [hcmp _ rfl _ h.rbx] at hcd
    exact leaf0 d1 pc1 hm1 (.inr ⟨hpc1, by simp at hcd; omega⟩)
  -- Table `t`'s state freed.
  have hcd : (!((low .W64 ((Sym.load 1 0 8).eval E)).msb ==
      CmpOp.apply .subV .W64 ((Sym.load 1 0 8).eval E) (BitVec.ofNat 64 0)) ||
      CmpOp.apply .eq .W64 ((Sym.load 1 0 8).eval E) (BitVec.ofNat 64 0)) = false := hc1.1
  obtain ⟨hx0, hx63⟩ := jle_false hcd
  have hw0 : (Sym.load 1 0 8).eval E = word st.data.dmem (tabA tp t) := by rw [hld 0 (by decide), add_ofNat_zero]
  rw [hw0] at hx0 hx63
  have hne : word st.data.dmem (tabA tp t) ≠ BitVec.allOnes 64 := fun he => by
    rw [he, BitVec.toNat_allOnes] at hx63; omega
  have hc0 : capAt st.data.dmem (tabA tp t) ≠ 0 := fun h0 => hx0 (by
    apply BitVec.eq_of_toNat_eq; unfold capAt at h0; simpa using h0)
  have hr0 : (blkR st.data.dmem (tabA tp t) 128).2 ≠ 0 := by
    simp only [blkR, blkAt, hc0, ↓reduceIte]
    have := Nat.pos_of_ne_zero hc0
    omega
  have hsplit : stBlksIn st.data.dmem tp t (nA m) =
      blkR st.data.dmem (tabA tp t) 128 :: stBlksIn st.data.dmem tp (t + 1) (nA m) := by
    rw [stBlksIn_split htl]; simp only [hne, ↓reduceIte, List.singleton_append]
  have hH : Heap K m st.data.dmem (blkR st.data.dmem (tabA tp t) 128 :: (tp, 72 * nA m) ::
      blkR st.data.dmem (outP m) 16 :: blkR st.data.dmem (at' (outP m) 24) 16 ::
      stBlksIn st.data.dmem tp (t + 1) (nA m)) := by
    have h0 := h.hp
    rw [hsplit] at h0
    exact heap_perm h0 (List.perm_middle (l₁ := [(tp, 72 * nA m), blkR st.data.dmem (outP m) 16,
      blkR st.data.dmem (at' (outP m) 24) 16]))
  have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem d1.dmem (Xof m [(0, 24, 32)]) := frR hm1 hwf ww1 (r := 0) rfl (by decide)
  have hX : ∀ q, Xof m [(0, 24, 32)] q → Lo K m q := fun q hq => xof_lo hpre (by decide) hq
  have hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 24)
  have hrdi : reg d1 .rdi = (blkR st.data.dmem (tabA tp t) 128).1 :=
    (hm1.regs .rdi _ di1).trans (hld 8 (by decide))
  have hcs1 : ∀ q, calleeSaved q = true → reg d1 q = reg st.data q := fun q hq => hm1.calleeSaved cs1 q hq
  have hFP := free_pre hpre hB hH List.mem_cons_self hr0 hf1 hX hk1 hsp1 hrdi hm1.df
  refine call_leaf (env := E) hpc1 hc.fr hFP fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hB2, hH2, hKB, hS2, hps2, hcs2, hlv2, -⟩ := free_post hpre hB hH hr0 hf1 hX hk1 hsp1 hrdi hm1.df hcs1 hsp2 hq
  obtain ⟨chi, ev, hrun, hO⟩ := h.out
  have hin : ∀ v ∈ [outP m, at' (outP m) 24], blkR st.data.dmem v 16 ∈ (tp, 72 * nA m) ::
      blkR st.data.dmem (outP m) 16 :: blkR st.data.dmem (at' (outP m) 24) 16 ::
      stBlksIn st.data.dmem tp (t + 1) (nA m) := fun v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp
  have hOK := outAt_keep hO (hpre.wMap (outP m, 48) (by simp)).2 hS2 (fun v hv => hKB _ (hin v hv))
    fun v hv h0 => hlv2 _ (heap_ne hH hr0 (hin v hv) h0)
  have hstb : stBlksIn st2.data.dmem tp (t + 1) (nA m) = stBlksIn st.data.dmem tp (t + 1) (nA m) :=
    stBlksIn_keep htn (hKB _ List.mem_cons_self) (Nat.le_refl _)
  rw [← hOK.2 (outP m) (by simp), ← hOK.2 (at' (outP m) 24) (by simp), ← hstb] at hH2
  have hout2 : OutOk m st2.data.dmem := ⟨chi, ev, by rw [hps2]; exact hrun, hOK.1⟩
  -- Walk `w824t`: on to 819 or 828.
  obtain ⟨m3, n3⟩ := r0_map hpre hB2.ko
  let E3 := Env.ofMachine st2.data [(R0 m, 832)] (fun _ => 0) 0
  have hwf3 : E3.WF := Env.wf_of ⟨⟨m3, n3⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm3 : Match E3 S824 st2.data := by
    have h0 : Match E3 (init [832] [(.rsp, .ptr 0 32)]) st2.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hB2.rsp.trans (r0_32 m).symm).trans (eval_ptr rfl 32).symm, trivial⟩
        trivial trivial trivial
    refine h0.withAlign (r := 0) (k := 5) ?_
    rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
  have e14 : reg st2.data .r14 = reg st.data .r14 := hcs2 .r14 rfl
  have ebx : reg st2.data .rbx = BitVec.ofNat 64 (72 * nA m) := (hcs2 .rbx rfl).trans h.rbx
  ok_split w824t_ok with kp3 sp3 r143 mem3 _rg3
  have leaf3 : ∀ (d3 : MachineData) (pc3 : Int64), Match E3 w824t.S0 d3 →
      ((pc3 = Host.addrOf (k + 819) ∧ t + 1 < nA m) ∨ (pc3 = Host.addrOf (k + 828) ∧ t + 1 = nA m)) →
      Eventually stepX (fun st' => C819 k K m tp (t + 1) st' ∨ Done K m st') ⟨d3, pc3⟩ := by
    intro d3 pc3 hm3' hcase
    have hd : d3.dmem = st2.data.dmem := Match.dmem_eq hm3' hwf3 mem3
    have kp : ∀ q ∈ [Reg64.rbx, .r13, .r15, .rbp], d3.regs.get64 q = st2.data.regs.get64 q :=
      fun q hq => hm3'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp3 q (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> simp)))
    have hsp3 : rspOf d3 = G m := (hm3'.regs .rsp _ sp3).trans ((eval_ptr rfl 32).trans (r0_32 m))
    have hB3 := body_same (pc := pc3) hpre hB2 hd hm3'.df hsp3 (kp .rbp (by simp))
    refine advance hp hc hpre hB3 ((kp .r13 (by simp)).trans ((hcs2 .r13 rfl).trans h.r13))
      ((hm3'.regs .r14 _ r143).trans (h14 _ e14)) ((kp .rbx (by simp)).trans ebx)
      ((kp .r15 (by simp)).trans ((hcs2 .r15 rfl).trans h.r15)) (by rw [hd]; exact hout2) (by rw [hd]; exact hH2)
      hcase
  refine walk_then hp w824t hwf3 (by walk_ret) hpc2 hm3 ⟨fun ⟨d3, pc3⟩ ⟨hm3', hc3, hpc3⟩ => ?_,
    fun ⟨d3, pc3⟩ ⟨hm3', hc3, hpc3⟩ => ?_, trivial⟩
  · simp only [Stop.Ok] at hpc3
    have hcd : (!CmpOp.apply .eq .W64 (reg st2.data .rbx)
        (BinOp.apply .add .W64 (BitVec.ofNat 64 72) (reg st2.data .r14))) = true := hc3.1
    rw [hcmp _ e14 _ ebx] at hcd
    exact leaf3 d3 pc3 hm3' (.inl ⟨hpc3, by simp at hcd; omega⟩)
  · simp only [Stop.Ok] at hpc3
    have hcd : (!CmpOp.apply .eq .W64 (reg st2.data .rbx)
        (BinOp.apply .add .W64 (BitVec.ofNat 64 72) (reg st2.data .r14))) = false := hc3.1
    rw [hcmp _ e14 _ ebx] at hcd
    exact leaf3 d3 pc3 hm3' (.inr ⟨hpc3, by simp at hcd; omega⟩)

end

end

end X86.Pilot.ConstraintsProveFree
