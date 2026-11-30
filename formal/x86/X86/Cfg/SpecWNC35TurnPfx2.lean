module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35TurnPfx2
public import X86.Cfg.SpecWNC35BodyPre2
public import X86.Cfg.SpecWNC35BodyPre4
public import X86.Cfg.SpecWNC35BodyPre5
public import X86.Cfg.SpecWNC35BodyPre6
public import X86.Cfg.SpecWNC35BodyPre8
public import X86.Cfg.SpecWNC35BodyPre9
public import X86.Cfg.SpecWNC35BodyTask
public import X86.Cfg.SpecWNC35TurnPfx1
import all X86.Pilot.NC35TurnWalks

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35TurnPfx2`

`step238`, `eqLoop`, `toEnd` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35TurnPfx2

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit X86.Pilot.NC35TurnWalks X86.Pilot.NC35TurnPfx1
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **A turn of the equality loop.** -/
theorem step238W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t h : Nat} {d0 : DataMem}
    {A : Alc} {c : Nat} (st : MachineState) (hL : L238 k m t h d0 A c st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => L238 k m t h d0 A (c + 1) st' ∨ N251 k m t h d0 A st' ∨
      F262 k m t h d0 A st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hT := hL.tk
  have hB := hT.bd
  have hk := hB.cf.kept
  have hlt := hL.lt
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have hn := hnF
  unfold NoWrap at hn
  have hB1 : (G m + BitVec.ofNat 64 (600 + 8 * c)).toNat = (G m).toNat + (600 + 8 * c) :=
    g_add hpre (by omega_only [hlt])
  have m0 : Mapped st.data.dmem (F m) 80 := mapped_sub hmF hnF (Nat.le_refl _) (by omega_only [])
  have n0 : NoWrap (F m) 80 := by unfold NoWrap; omega_only [hn]
  have m1 : Mapped st.data.dmem (G m + BitVec.ofNat 64 (600 + 8 * c)) 592 :=
    mapped_sub hmF hnF (by rw [hB1]; omega_only [f0, g3]) (by rw [hB1]; omega_only [f0, g3, hlt])
  have n1 : NoWrap (G m + BitVec.ofNat 64 (600 + 8 * c)) 592 := by
    unfold NoWrap; rw [hB1]; omega_only [g4, g0, g1, g5, hlt]
  let E := Env.ofMachine st.data [(F m, 80), (G m + BitVec.ofNat 64 (600 + 8 * c), 592)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, ⟨m1, n1⟩, trivial⟩
    (.cons (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      unfold Apart
      rw [hB1]
      omega_only [f0, g3]) (.cons (fun _ h => absurd h List.not_mem_nil) .nil))
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hrcx := hL.rcx
  have hm : Match E S238 st.data := by
    match_with using [S238] [hrsp, hrcx] [hal]
    show BinOp.apply .add .W64 ((Sym.ptr 0 32).eval E) (BinOp.apply .mul .W64 (E.regs .rcx) (BitVec.ofNat 64 8)) =
      E.base 1 + BitVec.ofInt 64 (-600)
    have hp32 : (Sym.ptr 0 32).eval E = G m := (eval_ptr rfl 32).trans (f32 m)
    rw [hp32, show E.regs .rcx = _ from hrcx, Env.base_eq rfl, mulNX,
      show BitVec.ofInt 64 (-600) = BitVec.ofNat 64 18446744073709551016 by decide]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Width.bits, Nat.reducePow, Nat.reduceMod]
    rw [hB1]
    have := (G m).isLt
    omega_only [this, g4, g0, g1, g5, hlt]
  have l10 : E.load 1 0 8 = fwd m st.data.dmem (600 + 8 * c) := by
    rw [load_eq (r := 1) rfl m1 (by decide)]
    unfold fwd
    exact congrArg (word st.data.dmem) (BitVec.add_zero _)
  have l1584 : E.load 1 584 8 = fwd m st.data.dmem (1184 + 8 * c) := by
    rw [load_eq (r := 1) rfl m1 (by decide)]
    unfold fwd
    rw [add_off, show 600 + 8 * c + 584 = 1184 + 8 * c by omega]
  have hc64 : c < 2 ^ 64 := by omega_only [hlt]
  ok_split w238_ok with asp akp aww arg bcx bsp bkp bww csp ckp cww cfw
  walk_openWX hp w238 hwf (allWithin_box w238 w238_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hL.pc
      hm [l10, l1584, hrcx] [hlt, hc64] as st1 hm1 hc1 hpc1
  · -- A difference: to `end_run`.
    have hne : ¬(fwd m st.data.dmem (600 + 8 * c)).toNat = (fwd m st.data.dmem (1184 + 8 * c)).toNat := by
      leaf_only hc1 [l10, l1584, hrcx] [hlt, hc64]
    have hk1 := hm1.kept hwf
    have hf1 := frR hm1 hwf aww (r := 0) rfl (by decide)
    have hin : ∀ q : BitVec 64, (∃ p ∈ [(0, 76, 80)], (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → (F m).toNat + 76 ≤ q.toNat ∧ q.toNat < (F m).toNat + 80 :=
      fun q h => inLim (by decide) h
    have hX : ∀ q : BitVec 64, (∃ p ∈ [(0, 76, 80)], (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat := fun q h => by
      have := hin q h; omega_only [this, f1, f2]
    have hw : ∀ q : BitVec 64, (∃ p ∈ [(0, 76, 80)], (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → (∃ w ∈ [(44, 48)], (G m).toNat + w.1 ≤ q.toNat ∧
        q.toNat < (G m).toNat + w.2) ∨ q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat := fun q h => by
      have := hin q h
      exact .inl ⟨(44, 48), .head _, by omega_only [this, f0, g3], by omega_only [this, f0, g3]⟩
    obtain ⟨l, hl⟩ := st0_some hL.fed
    have hsm : sm m t h = false := by
      rw [sm_eq hl]
      cases ha : (List.range 64).all fun x => l x == blk m t h x
      · rfl
      · have := beq_iff_eq.mp (List.all_eq_true.mp ha c (List.mem_range.mpr hlt))
        rw [← hL.last l hl c hlt, ← hL.wd c hlt] at this
        exact absurd (congrArg BitVec.toNat this) hne
    refine .done _ (.inr (.inl ⟨hpc1, tk_stk hpre hT hf1 hX [(44, 48)] hw (by decide +kernel) hk1 hm1.df
      ((reg_of hm1 asp).trans ((eval_ptr rfl 32).trans (f32 m)))
      ((reg_all hm1 akp (q := .rbp) (.head _)).trans hB.rbp)
      ((reg_all hm1 akp (q := .r15) (.tail _ (.tail _ (.head _)))).trans hB.r15)
      ((reg_all hm1 akp (q := .r12) (.tail _ (.head _))).trans hT.r12) (fun q h => by
        have := hin q h; exact .inl (by omega_only [this, f0, g3])),
      hsm, fun x hx => ?_, ps_stk hpre hB.k0 hB.heap hf1 hX hL.ps⟩))
    rw [fwd_win hpre hf1 hw (lo := 1184) (hi := 1696) (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; exact .inl (by decide)) (by decide)
      (by omega_only []) (by omega_only [hx])]
    exact hL.wd x hx
  · -- Equal, more words: on to word `c + 1`.
    have hc1' : c + 1 < 64 := by leaf_only hc1 [l10, l1584, hrcx] [hlt, hc64]
    have heq : (fwd m st.data.dmem (600 + 8 * c)).toNat = (fwd m st.data.dmem (1184 + 8 * c)).toNat := by
      leaf_only hc1 [l10, l1584, hrcx] [hlt, hc64]
    have hk1 := hm1.kept hwf
    have hf1 := frR hm1 hwf bww (r := 0) rfl (by decide)
    have hX : ∀ q : BitVec 64, (∃ p ∈ ([] : List (Nat × Nat × Nat)), (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → False := fun q ⟨p, hp, _⟩ => absurd hp (List.not_mem_nil)
    have kp : ∀ o, o + 8 ≤ 5888 → fwd m st1.data.dmem o = fwd m st.data.dmem o := fun o ho =>
      fwd_keep hpre hf1 (lo := 0) (hi := 5888) (by decide) (fun q h => (hX q h).elim) (Nat.zero_le _) ho
    refine .done _ (.inl ⟨hpc1, tk_stk hpre hT hf1 (fun q h => (hX q h).elim) [] (fun q h => (hX q h).elim)
      (by decide +kernel) hk1 hm1.df ((reg_of hm1 bsp).trans ((eval_ptr rfl 32).trans (f32 m)))
      ((reg_all hm1 bkp (q := .rbp) (.head _)).trans hB.rbp)
      ((reg_all hm1 bkp (q := .r15) (.tail _ (.tail _ (.head _)))).trans hB.r15)
      ((reg_all hm1 bkp (q := .r12) (.tail _ (.head _))).trans hT.r12) (fun q h => (hX q h).elim),
      hL.fed, hc1', ?_, by rw [kp 168 (by decide)]; exact hL.w168, fun x hx => ?_,
      ps_stk hpre hB.k0 hB.heap hf1 (fun q h => (hX q h).elim) hL.ps, fun l hl x hx => ?_, fun x hx => ?_⟩)
    · rw [reg_of hm1 bcx]
      show BinOp.apply .add .W64 (E.regs .rcx) (BitVec.ofNat 64 1) = _
      rw [show E.regs .rcx = _ from hrcx, addN]
    · rw [kp _ (by omega_only [hx])]; exact hL.wd x hx
    · rw [kp _ (by omega_only [hx])]; exact hL.last l hl x hx
    · rw [kp _ (by omega_only [hx, hc1']), kp _ (by omega_only [hx, hc1'])]
      by_cases hxc : x < c
      · exact hL.eq x hxc
      · obtain rfl : x = c := by omega_only [hx, hxc]
        exact BitVec.eq_of_toNat_eq heq
  · -- Equal, the last word: the prefix done, the flag set.
    have hc63 : c = 63 := by leaf_only hc1 [l10, l1584, hrcx] [hlt, hc64]
    have heq : (fwd m st.data.dmem (600 + 8 * c)).toNat = (fwd m st.data.dmem (1184 + 8 * c)).toNat := by
      leaf_only hc1 [l10, l1584, hrcx] [hlt, hc64]
    have hk1 := hm1.kept hwf
    have hf1 := frR hm1 hwf cww (r := 0) rfl (by decide)
    have hin : ∀ q : BitVec 64, (∃ p ∈ [(0, 76, 80)], (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → (F m).toNat + 76 ≤ q.toNat ∧ q.toNat < (F m).toNat + 80 :=
      fun q h => inLim (by decide) h
    have hX : ∀ q : BitVec 64, (∃ p ∈ [(0, 76, 80)], (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat := fun q h => by
      have := hin q h; omega_only [this, f1, f2]
    have hw : ∀ q : BitVec 64, (∃ p ∈ [(0, 76, 80)], (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → (∃ w ∈ [(44, 48)], (G m).toNat + w.1 ≤ q.toNat ∧
        q.toNat < (G m).toNat + w.2) ∨ q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat := fun q h => by
      have := hin q h
      exact .inl ⟨(44, 48), .head _, by omega_only [this, f0, g3], by omega_only [this, f0, g3]⟩
    have hall : ∀ x < 64, fwd m st.data.dmem (600 + 8 * x) = fwd m st.data.dmem (1184 + 8 * x) := fun x hx => by
      by_cases hxc : x < c
      · exact hL.eq x hxc
      · obtain rfl : x = c := by omega_only [hx, hxc, hc63]
        exact BitVec.eq_of_toNat_eq heq
    obtain ⟨l, hl⟩ := st0_some hL.fed
    have hsm : sm m t h = true := by
      rw [sm_eq hl]
      exact List.all_eq_true.mpr fun x hx => beq_iff_eq.mpr (by
        have hx' := List.mem_range.mp hx
        rw [← hL.last l hl x hx', ← hL.wd x hx']
        exact hall x hx')
    have hwin : ∀ lo hi, (lo = 168 ∧ hi = 176 ∨ lo = 592 ∧ hi = 1112 ∨ lo = 1184 ∧ hi = 1696) →
        ∀ w ∈ [(44, 48)], w.2 ≤ lo ∨ hi ≤ w.1 := fun lo hi hl w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; exact .inl (by omega_only [hl])
    have hb44 : st1.data.dmem.get? (G m + BitVec.ofNat 64 44) = some 1 := by
      have hb := hm1.bytesAt_write (r := 0) (o := 76) (n := 1) rfl (by decide) (fun i hi => by
        obtain rfl : i = 0 := by omega
        exact cfw)
      have := hb 0 (by simp)
      simp only [BitVec.add_zero, List.range_one, List.map_cons, List.map_nil, List.getElem_cons_zero] at this
      rw [← f_g m 44, show 44 + 32 = 76 from rfl, this, f44S, f44_byte]
    refine .done _ (.inr (.inr ⟨hpc1, ⟨tk_stk hpre hT hf1 hX [(44, 48)] hw (by decide +kernel) hk1 hm1.df
      ((reg_of hm1 csp).trans ((eval_ptr rfl 32).trans (f32 m)))
      ((reg_all hm1 ckp (q := .rbp) (.head _)).trans hB.rbp)
      ((reg_all hm1 ckp (q := .r15) (.tail _ (.tail _ (.head _)))).trans hB.r15)
      ((reg_all hm1 ckp (q := .r12) (.tail _ (.head _))).trans hT.r12) (fun q h => by
        have := hin q h; exact .inl (by omega_only [this, f0, g3])),
      by rw [hb44, hsm]; rfl, ?_, fun x hx => ?_, fun x hx => ?_⟩, ?_⟩))
    · rw [fwd_win hpre hf1 hw (hwin 168 176 (.inl ⟨rfl, rfl⟩)) (by decide) (Nat.le_refl _) (Nat.le_refl _)]
      exact hL.w168
    · rw [fwd_win hpre hf1 hw (hwin 1184 1696 (.inr (.inr ⟨rfl, rfl⟩))) (by decide) (by omega_only [])
        (by omega_only [hx])]
      exact hL.wd x hx
    · rw [fwd_win hpre hf1 hw (hwin 592 1112 (.inr (.inl ⟨rfl, rfl⟩))) (by decide) (by omega_only [])
        (by omega_only [hx]), hall x hx]
      exact hL.wd x hx
    · rw [pq0_sm hsm]
      exact ps_stk hpre hB.k0 hB.heap hf1 hX hL.ps

/-- **The equality loop**: from word `c` to `end_run` or 262. -/
theorem eqLoopW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t h : Nat} {d0 : DataMem}
    {A : Alc} {c : Nat} (st : MachineState) (hL : L238 k m t h d0 A c st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => N251 k m t h d0 A st' ∨ F262 k m t h d0 A st') st :=
  Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := fun st' => N251 k m t h d0 A st' ∨ F262 k m t h d0 A st')
    (fun n st => ∃ c, n = 64 - c ∧ L238 k m t h d0 A c st)
    (fun _ st ⟨c, hn, hL⟩ => Eventually.monoWX (step238W hp hpre st hL) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := hL.lt; have := h'.lt; omega, c + 1, rfl, h'⟩) .inl)
    ⟨c, rfl, hL⟩

/-- **From the block built** to `end_run` or 262. -/
theorem toEndW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t h : Nat} {d0 : DataMem}
    {A : Alc} (st : MachineState) (hA : B234 k m t h d0 A st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => N251 k m t h d0 A st' ∨ F262 k m t h d0 A st') st :=
  Eventually.bindWX (step234W hp hpre st hA) fun st1 h1 =>
    h1.elim (fun h1 => eqLoopW hp hpre st1 h1) fun h1 => .done _ (.inl h1)

end

end X86.Pilot.NC35TurnPfx2

end
