module

public import X86.Pilot.ConstraintsProveFold3Defs
import all X86.Pilot.ConstraintsProveWalksX
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: the old state's block freed (718 to 722)

Walk `w718y`: the old state's capacity is nonzero (the skip refuted), its pointer goes to `free`.
-/

namespace X86.Pilot.ConstraintsProveFold3b

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProveBindDefs X86.Pilot.ConstraintsProveFoldDefs X86.Pilot.ConstraintsProveFold3Kit
open X86.Pilot.ConstraintsProveFold3Defs
open X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveWalksX (w718y w718y_ok1 S718y)
open X86.Pilot.ConstraintsProveMax (toN)
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **The old state's block freed** (718 to 722). -/
theorem to722Ok {k : Nat} : To722Ok k K Kc D := by
  intro hp hc m hpre tp j s r t d0 st0 st h
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  have hB := h.bd
  have hn32 := hpre.n32
  have htl := h.g.tl
  have hH := h.hp
  have hT : (tp, 72 * nA m) ∈ (ptrAt st.data.dmem (fa m 320), 128 * (8 * wOf m j s t)) ::
      blkR d0 (tabA tp t) 128 :: restB m d0 tp t := by simp [restB]
  have htn : tp.toNat + 72 * nA m ≤ 2 ^ 64 := (hH.map _ hT).2
  have e2 : (tabA tp t).toNat = tp.toNat + 72 * t := toNat_add_ofNat _ _ (by omega)
  obtain ⟨m0, n0⟩ := r0_map hpre hB.ko
  obtain ⟨m1, n1⟩ := part_ok (B := tp) (N := 72 * nA m) (b := tabA tp t) (n := 72) (hH.map _ hT).1 htn
    (Kept.refl _) (by omega) (by omega)
  have hS2 : Apart tp (72 * nA m) (W K m) (stack + K + 8) :=
    blk_wr hH hT (w := Stack K m) (by simp [wrL]) (by show 72 * nA m ≠ 0; omega)
      (by show stack + K + 8 ≠ 0; omega)
  have a01 : Apart (R0 m) 832 (tabA tp t) 72 := by unfold Apart at hS2 ⊢; rw [e2]; omega
  let E := Env.ofMachine st.data [(R0 m, 832), (tabA tp t, 72)] (fun _ => 0) (Host.addrOf (k + 722)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, ⟨m1, n1⟩, trivial⟩
    (List.Pairwise.cons (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact a01)
      (List.pairwise_singleton _ _))
  have hld : ∀ o, o + 8 ≤ 72 → (Sym.load 1 o 8).eval E = word st.data.dmem (at' (tabA tp t) o) := fun o ho =>
    load_eq (m := st.data) (r := 1) (off := o) (vars := fun _ => 0) (ret := (Host.addrOf (k + 722)).toBitVec)
      rfl m1 ho
  have hm : Match E S718y st.data := by
    have h0 : Match E (init [832, 72] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans ((eval_ptr rfl 32).trans (r0_32 m)).symm, trivial⟩
        trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
    · rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
    · rw [Env.base_eq (b := tabA tp t) (n := 72) rfl]; exact h.r13.trans (BitVec.add_zero _).symm
  -- The old state's capacity is nonzero.
  have hc0 : capAt d0 (tabA tp t) ≠ 0 := fun h0 => h.g.bo0 (by simp only [blkR, blkAt, h0, ↓reduceIte])
  ok_split w718y_ok1 with kp1 di1 sp1 _ra1 ww1 rg1
  refine walk_then hp w718y hwf ⟨trivial, rfl, trivial⟩ h.pc hm ⟨fun ⟨d1, pc1⟩ ⟨_, hc1, _⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · have hc : CmpOp.apply .eq .W64 ((Sym.load 1 0 8).eval E) (BitVec.ofNat 64 0) = true := hc1.1
    rw [hld 0 (by decide), show at' (tabA tp t) 0 = tabA tp t from add_ofNat_zero _, h.w0, toN (word d0 _),
      ConstraintsProveMax.eqN (BitVec.isLt _) (by decide)] at hc
    exact absurd (of_decide_eq_true hc) hc0
  · have kp : ∀ q ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
        reg d1 q = reg st.data q := fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp1 q hq))
    have hcs1 : ∀ q, calleeSaved q = true → reg d1 q = reg st.data q := fun q hq => by
      cases q <;> simp [calleeSaved] at hq <;> exact kp _ (by simp)
    have hf1 : SameOutside st.data.dmem d1.dmem (Xof m [(0, 24, 32)]) := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hX : ∀ q, Xof m [(0, 24, 32)] q → Lo K m q := fun q hq => xof_lo hpre (by decide) hq
    have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
    have hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 24)
    have hrdi : reg d1 .rdi = (blkR d0 (tabA tp t) 128).1 :=
      (hm1.regs .rdi _ di1).trans ((hld 8 (by decide)).trans h.w8)
    have hH' : Heap K m st.data.dmem (blkR d0 (tabA tp t) 128 ::
        (ptrAt st.data.dmem (fa m 320), 128 * (8 * wOf m j s t)) :: restB m d0 tp t) :=
      heap_perm hH (List.Perm.swap _ _ _)
    have hFP := free_pre hpre hB hH' List.mem_cons_self h.g.bo0 hf1 hX hk1 hsp1 hrdi hm1.df
    refine call_leaf hpc1 hc.fr hFP fun st2 hpc2 hsp2 hq => ?_
    obtain ⟨hB2, hH2, hKB, -, hps2, hcs2, hlv2, hfw2⟩ :=
      free_post hpre hB hH' h.g.bo0 hf1 hX hk1 hsp1 hrdi hm1.df hcs1 hsp2 hq
    have hlv1 : ∀ q, live d1.dmem q = live st.data.dmem q := live_eq hf1 fun i hi hx => lo_reg hpre (hX _ hx) i hi rfl
    have hl : live d1.dmem (reg d1 .rdi) = some (blkR d0 (tabA tp t) 128).2 := by
      rw [hrdi, hlv1]; exact hH'.live _ List.mem_cons_self h.g.bo0
    obtain ⟨hAF, -, -⟩ := free_out hl hq
    have hsp1N : (rspOf d1).toNat = (G m).toNat - 8 := by rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega
    have hWn : (Alloc.win d1).toNat = (G m).toNat - 8 - stack := by
      unfold Alloc.win; rw [toNat_below (by omega), hsp1N]
    have hst := hpre.stk.wNw
    unfold NoWrap at hst
    -- Frame words through the walk.
    have fw1 : ∀ o, o + 8 ≤ 800 → word d1.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho =>
      hf1.word fun i hi hx => by
        obtain ⟨p, hp, a, b⟩ := hx
        rw [List.mem_singleton] at hp
        subst hp
        have e : (fa m o + BitVec.ofNat 64 i).toNat = (G m).toNat + o + i := by
          rw [toNat_add_ofNat _ _ (by rw [fa_nat hpre (by omega)]; omega), fa_nat hpre (by omega)]
        simp only at a b
        omega
    have fw : ∀ o, o + 8 ≤ 800 → word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho =>
      (hfw2 o ho).trans (fw1 o ho)
    have hp8 : ptrAt st2.data.dmem (fa m 320) = ptrAt st.data.dmem (fa m 320) := by
      unfold ptrAt; rw [fa_add]; exact fw (320 + 8) (by decide)
    have hos : (wsB m tp j s r).map Prod.fst = [160, 624, 192, 16, 64, 24, 736, 744, 752, 760, 96, 128, 40, 32] := rfl
    have hob : ∀ o ∈ [160, 624, 192, 16, 64, 24, 736, 744, 752, 760, 96, 128, 40, 32], o + 8 ≤ 800 := by decide
    refine .done _ ⟨hpc2, hB2, h.g, ?_, ?_, ?_, ?_, fun p hp => ?_, ?_, fun q hq hne => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcs2 .r13 rfl]; exact h.r13
    · rw [hcs2 .rbx rfl]; exact h.rbx
    · rw [hcs2 .r12 rfl]; exact h.r12
    · rw [hcs2 .r15 rfl]; exact h.r15
    · have hb := hob p.1 (hos ▸ List.mem_map_of_mem hp)
      exact (fw p.1 hb).trans (h.ws p hp)
    · refine ((h.fr.trans hf1).trans hAF).mono fun q hq => ?_
      rcases hq with (hq | hq) | hq | hq | hq
      · exact hq
      · obtain ⟨p, hp, a, b⟩ := hq
        rw [List.mem_singleton] at hp
        subst hp
        refine .inr (.inl ⟨hX q ⟨_, List.mem_singleton_self _, a, b⟩, fun ⟨rr, hrr, c, e⟩ => ?_⟩)
        simp only at a b
        omega
      · rw [hrdi] at hq; exact .inr (.inr (.inr (.inr hq)))
      · exact .inr (.inr (.inl hq))
      · rw [inRange_iff (by rw [hWn]; omega), hWn] at hq
        refine .inr (.inl ⟨⟨by omega, by omega⟩, fun ⟨rr, hrr, c, e⟩ => by omega⟩)
    · exact (hlv2 q hne).trans (h.lv q hq)
    · exact (fw 320 (by decide)).trans h.vcap
    · exact (fw 336 (by decide)).trans h.vlen
    · rw [hp8]; exact h.nal
    · intro c hcw i hi
      rw [hp8]
      have hnb := (hH.map _ List.mem_cons_self).2
      have e1 : (i + 1) * wOf m j s t ≤ 8 * wOf m j s t := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at e1
      rw [show at' (ptrAt st.data.dmem (fa m 320)) (128 * (i * wOf m j s t + c)) =
        (ptrAt st.data.dmem (fa m 320), 128 * (8 * wOf m j s t)).1 + BitVec.ofNat 64 (128 * (i * wOf m j s t + c))
        from rfl, keepB_word128 hnb (hKB _ List.mem_cons_self) (by simp only; omega)]
      exact h.vals c hcw i hi
    · rw [hp8]; exact hH2
    · show Cont _ _ _ (psAt m st2.data.dmem)
      rw [hps2]; exact h.cont

end

end

end X86.Pilot.ConstraintsProveFold3b
