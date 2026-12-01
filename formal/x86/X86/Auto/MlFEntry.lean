module

public import X86.Auto.MlFInv
public import X86.Auto.MlFMacros
public meta import X86.Auto.MlFInv
public meta import X86.Sym

/-!
# `multilinear::fold`: the entry

`entry0`: the entry cut with the table a heap range. `entry`: the empty block (`n < 2`) or `malloc(16 (n >> 1))`,
then the `DIV` cuts.
-/

namespace X86.Auto.MlF

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Multilinear_fold_85cb3a14 X86.Pilot
open X86.Pilot.MallocKit (Stk W)
open X86.Pilot.MlFold

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- The outer ranges: the allocator's window and the registry. -/
abbrev OF (m : MachineData) : List (BitVec 64 × Nat) := allocO m 176 0 ++ []

theorem awin (hpre : Pre m) : AllocWin m 176 0 :=
  ⟨hpre.stk.sp, hpre.stk.wMap.mono (by omega), hpre.stk.wNw, hpre.stk.wG, hpre.stk.df⟩


theorem tab_eval (hpre : Pre m) {env : Env} (h4 : env.vars 4 = reg m .rsi) (h3 : env.vars 3 = reg m .rdx) :
    (tabH.1.eval env, (tabH.2.eval env).toNat) = (tabOf m, 16 * nOf m) := by
  have hn := hpre.nLt
  refine Prod.ext ?_ ?_
  · simp only [tabH, ev_var]
    rw [h4]
    rfl
  · simp only [tabH, ev_bin, ev_var, ev_lit, ap_mul]
    rw [h3]
    unfold nOf reg at hn ⊢
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 < 2 ^ 64), Nat.mul_comm]
    exact Nat.mod_eq_of_lt (by omega)

/-- The table is cut `cT`'s heap. -/
theorem cT_H (hpre : Pre m) {g : Nat → BitVec 64} {d : MachineData} (hg : g 4 = reg m .rsi) (hg3 : g 3 = reg m .rdx) :
    cT.H k g d = [(tabOf m, 16 * nOf m)] := by
  unfold Cut2H.H
  rw [cT_heap]
  simp only [heapOf, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  exact tab_eval hpre hg hg3


omit [XHostV] [AllocModel] in
/-- `n >> 1 = 0` is a capacity of zero. -/
theorem cap0 {m : MachineData} (h : BinOp.shr.apply Width.W64 (m.regs.get64 Reg64.rdx) 1#64 = 0#64) :
    capOf m = 0 := by
  rw [shr1_eval] at h
  have h3 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.zero_mod] at h3
  have := (m.regs.get64 Reg64.rdx).isLt
  rw [Nat.mod_eq_of_lt (by omega)] at h3
  unfold capOf nOf reg
  exact h3

/-- **The entry**: the frame, the table a heap range. -/
theorem entry0 (hpre : Pre m) :
    At2H k m 176 (OF m) cT (fun _ _ => True) (entryG m 176 []) ⟨m, Host.addrOf k⟩ := by
  have hw := awin hpre
  have hsp : stack + 0 + 176 ≤ (rspOf m).toNat := hw.sp
  have hnw : (winBase m 176 0).toNat + (stack + 0 + 176 + 8) ≤ 2 ^ 64 := hw.nw
  have hg : (winBase m 176 0).toNat + (stack + 0 + 176 + 8) ≤ base.toNat ∨
    base.toNat + size ≤ (winBase m 176 0).toNat := hw.g
  have ho : (outOf m).toNat + 24 ≤ (winBase m 176 0).toNat ∨
    (winBase m 176 0).toNat + (stack + 0 + 176 + 8) ≤ (outOf m).toNat := hpre.oW
  have hoG : (outOf m).toNat + 24 ≤ base.toNat ∨ base.toNat + size ≤ (outOf m).toNat := hpre.oG
  have hb : (winBase m 176 0).toNat = (rspOf m).toNat - (stack + 0 + 176) := toNat_below hsp
  have hf : (rspOf m - BitVec.ofNat 64 176).toNat = (rspOf m).toNat - 176 := toNat_below (by omega)
  have hW : (MallocKit.W 176 m).toNat = (rspOf m).toNat - (stack + 176) := toNat_below (by omega)
  have h0 := entryO (k := k) (m0 := m) (fsz := 176) (O := OF m) (rest := [(5, 24)]) (ret := cE.ret)
    (Env.wf_of ⟨⟨fun i hi => ?_, (by unfold NoWrap; omega : NoWrap (rspOf m - BitVec.ofNat 64 176) (176 + 8))⟩,
      ⟨hpre.oMap, hpre.oNw⟩, trivial⟩ ?_) (fun r b n hb' o ho' => ?_)
    (by simpa only [OF, List.append_nil] using hw.onw)
  · have hr := hpre.tNw
    unfold NoWrap at hr
    refine at2H_cut rfl (At2H.addHeap h0 rfl (P' := fun _ _ => True) (e := tabH)
      (x := tabOf m) (l := 16 * nOf m) ?_ hpre.tNw hpre.tMap (fun _ o ho => ?_) (fun _ h => nomatch h) ?_ trivial)
    · exact tab_eval hpre (Fixed.rsi h0.fixed) (Fixed.rdx h0.fixed)
    · simp only [OF, allocO, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · have h := hpre.tW
        show Apart (tabOf m) (16 * nOf m) (MallocKit.W 176 m) (stack + 0)
        unfold Apart at h ⊢
        omega
      · exact hpre.tG
    · intro r b n hb'
      have hb'' : [(rspOf m - BitVec.ofNat 64 176, 176 + 8), (outOf m, 24)][r]? = some (b, n) := hb'
      have hrW := hpre.tW
      have hrO := hpre.ot
      unfold Apart at hrW hrO
      refine .inr (.inr ?_)
      unfold Apart
      rcases r with _ | _ | r <;> simp at hb'' <;> obtain ⟨rfl, rfl⟩ := hb'' <;> (try dsimp only) <;> omega
  · have hi' : i < 176 + 8 := hi
    show (m.dmem.get? (rspOf m - BitVec.ofNat 64 176 + BitVec.ofNat 64 i)).isSome
    rw [addr_eq (b := winBase m 176 0) (j := stack + 0 + i) (by omega) (by omega)]
    exact hpre.stk.wMap _ (by omega)
  · show List.Pairwise (fun e e' => Apart e.1 e.2 e'.1 e'.2) [(rspOf m - BitVec.ofNat 64 176, 176 + 8), (outOf m, 24)]
    exact List.pairwise_pair.mpr (show Apart (rspOf m - BitVec.ofNat 64 176) (176 + 8) (outOf m) 24 by
      unfold Apart; omega)
  · simp only [OF, allocO, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at ho'
    have hb'' : [(rspOf m - BitVec.ofNat 64 176, 176 + 8), (outOf m, 24)][r]? = some (b, n) := hb'
    unfold Apart
    rcases r with _ | _ | r <;> simp at hb'' <;> obtain ⟨rfl, rfl⟩ := hb'' <;> rcases ho' with rfl | rfl <;>
      (try dsimp only) <;> omega

/-- Back from `malloc`, or at a `DIV` with the empty block. -/
abbrev Nx (k : Nat) (m : MachineData) (st : MachineState) : Prop :=
  (∃ g, At2H k m 176 (OF m) cA (InvA m) g st) ∨ (∃ g, At2H k m 176 (OF m) c42 (Bk m) g st) ∨
    ∃ g, At2H k m 176 (OF m) c47 (I47 m) g st

theorem entry (hp : Placed code k) (hlibc : Alloc.Libc) (hpre : Pre m) :
    Eventually (stepX) (Nx k m) ⟨m, Host.addrOf k⟩ := by
  have hE := entry0 (k := k) hpre
  have := hpre.w1
  have := hpre.wLt
  have hH := cT_H (k := k) hpre (Fixed.rsi hE.fixed) (Fixed.rdx hE.fixed) (d := m)
  refine hE.walk hp wT (by walk_ret) ?_
  auto_leaves (fail "no return")
    (first
      | (auto_addH hE c42 (Bk m) [Bk, Nm, reg, blkH, Heap, TK] with (named ++ [(24, .lit 8)])
          pre (simp only [Cut2H.H, c42_heap, heapOf, List.map_cons, List.map_nil, List.getLast?_cons_cons,
            List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hxl; obtain ⟨rfl, rfl⟩ := hxl;
               have hl := leafLive hE hm (by decide +kernel) (by simp [OF, allocO]);
               have hk := leafApart hE hm (by decide +kernel) hpre.tNw (fun q hq b n hb => regSep1 hE hH rfl hb))
         all_goals (
           have hL : (BinOp.shr.apply Width.W64 (m.regs.get64 Reg64.rdx) 1#64 * 16#64).toNat = 0 := by
             rw [hc.2.2]; rfl
           first
             | (unfold NoWrap; rw [hL]; have := (8#64).isLt; omega)
             | (rw [hL]; exact fun i hi => absurd hi (by omega))
             | (rw [hL]; exact Or.inr (Or.inl rfl))
             | (intro h; rw [hL] at h; omega)
             | (intro y hy; rw [hL]; exact Or.inr (Or.inl rfl))
             | (intro r b n hb; rw [hL]; exact Or.inr (Or.inl rfl))
             | exact ⟨fun _ => ⟨rfl, fun q => congrFun hl q⟩, fun h => absurd (cap0 hc.2.2) h⟩
             | exact (n32_of hpre.wLt hc.1).1
             | exact (n32_of hpre.wLt hc.1).2
             | exact fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact hk
             | (intro hB; first | exact .inr (.inl ⟨_, hB⟩) | exact .inr (.inr ⟨_, hB⟩))))
      | (auto_addH hE c47 (I47 m) [I47, Bk, Nm, reg, blkH, Heap, TK] with (named ++ [(24, .lit 8)])
          pre (simp only [Cut2H.H, c47_heap, heapOf, List.map_cons, List.map_nil, List.getLast?_cons_cons,
            List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hxl; obtain ⟨rfl, rfl⟩ := hxl;
               have hl := leafLive hE hm (by decide +kernel) (by simp [OF, allocO]);
               have hk := leafApart hE hm (by decide +kernel) hpre.tNw (fun q hq b n hb => regSep1 hE hH rfl hb))
         all_goals (
           have hL : (BinOp.shr.apply Width.W64 (m.regs.get64 Reg64.rdx) 1#64 * 16#64).toNat = 0 := by
             rw [hc.2.2]; rfl
           first
             | (unfold NoWrap; rw [hL]; have := (8#64).isLt; omega)
             | (rw [hL]; exact fun i hi => absurd hi (by omega))
             | (rw [hL]; exact Or.inr (Or.inl rfl))
             | (intro h; rw [hL] at h; omega)
             | (intro y hy; rw [hL]; exact Or.inr (Or.inl rfl))
             | (intro r b n hb; rw [hL]; exact Or.inr (Or.inl rfl))
             | exact ⟨fun _ => ⟨rfl, fun q => congrFun hl q⟩, fun h => absurd (cap0 hc.2.2) h⟩
             | exact (n32_of hpre.wLt hc.1).1
             | exact (n32_of hpre.wLt hc.1).2
             | exact fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact hk
             | (intro hB; first | exact .inr (.inl ⟨_, hB⟩) | exact .inr (.inr ⟨_, hB⟩)))))
    (intro st1 hl
     have hm1 := relinE_match named cT.toCut cA.toCut hl.1
     refine (At2H.mallocH0 hE (awin hpre) (fun o ho => by cases ho) hm1 hl.2.2 hlibc.mallocOk rfl
       (σ0 := named) (res := [(.rax, 24)]) (resM := []) (lim := limOf wT.S3) (by decide +kernel) (by decide +kernel)
       fun st2 hq => ?_).mono fun _ h => .inl ⟨_, h⟩
     have hc := hl.2.1
     have hdi := hm1.regs .rdi (.bin .shl .W64 (.bin .shr .W64 (.var 3) (.lit 1)) (.lit 4)) (by decide +kernel)
     have hv3 : (cT.envAt k (entryG m 176 []) m).vars 3 = reg m .rdx := Fixed.rdx hE.fixed
     have hn := hpre.nLt
     have hdi' : reg st1.data .rdi = BitVec.ofNat 64 (16 * capOf m) := by
       rw [reg, hdi]
       simp only [ev_bin, ev_var, ev_lit]
       rw [hv3, shr1_eval, shl_eval _ 4 rfl, BitVec.toNat_ofNat]
       unfold capOf nOf at *
       rw [Nat.mod_eq_of_lt (by unfold reg at *; omega), Nat.mul_comm]
     have hsz : (reg st1.data .rdi).toNat = 16 * capOf m := by
       rw [hdi', BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
       unfold capOf nOf at *
       omega
     have hcap : capOf m ≠ 0 := by
       intro h0
       have h1 := hc.1
       simp only [sev_cmp, ev_bin, ev_var, ev_lit, vars_envAt, cmp_eq, Fixed.rdx hE.fixed] at h1
       rw [shr1_eval] at h1
       unfold capOf nOf reg at h0
       rw [h0] at h1
       exact absurd h1 (by decide)
     have g24 : gCH named [(.rax, 24)] [] cT cA (relinE named cT.toCut cA.toCut wT.S3)
         (cT.envAt k (entryG m 176 []) m) st2.data 24 = reg st2.data .rax := gCH_res
     have g18 : gCH named [(.rax, 24)] [] cT cA (relinE named cT.toCut cA.toCut wT.S3)
         (cT.envAt k (entryG m 176 []) m) st2.data 18 = tabOf m := by
       rw [gCH_lin (t := .var 4) (by decide) (by decide) (by decide +kernel), ev_var, vars_envAt, Fixed.rsi hE.fixed]
       rfl
     have g19 : gCH named [(.rax, 24)] [] cT cA (relinE named cT.toCut cA.toCut wT.S3)
         (cT.envAt k (entryG m 176 []) m) st2.data 19 = reg m .rdx := by
       rw [gCH_lin (t := .var 3) (by decide) (by decide) (by decide +kernel), ev_var, vars_envAt]
       exact Fixed.rdx hE.fixed
     have g20 : gCH named [(.rax, 24)] [] cT cA (relinE named cT.toCut cA.toCut wT.S3)
         (cT.envAt k (entryG m 176 []) m) st2.data 20 = reg m .rcx := by
       rw [gCH_lin (t := .var 2) (by decide) (by decide) (by decide +kernel), ev_var, vars_envAt]
       exact Fixed.rcx hE.fixed
     have g21 : gCH named [(.rax, 24)] [] cT cA (relinE named cT.toCut cA.toCut wT.S3)
         (cT.envAt k (entryG m 176 []) m) st2.data 21 = outOf m := by
       rw [gCH_lin (t := .var 5) (by decide) (by decide) (by decide +kernel), ev_var, vars_envAt]
       exact Fixed.rdi hE.fixed
     have g22 : gCH named [(.rax, 24)] [] cT cA (relinE named cT.toCut cA.toCut wT.S3)
         (cT.envAt k (entryG m 176 []) m) st2.data 22 = t0Of m := by
       rw [gCH_lin (t := .var 8) (by decide) (by decide) (by decide +kernel), ev_var, vars_envAt]
       exact Fixed.r8 hE.fixed
     have g23 : gCH named [(.rax, 24)] [] cT cA (relinE named cT.toCut cA.toCut wT.S3)
         (cT.envAt k (entryG m 176 []) m) st2.data 23 = t1Of m := by
       rw [gCH_lin (t := .var 9) (by decide) (by decide) (by decide +kernel), ev_var, vars_envAt]
       exact Fixed.r9 hE.fixed
     have hk1 : Kept m.dmem st1.data.dmem := hE.kept.trans (hl.1.kept hE.wf)
     have hl1 : live st1.data.dmem = live m.dmem := leafLive hE hl.1 (by decide +kernel) (by simp [OF, allocO])
     obtain ⟨⟨-, hok2, -⟩, h0⟩ := hq
     obtain ⟨hF, hal, hAd, hfr⟩ := hok2 h0
     rw [hsz] at hF hAd hfr
     refine ⟨?_, aliases_var (by decide +kernel) _ _ _,
       ⟨⟨g18, g19, g20, g21, g22, g23⟩, ⟨fun h => absurd h hcap,
       fun _ => ?_⟩, ?_⟩, hcap⟩
     · have g3 : gCH named [(.rax, 24)] [] cT cA (relinE named cT.toCut cA.toCut wT.S3)
           (cT.envAt k (entryG m 176 []) m) st2.data 3 = reg m .rdx := by
         rw [gCH_lin (t := .var 3) (by decide) (by decide) (by decide +kernel), ev_var, vars_envAt]
         exact Fixed.rdx hE.fixed
       rw [show cA.heap.drop cT.heap.length = [blkH] by rw [cA_heap, cT_heap]; rfl]
       simp only [heapOf, blkH, List.map_cons, List.map_nil, ev_var, ev_bin, ev_lit, vars_envAt, List.cons.injEq,
         and_true]
       rw [g24, g3, blk_bytes (by unfold nOf reg at hn; exact hn)]
       exact Prod.ext rfl hsz.symm
     · rw [g24]
       exact ⟨h0, hal, ⟨hF.1, fun i hi => none_of_kept hk1 (hF.2.1 i hi), hF.2.2.1, hF.2.2.2⟩,
         ⟨hAd.new, fun q hq => (hAd.keep q hq).trans (by rw [hl1]), by rw [← hl1]; exact hAd.was⟩⟩
     · intro x hx a ha
       rw [List.mem_singleton] at hx
       subst hx
       have hb0 : (cT.envAt k (entryG m 176 []) m).regions[0]? = some (entryG m 176 [] 17, 184) := by
         show (cT.regions _)[0]? = _
         rw [Cut.regions_get]
         rfl
       have g17 : entryG m 176 [] 17 = rspOf m - BitVec.ofNat 64 176 := Fixed.base_eq hE.fixed
       have hsp := hpre.stk.sp
       have hrW := hpre.tW
       have hrG := hpre.tG
       have hrn := hpre.tNw
       have hW : (MallocKit.W 176 m).toNat = (rspOf m).toNat - (stack + 176) := toNat_below (by omega)
       have hf : (rspOf m - BitVec.ofNat 64 176).toNat = (rspOf m).toNat - 176 := toNat_below (by omega)
       unfold Apart at hrW hrG
       unfold NoWrap at hrn
       have h1 : st1.data.dmem.get? a = m.dmem.get? a :=
         leafApart hE hl.1 (by decide +kernel) hpre.tNw (fun q hq b n hb => regSep1 hE hH rfl hb) a ha
       refine (hfr a fun h => ?_).trans h1
       rw [inRange_iff hrn] at ha
       rcases h with h | h | h
       · have hs := sep_fresh (hpre.tMap.of_kept hk1) hF.2.1
         unfold SepH Apart at hs
         rw [inRange_iff hF.1] at h
         omega
       · rw [inRange_iff base_nw] at h
         omega
       · have hr1 : rspOf st1.data = entryG m 176 [] 17 + BitVec.ofNat 64 0 :=
           (hl.1.regs .rsp (.ptr 0 (0 : Nat)) (by decide +kernel)).trans (eval_ptr hb0 0)
         unfold win at h
         rw [hr1, BitVec.add_zero, g17] at h
         rw [inRange_iff (by rw [toNat_below (by rw [hf]; omega), hf]; omega), toNat_below (by rw [hf]; omega),
           hf] at h
         omega)
    (auto_no [wOf, reg])

end

end

end X86.Auto.MlF
