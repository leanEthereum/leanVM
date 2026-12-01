module

public import X86.Pilot.LogBelowLoop

/-!
# `GPow::log_below`: the resolve loop's turn

`step35`: back from `coarse.get(y)` at turn `j`, `w35`: a hit joins with `k + j` (`At67`); a miss before turn 63
divides by `g` and turns again (`At30`); a miss at turn 63 calls `dlog` (`At59`).
-/

namespace X86.Pilot.LogBelow

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GPowX X86.Pilot.ExtKit X86.Cfg X86.Code.F.Log_below_bcb8c248
  X86.Pilot.LogBelowWalks

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **The loop's turn**: from `At35`. -/
theorem step35 {k : Nat} (hp : Placed code k) (hdlog : Spec (Labels.label dlogL) Dlog.Pre Dlog.Post)
    {m : MachineData} (hpre : Pre m) {j : Nat} {y : BitVec 64} {st : MachineState} (hA : At35 k m j y st) :
    Eventually (stepX) (fun st' => (∃ K, At67 k m K st') ∨ At30 k m (j + 1) (divByG y) st' ∨ At59 k m st')
      st := by
  have g := hpre.geo
  have gf := g.f
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have hk0 := hA.cf.kept
  obtain ⟨fM, fN⟩ := hpre.frame hk0
  have fN' := fN
  unfold NoWrap at fN'
  have hjl := hA.lt
  let E := Env.ofMachine st.data [(FL m, 120)] (fun _ => 0) (Host.addrOf (k + 59)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E S30 st.data := by match_auto using [S30] [hA.rsp]
  have hrax : st.data.regs.get64 .rax = if (getS (scOf m) y).isSome then 1 else 0 := hA.rax
  have hr15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 j := hA.r15
  have htag : ∀ b, (SBool.not (.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 1)) (.lit 0))).eval E = b →
      b = (getS (scOf m) y).isSome := fun b h => by
    subst h
    show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (st.data.regs.get64 .rax) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0)) = _
    rw [hrax]
    exact Dlog.tag_cond _
  have hinc : ∀ b, (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.reg .r15) (.lit 1)) (.lit 64))).eval E = b →
      b = !decide (j + 1 = 64) := fun b h => by
    subst h
    show (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 64)) = _
    rw [hr15, inc_eq hjl]
  have hw8 : E.load 0 8 8 = bndL m := by
    rw [load_eq (r := 0) rfl fM (by decide)]
    exact hA.cf.words (8, bndL m) (List.mem_append_right _ (.head _))
  have hw16 : E.load 0 16 8 = xL m := by
    rw [load_eq (r := 0) rfl fM (by decide)]
    exact hA.cf.words (16, xL m) (List.mem_append_right _ (.tail _ (.head _)))
  ok_split w35_ok with c1 c2 c3 c4 c5 c6 d1 d2 d3 d4 d5 d6 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  walk_leaves hp w35 hwf hA.pc hm []
  · -- a hit: `k + j`
    have hs := htag _ hc.1
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs.symm
    obtain ⟨hdx, hv32⟩ := hA.rdx v hv
    have hres : resAt (scOf m) 64 0 (xL m) = some (v.toNat + j) := by
      rw [← hA.md, show 64 - j = (63 - j) + 1 by omega_only [hjl]]
      simp only [resAt, hv]
    have hcand : candM (scOf m) (xL m) (bndL m) = some (v.toNat + j) := by simp only [candM, hres]
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf c5
    have hk1 : Kept m.dmem st'.data.dmem := by rw [hd]; exact hk0
    have hfr : SameOutside m.dmem st'.data.dmem (InRange (WL m) (stack + 424)) := by rw [hd]; exact hA.fr
    refine .done _ (.inl ⟨v.toNat + j, hpc', by rauto [], ?_, ?_, ?_, by omega_only [hv32, hjl], hA.miss, hcand,
      ⟨fun p hp => by rw [hd]; exact hA.cf.words p (List.mem_append_left _ hp), by rw [hm'.df]; exact hA.cf.df,
        hk1⟩, Mid.frame hpre hfr hk1⟩)
    · rw [show reg st'.data .rbx = _ from reg_of hm' c1]
      exact hw8
    · rw [show reg st'.data .r14 = _ from hm'.regs .r14 _ (keeps_mem c4 (by simp))]
      exact hA.r14
    · rw [show reg st'.data .r15 = _ from reg_of hm' c2]
      show BinOp.apply .add .W64 (UnOp.apply .trunc .W32 (st.data.regs.get64 .rdx)) (st.data.regs.get64 .r15) = _
      rw [show st.data.regs.get64 .rdx = v from hdx, trunc_lt hv32, hr15]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      show (v.toNat + j % 2 ^ 64) % 2 ^ 64 = (v.toNat + j) % 2 ^ 64
      omega_only [hv32, hjl]
  · -- a miss, another turn
    have hs := htag _ hc.2.1
    have hnone : getS (scOf m) y = none := by
      cases e : getS (scOf m) y with
      | none => rfl
      | some v => rw [e] at hs; cases hs
    have hj : ¬j + 1 = 64 := by
      have h := hinc _ hc.1
      intro e
      simp only [e, decide_true, Bool.not_true] at h
      cases h
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf d5
    have hrbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 0x800000000000000D := hA.rbx
    refine .done _ (.inr (.inl ⟨hpc', by rauto [], ?_, ?_, ?_, ?_, ?_, ?_, by omega_only [hjl, hj], ?_, hA.miss,
      ⟨by rw [hd]; exact hA.cf.words, by rw [hm'.df]; exact hA.cf.df, by rw [hd]; exact hA.cf.kept⟩,
      by rw [hd]; exact hA.fr⟩))
    · rw [show reg st'.data .rbx = _ from hm'.regs .rbx _ (keeps_mem d4 (by simp))]
      exact hA.rbx
    · rw [show reg st'.data .rbp = _ from hm'.regs .rbp _ (keeps_mem d4 (by simp))]
      exact hA.rbp
    · rw [show reg st'.data .r12 = _ from reg_of hm' d1, divS_eval E hrbx]
      show divByG (st.data.regs.get64 .r12) = _
      rw [show st.data.regs.get64 .r12 = y from hA.r12]
    · rw [show reg st'.data .r13 = _ from hm'.regs .r13 _ (keeps_mem d4 (by simp))]
      exact hA.r13
    · rw [show reg st'.data .r14 = _ from hm'.regs .r14 _ (keeps_mem d4 (by simp))]
      exact hA.r14
    · rw [show reg st'.data .r15 = _ from reg_of hm' d2]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1) = _
      rw [hr15]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    · rw [← hA.md, show 64 - j = 64 - (j + 1) + 1 by omega_only [hjl, hj]]
      simp only [resAt, hnone]
  · -- a miss at the last turn: `dlog`
    have hs := htag _ hc.2.1
    have hnone : getS (scOf m) y = none := by
      cases e : getS (scOf m) y with
      | none => rfl
      | some v => rw [e] at hs; cases hs
    have hj : j = 63 := by
      have h := hinc _ hc.1
      by_cases e : j + 1 = 64
      · omega_only [e]
      · simp only [e, decide_false, Bool.not_false] at h
        cases h
    have hrm : resAt (scOf m) 64 0 (xL m) = none := by
      rw [← hA.md, hj]
      simp only [resAt, hnone]
    have hk1 : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
    have hf1 : SameOutside st.data.dmem st'.data.dmem (InRange (FL m) 8) := by
      have h := hm'.sameOutside_range hwf e11 (r := 0) (lo := 0) (hi := 8) rfl (fN.mono (by decide)) (by decide)
      rw [BitVec.add_zero] at h
      exact h
    have wn : NoWrap (WL m) (stack + 424) := hpre.wNw.mono (Nat.add_le_add_left (by decide) stack)
    have fn8 : NoWrap (FL m) 8 := fN.mono (by decide)
    have hfW : SameOutside m.dmem st'.data.dmem (InRange (WL m) (stack + 424)) := (hA.fr.trans hf1).mono
      fun q hq => by
        rcases hq with hq | hq
        · exact hq
        · rw [inRange_iff fn8] at hq
          rw [inRange_iff wn]
          omega_only [hq, gf, gw, glo]
    have hcf1 : CallFrame m (FL m) (wsB m) st'.data := by cf_walk hA.cf hm' hwf e11
    refine Eventually.mono (dlogCall (env := E) hdlog hpre hpc' hcf1 (by rauto []) (by rauto []) ?_ ?_ ?_ ?_ ?_ ?_ (by
      rauto [])
      hfW hA.miss hrm) fun _ h => .inr (.inr h)
    · rw [show reg st'.data .rsi = _ from reg_of hm' e2]
      exact hA.r14
    · rw [show reg st'.data .rdx = _ from reg_of hm' e3]
      exact hw16
    · unfold Dlog.nbOf
      rw [show reg st'.data .rcx = _ from reg_of hm' e4, nbS_eval]
      show nbM (E.load 0 8 8) = _
      rw [hw8]
    · rw [show reg st'.data .rbx = _ from reg_of hm' e5]
      exact hw8
    · rw [show reg st'.data .rbp = _ from reg_of hm' e6]
      rfl
    · rw [show reg st'.data .r14 = _ from hm'.regs .r14 _ (keeps_mem e9 (by simp))]
      exact hA.r14

end

end

end X86.Pilot.LogBelow
