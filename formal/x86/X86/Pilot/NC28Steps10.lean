module

public import X86.Pilot.NC28Steps9

/-!
# `Dense::table`'s pool task (`New_call_28`): the `x_at` turns

Turn `j < 7` of a chunk: `x_at`'s result `j` stored at `1632 + 16 j`, then `x_at(lf, c + j + 1)` (`xstep`).
-/

namespace X86.Pilot.NC28Steps10

open X86.Sym X86.Code.F.New_call_28 X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.NC28Steps3 X86.Pilot.NC28Steps4 X86.Pilot.NC28Steps5 X86.Pilot.NC28Steps6 X86.Pilot.NC28Steps7
open X86.Pilot.NC28Steps8 X86.Pilot.NC28Steps9

@[expose] public section

/-- A walk's ranges against frame bytes, decided as numbers. -/
macro "lim_dec" : tactic => `(tactic| (
  first
  | (unfold limAv; simp <;> omega)
  | (unfold limIn; simp <;> omega)))

theorem xLeaf {j : Nat} (hj : j < 7) : ∃ l, wX j = some [l] ∧ (l.stop == .call xatL 194 && callOk l.S &&
    l.S.reg .rdi == some (.reg .r15) && l.S.reg .rsi == some (.reg .rbx) &&
    l.S.reg .rdx == some (.bin .add .W64 (.reg .r14) (.lit (j + 1))) && l.S.reg .r12 == some (.lit (16 * (j + 1))) &&
    l.S.reg .r13 == some (.lit (j + 1)) && kp l.S [.rbx, .r14, .r15] && xsOk l.S j &&
    writesWithin l.S [(0, 120, 128), (0, 1632 + 16 * j, 1648 + 16 * j)] && l.S.regions == [3712, 56]) = true := by
  have h := x_ok j hj
  unfold xOk at h
  split at h
  · rename_i l heq
    exact ⟨l, heq, h⟩
  · exact absurd h Bool.false_ne_true

section
variable [Host]

/-- **An `x_at` turn** `j < 7`. -/
theorem xstep {k : Nat} (hp : Placed code k) (hxat : Spec (Labels.label xatL) XmulXAtF128.Pre XmulXAtF128.Post)
    {m : MachineData} (hpre : Pre m) {b t q j : Nat} (hj : j < 7) (st : MachineState) (hX : X194 k m b t q j st) :
    Eventually (step1 Host.exe) (X194 k m b t q (j + 1)) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hW := hX.ww
  have hB := hW.rw.iv.it.bk
  have hk := hB.fx.cf.kept
  obtain ⟨c1, -⟩ := chunkB hpre hX.lt
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  unfold NoWrap at hnG hnS
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 194)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E (SX j) st.data := by
    have h0 : Match E (init [3712, 56] (F0 ++ [(.r12, .lit (16 * j)), (.r13, .lit j)])) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hX.rsp.trans (eval_ptr rfl 128).symm,
        hB.fx.rbp.trans (eval_ptr rfl 40).symm, hX.r12, hX.r13, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)
  obtain ⟨l, heq, hl⟩ := xLeaf hj
  ok_split hl with s0 hc hdi hsi hdx h12 h13 hkp hxs hww hrg
  refine walk_then hp heq hwf ⟨by show Stop.RetOk E k l.stop; rw [s0]; rfl, trivial⟩ hX.pc hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  rw [s0] at hpc1
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww (m := m) (sz := 3712) rfl (by lim_dec)
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    ((hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40)).trans hB.fx.rbp.symm
  have hW1 := ww_keep hpre hf1 (by lim_dec) hrbp1 hm1.df (hm1.kept hwf) hW (by lim_dec) (by lim_dec)
  have hw1 : ∀ o, o + 8 ≤ 3712 → fw m st1.data.dmem o = (loadSym l.S.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 3712) (by rw [hrg]; rfl) rfl ho
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 120 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120)
  unfold xsOk at hxs
  ok_split hxs with x0 x1
  have hcl : cAt m t q + (j + 1) < 2 ^ 64 := by
    have := (word m.dmem (lnP m + BitVec.ofNat 64 32)).isLt; unfold strd at c1; omega
  refine xcall (j := j + 1) hxat hpre hpc1 hW1 hX.lt hsp1 ((hm1.regs .rdi _ hdi).trans hX.r15)
    ((hm1.regs .rsi _ hsi).trans hX.rbx)
    ((hm1.regs .rdx _ hdx).trans (by
      show BinOp.apply .add .W64 ((Sym.reg .r14).eval E) (BitVec.ofNat 64 (j + 1)) = _
      rw [show (Sym.reg .r14).eval E = _ from hX.r14, addB]))
    fun st2 hpc2 hsp2 hax hdx2 hW2 hcs2 hf2 => .done _ ?_
  refine ⟨hpc2, hX.lt, by omega, hsp2, hax, hdx2, (hcs2 .rbx rfl).trans ((kp_reg hm1 hkp (by simp)).trans hX.rbx),
    (hcs2 .r12 rfl).trans (hm1.regs .r12 _ h12), (hcs2 .r13 rfl).trans (hm1.regs .r13 _ h13),
    (hcs2 .r14 rfl).trans ((kp_reg hm1 hkp (by simp)).trans hX.r14),
    (hcs2 .r15 rfl).trans ((kp_reg hm1 hkp (by simp)).trans hX.r15), hW2,
    ac_keep hpre (ac_keep hpre hX.ac hf1 (by lim_dec)) hf2 (by decide),
    ch_keep hpre (ch_keep hpre hX.ch hf1 (by lim_dec) (by lim_dec)) hf2 (by decide) (by decide),
    pc_keep hpre (pc_keep hpre hX.pz hf1 (by lim_dec)) hf2 (by decide), fun j' hj' h hh => ?_⟩
  rw [fwL hpre hf2 (lim := [(0, 0, 120)]) (lo := 120) (hi := 3712) (by decide) (by omega) (by omega) (by omega)]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj') with hlt | rfl
  · rw [fwL hpre hf1 (lo := 1632 + 16 * j') (hi := 1648 + 16 * j') (by lim_dec) (by omega) (by omega) (by omega)]
    exact hX.xr j' hlt h hh
  · rw [hw1 _ (by omega)]
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · rw [show 1632 + 16 * j' + 8 * 0 = 1632 + 16 * j' by omega, x0]; exact hX.rax
    · rw [show 1632 + 16 * j' + 8 * 1 = 1640 + 16 * j' by omega, x1]; exact hX.rdx

end

end

end X86.Pilot.NC28Steps10
