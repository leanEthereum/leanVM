module

public import X86.Pilot.NC28Steps11

/-!
# `Dense::table`'s pool task (`New_call_28`): the last `x_at` turn, product 0

Turn 7 (`wX7`): `x f` to 1504, `w0 + w1` to 512, the operand pointers at 432; then `mul_unreduced(w0, g)` (`ustep0`).
-/

namespace X86.Pilot.NC28Steps12

open X86.Sym X86.Code.F.New_call_28 X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.NC28Steps3 X86.Pilot.NC28Steps4 X86.Pilot.NC28Steps5 X86.Pilot.NC28Steps6 X86.Pilot.NC28Steps7
open X86.Pilot.NC28Steps8 X86.Pilot.NC28Steps9 X86.Pilot.NC28Steps10 X86.Pilot.NC28Steps11

@[expose] public section

/-- Turn 7 keeps RBX. -/
theorem x7_rbx : ((run code jumps [119, 279] 194 (SX 7)).map fun l => l.map fun lf => lf.S.reg .rbx) =
    some [some (.reg .rbx)] := by decide +kernel

theorem wX7_rbx : wX7.S0.reg .rbx = some (.reg .rbx) := by
  have h := x7_rbx
  rw [wX7] at h
  simp only [Option.map_some, List.map_cons, List.map_nil, Option.some.injEq, List.cons.injEq, and_true] at h
  exact h

section
variable [Host]

theorem op_keep {m : MachineData} (hpre : Pre m) {t q : Nat} {d d' : DataMem} (h : Op m t q d)
    {lim : List (Nat × Nat × Nat)} (hf : SameOutside d d' (limF m lim)) (h1 : limAv lim 432 640 = true)
    (h2 : limAv lim 1504 1632 = true) : Op m t q d' :=
  ⟨fun e he hh hh' => (fwL hpre hf h2 (by omega) (by omega) (by omega)).trans (h.x e he hh hh'),
    fun e he hh hh' => (fwL hpre hf h1 (by omega) (by omega) (by omega)).trans (h.w01 e he hh hh'),
    fun i hi => (fwL hpre hf h1 (by omega) (by omega) (by omega)).trans (h.pa i hi),
    fun i hi => (fwL hpre hf h1 (by omega) (by omega) (by omega)).trans (h.pb i hi)⟩

/-- **The last `x_at` turn**, through product 0. -/
theorem ustep0 {k : Nat} (hp : Placed code k) (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    {m : MachineData} (hpre : Pre m) {b t q : Nat} (st : MachineState) (hX : X194 k m b t q 7 st) :
    Eventually (step1 Host.exe) (U247 k m b t q 0) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hW := hX.ww
  have hB := hW.rw.iv.it.bk
  have hk := hB.fx.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  unfold NoWrap at hnG hnS
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 247)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E (SX 7) st.data := by
    have h0 : Match E (init [3712, 56] (F0 ++ [(.r12, .lit (16 * 7)), (.r13, .lit 7)])) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hX.rsp.trans (eval_ptr rfl 128).symm,
        hB.fx.rbp.trans (eval_ptr rfl 40).symm, hX.r12, hX.r13, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)
  have hld : ∀ o, o + 8 ≤ 3712 → (Sym.load 0 o 8).eval E = fw m st.data.dmem o :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  ok_split wX7_ok with hc hdi hsi hdx h12 h13 h14 h15 hx7 hww hrg
  refine walk_then hp wX7 hwf (by walk_ret) hX.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww (m := m) (sz := 3712) rfl (by decide)
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    ((hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40)).trans hB.fx.rbp.symm
  have hW1 := ww_keep hpre hf1 (by decide) hrbp1 hm1.df (hm1.kept hwf) hW (by decide) (by decide)
  have hw1 : ∀ o, o + 8 ≤ 3712 → fw m st1.data.dmem o = (loadSym wX7.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 3712) (by rw [hrg]; rfl) rfl ho
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 120 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120)
  have hCh1 := ch_keep hpre hX.ch hf1 (by decide) (by decide)
  unfold x7Ok at hx7
  ok_split hx7 with hxa hxb
  have hOp : Op m t q st1.data.dmem := by
    refine ⟨fun e he h hh => ?_, fun e he h hh => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · ok_split (List.all_eq_true.mp hxa (2 * e + h) (List.mem_range.mpr (by omega))) with xa xb
      rw [show 1504 + 16 * e + 8 * h = 1504 + 8 * (2 * e + h) by omega, hw1 _ (by omega), xa]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ he) with he' | rfl
      · simp only [show 2 * e + h < 14 by omega, ↓reduceIte]
        rw [hld _ (by omega), show 1632 + 8 * (2 * e + h) = 1632 + 16 * e + 8 * h by omega]
        exact hX.xr e he' h hh
      · rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
        · simp only [show ¬(2 * 7 + 0 < 14) by decide, show 2 * 7 + 0 = 14 by decide, ↓reduceIte]
          exact hX.rax
        · simp only [show ¬(2 * 7 + 1 < 14) by decide, show ¬(2 * 7 + 1 = 14) by decide, ↓reduceIte]
          exact hX.rdx
    · ok_split (List.all_eq_true.mp hxa (2 * e + h) (List.mem_range.mpr (by omega))) with xa xb
      have q2 : (2 * e + h) / 4 = e / 2 := by omega
      have q3 : 8 * ((2 * e + h) % 4) = 16 * (e % 2) + 8 * h := by omega
      have := c01_le (e / 2)
      rw [show 512 + 16 * e + 8 * h = 512 + 8 * (2 * e + h) by omega, hw1 _ (by omega), xb]
      show BinOp.apply .xor .W64 ((Sym.load 0 (c1.getD ((2 * e + h) / 4) 0 + 8 * ((2 * e + h) % 4)) 8).eval E)
        ((Sym.load 0 (c0.getD ((2 * e + h) / 4) 0 + 8 * ((2 * e + h) % 4)) 8).eval E) = _
      rw [q2, q3, hld _ (by omega), hld _ (by omega), ← Nat.add_assoc, ← Nat.add_assoc, hX.pz.p1 e he h hh,
        hX.pz.p0 e he h hh]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.xor_comm _ _
    · ok_split (List.all_eq_true.mp hxb i (List.mem_range.mpr hi)) with xa xb
      rw [hw1 _ (by omega), xa]; exact eval_ptr rfl _
    · ok_split (List.all_eq_true.mp hxb i (List.mem_range.mpr hi)) with xa xb
      rw [hw1 _ (by omega), xb]; exact eval_ptr rfl _
  refine mcall (a := 1248) (c := 1120) hmul hpre (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hpc1 hW1.rw.iv.it.bk.fx.cf hsp1 ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl _))
    ((hm1.regs .rsi _ hsi).trans (eval_ptr rfl _)) ((hm1.regs .rdx _ hdx).trans (eval_ptr rfl _))
    fun st2 hpc2 hsp2 hprod hf2 hcf2 hsv => .done _ ?_
  refine ⟨hpc2, hX.lt, by decide, hsp2,
    (hsv.1 .rbx rfl).trans ((hm1.regs .rbx _ wX7_rbx).trans hX.rbx), (hsv.1 .r12 rfl).trans (hm1.regs .r12 _ h12),
    (hsv.1 .r13 rfl).trans (hm1.regs .r13 _ h13), (hsv.1 .r14 rfl).trans ((hm1.regs .r14 _ h14).trans (eval_ptr rfl _)),
    (hsv.1 .r15 rfl).trans ((hm1.regs .r15 _ h15).trans (eval_ptr rfl _)),
    ww_keep hpre hf2 (by decide) (hsv.1 .rbp rfl) hsv.2.2 hsv.2.1 hW1 (by decide) (by decide),
    ac_keep hpre (ac_keep hpre hX.ac hf1 (by decide)) hf2 (by decide), ch_keep hpre hCh1 hf2 (by decide) (by decide),
    op_keep hpre hOp hf2 (by decide) (by decide), fun e he cc hc h hh => ?_⟩
  have a0 : fw m st1.data.dmem (1248 + 16 * e) = w0W m t q e 0 := hCh1.w0 e he 0 (by decide)
  have a1 : fw m st1.data.dmem (1248 + 16 * e + 8) = w0W m t q e 1 := hCh1.w0 e he 1 (by decide)
  have b0 : fw m st1.data.dmem (1120 + 16 * e) = gW m t q e 0 := hCh1.g e he 0 (by decide)
  have b1 : fw m st1.data.dmem (1120 + 16 * e + 8) = gW m t q e 1 := hCh1.g e he 1 (by decide)
  rw [hprod e he cc hc h hh, a0, a1, b0, b1]
  rfl

end

end

end X86.Pilot.NC28Steps12
