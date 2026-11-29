module

public import X86.Pilot.NC28Steps12

/-!
# `Dense::table`'s pool task (`New_call_28`): products 1 to 3

Back from product `j < 3`: the product XORed into accumulator `j`, then `mul_unreduced` of operands `j + 1`
(`ustep`).
-/

namespace X86.Pilot.NC28Steps13

open X86.Sym X86.Code.F.New_call_28 X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.NC28Steps3 X86.Pilot.NC28Steps4 X86.Pilot.NC28Steps5 X86.Pilot.NC28Steps6 X86.Pilot.NC28Steps7
open X86.Pilot.NC28Steps8 X86.Pilot.NC28Steps9 X86.Pilot.NC28Steps10 X86.Pilot.NC28Steps11 X86.Pilot.NC28Steps12

@[expose] public section

/-- Products 1 to 3 keep RBX. -/
theorem u_rbx : ∀ j < 3, ((run code jumps [119, 279] 247 (SU j)).map fun l => l.map fun lf => lf.S.reg .rbx) =
    some [some (.reg .rbx)] := by decide +kernel

theorem uLeaf {j : Nat} (hj : j < 3) : ∃ l, wU j = some [l] ∧ l.S.reg .rbx = some (.reg .rbx) ∧
    (l.stop == .call mulL 247 && callOk l.S && l.S.reg .rdi == some (.ptr 0 1632) &&
      l.S.reg .rsi == some (.load 0 (432 + 16 * (j + 1)) 8) &&
      l.S.reg .rdx == some (.load 0 (440 + 16 * (j + 1)) 8) && l.S.reg .r12 == some (.lit (256 * (j + 2))) &&
      l.S.reg .r13 == some (.lit (256 * (j + 1))) && l.S.reg .r14 == some (.ptr 0 (456 + 16 * j)) &&
      l.S.reg .r15 == some (.ptr 0 1632) && auOk l.S j &&
      writesWithin l.S [(0, 120, 128), (0, 2656 + 256 * j, 2912 + 256 * j)] && l.S.regions == [3712, 56]) = true := by
  have h := u_ok j hj
  have hr := u_rbx j hj
  unfold uOk at h
  split at h
  · rename_i l heq
    rw [show run code jumps [119, 279] 247 (SU j) = wU j from rfl, heq] at hr
    simp only [Option.map_some, List.map_cons, List.map_nil, Option.some.injEq, List.cons.injEq, and_true] at hr
    exact ⟨l, heq, hr, h⟩
  · exact absurd h Bool.false_ne_true

/-- The products' operands' places. -/
theorem opsOk {i : Nat} (hi : i < 4) : 128 ≤ opA.getD i 0 ∧ opA.getD i 0 + 128 ≤ 1632 ∧ opA.getD i 0 % 32 = 0 ∧
    128 ≤ opB.getD i 0 ∧ opB.getD i 0 + 128 ≤ 1632 ∧ opB.getD i 0 % 32 = 0 ∧
    (opA.getD i 0 + 128 ≤ opB.getD i 0 ∨ opB.getD i 0 + 128 ≤ opA.getD i 0) := by
  match i, hi with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide

section
variable [Host]

/-- Product `i`'s operands' words in the frame. -/
theorem opsW {m : MachineData} {t q i : Nat} (hi : i < 4) {d : DataMem} (hC : Ch m t q d) (hO : Op m t q d) {e : Nat}
    (he : e < 8) : fw m d (opA.getD i 0 + 16 * e) = opAW m t q i e 0 ∧
      fw m d (opA.getD i 0 + 16 * e + 8) = opAW m t q i e 1 ∧ fw m d (opB.getD i 0 + 16 * e) = opBW m t q i e 0 ∧
      fw m d (opB.getD i 0 + 16 * e + 8) = opBW m t q i e 1 :=
  match i, hi with
  | 0, _ => ⟨hC.w0 e he 0 (by decide), hC.w0 e he 1 (by decide), hC.g e he 0 (by decide), hC.g e he 1 (by decide)⟩
  | 1, _ => ⟨hO.w01 e he 0 (by decide), hO.w01 e he 1 (by decide), hC.f e he 0 (by decide),
      hC.f e he 1 (by decide)⟩
  | 2, _ => ⟨hC.w0 e he 0 (by decide), hC.w0 e he 1 (by decide), hO.x e he 0 (by decide), hO.x e he 1 (by decide)⟩
  | 3, _ => ⟨hC.w1 e he 0 (by decide), hC.w1 e he 1 (by decide), hO.x e he 0 (by decide), hO.x e he 1 (by decide)⟩

/-- **Accumulator `j` takes the product**: the accumulators after `q` chunks, those below `j + 1` after `q + 1`. -/
theorem ac_next {m : MachineData} {t q j : Nat} {d0 d1 d2 : DataMem} (hA : Ac m t q j d0)
    (hprod : ∀ e < 8, ∀ cc < 2, ∀ h < 2, fw m d0 (1632 + accOff e cc h) = termW m t q j e cc h)
    (hacc : ∀ w < 32, fw m d1 (2656 + 256 * j + 8 * w) = fw m d0 (1632 + 8 * w) ^^^ fw m d0 (2656 + 256 * j + 8 * w))
    (hoth : ∀ i < 4, i ≠ j → ∀ o, 2656 + 256 * i ≤ o → o + 8 ≤ 2912 + 256 * i → fw m d1 o = fw m d0 o)
    (h2 : ∀ o, 2656 ≤ o → o + 8 ≤ 3680 → fw m d2 o = fw m d1 o) : Ac m t q (j + 1) d2 := by
  intro i hi e he cc hc h hh
  have ho : accOff e cc h + 8 ≤ 256 := by unfold accOff; omega
  rw [h2 _ (by omega) (by omega)]
  by_cases hij : i = j
  · subst hij
    obtain ⟨w, hw⟩ : ∃ w, accOff e cc h = 8 * w := ⟨accOff e cc h / 8, by unfold accOff; omega⟩
    rw [hw, hacc w (by omega), ← hw, hprod e he cc hc h hh, hA i hi e he cc hc h hh]
    simp only [Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self]
    rw [BitVec.xor_comm]
    rfl
  · rw [hoth i hi hij _ (by omega) (by omega), hA i hi e he cc hc h hh]
    by_cases hlt : i < j
    · simp only [hlt, show i < j + 1 by omega, ↓reduceIte]
    · simp only [hlt, show ¬i < j + 1 by omega, ↓reduceIte]

/-- **A product** `j < 3` added to its accumulator, through product `j + 1`. -/
theorem ustep {k : Nat} (hp : Placed code k) (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    {m : MachineData} (hpre : Pre m) {b t q j : Nat} (hj : j < 3) (st : MachineState) (hU : U247 k m b t q j st) :
    Eventually (step1 Host.exe) (U247 k m b t q (j + 1)) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hW := hU.ww
  have hB := hW.rw.iv.it.bk
  have hk := hB.fx.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  unfold NoWrap at hnG hnS
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 247)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E (SU j) st.data := by
    have h0 : Match E (init [3712, 56] (F0 ++ [(.r12, .lit (256 * (j + 1))), (.r13, .lit (256 * j)),
        (.r14, .ptr 0 (440 + 16 * j)), (.r15, .ptr 0 1632)])) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hU.rsp.trans (eval_ptr rfl 128).symm,
        hB.fx.rbp.trans (eval_ptr rfl 40).symm, hU.r12, hU.r13, hU.r14.trans (eval_ptr rfl _).symm,
        hU.r15.trans (eval_ptr rfl _).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)
  have hld : ∀ o, o + 8 ≤ 3712 → (Sym.load 0 o 8).eval E = fw m st.data.dmem o :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  obtain ⟨l, heq, hrbx, hl⟩ := uLeaf hj
  ok_split hl with s0 hc hdi hsi hdx h12 h13 h14 h15 hau hww hrg
  refine walk_then hp heq hwf ⟨by show Stop.RetOk E k l.stop; rw [s0]; rfl, trivial⟩ hU.pc hm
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
  have hCh1 := ch_keep hpre hU.ch hf1 (by lim_dec) (by lim_dec)
  have hOp1 := op_keep hpre hU.op hf1 (by lim_dec) (by lim_dec)
  have hacc : ∀ w < 32, fw m st1.data.dmem (2656 + 256 * j + 8 * w) =
      fw m st.data.dmem (1632 + 8 * w) ^^^ fw m st.data.dmem (2656 + 256 * j + 8 * w) := fun w hw => by
    rw [hw1 _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hau w (List.mem_range.mpr hw))]
    show BinOp.apply .xor .W64 ((Sym.load 0 (1632 + 8 * w) 8).eval E)
      ((Sym.load 0 (2656 + 256 * j + 8 * w) 8).eval E) = _
    rw [hld _ (by omega), hld _ (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64]
  have hoth : ∀ i < 4, i ≠ j → ∀ o, 2656 + 256 * i ≤ o → o + 8 ≤ 2912 + 256 * i →
      fw m st1.data.dmem o = fw m st.data.dmem o := fun i hi hij o ho1 ho2 =>
    fwL hpre hf1 (lo := 2656 + 256 * i) (hi := 2912 + 256 * i) (by lim_dec) ho1 ho2 (by omega)
  obtain ⟨oa1, oa2, oa3, oc1, oc2, oc3, oac⟩ := opsOk (i := j + 1) (by omega)
  refine mcall (a := opA.getD (j + 1) 0) (c := opB.getD (j + 1) 0) hmul hpre oa1 oa2 oa3 oc1 oc2 oc3 oac hpc1
    hW1.rw.iv.it.bk.fx.cf hsp1 ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl _))
    ((hm1.regs .rsi _ hsi).trans ((hld _ (by omega)).trans (hU.op.pa (j + 1) (by omega))))
    ((hm1.regs .rdx _ hdx).trans ((hld _ (by omega)).trans (hU.op.pb (j + 1) (by omega))))
    fun st2 hpc2 hsp2 hprod hf2 hcf2 hsv => .done _ ?_
  refine ⟨hpc2, hU.lt, by omega, hsp2, (hsv.1 .rbx rfl).trans ((hm1.regs .rbx _ hrbx).trans hU.rbx),
    (hsv.1 .r12 rfl).trans ((hm1.regs .r12 _ h12).trans (by
      rw [show j + 2 = j + 1 + 1 by omega]; rfl)), (hsv.1 .r13 rfl).trans (hm1.regs .r13 _ h13),
    (hsv.1 .r14 rfl).trans ((hm1.regs .r14 _ h14).trans ((eval_ptr rfl _).trans (by
      rw [show 456 + 16 * j = 440 + 16 * (j + 1) by omega]))),
    (hsv.1 .r15 rfl).trans ((hm1.regs .r15 _ h15).trans (eval_ptr rfl _)),
    ww_keep hpre hf2 (by decide) (hsv.1 .rbp rfl) hsv.2.2 hsv.2.1 hW1 (by decide) (by decide),
    ac_next hU.ac hU.prod hacc hoth fun o ho1 ho2 =>
      fwL hpre hf2 (lo := 2656) (hi := 3680) (by decide) ho1 ho2 (by omega),
    ch_keep hpre hCh1 hf2 (by decide) (by decide), op_keep hpre hOp1 hf2 (by decide) (by decide),
    fun e he cc hc h hh => ?_⟩
  obtain ⟨a0, a1, b0, b1⟩ := opsW (i := j + 1) (by omega) hCh1 hOp1 he
  rw [hprod e he cc hc h hh, a0, a1, b0, b1]
  rfl

end

end

end X86.Pilot.NC28Steps13
