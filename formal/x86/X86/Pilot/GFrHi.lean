module

public import X86.Pilot.GFrHiKit
public meta import X86.Code.F.Grind_from_836b3d50
public meta import X86.Sym

/-!
# `grind_from`: a turn of the window loop

`hiTurn`: window `w`'s `fold_reduce` (`w177`, `frStep`); no hit, the next window (`w185`); a hit, its batch searched
again (`hiFN`) and the nonce found (`w204`). `fnArgs`: `first_nonce`'s range and mask as the walks' terms evaluate.
-/

namespace X86.Pilot.GFr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Model.Keccak X86.Pilot.ProverTr
  X86.Pilot.GrindN X86.Pilot.GFrWalks X86.Code.F.Grind_from_836b3d50
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.AddScalar (selfOf keep_of)

@[expose] public section

theorem shlB (x c : BitVec 64) : BinOp.apply .shl .W64 x c = x <<< shiftCount .W64 c := by
  simp [BinOp.apply, low_W64, ext_W64]

theorem notB (x : BitVec 64) : UnOp.apply .not .W64 x = ~~~x := by
  simp [UnOp.apply, low_W64, ext_W64]

/-- `first_nonce`'s range and mask from window `w`'s index `i0`. -/
theorem fnArgs [Labels] {E : Env} {w i0 frm bits : Nat} (h16 : E.load 0 16 8 = BitVec.ofNat 64 w)
    (hdx : E.regs .rdx = BitVec.ofNat 64 i0) (h112 : E.load 0 112 8 = BitVec.ofNat 64 frm)
    (h36 : E.load 0 36 1 = BitVec.ofNat 64 bits) (hb : bits < 64) (hn : 64 * (w + i0) < 2 ^ 64) :
    startS.eval E = stB (BitVec.ofNat 64 (64 * (w + i0))) (BitVec.ofNat 64 frm) ∧
      (∀ sat : Sym, sat.eval E = BitVec.allOnes 64 → (endS sat).eval E = enB (BitVec.ofNat 64 (64 * (w + i0)))) ∧
      (∀ ones : Sym, ones.eval E = BitVec.allOnes 64 → (maskS ones).eval E = (1 : BitVec 64) <<< bits - 1) := by
  have hbb : bbS.eval E = BitVec.ofNat 64 (64 * (w + i0)) := by
    show BinOp.apply .shl .W64 (BinOp.apply .add .W64 (E.load 0 16 8) (E.regs .rdx)) (BitVec.ofNat 64 6) = _
    rw [h16, hdx, shl6 hn]
  refine ⟨?_, fun sat hs => ?_, fun ones ho => ?_⟩
  · show (if ((!(CmpOp.apply .ult .W64 (bbS.eval E) (E.load 0 112 8))) &&
      !(CmpOp.apply .eq .W64 (bbS.eval E) (E.load 0 112 8))) = true then bbS.eval E else E.load 0 112 8) = _
    simp only [CmpOp.apply, low_W64]
    rw [GrindTask.start_eq, hbb, h112]
    rfl
  · show (if CmpOp.apply .addC .W64 (BitVec.ofNat 64 64) (bbS.eval E) = true then sat.eval E else
      BinOp.apply .add .W64 (BitVec.ofNat 64 64) (bbS.eval E)) = _
    rw [hs, GrindTask.end_eq, hbb]
    rfl
  · show UnOp.apply .not .W64 (BinOp.apply .shl .W64 (ones.eval E)
      (BinOp.apply .merge .W8 ((Sym.ptr 0 36).eval E) (UnOp.apply .trunc .W8 (E.load 0 36 1)))) = _
    rw [ho, h36, shlB, GrindTask.cnt_eq _ bits (by omega), Nat.mod_eq_of_lt hb, notB]
    exact GrindTask.mask_eq bits hb

section
variable [AllocModel] [XHostV]

/-- Back from the loop's `fold_reduce` (185), window `w`: the result. -/
structure A185 (K k : Nat) (m : MachineData) (n0 w : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 185)
  b10 : 10 ≤ bitsOf m
  le : w ≤ n0 / 64
  rsp : rspOf st.data = G m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = G m + BitVec.ofNat 64 16
  r15 : reg st.data .r15 = G m + BitVec.ofNat 64 120
  r13 : reg st.data .r13 = BitVec.allOnes 64
  r12 : reg st.data .r12 = BitVec.ofNat 64 (Wn (bitsOf m))
  r14 : reg st.data .r14 = BitVec.ofNat 64 w
  rbp : reg st.data .rbp = G m + BitVec.ofNat 64 376
  cp : WordsAt st.data.dmem (G m) (wsC m)
  s16 : word st.data.dmem (G m + BitVec.ofNat 64 16) = BitVec.ofNat 64 w
  fx : Fix K m st.data
  res : (reg st.data .rax = 1 ∧ reg st.data .rdx = BitVec.ofNat 64 (n0 / 64 - w) ∧ n0 / 64 - w < Wn (bitsOf m)) ∨
    (reg st.data .rax = 0 ∧ w + Wn (bitsOf m) ≤ n0 / 64)

/-- **The loop's `fold_reduce`.** -/
theorem hiTurn1 {K D k : Nat} (hp : Placed code k) (hx : ExtFs)
    (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32)
    (hfr : Spec (Labels.label frL) (FoldReduce.Pre D) (FRPost D)) {m : MachineData} (h : Pre K D m) {n0 w : Nat}
    (hl : IsNonce (tIn m) (bitsOf m) (frmOf m) n0) (hn0 : n0 + 1 < 2 ^ 64) {st : MachineState}
    (hH : HHead K k m n0 w st) (hfs : st.data.regs.fsBase = m.regs.fsBase) :
    Eventually stepX (A185 K k m n0 w) st := by
  obtain ⟨hG, hW, h0, k6, ww, sN, sW, wG, sG, b0⟩ := geo h
  obtain ⟨fM, fN⟩ := frm_ok h
  have hb64 := bits64 h
  have hk0 := hH.fx.kept
  have hle := hH.le
  let E := Env.ofMachine st.data [(G m, 632)] (fun _ => 0) (Host.addrOf (k + 185)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨fM.of_kept hk0, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S177 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hH.r15.trans (eval_ptr rfl 120).symm, hH.rbx.trans (eval_ptr rfl 16).symm,
      hH.rsp.trans (eval_ptr rfl 8).symm, hH.rbp.trans (eval_ptr rfl 376).symm, trivial⟩ trivial trivial trivial
  ok_split w177_0 with hk hax hbx hsi hdi hbp hsp h15 l0 l128 l120 l16 hww hrg
  refine walkThenFs hx hp w177 hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ hfs1 => ?_, trivial⟩
  have hf1 := X86.Match.sameOutside_lim hm1 hwf hww (r := 0) (b := G m) (sz := 632) rfl fN (by decide)
  have hF1 : Fix K m st1.data := hH.fx.frame h hf1 (by decide) (hm1.kept hwf) hm1.df
  have hcp1 : WordsAt st1.data.dmem (G m) (wsC m) := wsC_frame h hH.cp hf1 (by decide)
  have hW8 : ∀ o, o + 8 ≤ 632 →
      word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym w177.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 632) (by rw [hrg]; rfl) rfl ho
  refine frStep h hz hfr hl hn0 hH.b10 hle hpc1 (hfs1.trans hfs) ((reg_of hm1 hsp).trans (ptr0 rfl))
    ((reg_of hm1 hdi).trans hH.r12) ((reg_of hm1 hsi).trans (eval_ptr rfl 120))
    ((hW8 16 (by omega)).trans (by rw [l16]; exact hH.r14))
    ((hW8 120 (by omega)).trans (by rw [l120]; exact eval_ptr rfl 40))
    ((hW8 128 (by omega)).trans (by rw [l128]; exact eval_ptr rfl 16)) hF1 hcp1 wsC_o
    fun st2 hpc2 hsp2 hcs2 hF2 hws2 hres => ?_
  exact .done _ ⟨hpc2, hH.b10, hle, hsp2,
    (hcs2 .rbx rfl).trans ((reg_of hm1 hbx).trans (eval_ptr rfl 16)),
    (hcs2 .r15 rfl).trans ((reg_of hm1 h15).trans (eval_ptr rfl 120)),
    (hcs2 .r13 rfl).trans ((keep_of hm1 hk (by simp)).trans hH.r13),
    (hcs2 .r12 rfl).trans ((keep_of hm1 hk (by simp)).trans hH.r12),
    (hcs2 .r14 rfl).trans ((keep_of hm1 hk (by simp)).trans hH.r14),
    (hcs2 .rbp rfl).trans ((reg_of hm1 hbp).trans (eval_ptr rfl 376)),
    fun p hp => hws2 p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))),
    hws2 (16, BitVec.ofNat 64 w) List.mem_cons_self, hF2, hres⟩

/-- **A turn of the window loop**, back from `fold_reduce`. -/
theorem hiTurn2 {K D k : Nat} (hp : Placed code k)
    (hfn : Spec (Labels.label fnL) FirstNonce.Pre FirstNonce.Post) {m : MachineData} (h : Pre K D m) {n0 w : Nat}
    (hl : IsNonce (tIn m) (bitsOf m) (frmOf m) n0) (hn0 : n0 + 1 < 2 ^ 64) {st2 : MachineState}
    (hA : A185 K k m n0 w st2) :
    Eventually stepX (fun st' => HHead K k m n0 (w + Wn (bitsOf m)) st' ∨ T76 K k m n0 st') st2 := by
  obtain ⟨hG, hW, h0, k6, ww, sN, sW, wG, sG, b0⟩ := geo h
  obtain ⟨fM, fN⟩ := frm_ok h
  have hb64 := bits64 h
  have hle := hA.le
  have hF2 := hA.fx
  have hres := hA.res
  have hpc2 := hA.pc
  have hsp2 := hA.rsp
  have hws := hA.cp
  have r15 := hA.r15
  have rbx := hA.rbx
  have rbp := hA.rbp
  have r12 := hA.r12
  have r13 := hA.r13
  have r14 := hA.r14
  have hk2 := hF2.kept
  let E2 := Env.ofMachine st2.data [(G m, 632)] (fun _ => 0) (Host.addrOf (k + 204)).toBitVec
  have hwf2 : E2.WF := Env.wf_of ⟨⟨fM.of_kept hk2, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hL2 : ∀ o, o + 8 ≤ 632 → E2.load 0 o 8 = word st2.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl (fM.of_kept hk2) ho
  have hm2 : Match E2 S185 st2.data := by
    have h0' : Match E2 (init [632] [(.r15, .ptr 0 120), (.rbx, .ptr 0 16), (.rsp, .ptr 0 8), (.rbp, .ptr 0 376)])
        st2.data := match_ofMachine ⟨rfl, trivial⟩ ⟨r15.trans (eval_ptr rfl 120).symm,
          rbx.trans (eval_ptr rfl 16).symm, hsp2.trans (eval_ptr rfl 8).symm, rbp.trans (eval_ptr rfl 376).symm,
          trivial⟩ trivial trivial trivial
    refine h0'.withKnownWords fun x hx => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨rfl, _, _, rfl, (fM.of_kept hk2).shift (by decide),
        (hws (72, G m + BitVec.ofNat 64 36) (by simp [wsC])).trans (eval_ptr rfl 36).symm⟩
    · exact ⟨rfl, _, _, rfl, (fM.of_kept hk2).shift (by decide),
        (hws (80, G m + BitVec.ofNat 64 112) (by simp [wsC])).trans (eval_ptr rfl 112).symm⟩
    · exact ⟨rfl, _, _, rfl, (fM.of_kept hk2).shift (by decide),
        (hws (88, G m + BitVec.ofNat 64 136) (by simp [wsC])).trans (eval_ptr rfl 136).symm⟩
    · exact ⟨rfl, _, _, rfl, (fM.of_kept hk2).shift (by decide),
        (hws (96, G m + BitVec.ofNat 64 376) (by simp [wsC])).trans (eval_ptr rfl 376).symm⟩
  refine walk_then hp w185 hwf2 (by walk_ret) hpc2 hm2 ⟨fun st3 ⟨hm3, hc3, hpc3⟩ => ?_,
    fun st3 ⟨hm3, hc3, hpc3⟩ => ?_, trivial⟩
  · ok_split w185_0 with k3 bx3 bp3 sp3 r143 r153 me3 rg3
    have hd3 : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm3 hwf2 me3
    rcases hres with ⟨h1, -, -⟩ | ⟨h0', hlt⟩
    · exfalso
      have c : (!(CmpOp.apply .eq .W64 (E2.regs .rax) (BitVec.ofNat 64 1))) = true := hc3.1
      rw [show E2.regs .rax = _ from h1] at c
      exact absurd c (by decide)
    refine .done _ (.inl ⟨hpc3, hA.b10, hlt, (reg_of hm3 sp3).trans (eval_ptr rfl 8),
      (reg_of hm3 bx3).trans (eval_ptr rfl 16), (reg_of hm3 r153).trans (eval_ptr rfl 120),
      (keep_of hm3 k3 (by simp)).trans r13, (keep_of hm3 k3 (by simp)).trans r12, ?_,
      (reg_of hm3 bp3).trans (eval_ptr rfl 376), fun p hp => by rw [hd3]; exact hws p hp, ?_⟩)
    · refine (reg_of hm3 r143).trans ?_
      show BinOp.apply .add .W64 (E2.regs .r12) (E2.regs .r14) = _
      rw [show E2.regs .r12 = _ from r12, show E2.regs .r14 = _ from r14]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add, Nat.add_comm]
    · exact ⟨fun p hp => by rw [hd3]; exact hF2.ws p hp, by rw [hd3]; exact hF2.bt, by rw [hd3]; exact hF2.tpl,
        by rw [hd3]; exact hF2.cpy, by rw [hd3]; exact hF2.fr, fun q => by rw [hd3]; exact hF2.lv q,
        by rw [hd3]; exact hF2.kept, hm3.df.trans hF2.df⟩
  · ok_split w185_1 with k3 hax3 bx3 cx3 dx3 si3 di3 bp3 sp3 r83 r153 l03 ww3 rg3
    rcases hres with ⟨h1, hdx, hi0⟩ | ⟨h0', -⟩
    rotate_left
    · exfalso
      have c : (!(CmpOp.apply .eq .W64 (E2.regs .rax) (BitVec.ofNat 64 1))) = false := hc3.1
      rw [show E2.regs .rax = _ from h0'] at c
      exact absurd c (by decide)
    have hn' : w + (n0 / 64 - w) = n0 / 64 := by omega
    have hn64 : 64 * (w + (n0 / 64 - w)) < 2 ^ 64 := by rw [hn']; have := hl.2.1; omega_only [this, hn0]
    have hfr' : reg m .rdx = BitVec.ofNat 64 (frmOf m) := by
      unfold frmOf; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    obtain ⟨hs, he, hmk⟩ := fnArgs (E := E2) (w := w) (i0 := n0 / 64 - w) (frm := frmOf m) (bits := bitsOf m)
      ((hL2 16 (by omega)).trans hA.s16) hdx
      ((hL2 112 (by omega)).trans ((hF2.ws (112, reg m .rdx) (by simp [wsF])).trans hfr'))
      ((load_eqN (r := 0) rfl (fM.of_kept hk2) (by omega)).trans hF2.bt) hb64 hn64
    rw [hn'] at hs he
    have hf3 := X86.Match.sameOutside_lim hm3 hwf2 ww3 (r := 0) (b := G m) (sz := 632) rfl fN (by decide)
    have hF3 : Fix K m st3.data := hF2.frame h hf3 (by decide) (hm3.kept hwf2) hm3.df
    have hws3 : WordsAt st3.data.dmem (G m) (wsC m) := wsC_frame h hws hf3 (by decide)
    refine hiFN h hfn hl hn0 hpc3 ((reg_of hm3 sp3).trans (ptr0 rfl)) ((reg_of hm3 di3).trans (eval_ptr rfl 376))
      ((reg_of hm3 si3).trans ((hL2 136 (by omega)).trans
        (hF2.ws (136, BitVec.ofNat 64 (laneN (tIn m))) (by simp [wsF]))))
      ((reg_of hm3 dx3).trans hs) ((reg_of hm3 cx3).trans (he _ r13)) ((reg_of hm3 r83).trans (hmk _ r13))
      hF3 hws3 wsC_o fun st4 hpc4 hsp4 hcs4 hF4 hws4 hax4 hdx4 => ?_
    have hk4 := hF4.kept
    let E4 := Env.ofMachine st4.data [(G m, 632)] (fun _ => 0) 0
    have hwf4 : E4.WF := Env.wf_of ⟨⟨fM.of_kept hk4, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
    have hm4 : Match E4 S204 st4.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨((hcs4 .r15 rfl).trans ((reg_of hm3 r153).trans (eval_ptr rfl 120))).trans
          (eval_ptr rfl 120).symm, ((hcs4 .rbx rfl).trans ((reg_of hm3 bx3).trans (eval_ptr rfl 16))).trans
          (eval_ptr rfl 16).symm, hsp4.trans (eval_ptr rfl 8).symm,
        ((hcs4 .rbp rfl).trans ((reg_of hm3 bp3).trans (eval_ptr rfl 376))).trans (eval_ptr rfl 376).symm,
        trivial⟩ trivial trivial trivial
    refine walk_then hp w204 hwf4 (by walk_ret) hpc4 hm4 ⟨fun st5 ⟨hm5, hc5, hpc5⟩ => ?_,
      fun st5 ⟨hm5, hc5, hpc5⟩ => ?_, trivial⟩
    · ok_split w204_0 with k5 bx5 bp5 sp5 r155 me5 rg5
      have hd5 : st5.data.dmem = st4.data.dmem := Match.dmem_eq hm5 hwf4 me5
      refine .done _ (.inr ⟨hpc5, (reg_of hm5 sp5).trans (eval_ptr rfl 8), (reg_of hm5 bp5).trans hdx4, ?_,
        ⟨fun p hp => by rw [hd5]; exact hF4.ws p hp, by rw [hd5]; exact hF4.bt, by rw [hd5]; exact hF4.tpl,
          by rw [hd5]; exact hF4.cpy, by rw [hd5]; exact hF4.fr, fun q => by rw [hd5]; exact hF4.lv q,
          by rw [hd5]; exact hF4.kept, hm5.df.trans hF4.df⟩⟩)
      refine (reg_of hm5 r155).trans ?_
      show E4.load 0 24 8 = _
      rw [load_eq (r := 0) rfl (fM.of_kept hk4) (by omega)]
      exact hws4 (24, selfOf m) (by simp [wsC])
    · exfalso
      have c : (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (E4.regs .rax) (BitVec.ofNat 64 1))
          (BitVec.ofNat 64 0))) = false := hc5.1
      rw [show E4.regs .rax = _ from hax4, show (1 : BitVec 64) = BitVec.ofNat 64 (1 : Fin 2).val from rfl,
        al_tab] at c
      exact absurd c (by decide)

end

end

end X86.Pilot.GFr
