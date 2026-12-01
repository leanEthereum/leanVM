module

public import X86.Pilot.GFrHi
public meta import X86.Code.F.Grind_from_836b3d50
public meta import X86.Sym

/-!
# `grind_from`: the first window

From `HF0`: `fold_reduce` over window `from / 64` (`hiFirst1`, back at `A133`); no hit, the window loop's head at the
next window (`w133`); a hit, its batch searched again (`hiFN`) and the nonce found (`w157`, `hiFirst2`).
-/

namespace X86.Pilot.GFr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Model.Keccak X86.Pilot.ProverTr
  X86.Pilot.GrindN X86.Pilot.GFrWalks X86.Code.F.Grind_from_836b3d50
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.AddScalar (selfOf keep_of)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- Back from the first `fold_reduce` (133). -/
structure A133 (K k : Nat) (m : MachineData) (n0 : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 133)
  b10 : 10 ≤ bitsOf m
  le : frmOf m / 64 ≤ n0 / 64
  rsp : rspOf st.data = G m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = BitVec.ofNat 64 (frmOf m / 64)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (Wn (bitsOf m))
  r13 : reg st.data .r13 = 0
  r14 : reg st.data .r14 = BitVec.ofNat 64 (Wn (bitsOf m))
  r15 : reg st.data .r15 = selfOf m
  rbp : reg st.data .rbp = G m + BitVec.ofNat 64 376
  s16 : word st.data.dmem (G m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (frmOf m / 64)
  fx : Fix K m st.data
  res : (reg st.data .rax = 1 ∧ reg st.data .rdx = BitVec.ofNat 64 (n0 / 64 - frmOf m / 64) ∧
      n0 / 64 - frmOf m / 64 < Wn (bitsOf m)) ∨
    (reg st.data .rax = 0 ∧ frmOf m / 64 + Wn (bitsOf m) ≤ n0 / 64)

/-- **The first window's `fold_reduce`.** -/
theorem hiFirst1 {K D k : Nat} (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32)
    (hfr : Spec (Labels.label frL) (FoldReduce.Pre D) (FRPost D)) {m : MachineData} (h : Pre K D m) {n0 : Nat}
    (hl : IsNonce (tIn m) (bitsOf m) (frmOf m) n0) (hn0 : n0 + 1 < 2 ^ 64) {st : MachineState}
    (hH : HF0 K k m st) (hfs : st.data.regs.fsBase = m.regs.fsBase) : Eventually stepX (A133 K k m n0) st := by
  have hle : frmOf m / 64 ≤ n0 / 64 := Nat.div_le_div_right hl.1
  refine frStep (env := Env.ofMachine st.data [] (fun _ => 0) 0) (i := 133) h hz hfr hl hn0 hH.b10 hle
    ⟨hH.pc, hH.ret⟩ hfs hH.rsp hH.rdi hH.rsi hH.s16 hH.s120 hH.s128 hH.fx (ex := []) (fun _ h => by cases h)
    (fun _ h => by cases h) fun st2 hpc2 hsp2 hcs2 hF2 hws2 hres => .done _ ⟨hpc2, hH.b10, hle, hsp2,
      (hcs2 .rbx rfl).trans hH.rbx, (hcs2 .r12 rfl).trans hH.r12, (hcs2 .r13 rfl).trans hH.r13,
      (hcs2 .r14 rfl).trans hH.r14, (hcs2 .r15 rfl).trans hH.r15, (hcs2 .rbp rfl).trans hH.rbp,
      hws2 (16, BitVec.ofNat 64 (frmOf m / 64)) List.mem_cons_self, hF2, hres⟩

/-- **The first window, back from `fold_reduce`.** -/
theorem hiFirst2 {K D k : Nat} (hp : Placed code k)
    (hfn : Spec (Labels.label fnL) FirstNonce.Pre FirstNonce.Post) {m : MachineData} (h : Pre K D m) {n0 : Nat}
    (hl : IsNonce (tIn m) (bitsOf m) (frmOf m) n0) (hn0 : n0 + 1 < 2 ^ 64) {st2 : MachineState}
    (hA : A133 K k m n0 st2) :
    Eventually stepX (fun st' => HHead K k m n0 (frmOf m / 64 + Wn (bitsOf m)) st' ∨ T76 K k m n0 st') st2 := by
  obtain ⟨hG, hW, h0, k6, ww, sN, sW, wG, sG, b0⟩ := geo h
  obtain ⟨fM, fN⟩ := frm_ok h
  have hb64 := bits64 h
  have hle := hA.le
  have hF2 := hA.fx
  have hk2 := hF2.kept
  let E2 := Env.ofMachine st2.data [(G m, 632)] (fun _ => 0) (Host.addrOf (k + 157)).toBitVec
  have hwf2 : E2.WF := Env.wf_of ⟨⟨fM.of_kept hk2, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hL2 : ∀ o, o + 8 ≤ 632 → E2.load 0 o 8 = word st2.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl (fM.of_kept hk2) ho
  have hm2 : Match E2 S133 st2.data := by
    have h0' : Match E2 (init [632] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 376)]) st2.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 8).symm, hA.rbp.trans (eval_ptr rfl 376).symm,
        trivial⟩ trivial trivial trivial
    refine h0'.withKnownWords fun x hx => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨rfl, _, _, rfl, (fM.of_kept hk2).shift (by decide),
        (hF2.ws (40, G m + BitVec.ofNat 64 376) (by simp [wsF])).trans (eval_ptr rfl 376).symm⟩
    · exact ⟨rfl, _, _, rfl, (fM.of_kept hk2).shift (by decide),
        (hF2.ws (48, G m + BitVec.ofNat 64 136) (by simp [wsF])).trans (eval_ptr rfl 136).symm⟩
    · exact ⟨rfl, _, _, rfl, (fM.of_kept hk2).shift (by decide),
        (hF2.ws (56, G m + BitVec.ofNat 64 112) (by simp [wsF])).trans (eval_ptr rfl 112).symm⟩
    · exact ⟨rfl, _, _, rfl, (fM.of_kept hk2).shift (by decide),
        (hF2.ws (64, G m + BitVec.ofNat 64 36) (by simp [wsF])).trans (eval_ptr rfl 36).symm⟩
  refine walk_then hp w133 hwf2 (by walk_ret) hA.pc hm2 ⟨fun st3 ⟨hm3, hc3, hpc3⟩ => ?_,
    fun st3 ⟨hm3, hc3, hpc3⟩ => ?_, trivial⟩
  · ok_split w133_0 with k3 ax3 bx3 bp3 sp3 r133 r143 r153 l24 cp3 ww3 rg3
    simp only [cpOk, Bool.and_eq_true, beq_iff_eq] at cp3
    obtain ⟨⟨⟨c72, c80⟩, c88⟩, c96⟩ := cp3
    rcases hA.res with ⟨h1, -, -⟩ | ⟨h0', hlt⟩
    · exfalso
      have c : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (E2.regs .rax) (BitVec.ofNat 64 1))
          (BitVec.ofNat 64 0) = true := hc3.1
      rw [show E2.regs .rax = _ from h1] at c
      exact absurd (c.symm.trans (al_tab ⟨1, by decide⟩)) (by decide)
    have hf3 := X86.Match.sameOutside_lim hm3 hwf2 ww3 (r := 0) (b := G m) (sz := 632) rfl fN (by decide)
    have hW8 : ∀ o, o + 8 ≤ 632 →
        word st3.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym w133.S0.mem 0 o 8).eval E2 :=
      fun o ho => hm3.word hwf2 (r := 0) (sz := 632) (by rw [rg3]; rfl) rfl ho
    refine .done _ (.inl ⟨hpc3, hA.b10, hlt, (reg_of hm3 sp3).trans (eval_ptr rfl 8),
      (reg_of hm3 bx3).trans (eval_ptr rfl 16), (reg_of hm3 r153).trans (eval_ptr rfl 120),
      (reg_of hm3 r133).trans (show BitVec.ofNat 64 18446744073709551615 = BitVec.allOnes 64 by decide),
      (keep_of hm3 k3 (by simp)).trans hA.r12, ?_, (reg_of hm3 bp3).trans (eval_ptr rfl 376), fun p hp => ?_,
      hF2.frame h hf3 (by decide) (hm3.kept hwf2) hm3.df⟩)
    · refine (reg_of hm3 r143).trans ?_
      show BinOp.apply .add .W64 (E2.regs .r13) (BinOp.apply .add .W64 (E2.regs .rbx) (E2.regs .r14)) = _
      rw [show E2.regs .r13 = _ from hA.r13, show E2.regs .rbx = _ from hA.rbx, show E2.regs .r14 = _ from hA.r14]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add]
      exact BitVec.zero_add _
    · simp only [wsC, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact (hW8 24 (by omega)).trans (by rw [l24]; exact hA.r15)
      · exact (hW8 72 (by omega)).trans (by rw [c72]; exact eval_ptr rfl 36)
      · exact (hW8 80 (by omega)).trans (by rw [c80]; exact eval_ptr rfl 112)
      · exact (hW8 88 (by omega)).trans (by rw [c88]; exact eval_ptr rfl 136)
      · exact (hW8 96 (by omega)).trans (by rw [c96]; exact eval_ptr rfl 376)
  · ok_split w133_1 with k3 ax3 cx3 dx3 si3 di3 bp3 sp3 r83 l03 cp3 ww3 rg3
    rcases hA.res with ⟨h1, hdx, hi0⟩ | ⟨h0', -⟩
    rotate_left
    · exfalso
      have c : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (E2.regs .rax) (BitVec.ofNat 64 1))
          (BitVec.ofNat 64 0) = false := hc3.1
      rw [show E2.regs .rax = _ from h0'] at c
      exact absurd (c.symm.trans (al_tab ⟨0, by decide⟩)) (by decide)
    have hn' : frmOf m / 64 + (n0 / 64 - frmOf m / 64) = n0 / 64 := by omega
    have hn64 : 64 * (frmOf m / 64 + (n0 / 64 - frmOf m / 64)) < 2 ^ 64 := by
      rw [hn']; have := hl.2.1; omega_only [this, hn0]
    have hfr' : reg m .rdx = BitVec.ofNat 64 (frmOf m) := by
      unfold frmOf; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    obtain ⟨hs, he, hmk⟩ := fnArgs (E := E2) (w := frmOf m / 64) (i0 := n0 / 64 - frmOf m / 64) (frm := frmOf m)
      (bits := bitsOf m) ((hL2 16 (by omega)).trans hA.s16) hdx
      ((hL2 112 (by omega)).trans ((hF2.ws (112, reg m .rdx) (by simp [wsF])).trans hfr'))
      ((load_eqN (r := 0) rfl (fM.of_kept hk2) (by omega)).trans hF2.bt) hb64 hn64
    rw [hn'] at hs he
    have hf3 := X86.Match.sameOutside_lim hm3 hwf2 ww3 (r := 0) (b := G m) (sz := 632) rfl fN (by decide)
    have hF3 : Fix K m st3.data := hF2.frame h hf3 (by decide) (hm3.kept hwf2) hm3.df
    refine hiFN h hfn hl hn0 hpc3 ((reg_of hm3 sp3).trans (ptr0 rfl)) ((reg_of hm3 di3).trans (eval_ptr rfl 376))
      ((reg_of hm3 si3).trans ((hL2 136 (by omega)).trans
        (hF2.ws (136, BitVec.ofNat 64 (laneN (tIn m))) (by simp [wsF]))))
      ((reg_of hm3 dx3).trans hs) ((reg_of hm3 cx3).trans (he (.lit 18446744073709551615)
        (show BitVec.ofNat 64 18446744073709551615 = BitVec.allOnes 64 by decide)))
      ((reg_of hm3 r83).trans (hmk (.lit 18446744073709551615)
        (show BitVec.ofNat 64 18446744073709551615 = BitVec.allOnes 64 by decide)))
      hF3 (ex := []) (fun _ h => by cases h) (fun _ h => by cases h) fun st4 hpc4 hsp4 hcs4 hF4 _ hax4 hdx4 => ?_
    have hk4 := hF4.kept
    let E4 := Env.ofMachine st4.data [(G m, 632)] (fun _ => 0) 0
    have hwf4 : E4.WF := Env.wf_of ⟨⟨fM.of_kept hk4, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
    have hm4 : Match E4 S157 st4.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hsp4.trans (eval_ptr rfl 8).symm,
        ((hcs4 .rbp rfl).trans ((reg_of hm3 bp3).trans (eval_ptr rfl 376))).trans (eval_ptr rfl 376).symm,
        trivial⟩ trivial trivial trivial
    refine walk_then hp w157 hwf4 (by walk_ret) hpc4 hm4 ⟨fun st5 ⟨hm5, hc5, hpc5⟩ => ?_,
      fun st5 ⟨hm5, hc5, hpc5⟩ => ?_, trivial⟩
    · exfalso
      have c : (!(CmpOp.apply .eq .W64 (E4.regs .rax) (BitVec.ofNat 64 1))) = true := hc5.1
      rw [show E4.regs .rax = _ from hax4] at c
      exact absurd c (by decide)
    · ok_split w157_1 with k5 bp5 sp5 me5 rg5
      have hd5 : st5.data.dmem = st4.data.dmem := Match.dmem_eq hm5 hwf4 me5
      refine .done _ (.inr ⟨hpc5, (reg_of hm5 sp5).trans (eval_ptr rfl 8), (reg_of hm5 bp5).trans hdx4,
        (keep_of hm5 k5 (by simp)).trans ((hcs4 .r15 rfl).trans ((keep_of hm3 k3 (by simp)).trans hA.r15)),
        ⟨fun p hp => by rw [hd5]; exact hF4.ws p hp, by rw [hd5]; exact hF4.bt, by rw [hd5]; exact hF4.tpl,
          by rw [hd5]; exact hF4.cpy, by rw [hd5]; exact hF4.fr, fun q => by rw [hd5]; exact hF4.lv q,
          by rw [hd5]; exact hF4.kept, hm5.df.trans hF4.df⟩⟩)

end

end

end X86.Pilot.GFr
