module

public import X86.Pilot.GFrLo
public meta import X86.Code.F.Grind_from_836b3d50
public meta import X86.Sym

/-!
# `grind_from`: a turn of the batch loop

`loTurn`: batch `b`'s range (`w60`: `max(64 b, from)..(64 b).saturating_add(64)`), `first_nonce`, then (`w71`) the
next batch when nothing passes, else the nonce, `n0` (`batch_res`).
-/

namespace X86.Pilot.GFr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Model.Keccak X86.Pilot.ProverTr
  X86.Pilot.GrindN X86.Pilot.GFrWalks X86.Code.F.Grind_from_836b3d50
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.AddScalar (selfOf keep_of)

@[expose] public section

theorem al_tab : ∀ c : Fin 2, CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 c.val) (BitVec.ofNat 64 1))
    (BitVec.ofNat 64 0) = decide (c.val = 0) := by
  decide +kernel

theorem add64 (x : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 64) (BitVec.ofNat 64 x) = BitVec.ofNat 64 (x + 64) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, ← BitVec.ofNat_add]

section
variable [AllocModel] [XHostV]

/-- **A turn of the batch loop.** -/
theorem loTurn {K D k : Nat} (hp : Placed code k)
    (hfn : Spec (Labels.label fnL) FirstNonce.Pre FirstNonce.Post) {m : MachineData} (h : Pre K D m) {n0 b : Nat}
    (hl : IsNonce (tIn m) (bitsOf m) (frmOf m) n0) (hn0 : n0 + 1 < 2 ^ 64) {st : MachineState}
    (hH : LHead K k m n0 b st) :
    Eventually stepX (fun st' => LHead K k m n0 (b + 1) st' ∨ T76 K k m n0 st') st := by
  obtain ⟨hG, hW, h0, k6, ww, sN, sW, wG, sG, b0⟩ := geo h
  obtain ⟨fM, fN⟩ := frm_ok h
  have hb64 := bits64 h
  have hk0 := hH.fx.kept
  have hle := hH.le
  have hb6 : 64 * b ≤ n0 := by omega_only [hle]
  let E := Env.ofMachine st.data [(G m, 632)] (fun _ => 0) (Host.addrOf (k + 71)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨fM.of_kept hk0, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S60 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 8).symm, hH.rbp.trans (eval_ptr rfl 376).symm,
      trivial⟩ trivial trivial trivial
  ok_split w60_0 with hk hcx hdx hsi hdi hbp hsp h8 h15 l0 hww hrg
  refine walk_then hp w60 hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := X86.Match.sameOutside_lim hm1 hwf hww (r := 0) (b := G m) (sz := 632) rfl fN (by decide)
  have hF1 : Fix K m st1.data := hH.fx.frame h hf1 (by decide) (hm1.kept hwf) hm1.df
  have hsp1 : rspOf st1.data = G m := (reg_of hm1 hsp).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = G m + BitVec.ofNat 64 168 := (reg_of hm1 hdi).trans (eval_ptr rfl 168)
  have hsi1 : reg st1.data .rsi = BitVec.ofNat 64 (laneN (tIn m)) := (reg_of hm1 hsi).trans hH.r14
  have hfr : BitVec.ofNat 64 (frmOf m) = reg m .rdx := by unfold frmOf; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hdx1 : reg st1.data .rdx = stB (BitVec.ofNat 64 (64 * b)) (BitVec.ofNat 64 (frmOf m)) := by
    refine (reg_of hm1 hdx).trans ?_
    show (if ((!(CmpOp.apply .ult .W64 (E.regs .r15) (E.regs .rbx))) &&
      !(CmpOp.apply .eq .W64 (E.regs .r15) (E.regs .rbx))) = true then E.regs .r15 else E.regs .rbx) = _
    simp only [CmpOp.apply, low_W64]
    rw [GrindTask.start_eq, show E.regs .r15 = _ from hH.r15, show E.regs .rbx = _ from hH.rbx, ← hfr]
    rfl
  have hcx1 : reg st1.data .rcx = enB (BitVec.ofNat 64 (64 * b)) := by
    refine (reg_of hm1 hcx).trans ?_
    show (if CmpOp.apply .addC .W64 (BitVec.ofNat 64 64) (E.regs .r15) = true then E.regs .r12 else
      BinOp.apply .add .W64 (BitVec.ofNat 64 64) (E.regs .r15)) = _
    rw [show E.regs .r12 = _ from hH.r12, GrindTask.end_eq, show E.regs .r15 = _ from hH.r15]
    rfl
  refine call_leaf (env := E) hpc1 hfn (fnPre h hF1 hsp1 (.inl rfl) hdi1 hsi1) fun st2 hpc2 hsp2 hQ => ?_
  have hF2 := fnFix h hF1 hsp1 hQ
  obtain ⟨hres, hfc, hcs, -, -⟩ := hQ
  rw [fnTpl hF1 (.inl rfl) hdi1] at hres
  have ha : FirstNonce.atOf st1.data = laneN (tIn m) := by
    unfold FirstNonce.atOf
    rw [show st1.data.regs.get64 .rsi = _ from hsi1, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (laneN_lt h.gf.n4) (by decide))]
  have hmk : FirstNonce.maskOf st1.data = (1 : BitVec 64) <<< bitsOf m - 1 := (reg_of hm1 h8).trans hH.r13
  have hs : FirstNonce.sOf st1.data = (stB (BitVec.ofNat 64 (64 * b)) (BitVec.ofNat 64 (frmOf m))).toNat := by
    unfold FirstNonce.sOf; rw [show st1.data.regs.get64 .rdx = _ from hdx1]
  have he : FirstNonce.eOf st1.data = (enB (BitVec.ofNat 64 (64 * b))).toNat := by
    unfold FirstNonce.eOf; rw [show st1.data.regs.get64 .rcx = _ from hcx1]
  rw [ha, hmk, hs, he] at hres
  have hR := batch_res hl hn0 h.gf.n4 hb64 hle hres
  -- back at 71
  have hk2 : Kept m.dmem st2.data.dmem := hF2.kept
  have hsp2' : rspOf st2.data = G m + BitVec.ofNat 64 8 := by rw [hsp2, hsp1]
  have hbp2 : reg st2.data .rbp = G m + BitVec.ofNat 64 376 :=
    (hcs .rbp rfl).trans ((reg_of hm1 hbp).trans (eval_ptr rfl 376))
  have h24 : word st2.data.dmem (G m + BitVec.ofNat 64 24) = selfOf m := by
    have hT : (FirstNonce.TOf st1.data).toNat = (G m).toNat - 2832 := by
      unfold FirstNonce.TOf; rw [hsp1, toNat_below (by omega_only [hG, h0, k6])]
    rw [hfc.word fun i hi hr => by
      rw [← add_ofNat_add, inRange_iff (by omega_only [hT, hG, h0, k6]), hT,
        toNat_add_ofNat _ _ (by omega_only [hG, h0, k6, ww, hW, hi])] at hr
      omega_only [hr, hT, hG, h0, k6, hi]]
    rw [hf1.word fun i hi ⟨p, hpl, hr⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpl
      subst hpl
      simp only at hr
      have g1 : (G m).toNat + 632 ≤ 2 ^ 64 := by omega_only [hG, h0, k6, ww, hW]
      rw [← add_ofNat_add, BitVec.add_zero, inRange_iff (by omega_only [g1]),
        toNat_add_ofNat _ _ (by omega_only [g1, hi])] at hr
      omega_only [hr, hi]]
    exact hH.s24
  let E2 := Env.ofMachine st2.data [(G m, 632)] (fun _ => 0) 0
  have hwf2 : E2.WF := Env.wf_of ⟨⟨fM.of_kept hk2, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm2 : Match E2 S71 st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, hbp2.trans (eval_ptr rfl 376).symm,
      trivial⟩ trivial trivial trivial
  refine walk_then hp w71 hwf2 (by walk_ret) hpc2 hm2 ⟨fun st3 ⟨hm3, hc3, hpc3⟩ => ?_,
    fun st3 ⟨hm3, hc3, hpc3⟩ => ?_, trivial⟩
  · ok_split w71_0 with k3 bp3 sp3 me3 rg3
    have hd3 : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm3 hwf2 me3
    rcases hR with ⟨h1, -, -⟩ | ⟨h0, hlt⟩
    · exfalso
      have c : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (E2.regs .rax) (BitVec.ofNat 64 1))
          (BitVec.ofNat 64 0) = true := hc3.1
      rw [show E2.regs .rax = _ from h1] at c
      exact absurd (c.symm.trans (al_tab ⟨1, by decide⟩)) (by decide)
    have hr15 : reg st3.data .r15 = BitVec.ofNat 64 (64 * (b + 1)) := by
      refine (keep_of hm3 k3 (by simp)).trans ?_
      refine (hcs .r15 rfl).trans ((reg_of hm1 h15).trans ?_)
      show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (E.regs .r15) = _
      rw [show E.regs .r15 = _ from hH.r15, add64]
      congr 1
    refine .done _ (.inl ⟨hpc3, by omega_only [hH.ge], by omega_only [hlt], (reg_of hm3 sp3).trans (eval_ptr rfl 8),
      hr15, ?_, ?_, ?_, ?_, (reg_of hm3 bp3).trans (eval_ptr rfl 376), by rw [hd3]; exact h24, ?_⟩)
    · refine (keep_of hm3 k3 (by simp)).trans ?_
      exact (hcs .rbx rfl).trans ((keep_of hm1 hk (by simp)).trans hH.rbx)
    · refine (keep_of hm3 k3 (by simp)).trans ?_
      exact (hcs .r14 rfl).trans ((keep_of hm1 hk (by simp)).trans hH.r14)
    · refine (keep_of hm3 k3 (by simp)).trans ?_
      exact (hcs .r13 rfl).trans ((keep_of hm1 hk (by simp)).trans hH.r13)
    · refine (keep_of hm3 k3 (by simp)).trans ?_
      exact (hcs .r12 rfl).trans ((keep_of hm1 hk (by simp)).trans hH.r12)
    · exact ⟨fun p hp => by rw [hd3]; exact hF2.ws p hp, by rw [hd3]; exact hF2.bt, by rw [hd3]; exact hF2.tpl,
        by rw [hd3]; exact hF2.cpy, by rw [hd3]; exact hF2.fr, fun q => by rw [hd3]; exact hF2.lv q,
        by rw [hd3]; exact hF2.kept, hm3.df.trans hF2.df⟩
  · ok_split w71_1 with k3 bp3 sp3 r3 me3 rg3
    have hd3 : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm3 hwf2 me3
    rcases hR with ⟨h1, hdx, -⟩ | ⟨h0, -⟩
    · refine .done _ (.inr ⟨hpc3, (reg_of hm3 sp3).trans (eval_ptr rfl 8), (reg_of hm3 bp3).trans hdx, ?_, ?_⟩)
      · refine (reg_of hm3 r3).trans ?_
        show E2.load 0 24 8 = _
        rw [load_eq (r := 0) rfl (fM.of_kept hk2) (by omega)]
        exact h24
      · exact ⟨fun p hp => by rw [hd3]; exact hF2.ws p hp, by rw [hd3]; exact hF2.bt, by rw [hd3]; exact hF2.tpl,
          by rw [hd3]; exact hF2.cpy, by rw [hd3]; exact hF2.fr, fun q => by rw [hd3]; exact hF2.lv q,
          by rw [hd3]; exact hF2.kept, hm3.df.trans hF2.df⟩
    · exfalso
      have c : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (E2.regs .rax) (BitVec.ofNat 64 1))
          (BitVec.ofNat 64 0) = false := hc3.1
      rw [show E2.regs .rax = _ from h0] at c
      exact absurd (c.symm.trans (al_tab ⟨0, by decide⟩)) (by decide)

end

end

end X86.Pilot.GFr
