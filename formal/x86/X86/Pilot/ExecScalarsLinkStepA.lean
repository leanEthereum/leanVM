module

public import X86.Pilot.ExecScalarsLinkSlot

/-!
# `cpu::execute::execute_scalars`: the cell's state byte

`la`: `wA` from `LA` (941), the cell a region at RAX: its state byte not `0` (nothing written) or `0`, written `1`
(`Linked`), to `LB` with the `Mem` `lkA`.
-/

namespace X86.Pilot.ExecScalarsLink

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsRead X86.Pilot.ExecScalarsBack
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost] {S : Sem} (GR : GRep S)

theorem la {k : Nat} (hp : Placed code k) {m : MachineData} {s : StW S.G} {st : MachineState} {a1 a2 a3 : Nat}
    {mw0 : MemW} {g : S.G} {j : Nat} (hX : LA GR k m s a1 a2 a3 mw0 g j st) :
    Eventually stepX (LB GR k m s a1 a2 a3 mw0 g j) st := by
  obtain ⟨x, hx⟩ : ∃ x, tx a2 a3 j = x := ⟨_, rfl⟩
  have kk := hX.lk
  rw [hx] at kk
  have bd := kk.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  have hMC := memHd bd
  generalize hMd : at' (Fr m) 272 = M at hMC
  have hI : MemInv st.data.dmem M := hMC.inv
  have hlt : x / 65536 < lenAt st.data.dmem M := by rw [← hMd, ← hx]; exact hX.lt
  have hbm : (pptr st.data.dmem M (x / 65536), 1572864) ∈ memBlocks st.data.dmem M :=
    List.mem_of_getElem? (mb_pg hlt)
  have hmod := Nat.mod_lt x (show 0 < 65536 by decide)
  obtain ⟨cM, cN, cF, cE, pN⟩ := slot bd (by rw [hMd]; exact hbm) (o := 24 * (x % 65536)) (n := 24)
    (by dsimp only; omega) (by decide)
  dsimp only at cM cN cF cE pN
  generalize hP : pptr st.data.dmem M (x / 65536) = P at cM cN cF cE pN
  generalize hc : P + BitVec.ofNat 64 (24 * (x % 65536)) = c at cM cN cF cE
  have hcA : cellAddr st.data.dmem M x = c := by rw [← hc, ← hP]; rfl
  have hwf0 : (Env.ofMachine st.data [(F8 m, 1752), (c, 24)] (fun _ => 0) 0).WF := by
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨hF8, ⟨cM, cN⟩, trivial⟩
    · simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
      exact cF
  let E := Env.ofMachine st.data [(F8 m, 1752), (c, 24)] (fun _ => 0) 0
  have hwf : E.WF := hwf0
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hrax : st.data.regs.get64 .rax = c := by rw [← hcA, ← hMd, ← hx]; exact hX.rax
  have hm : Match E SA st.data := by
    match_with using [SA] [hrsp8] []
  -- the state byte
  have hdec : memOf st.data.dmem M = (tm mw0 a2 a3 j).ensure x := by rw [← hMd]; exact kk.dec.1
  have hcell : (memOf st.data.dmem M).cell x = cellOf st.data.dmem c := by
    show (if x / 65536 < lenAt st.data.dmem M then cellOf _ (cellAddr _ _ x) else CellW.unw) = _
    simp only [hlt, ↓reduceIte, hcA]
  have l20 : E.load 1 20 1 = wordN st.data.dmem (at' c 20) 1 := load_eqN (r := 1) rfl cM (by decide)
  have w20 := wordN1_lt (d := st.data.dmem) (a := at' c 20) (cM.shift (o := 20) (n' := 1) (by decide))
  have hst : (((tm mw0 a2 a3 j).ensure x).cell x).st = (wordN st.data.dmem (at' c 20) 1).toNat := by
    rw [← hdec, hcell]; rfl
  have hcmp : CmpOp.apply .eq .W8 (E.load 1 20 1) (BitVec.ofNat 64 0) =
      decide ((((tm mw0 a2 a3 j).ensure x).cell x).st = 0) := by
    rw [l20, eq8 w20 (by decide), hst]
  have e : (SBool.not (.cmp .eq .W8 (.load 1 20 1) (.lit 0))).eval E =
    !CmpOp.apply .eq .W8 (E.load 1 20 1) (BitVec.ofNat 64 0) := rfl
  walk_open hp wA hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- not `Unwritten`: nothing written
    have h : (SBool.not (.cmp .eq .W8 (.load 1 20 1) (.lit 0))).eval E = true := hc1.1
    have h0 : (((tm mw0 a2 a3 j).ensure x).cell x).st ≠ 0 := by
      rw [e, hcmp] at h
      simpa using h
    ok_split wA_f with g1 g2 g3 g4 g5 g6 g7 g8 g9
    have hf1 := frR hm1 hwf (lim := []) (by rw [writesWithin, g3]; rfl) (r := 0) rfl (by decide)
    have hall : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := fun q => hf1 q fun ⟨_, hp', _⟩ => by
      simp at hp'
    have hrsp1 : rspOf st1.data = rspOf st.data :=
      ((reg_of hm1 g1).trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm
    have hkp : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => keeps_reg hm1 g4 hq
    refine .done _ ⟨hpc1, ?_, ?_, ?_, ?_, ?_, hX.tg⟩
    · rw [hx, lkA_ne h0]
      exact lk_idle kk hall (hm1.kept hwf) hm1.df hrsp1 (by rw [reg, reg, hkp .r14 (by simp)])
    · rw [reg, hkp .rbp (by simp)]; exact hX.rbp
    · rw [reg, hkp .rbx (by simp)]; exact hX.rbx
    · rw [reg, hkp .r12 (by simp)]; exact hX.r12
    · rw [reg, hkp .r15 (by simp)]; exact hX.r15
  -- `Unwritten`: `Linked`
  have h : (SBool.not (.cmp .eq .W8 (.load 1 20 1) (.lit 0))).eval E = false := hc1.1
  have h0 : (((tm mw0 a2 a3 j).ensure x).cell x).st = 0 := by
    rw [e, hcmp] at h
    simpa using h
  ok_split wA_f with g1 g2 g3 g4 g5 g6 g7 g8 g9
  have hf1 := frR hm1 hwf g7 (r := 1) rfl (by decide)
  have hqP : ∀ q : BitVec 64, (∃ p ∈ [((1 : Nat), (20 : Nat), (21 : Nat))], c.toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < c.toNat + p.2.2) → q.toNat = P.toNat + 24 * (x % 65536) + 20 := by
    intro q hq
    obtain ⟨p, hp', h1, h2⟩ := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    subst hp'
    dsimp only at h1 h2
    omega
  obtain ⟨-, -, -, -, pG, pHdr, -⟩ := hI.pages.own (x / 65536) hlt
  rw [hP] at pG pHdr
  have pN' := pN
  unfold NoWrap at pN'
  have hinP : ∀ q, (∃ p ∈ [((1 : Nat), (20 : Nat), (21 : Nat))], c.toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < c.toNat + p.2.2) → InRange P 1572864 q := fun q hq => by
    have := hqP q hq
    rw [X86.Sym.inRange_iff pN']
    omega
  have hh : Agree st.data.dmem st1.data.dmem M 144 := fun i hi => hf1 _ fun hq =>
    not_inRange_of_apart (Apart.symm pHdr) hMC.hNw pN hi (hinP _ hq)
  have hW : WrIn st.data.dmem st1.data.dmem M fun _ => False := by
    refine ⟨hI, hMC.hNw, hMC.hdr, hf1.mono fun q hq => .inl (.inr (.inr (.inl ⟨x / 65536, hlt, ?_⟩))),
      fun _ h => h.elim, hm1.kept hwf, fun q => congrFun (AllocModel.live_congr fun i hi => hf1 _ fun hq =>
        not_inRange_of_apart (Apart.symm pG) base_nw pN hi (hinP _ hq)) q, ?_, ?_⟩
    · rw [hP]; exact hinP q hq
    · rw [len_eq hh (o := 56) (by decide)]; exact hI.chains.le
    · rw [len_eq hh (o := 80) (by decide)]; exact hI.edges.le
  have hv : wordN st1.data.dmem (at' c 20) 1 = BitVec.ofNat 64 1 := by
    show wordN st1.data.dmem (c + BitVec.ofNat 64 20) 1 = _
    rw [match_wordN hm1 hwf (r := 1) (sz := 24) (by rw [g6]; rfl) rfl (by decide) (by decide), g8]
    rfl
  have hcw : cellW st1.data.dmem st.data.dmem M = upd (memOf st.data.dmem M).cell x
      { (memOf st.data.dmem M).cell x with st := 1 } := by
    refine cellW_st hlt (fun j' hj' i hi hne => hf1 _ fun hq => hne ?_) (by rw [hcA]; exact hv) (by decide)
    have e1 := hqP _ hq
    obtain ⟨-, -, -, nj, -, -, -⟩ := hI.pages.own j' hj'
    have nj' := nj
    unfold NoWrap at nj'
    have e2 : (pptr st.data.dmem M j' + BitVec.ofNat 64 i).toNat = (pptr st.data.dmem M j').toNat + i :=
      toNat_add_ofNat _ _ (by omega)
    by_cases hj : j' = x / 65536
    · subst hj
      rw [hP] at e1 e2
      exact ⟨rfl, by omega_only [e1, e2]⟩
    · have hap := hI.pages.pp j' (x / 65536) hj' hlt hj
      rw [hP] at hap
      unfold Apart at hap
      omega_only [e1, e2, hap, hi, hmod]
  have hca : pairAt st1.data.dmem (ptrAt st.data.dmem (at' M 56)) (lenAt st1.data.dmem (at' M 56)) =
      (memOf st.data.dmem M).chains := by
    rw [len_eq hh (o := 56) (by decide)]
    funext i
    exact pairAt_congr (vec_agree hI.chains hf1 fun q hq hcq =>
      mb_disj hI (i := x / 65536) (j := lenAt st.data.dmem M + 2) (by omega) (mb_pg hlt) (mb_ch _ M)
        (by rw [hP]; exact hinP q hcq) hq) i
  have hea : pairAt st1.data.dmem (ptrAt st.data.dmem (at' M 80)) (lenAt st1.data.dmem (at' M 80)) =
      (memOf st.data.dmem M).edges := by
    rw [len_eq hh (o := 80) (by decide)]
    funext i
    exact pairAt_congr (vec_agree hI.edges hf1 fun q hq hcq =>
      mb_disj hI (i := x / 65536) (j := lenAt st.data.dmem M + 3) (by omega) (mb_pg hlt) (mb_ed _ M)
        (by rw [hP]; exact hinP q hcq) hq) i
  have hmem : memOf st1.data.dmem M = lkA (tm mw0 a2 a3 j) x := by
    rw [hW.dec, hcw, hca, hea, len_eq hh (o := 56) (by decide), len_eq hh (o := 80) (by decide), lkA_eq h0,
      ← hdec]
    rfl
  have hs1 := hs.sp
  have e1 := f8_nat hs
  have e2 := fr_nat hs
  have hFn := fr_nw hs
  have hfr : ∀ o n, o + n ≤ 1744 → Agree st.data.dmem st1.data.dmem (at' (Fr m) o) n := fun o n hon i hi =>
    hf1 _ fun hq => by
      have e3 := hqP _ hq
      have e4 : (at' (Fr m) o + BitVec.ofNat 64 i).toNat = (Fr m).toNat + o + i := by
        unfold at'
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
        omega
      have cF' := cF
      unfold Apart at cF'
      omega
  have hrsp1 : rspOf st1.data = rspOf st.data :=
    ((reg_of hm1 g5).trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm
  have hkp : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => keeps_reg hm1 g9 hq
  refine .done _ ⟨hpc1, ?_, ?_, ?_, ?_, ?_, hX.tg⟩
  · rw [hx]
    rw [← hMd] at hW hmem
    exact lk_wr kk hW hmem hm1.df hrsp1 (fun o ho => hfr o 8 (by
      simp only [lkW, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) (hfr 60 4 (by decide)) (hfr 80 16 (by decide))
      (by rw [reg, reg, hkp .r14 (by simp)])
  · rw [reg, hkp .rbp (by simp)]; exact hX.rbp
  · rw [reg, hkp .rbx (by simp)]; exact hX.rbx
  · rw [reg, hkp .r12 (by simp)]; exact hX.r12
  · rw [reg, hkp .r15 (by simp)]; exact hX.r15

end

end X86.Pilot.ExecScalarsLink
