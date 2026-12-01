module

public import X86.Pilot.CellsTask
public import X86.Cfg.SpecWKit
public import X86.Cfg.SpecWBlock

/-!
# `layout::build`'s memory columns' pool task (`New_call_16`), every step's writes confined: the walks to the chunk

The pilot's steps over `wstep (Wt m)`, `Wt m` what its `Post` frames: the three buffers and the frame below the
return address. A walk writing the frame covers by `covB`, the column's three words by `covJ2`; the others write
nothing. Continued in `SpecWCells2` (the chunk head, a column's page) and `SpecWCells3` (a column's words, the task).
-/

namespace X86.Pilot.CellsTask

open X86.Sym X86.Code.F.New_call_f0940e8a

@[expose] public section

theorem wA_w : allWithin (run code jumps [18] 0 SA) [(0, 0, 184)] = true := by decide +kernel
theorem wO_w : allWithin (run code jumps [] 18 SO) [(0, 0, 184)] = true := by decide +kernel
theorem wP_w : allWithin (run code jumps [35, 120] 26 SP) [(0, 0, 184)] = true := by decide +kernel
theorem wJ0_w : allWithin (run code jumps [92, 101] 85 SJ0) [] = true := by decide +kernel
theorem wJ1_w : allWithin (run code jumps [101] 92 SJ1) [] = true := by decide +kernel
theorem wJ2_w : allWithin (run code jumps [85, 115] 101 SJ2) [(3, 0, 8), (4, 0, 8), (5, 0, 8)] =
    true := by decide +kernel
theorem wF_w : allWithin (run code jumps [35, 120] 115 (init [] [])) [] = true := by decide +kernel
theorem wT_w : allWithin (run code jumps [18] 120 SE) [] = true := by decide +kernel

/-- A chunk head leaf's writes. -/
theorem cww {lf : Leaf} (h : cLeafOk lf = true) : writesWithin lf.S [(0, 64, 136)] = true := by
  simp only [cLeafOk, Bool.and_eq_true] at h
  exact h.1.1.2

section
variable [XHostV]

/-- What every step of the task may write: the three buffers, the frame below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := Frm m

/-- **Writes in the frame below the return address**, region 0 at `B m`. -/
theorem covB {m : MachineData} (hpre : Pre m) {env : Env} (hb : env.regions[0]? = some (B m, 192))
    {lim : List (Nat × Nat × Nat)} (hl : lim.all (fun p => p.1 == 0 && decide (p.2.2 ≤ 184)) = true) :
    ∀ p ∈ lim, ∀ b sz, env.regions[p.1]? = some (b, sz) → ∀ a : BitVec 64, b.toNat + p.2.1 ≤ a.toNat →
      a.toNat < b.toNat + p.2.2 → Wt m a := by
  intro p hp b sz hb' a h1 h2
  have hp' := List.all_eq_true.mp hl p hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp'
  obtain ⟨hr, hhi⟩ := hp'
  rw [hr, hb, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  have hk := (fixMN hpre (i := 0) (by decide)).2
  change NoWrap (B m) 192 at hk
  unfold NoWrap at hk
  exact .inr (.inr (.inr (inRange_of_nat (by omega) (by omega) (by omega))))

/-- **A column's three words**, regions 3 to 5. -/
theorem covJ2 {m : MachineData} (hpre : Pre m) {i c j : Nat} (hv : Vld m i c j) {env : Env}
    (h3 : env.regions[3]? = some (cptr m 0 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j), 8))
    (h4 : env.regions[4]? = some (cptr m 1 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j), 8))
    (h5 : env.regions[5]? = some (cptr m 2 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j), 8)) :
    ∀ p ∈ [(3, 0, 8), (4, 0, 8), (5, 0, 8)], ∀ b sz, env.regions[p.1]? = some (b, sz) → ∀ a : BitVec 64,
      b.toNat + p.2.1 ≤ a.toNat → a.toNat < b.toNat + p.2.2 → Wt m a := by
  intro p hp b sz hb a h1 h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · rw [h3, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inl (eIn hpre hv (by decide) ((inRange_iff (eF hpre hv (k := 0) (by decide)).2).mpr ⟨by omega, by omega⟩))
  · rw [h4, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inr (.inl (eIn hpre hv (by decide)
      ((inRange_iff (eF hpre hv (k := 1) (by decide)).2).mpr ⟨by omega, by omega⟩)))
  · rw [h5, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inr (.inr (.inl (eIn hpre hv (by decide)
      ((inRange_iff (eF hpre hv (k := 2) (by decide)).2).mpr ⟨by omega, by omega⟩))))

/-- **The entry**: an empty range returns; else the task head at `s`. -/
theorem entryW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (wstep (Wt m)) (fun st => Ret m st ∨ T k m (sOf m) st) ⟨m, Host.addrOf k⟩ := by
  have hF := ff hpre
  have k0 := hF.kB.2
  unfold NoWrap at k0
  let E := Env.ofMachine m [(B m, 192), (clOf m, 32)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hF.kB.1, hF.kB.2⟩, ⟨hF.kC.1, hF.kC.2⟩, trivial⟩ (by simp [E, hF.bC])
  have hm : Match E SA m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 184).trans (b_add m)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hl1 : ∀ o, o + 8 ≤ 32 → E.load 1 o 8 = word m.dmem (clOf m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 1) rfl hF.kC.1 ho
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp0, hcs0⟩, hww0⟩, hr0⟩, hrg⟩, h16⟩, h24⟩, h32⟩, h40⟩, hpush⟩, hww1⟩, hr1⟩ := hok
  simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg
  obtain ⟨hax, hsp1⟩ := hrg
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  refine walk_thenW hp wA hwf (by walk_ret) (allWithin_cov wA wA_w (covB hpre rfl (by decide))) rfl hm ⟨fun st' ⟨hm',
    hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hes := (hcond _ hc.1).mp rfl
    have hf := hm'.sameOutside_range hwf hww0 (r := 0) (sz := 192) (lo := 40) (hi := 184) rfl
      (hF.kB.2.mono (by decide)) (by decide)
    refine ⟨?_, ?_, fun i c j hv => absurd hv.2.1 (by have := hv.1; omega), hf.mono fun p h => .inr (.inr (.inr
      (h.widen (by decide) (hF.kB.2.mono (by decide)) (by decide)))), hm'.calleeSaved hcs0, hm'.kept hwf, hm'.df⟩
    · rw [hpc', show (Sym.load 0 184 8).eval E = E.load 0 184 8 from rfl, load_eq (r := 0) rfl hF.kB.1 (by decide),
        b_add]
      rfl
    · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp0]
      refine (eval_ptr (env := E) (sz := 192) rfl 192).trans ?_
      rw [← b_add m, BitVec.add_assoc, ← BitVec.ofNat_add]
  · have hlt : sOf m < eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hw0 : ∀ o, o + 8 ≤ 192 → word st'.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym wA.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 192) (by rw [hr1]; rfl) rfl ho
    have hf := hm'.sameOutside_range hwf hww1 (r := 0) (sz := 192) (lo := 16) (hi := 184) rfl
      (hF.kB.2.mono (by decide)) (by decide)
    refine ⟨hpc', Nat.le_refl _, hlt, (hm'.regs .rax _ hax).trans (BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (m.regs.get64 .rsi).isLt).symm)),
      (hm'.regs .rsp _ hsp1).trans (eval_ptr rfl 16),
      ⟨?_, ?_, ?_, ?_, fun p hp => ?_, ?_, hm'.kept hwf, hm'.df, hf.mono fun q h => .inr (.inr (.inr
        (h.widen (by decide) (hF.kB.2.mono (by decide)) (by decide))))⟩, done0⟩
    · rw [hw0 16 (by decide), h16]; exact hl1 24 (by decide)
    · rw [hw0 24 (by decide), h24]; exact hl1 16 (by decide)
    · rw [hw0 32 (by decide), h32]; exact hl1 8 (by decide)
    · rw [hw0 40 (by decide), h40]; rfl
    · have hb : p.2 + 8 ≤ 192 := by
        simp only [pushL, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hw0 _ hb, beq_iff_eq.mp (List.all_eq_true.mp hpush p hp)]
      rfl
    · rw [hf.word fun j hj => by range_omega, b_add]
      rfl

/-! ## The task head and back from `block` -/

/-- **The task head**: `block`'s arguments, the call. -/
theorem toBlkW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : T k m i st) : Eventually (wstep (Wt m)) (AtBlk k m i) st := by
  have hF := ff hpre
  have hkd := hH.fix.kept
  have k0 := hF.kB.2
  let E := Env.ofMachine st.data [(B m, 192), (nPOf m, 8), (bPOf m, 8)] (fun _ => 0) (Host.addrOf (k + 26)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hF.kB.1.of_kept hkd, hF.kB.2⟩, ⟨hF.kN.1.of_kept hkd, hF.kN.2⟩,
    ⟨hF.kBP.1.of_kept hkd, hF.kBP.2⟩, trivial⟩ (by simp [E, hF.bN, hF.bBP, hF.nBP])
  have hl0 : ∀ o, o + 8 ≤ 192 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl (hF.kB.1.of_kept hkd) ho
  have hm : Match E SO st.data := by
    have h0 : Match E (init [192, 8, 8] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlias ?_
    · show E.load 0 32 8 = E.base 1 + BitVec.ofInt 64 0
      rw [hl0 32 (by decide), hH.fix.s32, Env.base_eq (b := nPOf m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
    · show E.load 0 24 8 = E.base 2 + BitVec.ofInt 64 0
      rw [hl0 24 (by decide), hH.fix.s24, Env.base_eq (b := bPOf m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
  have hok := wO_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hrg, h48⟩, hww⟩, hr⟩ := hok
  simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg
  obtain ⟨hdi, hsi, hdx, hsp⟩ := hrg
  refine walk_thenW hp wO hwf (by walk_ret) (allWithin_cov wO wO_w (covB hpre rfl (by decide))) hH.pc hm ⟨fun st' ⟨hm',
    _, hpc'⟩ => .done _ ?_, trivial⟩
  have hpc'' : st'.pc = Labels.label blkL ∧ retOf st'.data = Host.addrOf (k + 26) := hpc'
  have hf : SameOutside st.data.dmem st'.data.dmem (SW m) :=
    (hm'.sameOutside_within hwf hww).mono (inSW (by decide) rfl k0)
  have hn := keepI hpre hH.fix (i := 2) (by decide) (by decide) (o := 0) (Nat.le_refl _)
  have hb := keepI hpre hH.fix (i := 3) (by decide) (by decide) (o := 0) (Nat.le_refl _)
  simp only [fixL, List.getElem_cons_succ, List.getElem_cons_zero, BitVec.add_zero] at hn hb
  refine ⟨hpc''.1, hpc''.2, hH.ge, hH.lt, (hm'.regs .rdi _ hdi).trans hH.rax,
    (hm'.regs .rsi _ hsi).trans ((load_eq (r := 1) rfl (hF.kN.1.of_kept hkd) (by decide)).trans
      (by rw [BitVec.add_zero]; exact hn)),
    (hm'.regs .rdx _ hdx).trans ((load_eq (r := 2) rfl (hF.kBP.1.of_kept hkd) (by decide)).trans
      (by rw [BitVec.add_zero]; exact hb)),
    (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 8), ?_, fix_sw hpre hH.fix hf (hm'.kept hwf) hm'.df,
    done_sw hpre hf hH.done⟩
  rw [hm'.word hwf (r := 0) (sz := 192) (by rw [hr]; rfl) rfl (by decide), h48]
  exact hH.rax

/-- **Back from `block`**: an empty block ends the task, else the chunk head at its first chunk. -/
theorem postBlkW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : A26 k m i st) :
    Eventually (wstep (Wt m)) (fun st' => C k m i (loOf m i).toNat st' ∨ E120 k m i st') st := by
  have hF := ff hpre
  have hkd := hH.fix.kept
  have k0 := hF.kB.2
  let E := Env.ofMachine st.data [(B m, 192), (pOf m, 16)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hF.kB.1.of_kept hkd, hF.kB.2⟩, ⟨hF.kP.1.of_kept hkd, hF.kP.2⟩, trivial⟩
    (by simp [E, hF.bP])
  have hm : Match E SP st.data := by
    have h0 : Match E (init [192, 16] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show E.load 0 16 8 = E.base 1 + BitVec.ofInt 64 0
    rw [load_eq (r := 0) rfl (hF.kB.1.of_kept hkd) (by decide), hH.fix.s16, Env.base_eq (b := pOf m) (n := 16) rfl]
    exact (BitVec.add_zero _).symm
  have hok := wP_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hk0, hsp0⟩, hm0⟩, hk1⟩, hrg⟩, h56⟩, hww⟩, hr⟩ := hok
  simp only [keepR, regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hk0 hk1 hrg
  have hc : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rax) (.reg .rdx))).eval E = b →
      (b = true ↔ (hiOf m i).toNat ≤ (loOf m i).toNat) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb, show (Sym.reg .rax).eval E = _ from hH.rax, show (Sym.reg .rdx).eval E = _ from hH.rdx]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
  have hlo : BitVec.ofNat 64 (loOf m i).toNat = loOf m i :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (loOf m i).isLt])
  refine walk_thenW hp wP hwf (by walk_ret) (allWithin_cov wP wP_w (covB hpre rfl (by decide))) hH.pc hm ⟨fun st' ⟨hm',
    hc', hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have he := (hc _ hc'.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm0
    exact ⟨hpc', hH.ge, hH.lt, (hm'.regs .rsp _ hsp0).trans (eval_ptr rfl 16), by rw [hd]; exact hH.s48,
      fix_eq hH.fix hd hm'.df, by rw [hd]; exact done_empty hH.done he⟩
  · have hlt : (loOf m i).toNat < (hiOf m i).toNat := by
      have := hc _ hc'.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hf : SameOutside st.data.dmem st'.data.dmem (SW m) :=
      (hm'.sameOutside_within hwf hww).mono (inSW (by decide) rfl k0)
    have hcp := keepI hpre hH.fix (i := 4) (by decide) (by decide) (o := 8) (Nat.le_refl _)
    have hdb := keepI hpre hH.fix (i := 4) (by decide) (by decide) (o := 0) (by decide : 0 + 8 ≤ 16)
    simp only [fixL, List.getElem_cons_succ, List.getElem_cons_zero, BitVec.add_zero] at hcp hdb
    obtain ⟨hax, hdx⟩ := hk1
    obtain ⟨hsi, hdi, hsp⟩ := hrg
    refine ⟨hpc', hH.ge, hH.lt, Nat.le_refl _, hlt, ⟨(hm'.regs .rax _ hax).trans (hH.rax.trans hlo.symm),
      (hm'.regs .rdx _ hdx).trans hH.rdx, ?_, (hm'.regs .rsi _ hsi).trans
        ((load_eq (r := 1) rfl (hF.kP.1.of_kept hkd) (by decide)).trans hcp),
      (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 16), ?_, ?_⟩, fix_sw hpre hH.fix hf (hm'.kept hwf) hm'.df,
      done_sw hpre hf (done_lo hH.done)⟩
    · rw [hm'.regs .rdi _ hdi]
      show BinOp.apply .shl .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 12) = _
      rw [hH.rax, ← hlo]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show shiftCount .W64 (BitVec.ofNat 64 12) = 12 from rfl]
      simp only [hlo]
    · have hf56 := hm'.sameOutside_range hwf hww (r := 0) (sz := 192) (lo := 56) (hi := 64) rfl
        (k0.mono (by decide)) (by decide)
      have k1 := k0
      unfold NoWrap at k1
      rw [hf56.word fun j hj => by range_omega]
      exact hH.s48
    · rw [hm'.word hwf (r := 0) (sz := 192) (by rw [hr]; rfl) rfl (by decide), h56]
      exact (load_eq (r := 1) rfl (hF.kP.1.of_kept hkd) (by decide)).trans (by rw [BitVec.add_zero]; exact hdb)

/-! ## The chunkW's and the task's ends -/

/-- **The chunk's end**: the next chunk, or the task's end. -/
theorem chunkEndW {k : Nat} (hp : Placed code k) {m : MachineData} {i c : Nat} (st : MachineState)
    (hH : E115 k m i c st) :
    Eventually (wstep (Wt m)) (fun st' => C k m i (c + 1) st' ∨ E120 k m i st') st := by
  have hhi := hH.hi
  have hlo := hH.lo
  have h64 : c + 1 < 2 ^ 64 := by have := (hiOf m i).isLt; omega
  let E := Env.ofMachine st.data [] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of trivial List.Pairwise.nil
  have hm : Match E (init [] []) st.data := match_ofMachine trivial trivial trivial trivial trivial
  have hok := wF_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hrg, hkp⟩, hm0⟩ := hok
  simp only [keepR, regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg hkp
  obtain ⟨hax, hdi⟩ := hrg
  obtain ⟨hdx, hsi, hsp⟩ := hkp
  have hax' : BinOp.apply .add .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (c + 1) := by
    rw [hH.regs.rax]
    simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .rax) (.lit 1)) (.reg .rdx))).eval E =
      b → (b = true ↔ c + 1 ≠ (hiOf m i).toNat) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64] at hb
    rw [← hb, show (Sym.bin .add .W64 (.reg .rax) (.lit 1)).eval E = _ from hax',
      show (Sym.reg .rdx).eval E = _ from hH.regs.rdx, bv_beq_ofNat h64]
    simp
  refine walk_thenW hp wF hwf (by walk_ret) (allWithin_cov wF wF_w nofun) hH.pc hm ⟨fun st' ⟨hm', hc,
    hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hn := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm0
    refine ⟨hpc', hH.ge, hH.lt, by omega, by omega, ⟨(hm'.regs .rax _ hax).trans hax',
      (hm'.regs .rdx _ hdx).trans hH.regs.rdx, ?_, (hm'.regs .rsi _ hsi).trans hH.regs.rsi,
      (hm'.regs .rsp _ hsp).trans hH.regs.rsp, by rw [hd]; exact hH.regs.s48, by rw [hd]; exact hH.regs.s56⟩,
      fix_eq hH.fix hd hm'.df, by rw [hd]; exact hH.done⟩
    rw [hm'.regs .rdi _ hdi]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 4096) (st.data.regs.get64 .rdi) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hH.regs.rdi, BitVec.add_comm, shl12]
  · have hn : c + 1 = (hiOf m i).toNat := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm0
    exact ⟨hpc', hH.ge, hH.lt, (hm'.regs .rsp _ hsp).trans hH.regs.rsp, by rw [hd]; exact hH.regs.s48,
      fix_eq hH.fix hd hm'.df, by rw [hd]; exact done_last hH.done hn⟩

/-- **The task's end**: the next task, or the return. -/
theorem taskEndW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : E120 k m i st) :
    Eventually (wstep (Wt m)) (fun st' => T k m (i + 1) st' ∨ Ret m st') st := by
  have hF := ff hpre
  have hkd := hH.fix.kept
  have hlt := hH.lt
  have he : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  let E := Env.ofMachine st.data [(B m, 192)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hF.kB.1.of_kept hkd, hF.kB.2⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SE st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  have hl0 : ∀ o, o + 8 ≤ 192 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl (hF.kB.1.of_kept hkd) ho
  have hok := wT_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hrg, hm0⟩, hsp1⟩, hpush⟩, hm1⟩ := hok
  simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg
  obtain ⟨hax, hsp0⟩ := hrg
  have hax' : BinOp.apply .add .W64 (E.load 0 48 8) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (i + 1) := by
    rw [hl0 48 (by decide), hH.s48]
    simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.load 0 48 8) (.lit 1))
      (.load 0 40 8))).eval E = b → (b = true ↔ i + 1 ≠ eOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64] at hb
    rw [← hb, show (Sym.bin .add .W64 (.load 0 48 8) (.lit 1)).eval E = _ from hax',
      show (Sym.load 0 40 8).eval E = E.load 0 40 8 from rfl, hl0 40 (by decide), hH.fix.s40,
      bv_beq_ofNat (by omega)]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, ne_eq]
    rfl
  refine walk_thenW hp wT hwf (by walk_ret) (allWithin_cov wT wT_w nofun) hH.pc hm ⟨fun st' ⟨hm', hc,
    hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hn := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm0
    exact ⟨hpc', by have := hH.ge; omega, by omega, (hm'.regs .rax _ hax).trans hax',
      (hm'.regs .rsp _ hsp0).trans (eval_ptr rfl 16), fix_eq hH.fix hd hm'.df, by rw [hd]; exact hH.done⟩
  · have hn : i + 1 = eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm1
    refine ⟨?_, ?_, ⟨fun i' c' j' hv => ?_, by rw [hd]; exact hH.fix.fr, ⟨fun r hr => ?_, by rw [hd]; exact hkd,
      hm'.df.trans hH.fix.df⟩⟩⟩
    · rw [hpc', show (Sym.load 0 184 8).eval E = E.load 0 184 8 from rfl, hl0 184 (by decide), hH.fix.retS]
      rfl
    · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp1]
      refine (eval_ptr (env := E) (sz := 192) rfl 192).trans ?_
      rw [← b_add m, BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [hd]
      exact hH.done i' c' j' hv (.inl (by have := hv.2.1; omega))
    · have hmem : ∃ o, (r, o) ∈ pushL := by cases r <;> simp_all [calleeSaved, pushL]
      obtain ⟨o, ho⟩ := hmem
      have hob : o + 8 ≤ 192 := by
        simp only [pushL, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ho
        rcases ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
      rw [hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hpush _ ho)),
        show (Sym.load 0 o 8).eval E = E.load 0 o 8 from rfl, hl0 o hob]
      exact hH.fix.push _ ho

/-! ## The chunkW head's templates -/

end

end

end X86.Pilot.CellsTask
