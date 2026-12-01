module

public import X86.Pilot.SweepFCKit
public meta import X86.Code.F.Cpu_finish_claims_232c408a
public meta import X86.Sym

/-!
# `cpu::finish_claims`: the bus claims' loop

`busCall`: from the head at claim `j` (`At31`), `w31` (the bound `n_vars ≤ bus.point.len`, a trap the precondition
excludes) and `push_claim(claims, l, col, &bus.point[..n_vars])`, to `At41`; `busNext`: `w41` to the head at `j + 1`
or table 0's head.
-/

namespace X86.Pilot.SweepFC

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ColKappa
  X86.Pilot.SweepFCWalks X86.Code.F.Cpu_finish_claims_232c408a

@[expose] public section

variable [AllocModel] [XHostV]

/-- Back from the push of claim `j`. -/
structure At41 (k : Nat) (m0 : MachineData) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 41)
  rsp : rspOf st.data = B m0 + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = BitVec.ofNat 64 (16 * j)
  rbp : reg st.data .rbp = bcOf m0
  r12 : reg st.data .r12 = lOf m0
  r13 : reg st.data .r13 = BitVec.ofNat 64 (16 * bnOf m0)
  r14 : reg st.data .r14 = plOf m0
  r15 : reg st.data .r15 = plW m0
  lt : j < bnOf m0
  cf : CallFrame m0 (B m0) (wsC m0) st.data
  wt : WordsAt st.data.dmem (B m0) (wsT m0 ++ wsB m0)
  mem : ∃ ps : List (CE × BitVec 64), ps.map Prod.fst = busL m0 (j + 1) ∧ Mem m0 ps st.data.dmem

/-- The bus loop's environment: the frame, claim `j`. -/
abbrev E31 (k : Nat) (m0 : MachineData) (j : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(B m0, 192), (bcOf m0 + BitVec.ofNat 64 (16 * j), 16)] (fun _ => 0)
    (Host.addrOf (k + 41)).toBitVec

/-- **A bus claim's push.** -/
theorem busCall {k : Nat} (hp : Placed code k) (hspec : Spec (Labels.label pcL) PushClaim.Pre PostQ)
    {m0 : MachineData} (hpre : Pre m0) {j : Nat} {st : MachineState} (hA : At31 k m0 j st) :
    Eventually (stepX) (At41 k m0 j) st := by
  obtain ⟨hW, hB, h0, w0, wG, b0⟩ := geo hpre
  obtain ⟨fM, fN, fG⟩ := frame_ok hpre
  obtain ⟨ps, hps, hM⟩ := hA.mem
  have hk := hA.cf.kept
  have hlt := hA.lt
  have cN := hpre.cN
  have cW := hpre.cW
  unfold NoWrap at cN
  unfold Apart at cW
  have ej : (bcOf m0 + BitVec.ofNat 64 (16 * j)).toNat = (bcOf m0).toNat + 16 * j := toNat_add_ofNat _ _ (by omega)
  have eM : Mapped st.data.dmem (bcOf m0 + BitVec.ofNat 64 (16 * j)) 16 := (hpre.cM.of_kept hk).shift (by omega)
  have eN : NoWrap (bcOf m0 + BitVec.ofNat 64 (16 * j)) 16 := hpre.cN.shift (by omega) (by decide)
  have eN' := eN
  unfold NoWrap at eN'
  have hwf : (E31 k m0 j st.data).WF := by
    env_with [⟨fM.of_kept hk, fN⟩, ⟨eM, eN⟩] [ej, cW, cN, hW, hB, h0, w0, hlt]
  have hrsp := hA.rsp
  have hrbp : st.data.regs.get64 .rbp = bcOf m0 := hA.rbp
  have hrbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (16 * j) := hA.rbx
  have hm : Match (E31 k m0 j st.data) S31 st.data := by
    match_with using [S31] [hrsp, hrbp, hrbx] []
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (st.data.regs.get64 .rbx) = _
    rw [Env.base_eq (show (E31 k m0 j st.data).regions[1]? = some (bcOf m0 + BitVec.ofNat 64 (16 * j), 16) from rfl),
      hrbp, hrbx, show BitVec.ofInt 64 0 = 0 from rfl]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact (BitVec.add_zero _).symm
  -- the words the walk reads
  have hwB := hA.wt
  have hl80 : (E31 k m0 j st.data).load 0 80 8 = bplW m0 := by
    rw [load_eq (r := 0) rfl (fM.of_kept hk) (by decide)]
    exact hwB (80, bplW m0) (by simp [wsT, wsB])
  have hl72 : (E31 k m0 j st.data).load 0 72 8 = bpOf m0 := by
    rw [load_eq (r := 0) rfl (fM.of_kept hk) (by decide)]
    exact hwB (72, bpOf m0) (by simp [wsT, wsB])
  have hcin : ∀ o, o + 8 ≤ 16 * bnOf m0 → word st.data.dmem (bcOf m0 + BitVec.ofNat 64 o) =
      word m0.dmem (bcOf m0 + BitVec.ofNat 64 o) := fun o ho => in_word hpre hM hpre.cM hpre.cN hpre.cW hpre.cG ho
  have hl0 : (E31 k m0 j st.data).load 1 0 8 = colJ m0 j := by
    rw [load_eq (r := 1) rfl eM (by decide), BitVec.add_zero]
    exact hcin _ (by omega)
  have hl8 : (E31 k m0 j st.data).load 1 8 8 = nWJ m0 j := by
    rw [load_eq (r := 1) rfl eM (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hcin _ (by omega)
  have hle := hpre.cLe j hlt
  have p16 := hpre.p16
  ok_split w31_ok with a1 a2 a3
  walk_open hp w31 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- the bound holds
    exfalso
    have h := hc1.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [show (E31 k m0 j st.data).load 1 8 8 = _ from hl8, show (E31 k m0 j st.data).load 0 80 8 = _ from hl80] at h
    obtain ⟨h1, h2⟩ := h
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, beq_eq_false_iff_ne, ne_eq] at h1 h2
    have : (nWJ m0 j).toNat ≤ (bplW m0).toNat := hle
    exact h2 (BitVec.eq_of_toNat_eq (by omega))
  · simp only [callOk, Bool.and_eq_true, beq_iff_eq] at a1
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩ := a1
    obtain ⟨hcf1, hM1, hwt1⟩ := callWalk hpre (rfl : [(B m0, 192), (bcOf m0 + BitVec.ofNat 64 (16 * j), 16)][0]? = _)
      hm1 hwf c9 hA.cf hM hA.wt (by simp [wordsAvoid, wsT, wsB])
    have hdi : reg st1.data .rdi = hv m0 := (hm1.regs .rdi _ c1).trans (eval_ptr rfl 24)
    have hsi : reg st1.data .rsi = plOf m0 := (hm1.regs .rsi _ c2).trans hA.r14
    have hdx : reg st1.data .rdx = plW m0 := (hm1.regs .rdx _ c3).trans hA.r15
    have hcx : reg st1.data .rcx = colJ m0 j := (hm1.regs .rcx _ c4).trans hl0
    have h8 : reg st1.data .r8 = bpOf m0 := (hm1.regs .r8 _ c5).trans hl72
    have h9 : reg st1.data .r9 = nWJ m0 j := (hm1.regs .r9 _ c6).trans hl8
    have hsp : rspOf st1.data = B m0 := (hm1.regs .rsp _ c7).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
    have hn : (reg st1.data .r9).toNat = nJ m0 j := by rw [h9]; rfl
    have hlen : ps.length ≤ 2 ^ 41 := by
      have := congrArg List.length hps
      rw [List.length_map, busL_len] at this
      have := hpre.bn
      omega
    have pM := hpre.pM
    refine pushStep hspec hpre hcf1 hM1 hpc1 hsp hdi hsi hdx hlen
      (by rw [hcx]; exact hpre.cInb j hlt) (by rw [h8, hn]; exact (pM.of_kept hcf1.kept).mono (by omega))
      (by rw [h8, hn]; exact hpre.pN.mono (by omega)) (by rw [h8, hn]; exact hpre.pW.mono (by omega) (Nat.le_refl _))
      (by rw [h8, hn]; exact hpre.pG.mono (by omega) (Nat.le_refl _)) (by rw [hn]; omega)
      fun st2 q hpc2 hsp2 hcf2 hM2 hcs hZ _ _ _ => ?_
    have hcs' : ∀ r, calleeSaved r = true → reg st2.data r = reg st.data r := fun r hr =>
      (hcs r hr).trans (reg_cs hm1 a2 hr)
    have hce : ceOf m0 st1.data = busC m0 j := by
      unfold ceOf busC
      rw [hcx, h9, h8, show (nWJ m0 j).toNat = nJ m0 j from rfl,
        in_bytes hpre hM1 hpre.pM hpre.pN hpre.pW hpre.pG (by omega)]
    rw [hce] at hM2
    exact .done _ ⟨hpc2, hsp2, (hcs' .rbx rfl).trans hA.rbx, (hcs' .rbp rfl).trans hA.rbp,
      (hcs' .r12 rfl).trans hA.r12, (hcs' .r13 rfl).trans hA.r13, (hcs' .r14 rfl).trans hA.r14,
      (hcs' .r15 rfl).trans hA.r15, hlt, hcf2, words_push hpre hcf1.kept hM1 hZ hwt1 (by simp [wsT, wsB]),
      ⟨_, by rw [List.map_append, hps, busL_succ]; rfl, hM2⟩⟩

omit [AllocModel] [XHostV] in
/-- The bus loop's end test `16 N = 16 + 16 j`. -/
theorem endTest [Labels] {E : Env} {a b : Nat} (h1 : E.regs .r13 = BitVec.ofNat 64 a)
    (h2 : E.regs .rbx = BitVec.ofNat 64 b) (ha : a < 2 ^ 64) (hb : b + 16 < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.reg .r13) (.bin .add .W64 (.lit 16) (.reg .rbx))).eval E = decide (a = b + 16) := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, h1, h2]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show 16 < 2 ^ 64 by decide),
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 16 + b < 2 ^ 64 by omega)]
  omega

/-- **The bus loop's increment**: the head at `j + 1`, or table 0's head after the last claim. -/
theorem busNext {k : Nat} (hp : Placed code k) {m0 : MachineData} (hpre : Pre m0) {j : Nat} {st : MachineState}
    (hA : At41 k m0 j st) : Eventually (stepX) (fun st' => At31 k m0 (j + 1) st' ∨ At50 k m0 0 st') st := by
  obtain ⟨fM, fN, fG⟩ := frame_ok hpre
  have hk := hA.cf.kept
  have hwf : (Env.ofMachine st.data [(B m0, 192)] (fun _ => 0) 0).WF := by
    env_with [⟨fM.of_kept hk, fN⟩] []
  have hrsp := hA.rsp
  have hm : Match (Env.ofMachine st.data [(B m0, 192)] (fun _ => 0) 0) S41 st.data := by
    match_with using [S41] [hrsp] []
  have hbn := hpre.bn
  have hlt := hA.lt
  have hr13 : (Env.ofMachine st.data [(B m0, 192)] (fun _ => 0) 0).regs .r13 = BitVec.ofNat 64 (16 * bnOf m0) :=
    hA.r13
  have hrbx : (Env.ofMachine st.data [(B m0, 192)] (fun _ => 0) 0).regs .rbx = BitVec.ofNat 64 (16 * j) := hA.rbx
  have het := endTest hr13 hrbx (by omega) (by omega)
  ok_split w41_ok with a1 a2 a3 a4 a5 b1 b2 b3 b4
  walk_open hp w41 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · have he : bnOf m0 = j + 1 := by
      have h : (SBool.cmp .eq .W64 (.reg .r13) (.bin .add .W64 (.lit 16) (.reg .rbx))).eval
        (Env.ofMachine st.data [(B m0, 192)] (fun _ => 0) 0) = true := hc1.1
      rw [het] at h
      have := of_decide_eq_true h
      omega
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a5
    have hcf : CallFrame m0 (B m0) (wsC m0) st1.data := ⟨by rw [hd]; exact hA.cf.words, hm1.df.trans hA.cf.df,
      by rw [hd]; exact hk⟩
    obtain ⟨ps, hps, hM⟩ := hA.mem
    refine .done _ (.inr ⟨hpc1, (hm1.regs .rsp _ a3).trans (eval_ptr rfl 8),
      (reg_all hm1 a4 (q := .r12) (by simp)).trans hA.r12, hm1.regs .r13 _ a2,
      (reg_all hm1 a4 (q := .r14) (by simp)).trans hA.r14, (reg_all hm1 a4 (q := .r15) (by simp)).trans hA.r15,
      by decide, hcf, by rw [hd]; exact WordsAt.sub hA.wt fun p hp => List.mem_append_left _ hp,
      ⟨ps, by rw [hps, he]; simp [tabL], by rw [hd]; exact hM⟩⟩)
  · have hne : bnOf m0 ≠ j + 1 := by
      have h : (SBool.cmp .eq .W64 (.reg .r13) (.bin .add .W64 (.lit 16) (.reg .rbx))).eval
        (Env.ofMachine st.data [(B m0, 192)] (fun _ => 0) 0) = false := hc1.1
      rw [het] at h
      have := of_decide_eq_false h
      omega
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf b4
    have hcf : CallFrame m0 (B m0) (wsC m0) st1.data := ⟨by rw [hd]; exact hA.cf.words, hm1.df.trans hA.cf.df,
      by rw [hd]; exact hk⟩
    have hrbx' : reg st1.data .rbx = BitVec.ofNat 64 (16 * (j + 1)) := by
      rw [show reg st1.data .rbx = _ from hm1.regs .rbx _ b1]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .rbx) = _
      rw [show st.data.regs.get64 .rbx = _ from hA.rbx]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
      omega
    refine .done _ (.inl ⟨hpc1, (hm1.regs .rsp _ b2).trans (eval_ptr rfl 8), hrbx',
      (reg_all hm1 b3 (q := .rbp) (by simp)).trans hA.rbp, (reg_all hm1 b3 (q := .r12) (by simp)).trans hA.r12,
      (reg_all hm1 b3 (q := .r13) (by simp)).trans hA.r13, (reg_all hm1 b3 (q := .r14) (by simp)).trans hA.r14,
      (reg_all hm1 b3 (q := .r15) (by simp)).trans hA.r15, by omega, hcf, by rw [hd]; exact hA.wt,
      by rw [hd]; exact hA.mem⟩)

end

end X86.Pilot.SweepFC
