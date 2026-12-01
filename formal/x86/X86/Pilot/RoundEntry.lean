module

public import X86.Pilot.RoundKit
public meta import X86.Code.F.Round_2cec2052
public meta import X86.Sym

/-!
# `Sumcheck::round`: the prologue, the tag test, `F128::inv`

The prologue and the tag test (`wA`, `Pr` after it); `None`: `r.inv()` (`wN`, `Hi` back from it); `Some`: the
coefficients written and the call to `add_round_poly` reached (`wS`, `Arp`).
-/

namespace X86.Pilot.Round

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.RoundWalks
  X86.Code.F.Round_2cec2052
open X86.Pilot.AddScalar (keep_of inRange_le)

@[expose] public section

theorem eval_xor [Labels] (E : Env) (a b : Sym) : (xorS a b).eval E = a.eval E ^^^ b.eval E := by
  simp only [xorS, Sym.eval, BinOp.apply, low_W64, ext_W64]

/-- The tag test. -/
theorem tag_eval [Labels] {E : Env} {m : MachineData} (h : E.load 1 0 4 = wordN m.dmem (oneP m) 4) :
    (SBool.not (SBool.cmp .eq .W32 (.load 1 0 4) (.lit 1))).eval E = !someOf m := by
  show (!(CmpOp.apply .eq .W32 (E.load 1 0 4) ((Sym.lit 1).eval E))) = _
  rw [h]
  rfl

variable [AllocModel] [XHostV]

/-- A stack argument's word through writes below the return address. -/
theorem arg_keep {m : MachineData} (hpre : Pre m) {d : DataMem}
    (hf : SameOutside m.dmem d (InRange (W 760 m) (stack + 760))) {j : Nat} (hj : 8 ≤ j) (hj' : j + 8 ≤ 32) :
    word d (rspOf m + BitVec.ofNat 64 j) = word m.dmem (rspOf m + BitVec.ofNat 64 j) := by
  obtain ⟨-, hW, h0, w0, -, -, -, -, -, -, -, -, -, -⟩ := geo hpre
  refine hf.word fun i hi h => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega_only [hW, h0, w0]),
    toNat_add_ofNat _ _ (by omega_only [w0, hj', hi]), hW] at h
  omega_only [h, h0, hj]

/-- A word of the `Sumcheck` through writes below the return address. -/
theorem self_keep {m : MachineData} (hpre : Pre m) {d : DataMem}
    (hf : SameOutside m.dmem d (InRange (W 760 m) (stack + 760))) {o : Nat} (ho : o + 8 ≤ 40) :
    word d (selfOf m + BitVec.ofNat 64 o) = word m.dmem (selfOf m + BitVec.ofNat 64 o) := by
  obtain ⟨-, hW, h0, w0, -, -, -, -, -, q0, qW, -, -, -⟩ := geo hpre
  refine hf.word fun i hi h => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega_only [hW, h0, w0]),
    toNat_add_ofNat _ _ (by omega_only [q0, ho, hi]), hW] at h
  omega_only [h, h0, hW, qW, ho, hi]

/-- The prologue's environment. -/
abbrev EA (m : MachineData) : Env := Env.ofMachine m [(B m, 144), (oneP m, 24)] (fun _ => 0) 0#64

theorem ea_wf {m : MachineData} (hpre : Pre m) : (EA m).WF := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, -, -, -, -, -⟩ := geo hpre
  obtain ⟨hBm, hBn⟩ := frame_ok hpre
  have hoM := hpre.oM
  have hoN := hpre.oN
  have oW := hpre.oW
  have hBn' := hBn
  have hoN' := hoN
  unfold NoWrap at hBn' hoN'
  unfold Apart at oW
  have oB : (B m).toNat + 144 ≤ (oneP m).toNat ∨ (oneP m).toNat + 24 ≤ (B m).toNat := by
    omega_only [hB, hW, h0, w0, oW]
  env_with [⟨hBm, hBn⟩, ⟨hoM, hoN⟩] [oB, hBn', hoN']

/-- **After the prologue**, from the walk's leaf. -/
theorem pr_of {m : MachineData} (hpre : Pre m) {st : MachineState} (hm1 : Match (EA m) wA.S0 st.data) : Pr m st := by
  have hwf := ea_wf hpre
  obtain ⟨hBm, hBn⟩ := frame_ok hpre
  ok_split wA_ok with hbx h12 h13 h14 h15 hcx hsp h8 hk hpu hww hr
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := pushes_words hm1 hwf (by rw [hr]; rfl) rfl hpu
  refine ⟨reg_of hm1 hbx, reg_of hm1 h12, reg_of hm1 h13, reg_of hm1 h14, reg_of hm1 h15, ?_, ?_, ?_, ⟨?_, hm1.df,
    hm1.kept hwf⟩, ?_⟩
  · refine (reg_of hm1 hcx).trans ?_
    show (EA m).load 0 120 8 = _
    rw [load_eq (r := 0) rfl hBm (by decide), show (120 : Nat) = 112 + 8 from rfl, B_hi]
    rfl
  · exact (reg_of hm1 h8).trans (ptr0 rfl)
  · exact (reg_of hm1 hsp).trans (eval_ptr rfl 8)
  · refine ws_of p1 p2 p3 p4 p5 p6 (p7.trans ?_)
    show (EA m).load 0 112 8 = _
    rw [load_eq (r := 0) rfl hBm (by decide), ← rsp_eq]
  · have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 144) (lo := 64) (hi := 112) rfl (hBn.mono (by decide))
      (by decide)
    exact h.mono fun q hq => B_in hpre (o := 64) (n := 48) (by decide) hq

/-- **The prologue and the tag test**: `Pr`, at the `None` side or the `Some` side. -/
theorem prologue {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => ((st.pc = Host.addrOf (k + 21) ∧ someOf m = false) ∨
      (st.pc = Host.addrOf (k + 16) ∧ someOf m = true)) ∧ Pr m st) ⟨m, Host.addrOf k⟩ := by
  have hwf := ea_wf hpre
  have hrsp := rsp_eq m
  have hr8 : reg m .r8 = oneP m := rfl
  have hm : Match (EA m) SA m := by match_with using [SA] [hrsp, hr8] []
  have ht : (EA m).load 1 0 4 = wordN m.dmem (oneP m) 4 := by
    rw [load_eqN (r := 1) rfl hpre.oM (by decide), BitVec.add_zero]
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st ⟨hm1, hc, hpc⟩ => .done _ ⟨.inl ⟨hpc, ?_⟩, pr_of hpre hm1⟩,
    fun st ⟨hm1, hc, hpc⟩ => .done _ ⟨.inr ⟨hpc, ?_⟩, pr_of hpre hm1⟩, trivial⟩
  · have h := hc.1
    dsimp only at h
    rw [tag_eval ht] at h
    simpa using h
  · have h := hc.1
    dsimp only at h
    rw [tag_eval ht] at h
    simpa using h

omit [AllocModel] [XHostV] in
/-- `wsI` from the saved `ps` and the pushes. -/
theorem wsI_of {m : MachineData} {d : DataMem} (h8 : word d (B m + BitVec.ofNat 64 8) = psOf m)
    (h : WordsAt d (B m) (ws m)) : WordsAt d (B m) (wsI m) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h8
  · exact h p hp

/-- `None`'s environment. -/
abbrev EN (k : Nat) (m : MachineData) (st : MachineState) : Env :=
  Env.ofMachine st.data [(B m, 144), (selfOf m, 40)] (fun _ => 0) (Host.addrOf (k + 30)).toBitVec

theorem en_wf {k : Nat} {m : MachineData} (hpre : Pre m) {st : MachineState} (hP : Pr m st) : (EN k m st).WF := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, q0, qW, -, -, -⟩ := geo hpre
  obtain ⟨hBm, hBn⟩ := frame_ok hpre
  have hqM := hpre.qM.of_kept hP.cf.kept
  have hqN := hpre.qN
  have hBm' := hBm.of_kept hP.cf.kept
  have hBn' := hBn
  have hqN' := hqN
  unfold NoWrap at hBn' hqN'
  have qB : (B m).toNat + 144 ≤ (selfOf m).toNat ∨ (selfOf m).toNat + 40 ≤ (B m).toNat := by
    omega_only [hB, hW, h0, w0, qW]
  env_with [⟨hBm', hBn⟩, ⟨hqM, hqN⟩] [qB, hBn', hqN']

/-- `inv`'s window as the stack window's part. -/
theorem inv_w {m : MachineData} (hpre : Pre m) {d : MachineData} (hsp : rspOf d = B m) :
    (F128Inv.W d).toNat = (B m).toNat - 184 ∧ 184 ≤ (B m).toNat ∧
      (W 760 m).toNat ≤ (F128Inv.W d).toNat ∧ (F128Inv.W d).toNat + 192 ≤ (W 760 m).toNat + (stack + 792) := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, -, -, -, -, -⟩ := geo hpre
  have e : (F128Inv.W d).toNat = (B m).toNat - 184 := by
    unfold F128Inv.W
    rw [hsp, toNat_below (by omega_only [hB, h0])]
  refine ⟨e, by omega_only [hB, h0], ?_, ?_⟩ <;> rw [e] <;> omega_only [hB, hW, h0]

/-- A window below `B` lies in the stack window. -/
theorem below_in {m : MachineData} (hpre : Pre m) {K : Nat} (hK : K ≤ 648) {q : BitVec 64}
    (h : InRange (B m - BitVec.ofNat 64 K) K q) : InRange (W 760 m) (stack + 760) q := by
  obtain ⟨hB, hW, h0, -, -, -, -, -, -, -, -, -, -, -⟩ := geo hpre
  refine AddScalar.in_below (o := stack + 648 - K) ?_ (by omega_only [hK]) h
  rw [toNat_below (by omega_only [hB, h0, hK])]
  omega_only [hB, hW, h0, hK]

/-- A table apart from the stack window is apart from `inv`'s. -/
theorem inv_apart {m : MachineData} (hpre : Pre m) {d : MachineData} (hsp : rspOf d = B m) {a : BitVec 64}
    {n : Nat} (h : Apart a n (W 760 m) (stack + 792)) : Apart a n (F128Inv.W d) 192 := by
  obtain ⟨e1, -, e2, e3⟩ := inv_w hpre hsp
  unfold Apart at h ⊢
  omega_only [h, e2, e3]

omit [XHostV] in
/-- Bytes apart from the stack window miss its part below the return address. -/
theorem out_W {m : MachineData} {a : BitVec 64} {n : Nat} (h : Apart a n (W 760 m) (stack + 792))
    (hn : NoWrap a n) (hw : NoWrap (W 760 m) (stack + 792)) :
    ∀ i < n, ¬InRange (W 760 m) (stack + 760) (a + BitVec.ofNat 64 i) := fun i hi hin =>
  not_inRange_of_apart (h.mono (Nat.le_refl _) (by omega_only [])) hn (hw.mono (by omega_only [])) hi hin

/-- **`None`**: `r.inv()`, back with `Hi`. -/
theorem noneInv {k : Nat} (hp : Placed code k) (hinv : Spec (Labels.label invL) X86.Auto.FInv.Pre F128Inv.Post)
    {m : MachineData} (hpre : Pre m) (hn : someOf m = false) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 21))
    (hP : Pr m st) : Eventually (stepX) (fun st' => st'.pc = Host.addrOf (k + 30) ∧ Hi m st') st := by
  have hwf := en_wf (k := k) hpre hP
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, -, -, -, -, -⟩ := geo hpre
  obtain ⟨hBm0, hBn⟩ := frame_ok hpre
  have hBm := hBm0.of_kept hP.cf.kept
  have hqM := hpre.qM.of_kept hP.cf.kept
  have hrsp := hP.rsp
  have hrbx := hP.rbx
  have hm : Match (EN k m st) SN st.data := by match_with using [SN] [hrsp, hrbx] []
  ok_split wN_ok with hk hbx hdi hsi hbp h14 hsp hw0 hw8 hww hr
  refine walk_then hp wN hwf (by walk_ret) hpc hm ⟨fun st2 ⟨hm2, _, hpc2⟩ => ?_, trivial⟩
  have hf2 : SameOutside st.data.dmem st2.data.dmem (InRange (B m) 16) := by
    have h := hm2.sameOutside_range hwf hww (r := 0) (sz := 144) (lo := 0) (hi := 16) rfl (hBn.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk2 : Kept m.dmem st2.data.dmem := hP.cf.kept.trans (hm2.kept hwf)
  have hfr2 : SameOutside m.dmem st2.data.dmem (InRange (W 760 m) (stack + 760)) :=
    (hP.fr.trans hf2).mono fun q h => h.elim id fun h => B_in hpre (o := 0) (n := 16) (by decide)
      (by rw [BitVec.add_zero]; exact h)
  have hsp2 : rspOf st2.data = B m := (reg_of hm2 hsp).trans (ptr0 rfl)
  have h8 : word st2.data.dmem (B m + BitVec.ofNat 64 8) = psOf m := by
    rw [hm2.word hwf (r := 0) (sz := 144) (by rw [hr]; rfl) rfl (by decide), hw8]
    exact hP.r14
  have hws : WordsAt st2.data.dmem (B m) (ws m) :=
    words_keepB hpre hP.cf.words (lo := 0) (hi := 16) (by rw [Nat.sub_zero, BitVec.add_zero]; exact hf2)
      (by rw [ws_fst]; decide) (by decide)
  have hcf2 : CallFrame m (B m) (wsI m) st2.data := ⟨wsI_of h8 hws, hm2.df.trans hP.cf.df, hk2⟩
  obtain ⟨e1, e0, e2, e3⟩ := inv_w hpre hsp2
  have hwN := hpre.fN
  unfold NoWrap at hwN
  have hfm : word128 st2.data.dmem FieldMul.tableAddr = word128 m.dmem FieldMul.tableAddr := by
    have h : ∀ o, o + 8 ≤ 16 → word st2.data.dmem (FieldMul.tableAddr + BitVec.ofNat 64 o) =
        word m.dmem (FieldMul.tableAddr + BitVec.ofNat 64 o) := fun o ho =>
      hfr2.word fun i hi h => out_W hpre.fmW hpre.fmN hpre.fN (o + i) (by omega_only [ho, hi])
        (by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact h)
    unfold word128
    rw [h 8 (by decide), ← BitVec.add_zero FieldMul.tableAddr, h 0 (by decide)]
  have hpre1 : F128Inv.Pre st2.data := by
    refine ⟨by rw [hsp2]; omega_only [e0], by rw [hsp2]; have := hpre.al; omega_only [hB, h0, this], ?_, ?_,
      ?_, hpre.ivGN, hpre.ivGA, inv_apart hpre hsp2 hpre.ivGW, ?_, hpre.ivTN, inv_apart hpre hsp2 hpre.ivTW⟩
    · exact (part_ok hpre.fM hpre.fN hk2 e2 e3).1
    · exact (part_ok hpre.fM hpre.fN hk2 e2 e3).2
    · exact hpre.ivG.of_sameOutside hfr2 fun i hi => out_W hpre.ivGW hpre.ivGN hpre.fN i
        (by rw [F128Inv.gBytes_length] at hi; exact hi)
    · exact hpre.ivT.of_sameOutside hfr2 fun i hi => out_W hpre.ivTW hpre.ivTN hpre.fN i
        (by rw [F64Inv.stepBytes_length] at hi; exact hi)
  have hpre2 : X86.Auto.FInv.Pre st2.data :=
    ⟨hpre1, hpre.fmM.of_kept hk2, hfm.trans hpre.fmV, hpre.fmN, hpre.fmA, inv_apart hpre hsp2 hpre.fmW⟩
  have hWd : F128Inv.W st2.data = B m - BitVec.ofNat 64 184 := by unfold F128Inv.W; rw [hsp2]
  refine CallFrame.step hcf2 hpc2 hinv hpre2 (X := InRange (F128Inv.W st2.data) 184)
    (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) (by rw [hWd]; exact words_below hpre (by rw [wsI_fst]; decide) e0)
    fun st3 hpc3 hsp3 hq hcf3 hcs3 => .done _ ⟨hpc3, ?_⟩
  obtain ⟨hax, hdx, hfq, -⟩ := hq
  have hr0 : F128Inv.c0Of st2.data = r0 m := by
    show reg st2.data .rdi = _
    refine (reg_of hm2 hdi).trans ?_
    show (EN k m st).load 0 128 8 = _
    rw [load_eq (r := 0) rfl hBm (by decide), show (128 : Nat) = 112 + 16 from rfl, B_hi]
    exact arg_keep hpre hP.fr (by decide) (by decide)
  have hr1 : F128Inv.c1Of st2.data = r1 m := by
    show reg st2.data .rsi = _
    refine (reg_of hm2 hsi).trans ?_
    show (EN k m st).load 0 136 8 = _
    rw [load_eq (r := 0) rfl hBm (by decide), show (136 : Nat) = 112 + 24 from rfl, B_hi]
    exact arg_keep hpre hP.fr (by decide) (by decide)
  refine ⟨hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcf3, ?_⟩
  · exact hax.trans (by rw [hr0, hr1]; rfl)
  · exact hdx.trans (by rw [hr0, hr1]; rfl)
  · refine (hcs3 _ rfl).trans ((reg_of hm2 hbp).trans ?_)
    rw [eval_xor]
    show (EN k m st).load 1 24 8 ^^^ reg st.data .r13 = _
    rw [load_eq (r := 1) rfl hqM (by decide), self_keep hpre hP.fr (by decide), hP.r13]
    rfl
  · refine (hcs3 _ rfl).trans ((reg_of hm2 h14).trans ?_)
    rw [eval_xor]
    show (EN k m st).load 1 32 8 ^^^ reg st.data .r12 = _
    rw [load_eq (r := 1) rfl hqM (by decide), self_keep hpre hP.fr (by decide), hP.r12]
    rfl
  · exact (hcs3 _ rfl).trans ((reg_of hm2 hbx).trans (ptr0 rfl))
  · exact (hcs3 _ rfl).trans ((keep_of hm2 hk (by simp)).trans hP.r12)
  · exact (hcs3 _ rfl).trans ((keep_of hm2 hk (by simp)).trans hP.r13)
  · exact (hcs3 _ rfl).trans ((keep_of hm2 hk (by simp)).trans hP.r15)
  · rw [hsp3, hsp2]
  · refine (hfr2.trans hfq).mono fun q h => h.elim id fun h => ?_
    rw [hWd] at h
    exact below_in hpre (by decide) h

end

end X86.Pilot.Round
