module

public import X86.Pilot.RoundEntry
public meta import X86.Code.F.Round_2cec2052
public meta import X86.Sym

/-!
# `Sumcheck::round`: `field::mul`, and the coefficients written

`Some`: the coefficients written, at the call to `add_round_poly` (`wS`, `someArp`). `None`: back from `inv`,
`mul(value + c0, r.inv())` (`wB`, `Hm` back from it), then the coefficients written, at the call to `add_round_poly`
(`wC`, `noneArp`).
-/

namespace X86.Pilot.Round

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.RoundWalks
  X86.Code.F.Round_2cec2052
open X86.Pilot.AddScalar (keep_of inRange_le)

@[expose] public section

variable [AllocModel] [XHostV]

/-- A word of `one` through writes below the return address. -/
theorem one_keep {m : MachineData} (hpre : Pre m) {d : DataMem}
    (hf : SameOutside m.dmem d (InRange (W 760 m) (stack + 760))) {o : Nat} (ho : o + 8 ≤ 24) :
    word d (oneP m + BitVec.ofNat 64 o) = word m.dmem (oneP m + BitVec.ofNat 64 o) :=
  hf.word fun i hi h => out_W hpre.oW hpre.oN hpre.fN (o + i) (by omega_only [ho, hi])
    (by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact h)

/-- `field::mul`'s table through writes below the return address. -/
theorem fm_keep {m : MachineData} (hpre : Pre m) {d : DataMem}
    (hf : SameOutside m.dmem d (InRange (W 760 m) (stack + 760))) :
    word128 d FieldMul.tableAddr = word128 m.dmem FieldMul.tableAddr := by
  have h : ∀ o, o + 8 ≤ 16 → word d (FieldMul.tableAddr + BitVec.ofNat 64 o) =
      word m.dmem (FieldMul.tableAddr + BitVec.ofNat 64 o) := fun o ho =>
    hf.word fun i hi h => out_W hpre.fmW hpre.fmN hpre.fN (o + i) (by omega_only [ho, hi])
      (by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact h)
  unfold word128
  rw [h 8 (by decide), ← BitVec.add_zero FieldMul.tableAddr, h 0 (by decide)]

/-- The frame written by a walk: its words from `lo` on kept, the window's other bytes. -/
theorem fr_walk {m : MachineData} (hpre : Pre m) {d d' : DataMem}
    (hf : SameOutside m.dmem d (InRange (W 760 m) (stack + 760))) {n : Nat} (hn : n ≤ 112)
    (hw : SameOutside d d' (InRange (B m) n)) : SameOutside m.dmem d' (InRange (W 760 m) (stack + 760)) :=
  (hf.trans hw).mono fun q h => h.elim id fun h =>
    B_in hpre (o := 0) (n := n) (by omega_only [hn]) (by rw [BitVec.add_zero]; exact h)

omit [AllocModel] [XHostV] in
/-- The walk's frame over `B`'s first `n` bytes. -/
theorem walk_fr [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) (hwf : E.WF) {b : BitVec 64}
    (hb : E.regions[0]? = some (b, 144)) (hnw : NoWrap b 144) {n : Nat} (hn : n ≤ 144)
    (hw : writesWithin S [(0, 0, n)] = true) : SameOutside E.mem0 d.dmem (InRange b n) := by
  have h := hm.sameOutside_range hwf hw (r := 0) (sz := 144) (lo := 0) (hi := n) hb (hnw.mono hn)
    (by simp [List.all_cons])
  simp only [BitVec.add_zero, Nat.sub_zero] at h
  exact h

/-- The `Some` side's environment. -/
abbrev ES (k : Nat) (m : MachineData) (st : MachineState) : Env :=
  Env.ofMachine st.data [(B m, 144), (oneP m, 24)] (fun _ => 0) (Host.addrOf (k + 52)).toBitVec

/-- **`Some`**: the coefficients written, at the call to `add_round_poly`. -/
theorem someArp {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hs : someOf m = true)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 16)) (hP : Pr m st) {R : MachineState → Prop}
    (kA : ∀ st', st'.pc = Labels.label arpL → retOf st'.data = Host.addrOf (k + 52) → Arp m st' →
      Eventually (stepX) R st') : Eventually (stepX) R st := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, -, -, -, -, -⟩ := geo hpre
  obtain ⟨hBm0, hBn⟩ := frame_ok hpre
  have hBm := hBm0.of_kept hP.cf.kept
  have hoM := hpre.oM.of_kept hP.cf.kept
  have hoN := hpre.oN
  have oW := hpre.oW
  have hBn' := hBn
  have hoN' := hoN
  unfold NoWrap at hBn' hoN'
  unfold Apart at oW
  have oB : (B m).toNat + 144 ≤ (oneP m).toNat ∨ (oneP m).toNat + 24 ≤ (B m).toNat := by
    omega_only [hB, hW, h0, w0, oW]
  have hwf : (ES k m st).WF := by env_with [⟨hBm, hBn⟩, ⟨hoM, hoN⟩] [oB, hBn', hoN']
  have hrsp := hP.rsp
  have hr8 := hP.r8
  have hm : Match (ES k m st) SS st.data := by match_with using [SS] [hrsp, hr8] []
  ok_split wS_ok with hk hdi hsi hdx hcx h12 hsp hw0 hw16 hw24 hw32 hw40 hw48 hw56 hww hr
  refine walk_then hp wS hwf (by walk_ret) hpc hm ⟨fun st2 ⟨hm2, _, hpc2⟩ => kA st2 hpc2.1 hpc2.2 ?_, trivial⟩
  have hf2 := walk_fr hm2 hwf rfl hBn (n := 64) (by decide) hww
  have hW2 : ∀ o, o + 8 ≤ 144 → word st2.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym wS.S0.mem 0 o 8).eval (ES k m st) :=
    fun o ho => hm2.word hwf (r := 0) (sz := 144) (by rw [hr]; rfl) rfl ho
  have hl8 : (ES k m st).load 1 8 8 = o0 m := by
    rw [load_eq (r := 1) rfl hoM (by decide)]; exact one_keep hpre hP.fr (by decide)
  have hl16 : (ES k m st).load 1 16 8 = o1 m := by
    rw [load_eq (r := 1) rfl hoM (by decide)]; exact one_keep hpre hP.fr (by decide)
  have hc : WordsAt st2.data.dmem (B m) (coefWs m) := by
    refine coef_of ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hW2 16 (by decide), hw16]; exact hP.r13
    · rw [hW2 24 (by decide), hw24]; exact hP.r12
    · rw [hW2 32 (by decide), hw32, eval_xor, eval_xor]
      show (ES k m st).load 1 8 8 ^^^ reg st.data .r13 ^^^ reg st.data .r15 = _
      rw [hl8, hP.r13, hP.r15]
      simp only [c1lo, hs, ↓reduceIte]
    · rw [hW2 40 (by decide), hw40, eval_xor, eval_xor]
      show (ES k m st).load 1 16 8 ^^^ reg st.data .r12 ^^^ reg st.data .rcx = _
      rw [hl16, hP.r12, hP.rcx]
      simp only [c1hi, hs, ↓reduceIte]
    · rw [hW2 48 (by decide), hw48]; exact hP.r15
    · rw [hW2 56 (by decide), hw56]; exact hP.rcx
  have hws : WordsAt st2.data.dmem (B m) (ws m) :=
    words_keepB hpre hP.cf.words (lo := 0) (hi := 64) (by rw [Nat.sub_zero, BitVec.add_zero]; exact hf2)
      (by rw [ws_fst]; decide) (by decide)
  exact ⟨(reg_of hm2 hdi).trans hP.r14, (reg_of hm2 hsi).trans (eval_ptr rfl 16), reg_of hm2 hdx,
    reg_of hm2 hcx, (keep_of hm2 hk (by simp)).trans hP.rbx, (reg_of hm2 h12).trans (eval_ptr rfl 16),
    (keep_of hm2 hk (by simp)).trans hP.r14, (reg_of hm2 hsp).trans (ptr0 rfl),
    ⟨X86.Cfg.WordsAt.append hws hc, hm2.df.trans hP.cf.df, hP.cf.kept.trans (hm2.kept hwf)⟩,
    fr_walk hpre hP.fr (by decide) hf2⟩

/-- Back from `mul`. -/
structure Hm (m : MachineData) (st : MachineState) : Prop where
  none : someOf m = false
  rax : reg st.data .rax = (prodN m).extractLsb' 0 64
  rdx : reg st.data .rdx = (prodN m).extractLsb' 64 64
  rbx : reg st.data .rbx = selfOf m
  r12 : reg st.data .r12 = z1 m
  r13 : reg st.data .r13 = z0 m
  r14 : reg st.data .r14 = psOf m
  r15 : reg st.data .r15 = i0 m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  cf : CallFrame m (B m) (ws m) st.data
  fr : SameOutside m.dmem st.data.dmem (InRange (W 760 m) (stack + 760))

/-- One-region environments over the frame. -/
abbrev EB (k i : Nat) (m : MachineData) (st : MachineState) : Env :=
  Env.ofMachine st.data [(B m, 144)] (fun _ => 0) (Host.addrOf (k + i)).toBitVec

theorem eb_wf {k i : Nat} {m : MachineData} (hpre : Pre m) {st : MachineState} (hk : Kept m.dmem st.data.dmem) :
    (EB k i m st).WF := by
  obtain ⟨hBm0, hBn⟩ := frame_ok hpre
  have hBm := hBm0.of_kept hk
  env_with [⟨hBm, hBn⟩] []

/-- **`mul(value + c0, r.inv())`**, back with `Hm`. -/
theorem mulStep {k : Nat} (hp : Placed code k) (hmul : Spec (Labels.label mulL) FieldMul.Pre FieldMul.Post)
    {m : MachineData} (hpre : Pre m) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 30)) (hH : Hi m st) :
    Eventually (stepX) (fun st' => st'.pc = Host.addrOf (k + 36) ∧ Hm m st') st := by
  have hwf := eb_wf (k := k) (i := 36) hpre hH.cf.kept
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, -, -, -, -, -⟩ := geo hpre
  obtain ⟨hBm0, hBn⟩ := frame_ok hpre
  have hBm := hBm0.of_kept hH.cf.kept
  have hrsp := hH.rsp
  have hm : Match (EB k 36 m st) SB st.data := by match_with using [SB] [hrsp] []
  ok_split wB_ok with hk hcx hdx hsi hdi h14 hsp hw0 hww hr
  refine walk_then hp wB hwf (by walk_ret) hpc hm ⟨fun st2 ⟨hm2, _, hpc2⟩ => ?_, trivial⟩
  have hf2 := walk_fr hm2 hwf rfl hBn (n := 8) (by decide) hww
  have hk2 : Kept m.dmem st2.data.dmem := hH.cf.kept.trans (hm2.kept hwf)
  have hfr2 := fr_walk hpre hH.fr (by decide) hf2
  have hsp2 : rspOf st2.data = B m := (reg_of hm2 hsp).trans (ptr0 rfl)
  have hws : WordsAt st2.data.dmem (B m) (ws m) :=
    words_keepB hpre (X86.Cfg.WordsAt.sub hH.cf.words fun p hp => List.mem_cons_of_mem _ hp) (lo := 0) (hi := 8)
      (by rw [Nat.sub_zero, BitVec.add_zero]; exact hf2) (by rw [ws_fst]; decide) (by decide)
  have h14v : reg st2.data .r14 = psOf m := by
    refine (reg_of hm2 h14).trans ?_
    show (EB k 36 m st).load 0 8 8 = _
    rw [load_eq (r := 0) rfl hBm (by decide)]
    exact hH.cf.words _ (List.mem_cons_self ..)
  have fN := hpre.fmN
  have fW := hpre.fmW
  unfold NoWrap at fN
  unfold Apart at fW
  obtain ⟨hrM, hrN⟩ := part_ok hpre.fM hpre.fN hk2 (b := rspOf st2.data) (n := 8)
    (by rw [hsp2]; omega_only [hB, hW, h0]) (by rw [hsp2]; omega_only [hB, hW, h0])
  have hpre2 : FieldMul.Pre st2.data := ⟨hpre.fmM.of_kept hk2, hpre.fmN, hpre.fmA, hrM, hrN,
    by unfold Apart; rw [hsp2]; omega_only [fW, hB, hW, h0, fN]⟩
  have hX : ∀ p ∈ ws m, ∀ j < 8, ¬(fun (_ : BitVec 64) => False) (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) :=
    fun _ _ _ _ h => h
  refine CallFrame.step ⟨hws, hm2.df.trans hH.cf.df, hk2⟩ hpc2 hmul hpre2 (X := fun _ => False)
    (fun d' hq => ⟨fun q _ => by rw [hq.2.2.1], hq.2.2.2⟩) hX fun st3 hpc3 hsp3 hq hcf3 hcs3 => .done _ ⟨hpc3, ?_⟩
  obtain ⟨hax, hdx3, hd3, -⟩ := hq
  have ha : FieldMul.a st2.data = X86.Model.pair (v1 m ^^^ z1 m) (v0 m ^^^ z0 m) := by
    unfold FieldMul.a
    rw [show reg st2.data .rsi = v1 m ^^^ z1 m from (reg_of hm2 hsi).trans hH.r14,
      show reg st2.data .rdi = v0 m ^^^ z0 m from (reg_of hm2 hdi).trans hH.rbp]
  have hb : FieldMul.b st2.data = X86.Model.pair (invR m).2 (invR m).1 := by
    unfold FieldMul.b
    rw [show reg st2.data .rcx = (invR m).2 from (reg_of hm2 hcx).trans hH.rdx,
      show reg st2.data .rdx = (invR m).1 from (reg_of hm2 hdx).trans hH.rax]
  have hprod : FieldMul.prod st2.data = prodN m := by
    unfold FieldMul.prod prodN gF
    rw [fm_keep hpre hfr2, ha, hb]
  refine ⟨hH.none, hax.trans (by rw [hprod]), hdx3.trans (by rw [hprod]),
    (hcs3 _ rfl).trans ((keep_of hm2 hk (by simp)).trans hH.rbx),
    (hcs3 _ rfl).trans ((keep_of hm2 hk (by simp)).trans hH.r12),
    (hcs3 _ rfl).trans ((keep_of hm2 hk (by simp)).trans hH.r13), (hcs3 _ rfl).trans h14v,
    (hcs3 _ rfl).trans ((keep_of hm2 hk (by simp)).trans hH.r15), by rw [hsp3, hsp2], hcf3, ?_⟩
  rw [hd3]
  exact hfr2

/-- **`None`**: the coefficients written, at the call to `add_round_poly`. -/
theorem noneArp {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 36)) (hH : Hm m st) {R : MachineState → Prop}
    (kA : ∀ st', st'.pc = Labels.label arpL → retOf st'.data = Host.addrOf (k + 52) → Arp m st' →
      Eventually (stepX) R st') : Eventually (stepX) R st := by
  have hwf := eb_wf (k := k) (i := 52) hpre hH.cf.kept
  obtain ⟨hBm0, hBn⟩ := frame_ok hpre
  have hBm := hBm0.of_kept hH.cf.kept
  have hrsp := hH.rsp
  have hm : Match (EB k 52 m st) SB st.data := by match_with using [SB] [hrsp] []
  ok_split wC_ok with hk hdi hsi hdx hcx h12 hsp hw0 hw16 hw24 hw32 hw40 hw48 hw56 hww hr
  refine walk_then hp wC hwf (by walk_ret) hpc hm ⟨fun st2 ⟨hm2, _, hpc2⟩ => kA st2 hpc2.1 hpc2.2 ?_, trivial⟩
  have hf2 := walk_fr hm2 hwf rfl hBn (n := 64) (by decide) hww
  have hW2 : ∀ o, o + 8 ≤ 144 → word st2.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym wC.S0.mem 0 o 8).eval (EB k 52 m st) :=
    fun o ho => hm2.word hwf (r := 0) (sz := 144) (by rw [hr]; rfl) rfl ho
  have hl120 : (EB k 52 m st).load 0 120 8 = i1 m := by
    rw [load_eq (r := 0) rfl hBm (by decide), show (120 : Nat) = 112 + 8 from rfl, B_hi]
    exact arg_keep hpre hH.fr (by decide) (by decide)
  have hn := hH.none
  have hc : WordsAt st2.data.dmem (B m) (coefWs m) := by
    refine coef_of ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hW2 16 (by decide), hw16]; exact hH.r13
    · rw [hW2 24 (by decide), hw24]; exact hH.r12
    · rw [hW2 32 (by decide), hw32, eval_xor]
      show reg st.data .rax ^^^ reg st.data .r15 = _
      rw [hH.rax, hH.r15]
      simp only [c1lo, hn, Bool.false_eq_true, ↓reduceIte]
    · rw [hW2 40 (by decide), hw40, eval_xor]
      show reg st.data .rdx ^^^ (EB k 52 m st).load 0 120 8 = _
      rw [hH.rdx, hl120]
      simp only [c1hi, hn, Bool.false_eq_true, ↓reduceIte]
    · rw [hW2 48 (by decide), hw48]; exact hH.r15
    · rw [hW2 56 (by decide), hw56]; exact hl120
  have hws : WordsAt st2.data.dmem (B m) (ws m) :=
    words_keepB hpre hH.cf.words (lo := 0) (hi := 64) (by rw [Nat.sub_zero, BitVec.add_zero]; exact hf2)
      (by rw [ws_fst]; decide) (by decide)
  exact ⟨(reg_of hm2 hdi).trans hH.r14, (reg_of hm2 hsi).trans (eval_ptr rfl 16), reg_of hm2 hdx,
    reg_of hm2 hcx, (keep_of hm2 hk (by simp)).trans hH.rbx, (reg_of hm2 h12).trans (eval_ptr rfl 16),
    (keep_of hm2 hk (by simp)).trans hH.r14, (reg_of hm2 hsp).trans (ptr0 rfl),
    ⟨X86.Cfg.WordsAt.append hws hc, hm2.df.trans hH.cf.df, hH.cf.kept.trans (hm2.kept hwf)⟩,
    fr_walk hpre hH.fr (by decide) hf2⟩

end

end X86.Pilot.Round
