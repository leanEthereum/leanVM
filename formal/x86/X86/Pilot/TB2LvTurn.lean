module

public import X86.Pilot.TB2LvKit

/-!
# `AggregateClaims::to_bytes` with the registry kept: the loops

`AtCL`, `HeadL`: the cuts with `MidL`. `turnL`, `afterCountL`, `loopL`: `turn`, `afterCount`, `loop` with them.
-/

namespace X86.Pilot.ToBytes2

open X86.Sym X86.Code.F.To_bytes_2 X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Cfg X86.Pilot.MallocKit

@[expose] public section

section
variable [AllocModel] [XHost]

/-- `AtC` with `MidL`. -/
structure AtCL (k : Nat) (m : MachineData) (bs : List UInt8) (e : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + e)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  mid : MidL m bs st.data

/-- `Head` with `MidL`. -/
structure HeadL (k : Nat) (m : MachineData) (pre : List UInt8) (p : BitVec 64) (n h i : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + h)
  lt : i < n
  r15 : reg st.data .r15 = p + BitVec.ofNat 64 (64 * i)
  rbx : reg st.data .rbx = p + BitVec.ofNat 64 (64 * n)
  r12 : reg st.data .r12 = B m + BitVec.ofNat 64 128
  r13 : reg st.data .r13 = B m + BitVec.ofNat 64 24
  r14 : reg st.data .r14 = B m + BitVec.ofNat 64 64
  rbp : reg st.data .rbp = B m + BitVec.ofNat 64 96
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  mid : MidL m (pre ++ bytesOf m.dmem p (64 * i)) st.data

/-- **A turn** of the loop at `h` (`h + 13`, `h + 18` its calls' returns, `e` its exit). -/
theorem turnL {k : Nat} (hp : Placed code k) (hse : Spec (Labels.label seL) SpecExtend.Pre SpecExtend.PostLv)
    {m : MachineData} (hpre : Pre m) {pre : List UInt8} {p : BitVec 64} {n h e i : Nat} (hP : Pairs m p n)
    (hlen : pre.length + 64 * n ≤ 2 ^ 60)
    (hwL : run code jumps cuts h SL = some [⟨[], wL29.S0, .call seL (h + 13)⟩])
    (hwM : run code jumps cuts (h + 13) SM = some [⟨[], wM42.S0, .call seL (h + 18)⟩])
    (hwE : run code jumps cuts (h + 18) SM =
      some [⟨[(eC, true)], wE47.S0, .at h⟩, ⟨[(eC, false)], wE47.S0, .at e⟩])
    (st : MachineState) (hH : HeadL k m pre p n h i st) :
    Eventually (stepX) (fun st' => HeadL k m pre p n h (i + 1) st' ∨
      (i + 1 = n ∧ AtCL k m (pre ++ bytesOf m.dmem p (64 * n)) e st')) st := by
  obtain ⟨hW, hB, hE, hal⟩ := geo hpre
  have h0 := hpre.sp
  obtain ⟨fM, fN0, fG0⟩ := frame_ok hpre (Kept.refl m.dmem)
  have hlt := hH.lt
  have hn0 : n ≠ 0 := by omega
  have pN := hP.nw
  have pW := hP.w hn0
  have pG := hP.g hn0
  have fN := fN0
  have fG := fG0
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at pN fN b0
  unfold Apart at pW pG fG
  simp only [Nat.reducePow, ← Nat.add_assoc] at pN fN pW pG fG b0
  have hV : (V m).toNat = (B m).toNat + 24 := by unfold V; rw [toNat_add_ofNat _ _ (by omega)]
  have hc : (p + BitVec.ofNat 64 (64 * i)).toNat = p.toNat + 64 * i := toNat_add_ofNat _ _ (by omega)
  have hc' : (p + BitVec.ofNat 64 (64 * i + 32)).toNat = p.toNat + 64 * i + 32 := toNat_add_ofNat _ _ (by omega)
  have hk := hH.mid.cf.kept
  -- The pairs as at the entry.
  have hS : ∀ j < 64 * n, ¬Xf m (p + BitVec.ofNat 64 j) := fun j hj hx => by
    have hj' : (p + BitVec.ofNat 64 j).toNat = p.toNat + j := toNat_add_ofNat _ _ (by omega)
    rcases hx with hx | hx | hx
    · rw [winR hpre, hj'] at hx
      omega
    · rw [inRange_iff (by omega), hj'] at hx
      omega
    · have := hP.map j hj
      rw [hx] at this
      exact absurd this (by decide)
  have hSw : ∀ {d : DataMem}, SameOutside m.dmem d (Xf m) → ∀ o, o + 8 ≤ 64 * n →
      word d (p + BitVec.ofNat 64 o) = word m.dmem (p + BitVec.ofNat 64 o) := fun hf o ho =>
    hf.word fun j hj => by rw [← add_ofNat_add]; exact hS _ (by omega)
  -- The first walk: the key into the frame, to the first call.
  have hk0 := hH.mid.cf.kept
  obtain ⟨fM1, -, -⟩ := frame_ok hpre hk0
  have cM1 : Mapped st.data.dmem (p + BitVec.ofNat 64 (64 * i)) 32 :=
    (hP.map.shift (o := 64 * i) (n' := 32) (by omega)).of_kept hk0
  let E1 := Env.ofMachine st.data [(B m, 192), (p + BitVec.ofNat 64 (64 * i), 32)] (fun _ => 0)
    (Host.addrOf (k + (h + 13))).toBitVec
  have hwf1 : E1.WF := by
    env_with [⟨fM1, fN0⟩, ⟨cM1, by unfold NoWrap; omega⟩] [hc, hB, hW, pW, hlt, h0]
  have hm1 : Match E1 SL st.data := by
    match_with using [SL] [hH.r12, hH.r13, hH.r14, hH.rsp, hH.rbp, hH.r15] [hal]
  refine walk_then hp hwL hwf1 ⟨rfl, trivial⟩ hH.pc hm1 ⟨fun st1 ⟨hm1', _, hpc1⟩ => ?_, trivial⟩
  ok_split wL_ok with hk1 p12 p13 p14 pbp hdx1 hsi1 hdi1 hsp1 h96 h104 h112 h120 hww1 hrg1
  have hM1 := hH.mid.walk hpre hm1' hwf1 hww1 rfl (by decide) (by simp [wordsAvoid, ws, hdrW])
  have hW1 : ∀ o, o + 8 ≤ 192 →
      word st1.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym wL29.S0.mem 0 o 8).eval E1 :=
    fun o ho => hm1'.word hwf1 (r := 0) (sz := 192) (by rw [hrg1]; rfl) rfl ho
  have hcp : ∀ o, o + 8 ≤ 32 → loadSym wL29.S0.mem 0 (96 + o) 8 = .load 1 o 8 →
      word st1.data.dmem (B m + BitVec.ofNat 64 96 + BitVec.ofNat 64 o) =
        word m.dmem (p + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 o) := fun o ho hl => by
    rw [← add_ofNat_add, hW1 _ (by omega), hl]
    show E1.load 1 o 8 = _
    rw [load_eq (r := 1) rfl cM1 ho, ← add_ofNat_add, hSw hH.mid.fr _ (by omega)]
  have hkey : bytesOf st1.data.dmem (B m + BitVec.ofNat 64 96) 32 =
      bytesOf m.dmem (p + BitVec.ofNat 64 (64 * i)) 32 := by
    refine bytes32_eq ((fM.shift (o := 96) (by decide)).of_kept (hm1'.kept hwf1 |> hk0.trans))
      (hP.map.shift (by omega)) fun o ho => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · exact hcp 0 (by decide) h96
    · exact hcp 8 (by decide) h104
    · exact hcp 16 (by decide) h112
    · exact hcp 24 (by decide) h120
  refine extCallL (src := B m + BitVec.ofNat 64 96) (n := 32) hpre hse hpc1 hM1
    ((reg_of hm1' hsp1).trans (eval_ptr rfl 8)) ((reg_of hm1' hdi1).trans (eval_ptr rfl 24))
    ((reg_of hm1' hsi1).trans (eval_ptr rfl 96))
    ((reg_of hm1' hdx1).trans ((eval_ptr rfl 128).trans (add_ofNat_add _ 96 32))) (by decide)
    (fM.shift (by decide)) (fN0.shift (by decide) (by decide))
    (by unfold Apart; rw [bN hpre (by decide)]; omega) (by unfold Apart; rw [bN hpre (by decide), hV]; omega)
    (by unfold Apart; rw [bN hpre (by decide)]; omega)
    (by simp only [List.length_append, bytesOf_length]; omega) fun st2 hpc2 hsp2 hM2 hcs2 => ?_
  rw [hkey] at hM2
  -- The second walk: to the message's call.
  have r12_2 : reg st2.data .r12 = B m + BitVec.ofNat 64 128 :=
    (hcs2 .r12 rfl).trans ((reg_of hm1' p12).trans (eval_ptr rfl 128))
  have r13_2 : reg st2.data .r13 = B m + BitVec.ofNat 64 24 := (hcs2 .r13 rfl).trans ((reg_of hm1' p13).trans
    (eval_ptr rfl 24))
  have r14_2 : reg st2.data .r14 = B m + BitVec.ofNat 64 64 := (hcs2 .r14 rfl).trans ((reg_of hm1' p14).trans
    (eval_ptr rfl 64))
  have rbp_2 : reg st2.data .rbp = B m + BitVec.ofNat 64 96 := (hcs2 .rbp rfl).trans ((reg_of hm1' pbp).trans
    (eval_ptr rfl 96))
  have r15_2 : reg st2.data .r15 = p + BitVec.ofNat 64 (64 * i) :=
    (hcs2 .r15 rfl).trans ((reg_all hm1' hk1 (q := .r15) (by simp)).trans hH.r15)
  have rbx_2 : reg st2.data .rbx = p + BitVec.ofNat 64 (64 * n) :=
    (hcs2 .rbx rfl).trans ((reg_all hm1' hk1 (q := .rbx) (by simp)).trans hH.rbx)
  have hk2 := hM2.cf.kept
  obtain ⟨fM2, -, -⟩ := frame_ok hpre hk2
  let E2 := Env.ofMachine st2.data [(B m, 192)] (fun _ => 0) (Host.addrOf (k + (h + 18))).toBitVec
  have hwf2 : E2.WF := by env_with [⟨fM2, fN0⟩] []
  have hm2 : Match E2 SM st2.data := by match_with using [SM] [r12_2, r13_2, r14_2, hsp2, rbp_2] [hal]
  refine walk_then hp hwM hwf2 ⟨rfl, trivial⟩ hpc2 hm2 ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  ok_split wM_ok with hk3 q12 q13 q14 qbp hdx3 hsi3 hdi3 hsp3 h153 hww3 hrg3
  have hM3 := hM2.walk hpre hm3 hwf2 hww3 rfl (by decide) (by simp [wordsAvoid, ws, hdrW])
  have hsi : reg st3.data .rsi = p + BitVec.ofNat 64 (64 * i + 32) := by
    refine (reg_of hm3 hsi3).trans ?_
    val_fast [r15_2] []
  have hdx : reg st3.data .rdx = p + BitVec.ofNat 64 (64 * i + 32) + BitVec.ofNat 64 32 := by
    refine (reg_of hm3 hdx3).trans ?_
    val_fast [r15_2] []
  refine extCallL (src := p + BitVec.ofNat 64 (64 * i + 32)) (n := 32) hpre hse hpc3 hM3
    ((reg_of hm3 hsp3).trans (eval_ptr rfl 8)) ((reg_of hm3 hdi3).trans (eval_ptr rfl 24)) hsi hdx (by decide)
    (hP.map.shift (by omega)) (hP.nw.shift (by omega) (by decide)) (by unfold Apart; rw [hc']; omega)
    (by unfold Apart; rw [hc', hV]; omega) (by unfold Apart; rw [hc']; omega)
    (by simp only [List.length_append, bytesOf_length]; omega) fun st4 hpc4 hsp4 hM4 hcs4 => ?_
  rw [bytesOf_congr hM3.fr fun j hj => by rw [← add_ofNat_add]; exact hS _ (by omega)] at hM4
  have hbs : pre ++ bytesOf m.dmem p (64 * i) ++ bytesOf m.dmem (p + BitVec.ofNat 64 (64 * i)) 32 ++
      bytesOf m.dmem (p + BitVec.ofNat 64 (64 * i + 32)) 32 = pre ++ bytesOf m.dmem p (64 * (i + 1)) := by
    rw [show 64 * (i + 1) = 64 * i + 32 + 32 by omega, bytesOf_append, bytesOf_append]
    simp only [List.append_assoc]
  rw [hbs] at hM4
  -- The third walk: the head or the exit.
  have r15_4 : reg st4.data .r15 = p + BitVec.ofNat 64 (64 * (i + 1)) := by
    refine (hcs4 .r15 rfl).trans ((reg_of hm3 h153).trans ?_)
    val_fast [r15_2] []
  have rbx_4 : reg st4.data .rbx = p + BitVec.ofNat 64 (64 * n) :=
    (hcs4 .rbx rfl).trans ((reg_all hm3 hk3 (q := .rbx) (by simp)).trans rbx_2)
  have r12_4 : reg st4.data .r12 = B m + BitVec.ofNat 64 128 :=
    (hcs4 .r12 rfl).trans ((reg_of hm3 q12).trans (eval_ptr rfl 128))
  have r13_4 : reg st4.data .r13 = B m + BitVec.ofNat 64 24 :=
    (hcs4 .r13 rfl).trans ((reg_of hm3 q13).trans (eval_ptr rfl 24))
  have r14_4 : reg st4.data .r14 = B m + BitVec.ofNat 64 64 :=
    (hcs4 .r14 rfl).trans ((reg_of hm3 q14).trans (eval_ptr rfl 64))
  have rbp_4 : reg st4.data .rbp = B m + BitVec.ofNat 64 96 :=
    (hcs4 .rbp rfl).trans ((reg_of hm3 qbp).trans (eval_ptr rfl 96))
  have hk4 := hM4.cf.kept
  obtain ⟨fM4, -, -⟩ := frame_ok hpre hk4
  let E4 := Env.ofMachine st4.data [(B m, 192)] (fun _ => 0) 0
  have hwf4 : E4.WF := by env_with [⟨fM4, fN0⟩] []
  have hm4 : Match E4 SM st4.data := by match_with using [SM] [r12_4, r13_4, r14_4, hsp4, rbp_4] [hal]
  ok_split wE_ok with hk5 s12 s13 s14 sbp hsp5 hmem5 hrg5
  have hww5 : writesWithin wE47.S0 [] = true := by simp only [writesWithin, hmem5, List.all_nil]
  refine walk_then hp hwE hwf4 ⟨trivial, trivial, trivial⟩ hpc4 hm4
    ⟨fun st5 ⟨hm5, hc5, hpc5⟩ => .done _ (.inl ?_), fun st5 ⟨hm5, hc5, hpc5⟩ => .done _ (.inr ?_), trivial⟩
  · have hq : (SBool.not (SBool.cmp .eq .W64 (.reg .r15) (.reg .rbx))).eval E4 = true := hc5.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, Bool.not_eq_true', beq_eq_false_iff_ne] at hq
    have hlt' : i + 1 < n := by
      have : i + 1 ≠ n := fun h' => hq (by
        show reg st4.data .r15 = reg st4.data .rbx
        rw [r15_4, rbx_4, h'])
      omega
    have hM5 := hM4.walk hpre hm5 hwf4 hww5 rfl (by decide) (by simp [wordsAvoid, ws, hdrW])
    exact ⟨hpc5, hlt', (reg_all hm5 hk5 (q := .r15) (by simp)).trans r15_4,
      (reg_all hm5 hk5 (q := .rbx) (by simp)).trans rbx_4,
      (reg_of hm5 s12).trans (eval_ptr rfl 128), (reg_of hm5 s13).trans (eval_ptr rfl 24),
      (reg_of hm5 s14).trans (eval_ptr rfl 64), (reg_of hm5 sbp).trans (eval_ptr rfl 96),
      (reg_of hm5 hsp5).trans (eval_ptr rfl 16), hM5⟩
  · have hq : (SBool.not (SBool.cmp .eq .W64 (.reg .r15) (.reg .rbx))).eval E4 = false := hc5.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, Bool.not_eq_false', beq_iff_eq] at hq
    have heq : reg st4.data .r15 = reg st4.data .rbx := hq
    rw [r15_4, rbx_4] at heq
    have hi : i + 1 = n := by
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega_only [this, hlt, pN]
    have hM5 := hM4.walk hpre hm5 hwf4 hww5 rfl (by decide) (by simp [wordsAvoid, ws, hdrW])
    rw [← hi]
    exact ⟨rfl, hpc5, (reg_of hm5 hsp5).trans (eval_ptr rfl 16), hM5⟩


/-- **After a count's `spec_extend`**: to the cut `e` for no pairs, else to the loop's head `h` at pair 0. -/
theorem afterCountL {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {bs : List UInt8}
    {p c : BitVec 64} {r h e : Nat}
    (hw : run code jumps cuts r SF = some [⟨[(zC, true)], wC21.S0, .at e⟩, ⟨[(zC, false)], wC21.S1, .at h⟩])
    (st : MachineState) (hpc : st.pc = Host.addrOf (k + r)) (hsp : rspOf st.data = B m + BitVec.ofNat 64 16)
    (hM : MidL m bs st.data) (hbx : reg st.data .rbx = c) (h15 : reg st.data .r15 = p) :
    Eventually (stepX) (fun st' => (c.toNat = 0 ∧ AtCL k m bs e st') ∨ HeadL k m bs p c.toNat h 0 st')
      st := by
  obtain ⟨hW, hB, hE, hal⟩ := geo hpre
  obtain ⟨fM, fN, -⟩ := frame_ok hpre hM.cf.kept
  let E := Env.ofMachine st.data [(B m, 192)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hm : Match E SF st.data := by match_with using [SF] [hsp] [hal]
  ok_split wC_ok with s0 k0 m0 g0 k1 bx1 r12 r13 r14 rbp sp1 m1 g1
  refine walk_then hp hw hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hz := (zero_test .rbx true hc.1).mp rfl
    have hz' : c = 0 := by rw [← hbx]; exact hz
    have hww : writesWithin wC21.S0 [] = true := by simp only [writesWithin, m0, List.all_nil]
    exact ⟨by rw [hz']; rfl, hpc', (reg_of hm' s0).trans (eval_ptr rfl 16),
      hM.walk hpre hm' hwf hww rfl (by decide) (by simp [wordsAvoid, ws, hdrW])⟩
  · have hz : ¬E.regs .rbx = 0 := fun h0 => by
      have := (zero_test .rbx false hc.1).mpr h0
      exact absurd this (by decide)
    have hc0 : c.toNat ≠ 0 := fun h0 => hz (by
      show reg st.data .rbx = 0
      rw [hbx]
      exact BitVec.eq_of_toNat_eq h0)
    have hww : writesWithin wC21.S1 [] = true := by simp only [writesWithin, m1, List.all_nil]
    have hM' := hM.walk hpre hm' hwf hww rfl (by decide) (by simp [wordsAvoid, ws, hdrW])
    refine ⟨hpc', Nat.pos_of_ne_zero hc0, ?_, ?_, (reg_of hm' r12).trans (eval_ptr rfl 128),
      (reg_of hm' r13).trans (eval_ptr rfl 24), (reg_of hm' r14).trans (eval_ptr rfl 64),
      (reg_of hm' rbp).trans (eval_ptr rfl 96), (reg_of hm' sp1).trans (eval_ptr rfl 16), ?_⟩
    · refine (reg_all hm' k1 (q := .r15) (by simp)).trans ?_
      rw [Nat.mul_zero, BitVec.add_zero]
      exact h15
    · refine (reg_of hm' bx1).trans ?_
      show BinOp.apply .add .W64 (reg st.data .r15) (BinOp.apply .shl .W64 (reg st.data .rbx) (BitVec.ofNat 64 6)) = _
      rw [h15, hbx, shl6]
      rfl
    · rw [show bytesOf m.dmem p (64 * 0) = [] from rfl, List.append_nil]
      exact hM'

/-- **A loop** from its head at pair `i` to its exit, the vector then holding `pre` and the `n` pairs. -/
theorem loopL {k : Nat} (hp : Placed code k) (hse : Spec (Labels.label seL) SpecExtend.Pre SpecExtend.PostLv)
    {m : MachineData} (hpre : Pre m) {pre : List UInt8} {p : BitVec 64} {n h e : Nat} (hP : Pairs m p n)
    (hlen : pre.length + 64 * n ≤ 2 ^ 60)
    (hwL : run code jumps cuts h SL = some [⟨[], wL29.S0, .call seL (h + 13)⟩])
    (hwM : run code jumps cuts (h + 13) SM = some [⟨[], wM42.S0, .call seL (h + 18)⟩])
    (hwE : run code jumps cuts (h + 18) SM =
      some [⟨[(eC, true)], wE47.S0, .at h⟩, ⟨[(eC, false)], wE47.S0, .at e⟩]) :
    ∀ j i st, n - i = j → HeadL k m pre p n h i st →
      Eventually (stepX) (AtCL k m (pre ++ bytesOf m.dmem p (64 * n)) e) st := by
  intro j
  induction j with
  | zero => intro i st hj hH; have := hH.lt; omega
  | succ j ih =>
    intro i st hj hH
    refine Eventually.bind (turnL hp hse hpre hP hlen hwL hwM hwE st hH) fun st' h' => ?_
    rcases h' with h' | ⟨-, h'⟩
    · exact ih (i + 1) st' (by omega) h'
    · exact .done _ h'

end

end

end X86.Pilot.ToBytes2
