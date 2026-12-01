module

public import X86.Pilot.TfBRgA
public import X86.Pilot.TfBKRec

/-!
# `transform_block` keeping the registry's invariant: the recursive calls

`rec135Rg`: `rec135K` over the recursive call's contract with `PostRg` (the registry restored), with `RS`; `ret150Rg`:
`ret150K` with `RS`.
-/

namespace X86.Pilot.TfB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TransformCache X86.Pilot.LeafHash
open X86.Code.F.Transform_block_d4d1c2fa X86.Cfg
open X86.Pilot.DispatchAlloc (RegKept)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **The recursive call for chunk `j`**, with `RegKept` and `RS`. -/
theorem rec135Rg {k : Nat} (hp : Placed code k) {n : Nat}
    (hself : Spec (Labels.label selfL) (fun m => Pre m ∧ rOf m < n) PostRg) {m : MachineData} (hpre : Pre m)
    (hn : rOf m = n) {j : Nat} {st : MachineState} (hA : At135 k m j st) (hrk : RegKept m st.data)
    (hrs : RS m st.data) :
    Eventually (stepX) (fun st' => At150 k m j st' ∧ RegKept m st'.data ∧ RS m st'.data) st := by
  have g := hpre.geo
  have gs := g.sp
  have gw := g.w
  have gb := g.b
  have gws := g.ws
  have gt := g.top
  obtain ⟨rM, rN, rG, -, -⟩ := hpre.bm
  have hsub := hpre.sub
  have hlen := hpre.lenLt
  have hrl := hpre.rLt
  have hj := hA.lt
  have hg1 : 1 ≤ gOf m := by have := hA.r1; unfold gOf; omega
  have hgr : gOf m ≤ rOf m := Nat.min_le_left _ _
  have hr1 := hA.r1
  have hk0 : Kept m.dmem st.data.dmem := hA.mem.cf.kept
  have hwf : (EF k 150 m st.data).WF := ef_wf hpre hk0 k 150
  refine walk_then hp w135 hwf (by walk_ret) hA.pc (ef_matchF hA.rsp) ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  ok_split w135_c with c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13
  have wv : ∀ o v', (o, v') ∈ fw135 m → (Sym.load 0 o 8).eval (EF k 150 m st.data) = v' := fun o v' h => by
    have := List.all_eq_true.mp (fw135_in m) _ h
    simp only [decide_eq_true_eq] at this
    exact (ef_load hpre hk0 this.2).trans (hA.fw _ h)
  have L72 : (Sym.load 0 72 8).eval (EF k 150 m st.data) = BitVec.ofNat 64 (subOf m) := wv _ _ (by simp [fw135])
  have L48 : (Sym.load 0 48 8).eval (EF k 150 m st.data) = BitVec.ofNat 64 (rowsC m) := wv _ _ (by simp [fw135])
  have L64 : (Sym.load 0 64 8).eval (EF k 150 m st.data) = idxOf m <<< gOf m := wv _ _ (by simp [fw135])
  have L120 : (Sym.load 0 120 8).eval (EF k 150 m st.data) = cloOf m := wv _ _ (by simp [fw135])
  have L104 : (Sym.load 0 104 8).eval (EF k 150 m st.data) = vtOf m := wv _ _ (by simp [fw135])
  have hkp : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (keeps_reg c1 hq)
  have hdi : st1.data.regs.get64 .rdi = selfOf m := (hm1.regs _ _ c2).trans hA.rbx
  have hsi : st1.data.regs.get64 .rsi = blkAt m (j * subOf m) := (hm1.regs _ _ c3).trans hA.r13
  have hdx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (subOf m) := (hm1.regs _ _ c4).trans L72
  have hcx : st1.data.regs.get64 .rcx = outOf m + BitVec.ofNat 64 (32 * (j * rowsC m)) :=
    (hm1.regs _ _ c5).trans hA.r14
  have h8 : st1.data.regs.get64 .r8 = BitVec.ofNat 64 (rowsC m) := (hm1.regs _ _ c6).trans L48
  have h9 : st1.data.regs.get64 .r9 = BitVec.ofNat 64 (nnOf m) := (hm1.regs _ _ c7).trans hA.r12
  have hbp : st1.data.regs.get64 .rbp = BitVec.ofNat 64 (layOf m + gOf m) := (hm1.regs _ _ c8).trans hA.r10
  have hsp1 : rspOf st1.data = Bm m := (hm1.regs _ _ c9).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  have h15 : st1.data.regs.get64 .r15 = BitVec.ofNat 64 (j + 1) := by
    rw [hm1.regs _ _ c10]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r11) (BitVec.ofNat 64 1) = _
    rw [addE, show st.data.regs.get64 .r11 = _ from hA.r11, ← BitVec.ofNat_add]
  have hW := words_walk hm1 hwf (r := 0) (sz := 216) (by rw [c13]; rfl) rfl c11
  simp only [List.map] at hW
  obtain ⟨w8, hW⟩ := wuncons hW
  obtain ⟨w16, hW⟩ := wuncons hW
  obtain ⟨w24, hW⟩ := wuncons hW
  obtain ⟨w32, -⟩ := wuncons hW
  have w8' : X86.word st1.data.dmem (Bm m + BitVec.ofNat 64 8) = BitVec.ofNat 64 (layOf m + gOf m) :=
    w8.trans hA.r10
  have w16' : X86.word st1.data.dmem (Bm m + BitVec.ofNat 64 16) =
      idxOf m * BitVec.ofNat 64 (2 ^ gOf m) + BitVec.ofNat 64 j := by
    rw [w16]
    show BinOp.apply .or .W64 (st.data.regs.get64 .r11) ((Sym.load 0 64 8).eval (EF k 150 m st.data)) = _
    rw [orE, show st.data.regs.get64 .r11 = _ from hA.r11, L64, or_shl hj, shl_eq_mul, BitVec.add_comm]
  have hw1 : SameOutside st.data.dmem st1.data.dmem (InRange (Bm m) 40) := by
    have := hm1.sameOutside_range hwf c12 (r := 0) (sz := 216) (lo := 0) (hi := 40) rfl (rN.mono (by omega))
      (by decide)
    rwa [BitVec.add_zero] at this
  have hk1 : Kept m.dmem st1.data.dmem := hk0.trans (hm1.kept hwf)
  have hwin : ∀ q, InRange (Bm m) 40 q → Fr m q := fun q h => .inr (.inr (.inl
    (inR_sub (hpre.wNw.mono (by unfold wN; omega)) (by unfold NoWrap at rN ⊢; omega) (by omega) (by omega) h)))
  have hf1 : SameOutside m.dmem st1.data.dmem (Fr m) := (hA.mem.f.trans hw1).mono fun q h => h.elim id (hwin q)
  obtain ⟨hP', hr', hly'⟩ := recPre hpre hj hA.r1 hsp1 hdi hsi hdx hcx h8 h9 w8' (w24.trans L120) (w32.trans L104)
    hf1 hk1 (hm1.df.trans hA.mem.cf.df)
  have hlenN : lenOf st1.data = subOf m := by
    show (st1.data.regs.get64 .rdx).toNat = _; rw [hdx]; exact toN (by have := hpre.slot hj; omega)
  have hbN := hpre.bNw
  have hoN := hpre.oNw
  unfold NoWrap at hbN hoN
  have hR : RecGeo m st1.data j := by
    refine ⟨hP', hsp1, ?_, hlenN, ?_, by unfold oN; rw [hr']; rfl, hk1, hj, by unfold wsz; rw [hr']; omega⟩
    · show (st1.data.regs.get64 .rsi).toNat = _
      have := hpre.slot hj
      rw [hsi]; unfold blkAt; rw [toNat_add_ofNat _ _ (by rw [Nat.mul_comm j]; omega)]
    · show (st1.data.regs.get64 .rcx).toNat = _
      have hpw : rowsC m * cnt m = 2 ^ rOf m := by
        unfold rowsC cnt; rw [← Nat.pow_add]; congr 1; have := Nat.min_le_left (rOf m) 3; unfold gOf; omega
      have hjr : j * rowsC m + rowsC m ≤ 2 ^ rOf m := by
        rw [← hpw, ← Nat.succ_mul, Nat.mul_comm (rowsC m)]; exact Nat.mul_le_mul_right _ hj
      have hoNm : oN m = 32 * 2 ^ rOf m := rfl
      have := Nat.two_pow_pos (rOf m - gOf m)
      have hr : rowsC m = 2 ^ (rOf m - gOf m) := rfl
      rw [hcx, toNat_add_ofNat _ _ (by omega)]
  have hcf1 := CallFrame.walk1 hA.mem.cf hm1 hwf c12 (r := 0) (sz := 216) rfl (ws_av135 m) rfl
  have hfw1 := WordsAt.walk1 hA.fw hm1 hwf c12 (r := 0) (sz := 216) rfl (fw135_av m) rfl
  have hl1 : live st1.data.dmem = live st.data.dmem := AllocModel.live_congr fun i hi => hw1 _ fun h =>
    not_inRange_of_apart (apart_sub rG.symm (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      (by omega : (Bm m).toNat + 40 ≤ (Bm m).toNat + 216)) base_nw (rN.mono (by omega)) hi h
  have hnnN : nnOf st1.data = nnOf m := by
    show (st1.data.regs.get64 .r9).toNat = _; rw [h9]; exact toN (BitVec.isLt _)
  have hidx : idxOf st1.data = idxOf m * BitVec.ofNat 64 (2 ^ gOf m) + BitVec.ofNat 64 j := by
    show X86.word st1.data.dmem (rspOf st1.data + 16#64) = _; rw [hsp1]; exact w16'
  have hclo : cloOf st1.data = cloOf m := by
    show X86.word st1.data.dmem (rspOf st1.data + 24#64) = _; rw [hsp1]; exact w24.trans L120
  have hhs : hsOf st1.data = hsOf m := by unfold hsOf; rw [hclo]; exact hpre.clo.word0 hpre hf1 (by omega)
  have hmiss : ∀ {t : List (Nat × BitVec 64)}, t.all (fun p => decide (32 ≤ p.1 ∧ p.1 + 8 ≤ 216)) = true →
      ∀ p ∈ t, ∀ i < 8, ¬Fr st1.data (Bm m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := fun ht p hp i hi => by
    have := List.all_eq_true.mp ht p hp
    simp only [decide_eq_true_eq] at this
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hR.missB hpre (by omega)
  refine call_leaf hpc1 hself ⟨hP', by rw [hr', ← hn]; omega⟩ fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨⟨⟨hT, hdig, hfr2, hlv2, hsv2⟩, hrk2⟩, hrs2⟩ := hq
  have hcs : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st1.data.regs.get64 q := hsv2.1
  refine .done _ ⟨⟨hpc2, hA.big, hA.r1, hj, by rw [hsp2, hsp1], (hcs _ rfl).trans ((hkp _ (by simp)).trans hA.rbx),
    (hcs _ rfl).trans hbp, (hcs _ rfl).trans ((hkp _ (by simp)).trans hA.r12),
    (hcs _ rfl).trans ((hkp _ (by simp)).trans hA.r13), (hcs _ rfl).trans ((hkp _ (by simp)).trans hA.r14),
    (hcs _ rfl).trans h15, hfw1.keep hfr2 (hmiss (fw135_in m)),
    ⟨hcf1.call hsv2 hfr2 (hmiss (ws_in m)), (hf1.trans hfr2).mono fun q h => h.elim id (hR.fr hpre),
      fun q hq => ?_⟩,
    done150 hpre hR hr' hly' hnnN hdi hidx hhs hsi hcx hA.done hA.mem.f hw1 hT hdig hfr2⟩,
    fun q hq => by rw [hrk2 q (hk1 q hq), hl1]; exact hrk q hq, ?rs⟩
  case rs =>
    intro r q
    have h1 : RegInv st1.data.dmem := Reg0Alloc.regInv_same r (fun x => by rw [hl1]; exact hrs r x) hk1
    rw [hrs2 h1 q, hl1]
    exact hrs r q
  have h1 := hlv2 q (hk1 q hq)
  rw [hl1] at h1
  rcases hA.mem.lv q hq with h2 | h2 <;> rcases h1 with h1 | h1
  · exact .inl (h1.trans h2)
  · exact .inr h1
  · exact .inr (h1.trans h2)
  · exact .inr h1

/-- **The next chunk or the return**, with `RegKept` and `RS`. -/
theorem ret150Rg {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {j : Nat} {st : MachineState}
    (hA : At150 k m j st) (hrk : RegKept m st.data) (hrs : RS m st.data) :
    Eventually (stepX) (fun st' => (At135 k m (j + 1) st' ∧ RegKept m st'.data ∧ RS m st'.data) ∨ RetRg m st') st := by
  have g := hpre.geo
  have gs := g.sp
  have gb := g.b
  have gws := g.ws
  have gt := g.top
  obtain ⟨rM, rN, -, -, -⟩ := hpre.bm
  have hk0 : Kept m.dmem st.data.dmem := hA.mem.cf.kept
  have hwf : (EF k 0 m st.data).WF := ef_wf hpre hk0 k 0
  have hm : Match (EF k 0 m st.data) S150 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w150_c with c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  have hsub := hpre.sub
  have hc8 := cnt8 m
  have hj := hA.lt
  have wv : ∀ o v', (o, v') ∈ fw135 m → (Sym.load 0 o 8).eval (EF k 0 m st.data) = v' := fun o v' h => by
    have := List.all_eq_true.mp (fw135_in m) _ h
    simp only [decide_eq_true_eq] at this
    exact (ef_load hpre hk0 this.2).trans (hA.fw _ h)
  have L96 : (Sym.load 0 96 8).eval (EF k 0 m st.data) = BitVec.ofNat 64 (cnt m) := wv _ _ (by simp [fw135])
  have L88 : (Sym.load 0 88 8).eval (EF k 0 m st.data) = BitVec.ofNat 64 (8 * subOf m) := wv _ _ (by simp [fw135])
  have L56 : (Sym.load 0 56 8).eval (EF k 0 m st.data) = BitVec.ofNat 64 (32 * rowsC m) :=
    wv _ _ (by simp [fw135])
  have hc' : ∀ b, CmpOp.apply .ult .W64 (st.data.regs.get64 .r15) ((Sym.load 0 96 8).eval (EF k 0 m st.data)) = b →
      (b = true ↔ j + 1 < cnt m) := fun b hb => by
    rw [hA.r15, L96] at hb
    subst hb
    simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq]
    rw [toN (by omega), toN (by omega)]
  refine walk_then hp w150 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · have hlt : j + 1 < cnt m := (hc' true hc.1).mp rfl
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf c7
    have hkp : ∀ q ∈ [Reg64.rbx, .r12], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (keeps_reg c1 hq)
    refine ⟨⟨hpc1, hA.big, hA.r1, hlt, (hm1.regs _ _ c2).trans (eval_ptr rfl 40), (hkp _ (by simp)).trans hA.rbx,
      (hm1.regs _ _ c3).trans hA.rbp, (hm1.regs _ _ c4).trans hA.r15, (hkp _ (by simp)).trans hA.r12, ?_, ?_,
      by rw [hd]; exact hA.fw, ⟨⟨by rw [hd]; exact hA.mem.cf.words, hm1.df.trans hA.mem.cf.df,
        by rw [hd]; exact hA.mem.cf.kept⟩, by rw [hd]; exact hA.mem.f, by rw [hd]; exact hA.mem.lv⟩,
      by rw [hd]; exact hA.done⟩, fun q hq => by rw [hd]; exact hrk q hq, fun r q => by rw [hd]; exact hrs r q⟩
    · simp only [reg]
      rw [hm1.regs _ _ c5]
      show BinOp.apply .add .W64 ((Sym.load 0 88 8).eval (EF k 0 m st.data)) (st.data.regs.get64 .r13) = _
      rw [addE, L88, show st.data.regs.get64 .r13 = _ from hA.r13]
      unfold blkAt
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
      have e : (j + 1) * subOf m = j * subOf m + subOf m := by rw [Nat.add_mul, Nat.one_mul]
      congr 2
      omega
    · simp only [reg]
      rw [hm1.regs _ _ c6]
      show BinOp.apply .add .W64 ((Sym.load 0 56 8).eval (EF k 0 m st.data)) (st.data.regs.get64 .r14) = _
      rw [addE, L56, show st.data.regs.get64 .r14 = _ from hA.r14, BitVec.add_comm, BitVec.add_assoc,
        ← BitVec.ofNat_add]
      have e : (j + 1) * rowsC m = j * rowsC m + rowsC m := by rw [Nat.add_mul, Nat.one_mul]
      congr 2
      omega
  · have hlast : j + 1 = cnt m := by
      have := hc' false hc.1
      simp only [Bool.false_eq_true, false_iff] at this
      omega
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf c10
    have hcf := hA.mem.cf
    obtain ⟨w128, hW⟩ := wuncons hcf.words
    obtain ⟨w136, hW⟩ := wuncons hW
    obtain ⟨w144, hW⟩ := wuncons hW
    obtain ⟨w152, hW⟩ := wuncons hW
    obtain ⟨w160, hW⟩ := wuncons hW
    obtain ⟨w168, hW⟩ := wuncons hW
    obtain ⟨w176, -⟩ := wuncons hW
    have hcs : ∀ q, calleeSaved q = true → st1.data.regs.get64 q = m.regs.get64 q :=
      exit_saved hm1 rfl (rM.of_kept hk0) c9 (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, w128⟩
        · exact ⟨by decide, w136⟩
        · exact ⟨by decide, w144⟩
        · exact ⟨by decide, w152⟩
        · exact ⟨by decide, w160⟩
        · exact ⟨by decide, w168⟩) fun q hq hn => by
        exfalso
        apply hn
        have h := calleeSaved_mem hq
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hdone : Done m (cnt m) st1.data.dmem := by rw [hd, ← hlast]; exact hA.done
    have hrc : cnt m * rowsC m = 2 ^ rOf m := by
      unfold rowsC cnt; rw [← Nat.pow_add]; congr 1; have := Nat.min_le_left (rOf m) 3; unfold gOf; omega
    refine ⟨⟨⟨exit_ret (r := 0) rfl (rM.of_kept hk0) (o := 176) (by omega) w176 hpc1,
      exit_rsp hm1 rfl c8 (bm_add m 8 184 rfl), T_of_done hpre hdone, fun i hi q hq => hdone.dig i
        (by rw [hrc]; exact hi) q hq, by rw [hd]; exact hA.mem.f, by rw [hd]; exact hA.mem.lv, hcs,
      by rw [hd]; exact hcf.kept, hm1.df.trans hcf.df⟩,
      fun q hq => by rw [hd]; exact hrk q hq⟩, fun r q => by rw [hd]; exact hrs r q⟩

end

end

end X86.Pilot.TfB
