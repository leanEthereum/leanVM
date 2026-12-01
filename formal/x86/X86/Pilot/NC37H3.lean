module

public import X86.Pilot.NC37H2
public import X86.Code.F.Try_map_d5110cf3

/-!
# `induce_basis`' tables task: a product, up to `try_map`

`w180b` from the products loop's head: the bounds check `i < weights.len()` refuted, `weights[i]` copied, both
carry-less products by `t[j]` into the frame (the inner loop unrolled, its early exit refuted by `flag_rcx`), then
`try_map(reduce)` into 112 (`toC209`).
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel
open X86.Code.F.New_call_ccde8afd X86.Pilot.NC37Walks
open X86.Pilot.XmulXAt (mulF64)

@[expose] public section

def tryL : Label := X86.Code.F.Try_map_d5110cf3.sym

theorem word_vals {d : DataMem} {p : BitVec 64} {n : Nat} {l : List (BitVec 64)} (h : vals d p n = l) {j : Nat}
    (hj : j < n) : word d (p + BitVec.ofNat 64 (8 * j)) = l.getD j 0 := by
  subst h
  simp [vals, List.getD_eq_getElem?_getD, hj]

section
variable [XHostV] [AllocModel]

/-- `try_map`'s red zone, from the frame's base: in the callee window. -/
theorem zW {m c : MachineData} (hpre : Pre m) (hsp : rspOf c = B m + BitVec.ofNat 64 8) {a : BitVec 64}
    (h : InRange (ReduceMap.zOf c) 16 a) : InRange (Wn m) (stack + 296) a := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have e := (callW hpre hsp).2
  have hw := hpre.stk.wNw
  rw [show W 664 m = Wn m from rfl] at hw
  unfold NoWrap at hw
  have ez : (ReduceMap.zOf c).toNat = (rspOf c).toNat - 16 := by
    unfold ReduceMap.zOf
    rw [toNat_below (by omega_only [e, g0])]
  rw [inRange_iff (by rw [ez]; omega_only [e, g0, g3]), ez] at h
  rw [inRange_iff (by omega_only [hw]), g1]
  omega_only [h, e, g0]

/-- The products' environment: the frame, `weights[i]`, `t[j]`. -/
abbrev E180 (m d : MachineData) (i : Nat) (p2 : BitVec 64) (j : Nat) (r : BitVec 64) : Env :=
  Env.ofMachine d [(B m, 384), (wP m + BitVec.ofNat 64 (16 * i), 16), (p2 + BitVec.ofNat 64 (8 * j), 8)]
    (fun _ => 0) r

/-- **A product**: from the loop's head to `try_map`'s return. -/
theorem toC209 {k : Nat} (hp : Placed code k) (htm : Spec (Labels.label tryL) ReduceMap.Pre ReduceMap.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} {p : BitVec 64} {cL : Nat} {pL : BitVec 64} {c2 : Nat}
    {p2 pH : BitVec 64} {j : Nat} (st : MachineState) (hL : L180 k m i p cL pL c2 p2 pH j st) :
    Eventually (stepX) (C209 k m i p cL pL c2 p2 pH j) st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hq := hL.q
  have hk := hq.bs.cf.kept
  have hie := hq.ie
  have hjn := hL.jn
  have hle2 := hL.lh.le2
  have hc63 := hL.lh.c63'
  have hew := hpre.ew
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hk
  have wn := hpre.wR.nw
  unfold NoWrap at wn
  have ew : (wP m + BitVec.ofNat 64 (16 * i)).toNat = (wP m).toNat + 16 * i :=
    toNat_add_ofNat _ _ (by omega_only [wn, hie])
  have wM : Mapped st.data.dmem (wP m + BitVec.ofNat 64 (16 * i)) 16 :=
    (hpre.wR.map.shift (by omega_only [hie])).of_kept hk
  have wN : NoWrap (wP m + BitVec.ofNat 64 (16 * i)) 16 := NoWrap.shift hpre.wR.nw (by omega_only [hie]) (by decide)
  have m2 : (p2, c2 * 8) ∈ bl3 m p cL pL c2 p2 ++ [(pH, nH m * 16)] := by simp [bl3]
  have hB2 := hq.fb.blk _ m2
  have hp2 : 0 < c2 * 8 := by have := nH_pos m; omega
  have pn := hB2.nw
  unfold NoWrap at pn
  have et : (p2 + BitVec.ofNat 64 (8 * j)).toNat = p2.toNat + 8 * j :=
    toNat_add_ofNat _ _ (by omega_only [pn, hjn, hle2])
  have tM : Mapped st.data.dmem (p2 + BitVec.ofNat 64 (8 * j)) 8 := hB2.map.shift (by omega_only [hjn, hle2])
  have tN : NoWrap (p2 + BitVec.ofNat 64 (8 * j)) 8 := NoWrap.shift hB2.nw (by omega_only [hjn, hle2]) (by decide)
  have a1 := hpre.wR.w
  have a2 := blk_win hpre hB2 hp2
  have a3 := blk_apart hB2 hp2 hpre.wR.map hpre.wR.nw (by omega_only [hie])
  unfold Apart at a1 a2 a3
  rw [g1] at a1 a2
  have hwf : (E180 m st.data i p2 j (Host.addrOf (k + 209)).toBitVec).WF := by
    env_with [⟨hFm, hFn⟩, ⟨wM, wN⟩, ⟨tM, tN⟩] [g0, g2, g3, a1, a2, a3, ew, et, hie, hjn, hle2]
  have hal0 : ((E180 m st.data i p2 j (Host.addrOf (k + 209)).toBitVec).base 0).toNat % 2 ^ 4 = 0 := by
    rw [Env.base_eq (b := B m) (n := 384) rfl, g2]
    have := hpre.al
    omega_only [this, g0]
  have h0 : Match (E180 m st.data i p2 j (Host.addrOf (k + 209)).toBitVec)
      (init [384, 16, 8] [(.r12, .ptr 0 288), (.rsp, .ptr 0 16)]) st.data := match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨hq.r12.trans (eval_ptr rfl 288).symm, hq.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  have hm : Match (E180 m st.data i p2 j (Host.addrOf (k + 209)).toBitVec) S180 st.data := by
    refine ((h0.withAlign hal0).withAlias ?_).withAlias ?_
    · show st.data.regs.get64 .r14 = _
      rw [Env.base_eq (b := wP m + BitVec.ofNat 64 (16 * i)) (n := 16) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
      exact hL.r14
    · show st.data.regs.get64 .r13 = _
      rw [Env.base_eq (b := p2 + BitVec.ofNat 64 (8 * j)) (n := 8) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
      exact hL.r13
  have hld : ∀ o, o + 8 ≤ 384 → (E180 m st.data i p2 j (Host.addrOf (k + 209)).toBitVec).load 0 o 8 =
      word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho => load_eq (r := 0) rfl hFm ho
  have l24 : (E180 m st.data i p2 j (Host.addrOf (k + 209)).toBitVec).load 0 24 8 = BitVec.ofNat 64 i :=
    (hld 24 (by decide)).trans (hq.tw (24, BitVec.ofNat 64 i) (by simp [tbH, tb167]))
  have l208 : (E180 m st.data i p2 j (Host.addrOf (k + 209)).toBitVec).load 0 208 8 = cw m 40 :=
    (hld 208 (by decide)).trans (hq.bs.fw (208, cw m 40) (by simp [NC37Model.fw]))
  have lw : ∀ h < 2, (E180 m st.data i p2 j (Host.addrOf (k + 209)).toBitVec).load 1 (8 * h) 8 = wv m i h :=
    fun h hh => by
      rw [load_eq (r := 1) rfl wM (by omega), ← add_ofNat_add]
      exact ro_word hpre (Nat.le_of_lt hie) hq.bs.fr hpre.wR (by omega_only [hie, hh])
  have lt : (E180 m st.data i p2 j (Host.addrOf (k + 209)).toBitVec).load 2 0 8 = (highT m i).getD j 0 := by
    rw [load_eq (r := 2) rfl tM (by decide), add_ofNat_zero]
    exact word_vals hL.lh.hv hjn
  refine walk_then hp w180b hwf ?_ hL.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  ok_split w180b_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13
  refine ⟨fun st1 hl => ?_, fun st1 hl => ?_, fun st1 hl => ?_⟩
  · exfalso
    have c := hl.2.1.1
    dsimp only at c
    rw [ev_not, ev_cmp, ev_load, ev_load, l24, l208, ultN, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show i < 2 ^ 64 by have := (reg m .rdx).isLt; unfold eOf at hie; omega)] at c
    unfold nW at hew
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c
    omega
  rotate_left
  · exfalso
    have c := hl.2.1.1
    dsimp only at c
    rw [flag_rcx] at c
    exact absurd c (by decide)
  have hm1 : Match (E180 m st.data i p2 j (Host.addrOf (k + 209)).toBitVec) w180b.S1 st1.data := hl.1
  have hpc1 := hl.2.2
  obtain ⟨hbs1, hfb1, htw1, hbw1, -, hk1⟩ := qs_frame hpre hq rfl hm1 hwf o12 (by decide)
    (by simp [wordsAvoid, ws]) hq.tw (by simp [wordsAvoid, tbH, tb167, vecT])
  have hW : ∀ o, o + 8 ≤ 384 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym w180b.S1.mem 0 o 8).eval (E180 m st.data i p2 j (Host.addrOf (k + 209)).toBitVec) :=
    fun o ho => hm1.word hwf (r := 0) (sz := 384) (by rw [o13]; rfl) rfl ho
  have hcf1 := hbs1.cf
  have hkm1 := hcf1.kept
  have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := (hm1.regs .rsp _ o4).trans (eval_ptr rfl 8)
  have hdi1 : ReduceMap.outOf st1.data = B m + BitVec.ofNat 64 112 := (hm1.regs .rdi _ o3).trans (eval_ptr rfl 112)
  have hsi1 : ReduceMap.inOf st1.data = B m + BitVec.ofNat 64 48 := (hm1.regs .rsi _ o2).trans (eval_ptr rfl 48)
  obtain ⟨fm1, fn1⟩ := frame_ok hpre hkm1
  have e8 := fr_nat hpre (o := 8) (by decide)
  have e48 := fr_nat hpre (o := 48) (by decide)
  have e112 := fr_nat hpre (o := 112) (by decide)
  have ez : (ReduceMap.zOf st1.data).toNat = (B m).toNat - 8 := by
    unfold ReduceMap.zOf
    rw [toNat_below (by rw [hsp1, e8]; omega_only [g0, g2]), hsp1, e8]
    omega_only [g0, g2]
  obtain ⟨zm, zn⟩ := win_part hpre hkm1 (b := ReduceMap.zOf st1.data) (n := 24) (by rw [ez]; omega_only [g0, g2])
    (by rw [ez]; omega_only [g0, g2])
  have hP : ReduceMap.Pre st1.data := by
    refine ⟨by rw [hdi1]; exact fm1.shift (by decide), by rw [hdi1]; exact NoWrap.shift fn1 (by decide) (by decide),
      by rw [hsi1]; exact fm1.shift (by decide), by rw [hsi1]; exact NoWrap.shift fn1 (by decide) (by decide),
      by rw [hsp1, e8]; omega_only [g0, g2], zm, zn, ?_, ?_, ?_⟩ <;> unfold Apart
    · rw [hdi1, hsi1, e112, e48]; omega_only []
    · rw [hdi1, ez, e112]; omega_only [g0, g2]
    · rw [hsi1, ez, e48]; omega_only [g0, g2]
  have wG := hpre.stk.wG
  have wNw := hpre.stk.wNw
  rw [show W 664 m = Wn m from rfl] at wG wNw
  refine CallFrame.step hcf1 hpc1 htm hP
    (X := fun q => InRange (ReduceMap.outOf st1.data) 16 q ∨ InRange (ReduceMap.zOf st1.data) 16 q)
    (fun d' hq' => ⟨hq'.2.1, hq'.2.2⟩) (fun q hq' j' hj hx => ?_) fun st2 hpc2 hsp2 hq2 hcf2 hcs2 => .done _ ?_
  · have hql := ws_le q hq'
    rcases hx with hx | hx
    · rw [hdi1] at hx
      exact fr_disj hpre (o := 112) (n := 16) (by decide) hql.2 hj (by omega) hx
    · exact fr_notCall hpre hkm1 (o := q.1) (by omega) hql.2 hj (.inr (.inr (zW hpre hsp1 hx)))
  obtain ⟨hw2, hfr2, hsv2⟩ := hq2
  have hkd : Kept st1.data.dmem st2.data.dmem := hsv2.2.1
  have hXW : ∀ a, (InRange (ReduceMap.outOf st1.data) 16 a ∨ InRange (ReduceMap.zOf st1.data) 16 a) →
      Wr m st1.data.dmem i a ∧ ¬InRange base size a := fun a h => by
    rcases h with h | h
    · rw [hdi1] at h
      exact wr_range hpre (by decide) h
    · exact ⟨wr_callee hpre hkm1 (.inr (.inr (zW hpre hsp1 h))),
        fun hb => not_both wG wNw base_nw (win_wide (by omega) (zW hpre hsp1 h)) hb⟩
  have hlv := live_nreg hfr2 fun a h => (hXW a h).2
  have hbs2 := hbs1.gen hpre (Nat.le_of_lt hie) hcf2 (keptX_of hkd) hfr2 (fun a h => (hXW a h).1)
    (fun a _ => hlv a) (fun _ _ _ x _ => hlv x.1)
  have hfb2 := hfb1.gen hpre (Nat.le_of_lt hie) hkm1 hfr2 (fun a h => (hXW a h).1)
    (fun x hx => (hfb1.blk x hx).map.of_kept hkd) (fun x _ => hlv x.1)
  have hbw2 : ∀ y ∈ bl3 m p cL pL c2 p2 ++ [(pH, nH m * 16)], ∀ o, o + 8 ≤ y.2 →
      word st2.data.dmem (y.1 + BitVec.ofNat 64 o) = word st.data.dmem (y.1 + BitVec.ofNat 64 o) :=
    fun y hy o ho => (hfb1.word hfr2 hy (fun a ha hx => blk_notCall hpre (hfb1.blk y hy) ha (o := 112) (n' := 16)
      (by decide) (by
        rcases hx with hx | hx
        · rw [hdi1] at hx
          exact .inr (.inr (.inr hx))
        · exact .inr (.inr (.inl (zW hpre hsp1 hx)))) ) ho).trans (hbw1 y hy o ho)
  have htw2 : WordsAt st2.data.dmem (B m) (tbH m i cL pL c2 p2 pH) :=
    tw_call hpre hkm1 htw1 (fun q hq' => by
      simp only [tbH, tb167, vecT, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with (((rfl | rfl) | rfl | rfl | rfl) | rfl | rfl | rfl) | rfl | rfl | rfl <;>
        exact ⟨by dsimp only; omega, by dsimp only; omega⟩) hfr2 (Y := InRange (B m + BitVec.ofNat 64 112) 16)
      (fun a h => by
        rcases h with h | h
        · rw [hdi1] at h
          exact .inr (.inr (.inr h))
        · exact .inr (.inr (.inl (zW hpre hsp1 h))))
      fun q hq' j' hj hx => by
        simp only [tbH, tb167, vecT, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with (((rfl | rfl) | rfl | rfl | rfl) | rfl | rfl | rfl) | rfl | rfl | rfl <;>
          exact fr_disj hpre (o := 112) (n := 16) (by decide) (by dsimp only; omega) hj (by dsimp only; omega) hx
  have hin : ∀ o, o + 8 ≤ 32 → word st1.data.dmem (ReduceMap.inOf st1.data + BitVec.ofNat 64 o) =
      word st1.data.dmem (B m + BitVec.ofNat 64 (48 + o)) := fun o _ => by rw [hsi1, add_ofNat_add]
  have hprod : ∀ h < 2, word st2.data.dmem (B m + BitVec.ofNat 64 (112 + 8 * h)) = hiW m i j h := fun h hh => by
    have e := hw2 h hh
    rw [hdi1, ← add_ofNat_add, hin (16 * h) (by omega), hin (16 * h + 8) (by omega)] at e
    rw [e]
    rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
    · rw [hW 48 (by decide), hW 56 (by decide), o8, o9, prS_lane0, prS_lane1]
      show mulF64 _ _ = _
      rw [show (0 : Nat) = 8 * 0 from rfl, lw 0 (by decide), lt]
      rfl
    · rw [hW 64 (by decide), hW 72 (by decide), o10, o11, prS_lane0, prS_lane1]
      show mulF64 _ _ = _
      rw [show (8 : Nat) = 8 * 1 from rfl, lw 1 (by decide), lt]
      rfl
  have hcs : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := hcs2
  refine ⟨hpc2, ⟨hq.si, hie, hbs2, by rw [hsp2, hsp1, BitVec.add_assoc]; rfl,
      (hcs .r12 rfl).trans ((hm1.regs .r12 _ o5).trans (eval_ptr rfl 288)), hfb2,
      X86.Cfg.WordsAt.append htw2 fun q hq' => ?_⟩, hjn,
    (hcs .rbx rfl).trans ((hm1.regs .rbx (.reg .rbx) (keeps_reg o1 (by simp))).trans hL.rbx), ?_,
    (hcs .r14 rfl).trans ((hm1.regs .r14 (.reg .r14) (keeps_reg o1 (by simp))).trans hL.r14),
    (hcs .r15 rfl).trans ((hm1.regs .r15 (.reg .r15) (keeps_reg o1 (by simp))).trans hL.r15),
    (hcs .rbp rfl).trans ((hm1.regs .rbp (.reg .rbp) (keeps_reg o1 (by simp))).trans hL.rbp),
    ⟨hL.lh.c63, hL.lh.le, ?_, hc63, hle2, ?_⟩, fun j' hj' h hh => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl
    · exact hprod 0 (by decide)
    · exact hprod 1 (by decide)
  · refine (hcs .r13 rfl).trans ((hm1.regs .r13 _ o6).trans ?_)
    rw [ev_bin, ev_lit, ev_reg, show (E180 m st.data i p2 j (Host.addrOf (k + 209)).toBitVec).regs .r13 =
      p2 + BitVec.ofNat 64 (8 * j) from hL.r13]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show 8 * (j + 1) = 8 * j + 8 by omega, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 8),
      BitVec.add_assoc]
  · rw [vals_of (hbw2 (pL, cL * 8) (by simp [bl3])) (by have := hL.lh.le; dsimp only; omega)]
    exact hL.lh.lv
  · rw [vals_of (hbw2 (p2, c2 * 8) (by simp [bl3])) (by dsimp only; omega)]
    exact hL.lh.hv
  · rw [hbw2 (pH, nH m * 16) (by simp) _ (by dsimp only; omega)]
    exact hL.hw j' hj' h hh

end

end

end X86.Pilot.NC37Model
