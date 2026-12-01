module

public import X86.Pilot.NC39CH109
public import X86.Pilot.NC39CT132
public import X86.Pilot.NC39CA244
public import X86.Cfg.SpecWNC39Kit
public import X86.Cfg.SpecWXTac
public import X86.Cfg.SpecWMemset
public import X86.Cfg.SpecWBlock
public import X86.Cfg.SpecWFieldMul

/-!
# `eq_sums`' fold block task, every step's writes confined: rows, columns, the slot update

The pilot's `h109Ok`, `t132Ok`, `a244Ok` over `wstepX Alloc.Reg (NC39Iface.Wt m)`: the walks write the frame's words
(`wtG`), the update one element of the vector's block (`wtBlk`).
-/

namespace X86.Pilot.NC39CH109

open X86.Sym X86.Cfg X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39CWalks X86.Pilot.NC39Model
open X86.Pilot.NC39CKit X86.Pilot.NC39CVals X86.Alloc X86.AllocModel
open X86.Pilot.NC39Model

@[expose] public section

theorem w109_w : allWithin (run code jumps cuts 109 S109) [(0, 8, 328)] = true := by decide +kernel

variable [AllocModel] [XHostV]

/-- **A row's head**: the first column's test. -/
theorem h109OkW {k : Nat} (hp : Placed code k) : NC39Iface.H109OkW k := by
  intro m hpre b i h p st hH
  have hc := hH.hc
  have hBk := hc.rw.bk
  have hB := hBk.bs
  have hb : b ≤ eOf m := Nat.le_of_lt hBk.lt
  obtain ⟨g0, g1, g2, g3⟩ := gp hpre
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hmL := hpre.lbC.map.of_kept hB.cf.kept
  have hmC := hpre.cC.map.of_kept hB.cf.kept
  have a01 := ro_apartG hpre hpre.lbC
  have a02 := ro_apartG hpre hpre.cC
  have a12 := hpre.lbc
  let E := Env.ofMachine st.data [(G m, 336), (lbP m, 1), (cP m, 16)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmL, hpre.lbC.nw⟩, ⟨hmC, hpre.cC.nw⟩, trivial⟩
    (by simp [E, a01, a02, a12])
  have hlb : E.load 1 0 1 = wordN m.dmem (lbP m) 1 := by
    rw [load_eqN (r := 1) rfl hmL (by decide), BitVec.add_zero]
    exact hB.frame.wordN fun j hj hx => ro_notXT hpre hb hpre.lbC hj hx
  have hc0 : E.load 2 0 8 = colP m := by
    rw [load_eq (r := 2) rfl hmC (by decide), BitVec.add_zero]
    exact ro_word0 hpre hb hB.frame hpre.cC (by decide)
  have hc8 : E.load 2 8 8 = colLW m := by
    rw [load_eq (r := 2) rfl hmC (by decide)]
    exact ro_word hpre hb hB.frame hpre.cC (o := 8) (by decide)
  have hz0 : z0S.eval E = z0W m h := by
    show BinOp.apply .shl .W64 (E.regs .rdi) (UnOp.apply (.zext .W8) .W32 (E.load 1 0 1)) = _
    rw [shl_zext, hlb, show E.regs .rdi = _ from hH.rdi]
    rfl
  have hmn : mnS.eval E = BitVec.ofNat 64 (nz m) := by
    show (if CmpOp.apply .ult .W64 (E.regs .rsi) (E.load 2 8 8) = true then E.regs .rsi else E.load 2 8 8) = _
    rw [show E.regs .rsi = _ from hH.rsi, hc8, min_ite]
    rfl
  have hc16 : c16S.eval E = colP m - 16#64 := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551600) (E.load 2 0 8) = _
    rw [sub16, hc0]
  have hm : Match E S109 st.data := by
    have h0 : Match E (init [336, 1, 16] ptrs) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hBk.rg.r12.trans (eval_ptr rfl 264).symm,
        hBk.rg.r13.trans (eval_ptr rfl 80).symm, hBk.rg.rsp.trans (eval_ptr rfl 16).symm, trivial⟩
        trivial trivial trivial
    refine ((h0.withAlign (r := 0) (k := 4) ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := G m) (n := 336) rfl]; exact g2
    · rw [Env.base_eq (b := lbP m) (n := 1) rfl, show (Sym.load 0 200 8).eval E = E.load 0 200 8 from rfl,
        load_eq (r := 0) rfl hmG (by decide)]
      exact hc.w200.trans (by simp)
    · rw [Env.base_eq (b := cP m) (n := 16) rfl, show (Sym.load 0 192 8).eval E = E.load 0 192 8 from rfl,
        load_eq (r := 0) rfl hmG (by decide)]
      exact hc.w192.trans (by simp)
  ok_split w109_0 with hkp hrg hmem hww hrr
  refine walk_thenWX hp w109 hwf (by walk_ret)
    (allWithin_box w109 w109_w (r := 0) (lo := 8) (hi := 328) rfl (by decide) (wtG hpre)) hH.pc hm ⟨fun st1 ⟨hm1, _,
        hpc1⟩ => .done _ ?_, trivial⟩
  have hd : SameOutside st.data.dmem st1.data.dmem (X216 m) :=
    (hm1.sameOutside_within hwf hww).mono fun q ⟨pp, hpp, b', sz', hbq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpp
      subst hpp
      have e : some (G m, 336) = some (b', sz') := hbq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      exact ⟨h1, h2⟩
  have hk := hm1.kept hwf
  have hX : ∀ q, X216 m q → W m p q := fun q hq => x216_W hpre hq
  have fk : ∀ o, o + 8 ≤ 216 → fwd m st1.data o = fwd m st.data o := fun o ho =>
    hd.word (x216_miss hpre (.inl ho) (by omega))
  have hws : ∀ e ∈ ws m, ∀ j < 8, ¬X216 m (G m + BitVec.ofNat 64 e.1 + BitVec.ofNat 64 j) := by
    intro e he
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact x216_miss hpre (by simp) (by simp)
  have hacc := acc_keepW hpre hb hBk.acc hd hX hk fun o ho => x216_miss hpre (by omega) (by omega)
  have hBs : Bs m b st1.data :=
    ⟨CallFrame.keep hB.cf hd hws hm1.df hk, done_keepW hpre hb hBk.acc hB.done hd hX hk,
      xt_keepW hBk.acc hB.frame hd hX⟩
  have hBk1 : Bk m b p st1.data := ⟨hBk.ge, hBk.lt, hBs, rg_of hm1 rfl (ptrs_sub hrg), hacc,
    (fk 104 (by decide)).trans hBk.w104, (fk 120 (by decide)).trans hBk.w120, (fk 128 (by decide)).trans hBk.w128⟩
  have hRw : Rw m b p st1.data := ⟨hBk1, (fk 112 (by decide)).trans hc.rw.w112, hc.rw.lohi,
    (fk 152 (by decide)).trans hc.rw.w152, (fk 160 (by decide)).trans hc.rw.w160,
    (fk 176 (by decide)).trans hc.rw.w176⟩
  have hc1 : Hc m b i h p st1.data := ⟨hRw, hc.i1, hc.i2, (fk 168 (by decide)).trans hc.w168,
    (fk 184 (by decide)).trans hc.w184, (fk 192 (by decide)).trans hc.w192, (fk 200 (by decide)).trans hc.w200,
    (fk 208 (by decide)).trans hc.w208, hc.hge, hc.hlt⟩
  have rr : ∀ {q : Reg64} {s : Sym}, (q, s) ∈ ptrs ++ [(.rax, c16S), (.rbx, .lit 0), (.rdx, mxS),
      (.rdi, .bin .add .W64 (.reg .rdi) (.lit 1)), (.rbp, .reg .rdi), (.r9, z0S), (.r10, mnS), (.r11, c16S)] →
      st1.data.regs.get64 q = s.eval E := fun hq => hm1.regs _ _ (regs_of hrg hq)
  have rk : ∀ q ∈ [Reg64.rsi, .r8, .r14], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (kp_of hkp hq)
  refine ⟨hpc1, ⟨hc1, ?_, ?_, (rr (q := .rbp) (s := .reg .rdi) (by simp)).trans hH.rdi,
    (rk .r8 (by simp)).trans hH.r8, (rr (q := .r9) (s := z0S) (by simp)).trans hz0,
    (rr (q := .r10) (s := mnS) (by simp)).trans hmn, (rr (q := .r11) (s := c16S) (by simp)).trans hc16,
    (rk .rsi (by simp)).trans hH.rsi, (rk .r14 (by simp)).trans hH.r14, rr (q := .rbx) (s := .lit 0) (by simp),
    fun t ht => ?_⟩, Nat.zero_le _, ?_, ?_⟩
  · unfold fwd
    rw [hm1.word hwf (r := 0) (sz := 336) (by rw [hrr]; rfl) rfl (o := 216) (by decide),
      mem_of hmem (o := 216) (s := .bin .mul .W64 z0S (.lit 8)) (by simp)]
    show BinOp.apply .mul .W64 (z0S.eval E) (BitVec.ofNat 64 8) = _
    rw [hz0, mul8]
  · rw [rr (q := .rdi) (s := .bin .add .W64 (.reg .rdi) (.lit 1)) (by simp)]
    show BinOp.apply .add .W64 (E.regs .rdi) (BitVec.ofNat 64 1) = _
    rw [show E.regs .rdi = _ from hH.rdi, add_eq, ← BitVec.ofNat_add]
  · have hn : nA m ≠ 0 := by omega
    exact (hd.word128 fun j hj hx => x216_notBlk hpre hBk.acc hn hx (by
      rw [add_off]; exact inRange_add (hBk.acc.blk hn).nw (by omega))).trans (hH.vals t ht)
  · rw [rr (q := .rdx) (s := mxS) (by simp)]
    show (if ((!CmpOp.apply .ult .W64 (BitVec.ofNat 64 0) (mnS.eval E)) &&
      !CmpOp.apply .eq .W64 (BitVec.ofNat 64 0) (mnS.eval E)) = true then BitVec.ofNat 64 0 else mnS.eval E) = _
    rw [hmn]
    exact max0_ite
  · rw [rr (q := .rax) (s := c16S) (by simp), hc16]
    simp

end

end X86.Pilot.NC39CH109

namespace X86.Pilot.NC39CT132

open X86.Sym X86.Cfg X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39CWalks X86.Pilot.NC39Model
open X86.Pilot.NC39CKit X86.Pilot.NC39CVals X86.Alloc X86.AllocModel
open X86.Pilot.NC39Model

@[expose] public section

theorem w132_w : allWithin (run code jumps cuts 132 S132) [(0, 8, 328)] = true := by decide +kernel

variable [AllocModel] [XHostV]

/-- **A column's test**. -/
theorem t132OkW {k : Nat} (hp : Placed code k) : NC39Iface.T132OkW k := by
  intro m hpre b i h t p st hT
  have hc := hT.tc.hc
  obtain ⟨hmG, hnG⟩ := mapG hpre hc.rw.bk.bs.cf.kept
  let E := Env.ofMachine st.data [(G m, 336)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S132 st.data := by
    have h0 : Match E (init [336] ptrs) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hc.rw.bk.rg.r12.trans (eval_ptr rfl 264).symm,
        hc.rw.bk.rg.r13.trans (eval_ptr rfl 80).symm, hc.rw.bk.rg.rsp.trans (eval_ptr rfl 16).symm, trivial⟩
        trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 336) rfl]; exact (gp hpre).2.2.1)
  have hnz := nz_lt m
  have ht2 := hT.t2
  have hh1 : h1 m i < 2 ^ 64 := (h1W m i).isLt
  have hlt := hc.hlt
  have hge := hc.hge
  have heq : ∀ c : Bool, (SBool.cmp .eq .W64 (.reg .rdx) (.reg .rbx)).eval E = c → (c = true ↔ t = nz m) := by
    intro c hc'
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval] at hc'
    rw [show E.regs .rdx = _ from hT.rdx, show E.regs .rbx = _ from hT.tc.rbx] at hc'
    rw [← hc', beq_iff_eq]
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      rw [ofNat_toNat_lt hnz, ofNat_toNat_lt (by omega)] at this
      omega
    · intro e; rw [e]
  have hult : ∀ c : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rdi) (.load 0 208 8))).eval E = c →
      (c = true ↔ h1 m i ≤ h + 1) := by
    intro c hc'
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval] at hc'
    rw [show E.regs .rdi = _ from hT.tc.rdi, show E.load 0 208 8 = _ from
      (load_eq (r := 0) rfl hmG (by decide)).trans hc.w208] at hc'
    rw [← hc']
    simp only [BitVec.ult, ofNat_toNat_lt (show h + 1 < 2 ^ 64 by omega), Bool.not_eq_true', decide_eq_false_iff_not]
    unfold h1
    omega
  ok_split w132_0 with hkp0 hpt0 hmem0 hrr0
  ok_split w132_1 with hkp1 hpt1 hmem1 hrr1
  have after : ∀ {S : SState} (st1 : MachineState), Match E S st1.data → kp S kp132 = true →
      regsAre S ptrs = true → S.mem = [] → Tc m b i h t p st1.data ∧ st1.data.dmem = st.data.dmem ∧
        ∀ q ∈ kp132, st1.data.regs.get64 q = st.data.regs.get64 q := by
    intro S st1 hm1 hkp hpt hmem
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hmem
    have hr : ∀ q ∈ kp132, st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => hm1.regs q _ (kp_of hkp hq)
    exact ⟨tc_keep hT.tc hd hm1.df (rg_of hm1 rfl hpt) hr, hd, hr⟩
  refine walk_thenWX hp w132 hwf (by walk_ret)
    (allWithin_box w132 w132_w (r := 0) (lo := 8) (hi := 328) rfl (by decide) (wtG hpre)) hT.pc hm ⟨fun st1 ⟨hm1, hc1,
        hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr (.inl ?_)), fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr (.inr ?_)),
    trivial⟩
  · have hte := (heq _ hc1.2.1).mp rfl
    have he := (hult _ hc1.1).mp rfl
    obtain ⟨hT1, -, -⟩ := after st1 hm1 hkp0 hpt0 hmem0
    subst hte
    exact ⟨hpc1, hT1.hc.rw, hc.i1, hc.i2, hT1.hc.w168, hT1.rsi, hT1.r14,
      vt_end hT1.vals hc.hge (by omega) hc.i1⟩
  · have hte := (heq _ hc1.2.1).mp rfl
    have hne : ¬h1 m i ≤ h + 1 := fun h' => absurd ((hult _ hc1.1).mpr h') (by decide)
    obtain ⟨hT1, -, -⟩ := after st1 hm1 hkp0 hpt0 hmem0
    subst hte
    exact ⟨hpc1, { hT1.hc with hge := by omega, hlt := by omega }, hT1.rdi, hT1.r8, hT1.rsi, hT1.r14,
      vt_next hT1.vals hc.hge⟩
  · have hne : t ≠ nz m := fun h' => absurd ((heq _ hc1.1).mpr h') (by decide)
    obtain ⟨hT1, -, hr⟩ := after st1 hm1 hkp1 hpt1 hmem1
    exact ⟨hpc1, hT1, by omega, (hr .rdx (by simp [kp132])).trans hT.rdx,
      (hr .rax (by simp [kp132])).trans hT.rax⟩

end

end X86.Pilot.NC39CT132

namespace X86.Pilot.NC39CA244

open X86.Sym X86.Cfg X86.Model X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39CWalks
open X86.Pilot.NC39Model X86.Pilot.NC39CKit X86.Pilot.NC39CVals X86.Alloc X86.AllocModel
open X86.Pilot.NC39Model

@[expose] public section

theorem w244_w : allWithin (run code jumps cuts 244 S244) [(1, 0, 16)] = true := by decide +kernel

variable [AllocModel] [XHostV]

/-- **Back from `field::mul`**: the slot updated, the next column's test. -/
theorem a244OkW {k : Nat} (hp : Placed code k) : NC39Iface.A244OkW k := by
  intro m hpre b i h t p st hA
  have hc := hA.hc
  have hBk := hc.rw.bk
  have hB := hBk.bs
  have hb : b ≤ eOf m := Nat.le_of_lt hBk.lt
  have ht := hA.t2
  have hnzA : nz m ≤ nA m := Nat.min_le_right _ _
  have hn : nA m ≠ 0 := by omega
  have h16 := hpre.n16
  obtain ⟨g0, g1, g2, g3⟩ := gp hpre
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hBl := hBk.acc.blk hn
  have hnw := hBl.nw
  unfold NoWrap at hnw
  have hmS : Mapped st.data.dmem (p + BitVec.ofNat 64 (16 * t)) 16 := hBl.map.shift (by omega)
  have hnS : NoWrap (p + BitVec.ofNat 64 (16 * t)) 16 := hBl.nw.shift (by omega) (by decide)
  have a01 := apart_frame_blk hpre hBk.acc hn (o := 16 * t) (n' := 16) (by omega) (by decide)
  have eS : (p + BitVec.ofNat 64 (16 * t)).toNat = p.toNat + 16 * t := toNat_add_ofNat _ _ (by omega)
  let E := Env.ofMachine st.data [(G m, 336), (p + BitVec.ofNat 64 (16 * t), 16)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmS, hnS⟩, trivial⟩ (by simp [E, a01])
  have ld0 : ∀ o, o + 8 ≤ 336 → E.load 0 o 8 = fwd m st.data o := fun o ho => load_eq (r := 0) rfl hmG ho
  have hm : Match E S244 st.data := by
    have h0 : Match E (init [336, 16] ptrs) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hBk.rg.r12.trans (eval_ptr rfl 264).symm,
        hBk.rg.r13.trans (eval_ptr rfl 80).symm, hBk.rg.rsp.trans (eval_ptr rfl 16).symm, trivial⟩
        trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 4) ?_).withAlias ?_
    · rw [Env.base_eq (b := G m) (n := 336) rfl]; exact g2
    · rw [Env.base_eq (b := p + BitVec.ofNat 64 (16 * t)) (n := 16) rfl]
      exact hA.r15.trans (by simp)
  ok_split w244_0 with hkp hrg hmem hww hrr
  refine walk_thenWX hp w244 hwf (by walk_ret)
    (allWithin_box w244 w244_w (r := 1) (lo := 0) (hi := 16) rfl (by decide)
      (wtBlk hBl (by omega_only [ht, hnzA]))) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hd : SameOutside st.data.dmem st1.data.dmem (fun q => (p + BitVec.ofNat 64 (16 * t)).toNat ≤ q.toNat ∧
      q.toNat < (p + BitVec.ofNat 64 (16 * t)).toNat + 16) :=
    (hm1.sameOutside_within hwf hww).mono fun q ⟨pp, hpp, b', sz', hbq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpp
      subst hpp
      have e : some (p + BitVec.ofNat 64 (16 * t), 16) = some (b', sz') := hbq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      exact ⟨h1, h2⟩
  have hk := hm1.kept hwf
  have xB : ∀ q, (p + BitVec.ofNat 64 (16 * t)).toNat ≤ q.toNat ∧
      q.toNat < (p + BitVec.ofNat 64 (16 * t)).toNat + 16 → InRange p (16 * nA m) q := fun q hq => by
    rw [inRange_iff hBl.nw]; omega
  have hX : ∀ q, _ → W m p q := fun q hq => .inr ⟨hn, xB q hq⟩
  have miss : ∀ o, o + 8 ≤ 336 → ∀ j < 8, ¬((p + BitVec.ofNat 64 (16 * t)).toNat ≤
      (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat ∧ (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat <
        (p + BitVec.ofNat 64 (16 * t)).toNat + 16) := fun o ho j hj hx => by
    have := xB _ hx
    rw [add_off] at this
    exact frame_notBlk hpre hBk.acc hn (by omega) this
  have fk : ∀ o, o + 8 ≤ 336 → fwd m st1.data o = fwd m st.data o := fun o ho => hd.word (miss o ho)
  have hws : ∀ e ∈ ws m, e.1 + 8 ≤ 336 := by
    intro e he
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hacc := acc_keepW hpre hb hBk.acc hd hX hk fun o ho => miss o (by omega)
  have hBs : Bs m b st1.data :=
    ⟨CallFrame.keep hB.cf hd (fun e he => miss e.1 (hws e he)) hm1.df hk,
      done_keepW hpre hb hBk.acc hB.done hd hX hk, xt_keepW hBk.acc hB.frame hd hX⟩
  have hBk1 : Bk m b p st1.data := ⟨hBk.ge, hBk.lt, hBs, rg_of hm1 rfl
    (List.all_eq_true.mpr fun x hx => List.all_eq_true.mp hrg x (List.mem_append_left _ hx)), hacc,
    (fk 104 (by decide)).trans hBk.w104, (fk 120 (by decide)).trans hBk.w120, (fk 128 (by decide)).trans hBk.w128⟩
  have hRw : Rw m b p st1.data := ⟨hBk1, (fk 112 (by decide)).trans hc.rw.w112, hc.rw.lohi,
    (fk 152 (by decide)).trans hc.rw.w152, (fk 160 (by decide)).trans hc.rw.w160,
    (fk 176 (by decide)).trans hc.rw.w176⟩
  have hc1 : Hc m b i h p st1.data := ⟨hRw, hc.i1, hc.i2, (fk 168 (by decide)).trans hc.w168,
    (fk 184 (by decide)).trans hc.w184, (fk 192 (by decide)).trans hc.w192, (fk 200 (by decide)).trans hc.w200,
    (fk 208 (by decide)).trans hc.w208, hc.hge, hc.hlt⟩
  have rr : ∀ {q : Reg64} {s : Sym}, (q, s) ∈ ptrs ++ [(.rax, .bin .add .W64 (.load 0 224 8) (.bin .shl .W64
      (.reg .rbx) (.lit 4))), (.rdx, mx2S), (.rsi, .load 0 24 8), (.rdi, .bin .add .W64 (.reg .rbp) (.lit 1)),
      (.r8, .load 0 184 8), (.r9, .load 0 240 8), (.r10, .load 0 232 8), (.r11, .load 0 224 8)] →
      st1.data.regs.get64 q = s.eval E := fun hq => hm1.regs _ _ (regs_of hrg hq)
  have rk : ∀ q ∈ [Reg64.rbx, .rbp, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (kp_of hkp hq)
  have hnz : nz m < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (colLW m).isLt
  -- the slot's new words
  have wlo : word st1.data.dmem (p + BitVec.ofNat 64 (16 * t)) =
      word st.data.dmem (p + BitVec.ofNat 64 (16 * t)) ^^^ (prod m h t).extractLsb' 0 64 := by
    have := hm1.word hwf (r := 1) (sz := 16) (by rw [hrr]; rfl) rfl (o := 0) (by decide)
    rw [BitVec.add_zero] at this
    rw [this, mem_of hmem (o := 0) (s := .bin .xor .W64 (.load 1 0 8) (.reg .rax)) (by simp)]
    show BinOp.apply .xor .W64 (E.load 1 0 8) (E.regs .rax) = _
    rw [load_eq (r := 1) rfl hmS (by decide), BitVec.add_zero, show E.regs .rax = _ from hA.rax, xor_eq]
  have whi : word st1.data.dmem (p + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 8) =
      word st.data.dmem (p + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 8) ^^^ (prod m h t).extractLsb' 64 64 := by
    rw [hm1.word hwf (r := 1) (sz := 16) (by rw [hrr]; rfl) rfl (o := 8) (by decide),
      mem_of hmem (o := 8) (s := .bin .xor .W64 (.load 1 8 8) (.reg .rdx)) (by simp)]
    show BinOp.apply .xor .W64 (E.load 1 8 8) (E.regs .rdx) = _
    rw [load_eq (r := 1) rfl hmS (by decide), show E.regs .rdx = _ from hA.rdx, xor_eq]
  have w128 : word128 st1.data.dmem (p + BitVec.ofNat 64 (16 * t)) =
      word128 st.data.dmem (p + BitVec.ofNat 64 (16 * t)) ^^^ prod m h t := by
    unfold word128
    rw [wlo, whi, ← xor_append, ← split128]
  have hterm : term m h t = prod m h t := by
    unfold term
    simp only [ht, hA.hit, and_self, ↓reduceIte]
  have hvals : VT m b i h (t + 1) p st1.data.dmem := by
    intro t' ht'
    by_cases e : t' = t
    · subst e
      rw [w128, hA.vals t' ht', hterm]
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self]
      exact congrArg (· ^^^ prod m h t') BitVec.xor_zero
    · have hlt : (if t' < t + 1 then term m h t' else 0) = (if t' < t then term m h t' else 0) := by
        by_cases h1 : t' < t
        · simp only [h1, show t' < t + 1 by omega, ↓reduceIte]
        · simp only [h1, show ¬t' < t + 1 by omega, ↓reduceIte]
      rw [hlt]
      refine (hd.word128 fun j hj hx => ?_).trans (hA.vals t' ht')
      have e2 : (p + BitVec.ofNat 64 (16 * t' + j)).toNat = p.toNat + (16 * t' + j) :=
        toNat_add_ofNat _ _ (by omega)
      rw [add_off, e2, eS] at hx
      omega
  refine ⟨hpc1, ⟨hc1, (fk 216 (by decide)).trans hA.w216, ?_, (rk .rbp (by simp)).trans hA.rbp,
    (rr (q := .r8) (s := .load 0 184 8) (by simp)).trans ((ld0 184 (by decide)).trans hc.w184),
    (rr (q := .r9) (s := .load 0 240 8) (by simp)).trans ((ld0 240 (by decide)).trans hA.sv.w240),
    (rr (q := .r10) (s := .load 0 232 8) (by simp)).trans ((ld0 232 (by decide)).trans hA.sv.w232),
    (rr (q := .r11) (s := .load 0 224 8) (by simp)).trans ((ld0 224 (by decide)).trans hA.sv.w224),
    (rr (q := .rsi) (s := .load 0 24 8) (by simp)).trans ((ld0 24 (by decide)).trans hBk.acc.len),
    (rk .r14 (by simp)).trans hA.r14, (rk .rbx (by simp)).trans hA.rbx, hvals⟩, ht, ?_, ?_⟩
  · rw [rr (q := .rdi) (s := .bin .add .W64 (.reg .rbp) (.lit 1)) (by simp)]
    show BinOp.apply .add .W64 (E.regs .rbp) (BitVec.ofNat 64 1) = _
    rw [show E.regs .rbp = _ from hA.rbp, add_eq, ← BitVec.ofNat_add]
  · rw [rr (q := .rdx) (s := mx2S) (by simp)]
    show (if ((!CmpOp.apply .ult .W64 (E.regs .rbx) (E.load 0 232 8)) &&
      !CmpOp.apply .eq .W64 (E.regs .rbx) (E.load 0 232 8)) = true then E.regs .rbx else E.load 0 232 8) = _
    rw [show E.regs .rbx = _ from hA.rbx, (ld0 232 (by decide)).trans hA.sv.w232]
    exact max_ite (by omega) hnz
  · rw [rr (q := .rax) (s := .bin .add .W64 (.load 0 224 8) (.bin .shl .W64 (.reg .rbx) (.lit 4))) (by simp)]
    show BinOp.apply .add .W64 (E.load 0 224 8) (BinOp.apply .shl .W64 (E.regs .rbx) (BitVec.ofNat 64 4)) = _
    rw [(ld0 224 (by decide)).trans hA.sv.w224, show E.regs .rbx = _ from hA.rbx, shl4, add_eq,
      sub_add16]

end

end X86.Pilot.NC39CA244
