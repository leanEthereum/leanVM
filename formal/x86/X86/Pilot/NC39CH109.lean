module

public import X86.Pilot.NC39CKit
public import X86.Pilot.NC39CVals
public import X86.Pilot.NC39Iface

/-!
# `eq_sums`' fold block task: a row's head

`z0 = h << lo_bits` (the byte, `shlx` taking it mod 64), `z0 * 8` stored at 216, `nz = min(n, columns.len())`,
`colP - 16`, RBX zero: the first column's test (`h109Ok`). The walk writes the frame word at 216 only.
-/

namespace X86.Pilot.NC39CH109

open X86.Sym X86.Cfg X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39CWalks X86.Pilot.NC39Model
open X86.Pilot.NC39CKit X86.Pilot.NC39CVals X86.Alloc X86.AllocModel

@[expose] public section

theorem sc_zext (y : BitVec 64) : shiftCount .W64 (UnOp.apply (.zext .W8) .W32 y) = y.toNat % 64 := by
  unfold shiftCount shiftMask
  rw [show (0x3f : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, Nat.reducePow]
  omega

theorem shl_zext (x y : BitVec 64) :
    BinOp.apply .shl .W64 x (UnOp.apply (.zext .W8) .W32 y) = x <<< (y.toNat % 64) := by
  simp only [BinOp.apply, low_W64, ext_W64, sc_zext]

theorem mul8 (x : BitVec 64) : BinOp.apply .mul .W64 x (BitVec.ofNat 64 8) = x <<< 3 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Width.bits,
    Nat.reducePow]

theorem sub16 (x : BitVec 64) : BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551600) x = x - 16#64 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]

theorem min_ite (x y : BitVec 64) :
    (if CmpOp.apply .ult .W64 x y = true then x else y) = BitVec.ofNat 64 (min y.toNat x.toNat) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq]
  by_cases h : x.toNat < y.toNat
  · simp only [h, ↓reduceIte]; rw [Nat.min_eq_right (by omega)]; exact toN x
  · simp only [h, ↓reduceIte]; rw [Nat.min_eq_left (by omega)]; exact toN y

theorem max0_ite {x : BitVec 64} :
    (if ((!CmpOp.apply .ult .W64 (BitVec.ofNat 64 0) x) && !CmpOp.apply .eq .W64 (BitVec.ofNat 64 0) x) = true
      then BitVec.ofNat 64 0 else x) = x := by
  by_cases h : x = 0#64
  · subst h; simp only [CmpOp.apply, low_W64, beq_self_eq_true, Bool.not_true, Bool.and_false]; rfl
  · have : CmpOp.apply .ult .W64 (BitVec.ofNat 64 0) x = true := by
      simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, Width.bits,
        Nat.reducePow, Nat.zero_mod]
      have : x.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
      omega
    simp only [this, Bool.not_true, Bool.false_and]
    rfl

section
variable [AllocModel] [XHostV]

/-- The walk's write: the frame word at 216. -/
def X216 (m : MachineData) (q : BitVec 64) : Prop := (G m).toNat + 216 ≤ q.toNat ∧ q.toNat < (G m).toNat + 224

theorem x216_W {m : MachineData} (hpre : Pre m) {p q : BitVec 64} (hq : X216 m q) : W m p q := by
  obtain ⟨g0, g1, g2, g3⟩ := gp hpre
  unfold X216 at hq
  exact .inl (by rw [inRange_iff (tNw hpre)]; omega)

theorem x216_miss {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o + 8 ≤ 216 ∨ 224 ≤ o) (ho2 : o + 8 ≤ 336) :
    ∀ i < 8, ¬X216 m (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  intro i hi hx
  unfold X216 at hx
  rw [add_off, gk hpre (by omega)] at hx
  omega

theorem x216_notBlk {m : MachineData} (hpre : Pre m) {b : Nat} {p : BitVec 64} {d : DataMem} (hacc : Acc m b p d)
    (hn : nA m ≠ 0) {q : BitVec 64} (hq : X216 m q) : ¬InRange p (16 * nA m) q := by
  intro hin
  obtain ⟨g0, g1, g2, g3⟩ := gp hpre
  unfold X216 at hq
  have := some_of_in hpre.kMap hpre.kNw (q := q) (by rw [inRange_iff (tNw hpre)]; omega)
  rw [fresh_none (hacc.blk hn) hin] at this
  exact absurd this (by decide)

omit [AllocModel] [XHostV] in
theorem ptrs_sub {S : SState} {l : List (Reg64 × Sym)} (h : regsAre S (ptrs ++ l) = true) :
    regsAre S ptrs = true :=
  List.all_eq_true.mpr fun x hx => List.all_eq_true.mp h x (List.mem_append_left _ hx)

/-- **A row's head**: the first column's test. -/
theorem h109Ok {k : Nat} (hp : Placed code k) : NC39Iface.H109Ok k := by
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
  refine walk_then hp w109 hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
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
  refine ⟨?_, NC39Iface.Lv.all (live_keepW hpre hBk.acc hd hX)⟩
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

end

end X86.Pilot.NC39CH109
