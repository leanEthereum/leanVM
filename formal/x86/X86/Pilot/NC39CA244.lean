module

public import X86.Pilot.NC39CKit
public import X86.Pilot.NC39CVals
public import X86.Pilot.NC39Iface

/-!
# `eq_sums`' fold block task: back from `field::mul`

Slot `t` XORed with `mul(hi[h], row)`, the registers restored from the frame, the next column's test (`a244Ok`).
The walk writes slot `t` only.
-/

namespace X86.Pilot.NC39CA244

open X86.Sym X86.Cfg X86.Model X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39CWalks
open X86.Pilot.NC39Model X86.Pilot.NC39CKit X86.Pilot.NC39CVals X86.Alloc X86.AllocModel

@[expose] public section

theorem split128 (x : BitVec 128) : x = x.extractLsb' 64 64 ++ x.extractLsb' 0 64 := by
  ext i hi
  rw [BitVec.getElem_append]
  split
  · rw [BitVec.getElem_extractLsb', BitVec.getLsbD_eq_getElem (by omega)]; congr 1; omega
  · rw [BitVec.getElem_extractLsb', BitVec.getLsbD_eq_getElem (by omega)]; congr 1; omega

theorem xor_append (a b c d : BitVec 64) : (a ++ b) ^^^ (c ++ d) = (a ^^^ c) ++ (b ^^^ d) := by
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_append]
  split <;> rfl

theorem xor_eq (x y : BitVec 64) : BinOp.apply .xor .W64 x y = x ^^^ y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem shl4 {n : Nat} :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * n) := by
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
  omega

theorem max_ite {a c : Nat} (h : a ≤ c) (hc : c < 2 ^ 64) :
    (if ((!CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 c)) &&
      !CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 c)) = true
      then BitVec.ofNat 64 a else BitVec.ofNat 64 c) = BitVec.ofNat 64 c := by
  rcases Nat.lt_or_eq_of_le h with hl | rfl
  · have e : CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 c) = true := by
      simpa only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq, ofNat_toNat_lt hc,
        ofNat_toNat_lt (show a < 2 ^ 64 by omega)] using hl
    simp only [e, Bool.not_true, Bool.false_and]
    rfl
  · simp only [CmpOp.apply, low_W64, beq_self_eq_true, Bool.not_true, Bool.and_false]
    rfl

theorem sub_add16 (c y : BitVec 64) : c - 16#64 + y = c + y - 16#64 := by
  simp only [BitVec.sub_eq_add_neg]
  ac_rfl

section
variable [AllocModel] [XHostV]

/-- The frame and part of the vector's block are apart. -/
theorem apart_frame_blk {m : MachineData} (hpre : Pre m) {b : Nat} {p : BitVec 64} {d : DataMem}
    (hacc : Acc m b p d) (hn : nA m ≠ 0) {o n' : Nat} (ho : o + n' ≤ 16 * nA m) (hn' : 0 < n') :
    Apart (G m) 336 (p + BitVec.ofNat 64 o) n' := by
  have nw := (hacc.blk hn).nw
  unfold NoWrap at nw
  obtain ⟨g0, g1, g2, g3⟩ := gp hpre
  have e : (p + BitVec.ofNat 64 o).toNat = p.toNat + o := toNat_add_ofNat _ _ (by omega)
  unfold Apart
  rw [e]
  refine Classical.byContradiction fun hc => ?_
  simp only [not_or, Nat.not_le] at hc
  have := frame_notBlk hpre hacc hn (o := max (G m).toNat (p.toNat + o) - (G m).toNat) (by omega)
  apply this
  rw [inRange_iff nw, gk hpre (by omega)]
  omega

/-- **Back from `field::mul`**: the slot updated, the next column's test. -/
theorem a244Ok {k : Nat} (hp : Placed code k) : NC39Iface.A244Ok k := by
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
  refine walk_then hp w244 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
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
  refine ⟨?_, NC39Iface.Lv.all (live_keepW hpre hBk.acc hd hX)⟩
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

end

end X86.Pilot.NC39CA244
