module

public import X86.Auto.ETSKit
public meta import X86.Auto.ETSWalks
public meta import X86.Sym

/-!
# `Multilinear_eq_table_serial_5b3c2f89`: after `calloc`

`eq[0]` carved; the header written, `eq[0] = 1`; the return for `n = 0`, else the outer head at `i = 0`.
-/

namespace X86.Auto.ETS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Multilinear_eq_table_serial_5b3c2f89 X86.Pilot
open X86.Pilot.MallocKit (Stk)
open X86.Pilot.EqTableSerial (outOf rP nOf rV lenOf szOf blk eqT midT TblAt El mulEl kS_val shlB pow_lt)

@[expose] public section

/-- The walk's stores: the header `(1 << n, q, 1 << n)`, `eq[0]`'s low word 1. -/
def stZ (S : SState) : Bool :=
  loadSym S.mem 1 0 8 == .bin .shl .W64 (.lit 1) (nM (.var 3)) && loadSym S.mem 1 8 8 == .var 23 &&
    loadSym S.mem 1 16 8 == .bin .shl .W64 (.lit 1) (nM (.var 3)) && loadSym S.mem 2 0 8 == .lit 1 &&
    loadSym S.mem 2 8 8 == .load 2 8 8 && S.regions[1]? == some 24 && S.regions[2]? == some 16

theorem stZ1 : stZ wZ.S1 = true := by decide +kernel
theorem stZ2 : stZ wZ.S2 = true := by decide +kernel

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

omit [XHostV] in
theorem InvA.congr {g g' : Nat → BitVec 64} {d : MachineData}
    (h : [18, 19, 20, 21, 22, 23].map g' = [18, 19, 20, 21, 22, 23].map g) (hA : InvA m g d) : InvA m g' d := by
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  obtain ⟨e18, e19, e20, e21, e22, e23⟩ := h
  unfold InvA Blk Nm at *
  rw [e18, e19, e20, e21, e22, e23]
  exact hA

/-- The header and `eq[0]` after the walk from `eq[0]`'s carve, and the table at level 0. -/
theorem zWrites (hpre : PreH m) {g : Nat → BitVec 64} {st st' : MachineState}
    (hZ : At2H k m 96 (O0 m) cZ (InvZ m) g st) {S : SState} (hm : Match (cZ.envAt k g st.data) S st'.data)
    (hs : stZ S = true) (hsz : (limOf S).all (fun q => decide (q.2.2 ≤ sizeAt cZ.toCut q.1)) = true) :
    Hdr m g st'.data ∧ TblAt st'.data.dmem (g 23) (eqT (rV m) 0) (lenOf m) := by
  obtain ⟨⟨hB, hT⟩, h24⟩ := id hZ.p
  have hH := heapAt (k := k) hpre (c := cZ) rfl hB.1 st.data
  obtain ⟨⟨h18, -, h20, -, -⟩, -⟩ := hB
  simp only [stZ, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨l0, l8⟩, l16⟩, e0⟩, e8⟩, r1⟩, r2⟩ := hs
  have hb1 : (cZ.envAt k g st.data).regions[1]? = some (outOf m, 24) := by
    show (cZ.regions g)[1]? = _
    rw [Cut.regions_get]
    show some (g 5, 24) = _
    rw [Fixed.rdi hZ.fixed]
    rfl
  have hb2 : (cZ.envAt k g st.data).regions[2]? = some (g 23, 16) := by
    show (cZ.regions g)[2]? = _
    rw [Cut.regions_get, ← h24]
    rfl
  have hv3 : (cZ.envAt k g st.data).vars 3 = reg m .rdx := Fixed.rdx hZ.fixed
  have hL : (Sym.bin .shl .W64 (.lit 1) (nM (.var 3))).eval (cZ.envAt k g st.data) = BitVec.ofNat 64 (lenOf m) :=
    (shE hv3 hpre.n58 1 (by decide)).trans (by rw [Nat.one_mul]; rfl)
  have w := fun (o : Nat) (ho : o + 8 ≤ 24) => hm.word hZ.wf r1 hb1 ho
  refine ⟨⟨?_, ?_, ?_⟩, fun j hj => ?_⟩
  · have := w 0 (by decide)
    rw [BitVec.add_zero, l0, hL] at this
    exact this
  · rw [w 8 (by decide), l8, ev_var, vars_envAt]
  · rw [w 16 (by decide), l16, hL]
  · rw [show eqT (rV m) 0 j = if j = 0 then (BitVec.ofNat 64 1, 0) else (0, 0) from rfl]
    by_cases h0 : j = 0
    · subst h0
      have v0 := hm.word hZ.wf r2 hb2 (o := 0) (by decide)
      have v8 := hm.word hZ.wf r2 hb2 (o := 8) (by decide)
      rw [e0, ev_lit] at v0
      have hb2r : (cZ.regions g)[2]? = some (g 23, 16) := hb2
      have hL1 := Nat.one_le_two_pow (n := nOf m)
      have hmq : Mapped st.data.dmem (g 23) 16 :=
        (hZ.hmap (g 23, szOf m) (by rw [hH]; simp)).mono (by unfold szOf lenOf at *; omega)
      rw [e8, ev_load (b := g 23) hb2r hmq (by decide)] at v8
      rw [Nat.mul_zero, BitVec.add_zero]
      refine ⟨by rw [← BitVec.add_zero (g 23)]; exact v0, v8.trans ?_⟩
      have := (hT 0 hj).2
      rw [Nat.mul_zero, BitVec.add_zero] at this
      exact this
    · rw [ite_eq_right (c := j = 0) (fun h => absurd h h0)]
      have he0 : (cZ.regions g)[2]? = some (g 23 + BitVec.ofNat 64 (16 * 0), 16) := by
        rw [Nat.mul_zero, BitVec.add_zero]
        exact hb2
      have hl0 : 0 < lenOf m := Nat.one_le_two_pow
      have k0 := fun (o : Nat) (ho : o + 8 ≤ 16) => tblKeep hZ hm hsz hH rfl he0 hl0 hj h0 ho
      refine ⟨?_, ?_⟩
      · rw [← BitVec.add_zero (g 23 + _), k0 0 (by decide), BitVec.add_zero]
        exact (hT j hj).1
      · rw [k0 8 (by decide)]
        exact (hT j hj).2

omit [XHostV] [AllocModel] in
theorem eqz_eval [Labels] (env : Env) (t : Sym) :
    (SBool.cmp .eq .W64 (.bin .and .W64 t t) (.lit 0)).eval env = (t.eval env == 0#64) := by
  simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, BitVec.and_self]

omit [XHostV] in
/-- The outer head's invariant at `i = 0`. -/
theorem invO_of {g0 g' : Nat → BitVec 64} {d : MachineData} (hB : Blk m g' d) (hHd : Hdr m g0 d)
    (hT : TblAt d.dmem (g0 23) (eqT (rV m) 0) (lenOf m)) (h23 : g' 23 = g0 23) (h25 : g' 25 = 0)
    (h37 : g' 37 = g0 23 + BitVec.ofNat 64 8) (h38 : g' 38 = rP m + BitVec.ofNat 64 (16 * nOf m))
    (hn : 0 < nOf m) : InvO m g' d := by
  have hi : iN g' = 0 := by unfold iN; rw [h25]; rfl
  unfold Hdr at hHd
  refine ⟨⟨hB, ?_, by rw [h37, h23], h38⟩, by rw [hi]; exact hn, by rw [hi, h23]; exact hT⟩
  unfold Hdr
  rw [h23]
  exact hHd

/-- The frame at a return from a cut with the heap `[r, table]` and the header written. -/
theorem retFrame {c : Cut2H} {g : Nat → BitVec 64} {st : MachineState} {d : MachineData}
    (hH : c.H k g st.data = [(rP m, 16 * nOf m), (g 23, szOf m)])
    (hb : (c.regions g)[1]? = some (outOf m, 24))
    (h4 : SameOutside m.dmem d.dmem (fun a => Foot m 96 (O0 m) (c.H k g st.data) a ∨
      ∃ r ∈ [1], ∃ b n, (c.regions g)[r]? = some (b, n) ∧ InRange b n a)) :
    SameOutside m.dmem d.dmem (fun a => Foot m 96 (allocO m 96 0 ++ [])
      [(rP m, 16 * nOf m), (g 23, szOf m)] a ∨ InRange (outOf m) 24 a) := by
  rw [hH] at h4
  refine h4.mono fun a h => ?_
  rcases h with h | ⟨r, hr, b, n, hbr, ha⟩
  · exact .inl h
  · rw [List.mem_singleton] at hr
    subst hr
    rw [hb] at hbr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr)
    exact .inr ha

/-- **After `calloc`**: `eq[0]` carved, the header and `eq[0] = 1` written; the return for `n = 0`, else the outer
head at `i = 0`. -/
theorem zStep (hp : Placed code k) (hpre : PreH m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 96 (O0 m) cA (InvA m) g st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ ∃ g', At2H k m 96 (O0 m) cO (InvO m) g' st' ∧ iN g' = 0) st := by
  have hH := heapAt (k := k) hpre (c := cA) rfl hA.p.1.1 st.data
  have hl0 : 0 < lenOf m := Nat.one_le_two_pow
  have hZ := At2H.carveH hA 24 16 1 (.var 23) e0Ok (B := cZ) (P' := InvZ m) (by rw [hH]; rfl)
    (by auto_ghosts; unfold Within; unfold szOf at *; omega)
    ⟨InvA.congr (by simp only [List.map_cons, List.map_nil]; auto_ghosts) hA.p, by auto_ghosts⟩
  have hB := hZ.p.1.1
  have hHZ := heapAt (k := k) hpre (c := cZ) rfl hB.1 st.data
  have hr : ∀ {S : SState}, ∀ q ∈ limOf S, ∀ b n, (cZ.regions _)[q.1]? = some (b, n) →
      SepH b n (rP m) (16 * nOf m) := fun _ _ b n hb => regSep hZ hHZ (fun q hq => by
        rw [show cZ.hregs = [(2, 1)] from rfl, List.mem_singleton] at hq
        rw [hq]) hb
  have hO : (base, size) ∈ O0 m := by simp [allocO]
  have h20 := hB.1.2.2.1
  refine hZ.walk hp wZ (by walk_ret) ?_
  auto_leaves
    (auto_retW hZ [1]
     have hc2 : _ = _ := hc.1
     rw [eqz_eval, ev_var, vars_envAt, h20] at hc2
     have hn0 : nOf m = 0 := by
       have := beq_iff_eq.mp hc2
       unfold nOf
       rw [this]
       rfl
     obtain ⟨hHd, hT⟩ := zWrites hpre hZ hm stZ1 (by decide +kernel)
     refine .inl ⟨h1, h2, post_of hpre (blk_leaf hZ hm (by decide +kernel) hO hr hpre.rNw hB rfl hB.1) hHd
       (by rw [hn0]; exact hT) (retFrame hHZ ?_ h4) h3⟩
     rw [Cut.regions_get]
     exact congrArg (fun x => some (x, 24)) (Fixed.rdi hZ.fixed))
    (refine leafToH hZ (σ0 := σO) (B := cO) (P' := InvO m) zOk fun st' hm hc =>
       ⟨fun q hq => (by rw [show cO.hregs = [] from rfl] at hq; simp at hq), ?_,
         fun hB' => .inr ⟨_, hB', by unfold iN; auto_ghosts; rfl⟩⟩
     have hc2 : _ = _ := hc.1
     rw [eqz_eval, ev_var, vars_envAt, h20] at hc2
     have hn0 : 0 < nOf m := by
       have := beq_eq_false_iff_ne.mp hc2
       unfold nOf
       have h' : (reg m .rdx).toNat ≠ 0 := fun h => this (BitVec.eq_of_toNat_eq h)
       omega
     obtain ⟨hHd, hT⟩ := zWrites hpre hZ hm stZ2 (by decide +kernel)
     have h19 := hB.1.2.1
     exact invO_of (blk_leaf hZ hm (by decide +kernel) hO hr hpre.rNw hB (by auto_ghosts)
       (by have := hB.1; unfold Nm at this ⊢; auto_ghosts; exact this)) hHd hT (by auto_ghosts) (by auto_ghosts; rfl)
       (by auto_ghosts; rw [BitVec.add_comm]) (by
         auto_ghosts
         rw [h19, h20]
         have hn := hpre.n58
         unfold nOf at hn ⊢
         auto_bv) hn0)
    (fail "no call")
    (refine leafNo fun hc => ?_
     have hc1 : _ = _ := hc.1
     rw [eqz_eval, ev_var, vars_envAt] at hc1
     exact hB.2.1 (beq_iff_eq.mp hc1))

end

end

end X86.Auto.ETS
