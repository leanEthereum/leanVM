module

public import X86.Auto.ETSZ
public meta import X86.Auto.ETSWalks
public meta import X86.Sym

/-!
# `Multilinear_eq_table_serial_5b3c2f89`: the outer head

`r[i]` carved, the level's checks (`2 << i ≤ 2^n`, `i ≠ 63`, `i ≤ 59`), `r_i`'s words read; the inner head at
`t = 0`.
-/

namespace X86.Auto.ETS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Multilinear_eq_table_serial_5b3c2f89 X86.Pilot
open X86.Pilot.MallocKit (Stk)
open X86.Pilot.EqTableSerial (outOf rP nOf rV lenOf szOf blk eqT midT TblAt El mulEl kS_val shlB shrB pow_lt)

@[expose] public section

/-- `max(2^i, 1)` as the code computes it is `2^i`. -/
theorem cT_eval [Labels] {env : Env} {i : Nat} (h : env.vars 25 = BitVec.ofNat 64 i) (hi : i < 59) :
    cT.eval env = BitVec.ofNat 64 (2 ^ i) := by
  have hp : 2 ^ i < 2 ^ 59 := Nat.pow_lt_pow_right (by decide) hi
  have hs : (pT.eval env) = BitVec.ofNat 64 (16 * 2 ^ i) := by
    rw [pT, ev_bin, ev_lit, ev_var, h, shlB _ (by omega)]
    rfl
  have hr : BinOp.apply .shr .W64 (pT.eval env) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (2 ^ i) := by
    rw [hs, shrB _ (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    congr 1
    omega
  have hc : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (2 ^ i)) (BitVec.ofNat 64 1) = false := by
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not,
      show Width.W64.bits = 64 from rfl]
    have := Nat.one_le_two_pow (n := i)
    omega
  rw [cT, ev_bin, ev_bin, ev_lit, hr, ev_ite, sev_cmp, ev_bin, ev_lit, hr, ev_lit, hc]
  simp only [Bool.false_eq_true, ↓reduceIte, ev_lit, BinOp.apply, low_W64, ext_W64, BitVec.add_zero]

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- A word of `r` kept since the entry. -/
theorem rWord (hpre : PreH m) {g : Nat → BitVec 64} {d : MachineData} (hB : Blk m g d) {i o : Nat} (hi : i < nOf m)
    (ho : o + 8 ≤ 16) : word d.dmem (rP m + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 o) =
      word m.dmem (rP m + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 o) := by
  have hrn := hpre.rNw
  unfold NoWrap at hrn
  refine word_congr fun j hj => hB.2.2.2.2.2 _ (List.mem_singleton_self _) _ ?_
  rw [inRange_iff hrn, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    toNat_add_ofNat _ _ (by omega)]
  omega

omit [XHostV] in
theorem InvO.congr {g g' : Nat → BitVec 64} {d : MachineData}
    (h : [18, 19, 20, 21, 22, 23, 25, 37, 38].map g' = [18, 19, 20, 21, 22, 23, 25, 37, 38].map g)
    (hA : InvO m g d) : InvO m g' d := by
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  obtain ⟨e18, e19, e20, e21, e22, e23, e25, e37, e38⟩ := h
  unfold InvO Lp Blk Nm Hdr iN at *
  rw [e18, e19, e20, e21, e22, e23, e25, e37, e38]
  exact hA

/-- The level's checks over `r[i]`'s carve: `2^n`, `2^(i+1)`, `i`. -/
theorem oF (hpre : PreH m) {g : Nat → BitVec 64} {st : MachineState} (hO : At2H k m 96 (O0 m) cO (InvO m) g st) :
    (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BinOp.apply .and .W32 (UnOp.apply .trunc .W32
      (carveG cO cR 26 riX (cO.envAt k g st.data) 3)) (BitVec.ofNat 64 63))).toNat = 2 ^ nOf m ∧
    (BinOp.apply .shl .W64 (BitVec.ofNat 64 2) (carveG cO cR 26 riX (cO.envAt k g st.data) 25)).toNat =
      2 * 2 ^ iN g ∧ (carveG cO cR 26 riX (cO.envAt k g st.data) 25).toNat = iN g ∧
    2 * 2 ^ iN g ≤ 2 ^ nOf m ∧ iN g < 58 := by
  have hi := hO.p.2.1
  have hn := hpre.n58
  have hn' : (reg m .rdx).toNat ≤ 58 := hn
  have c3 : carveG cO cR 26 riX (cO.envAt k g st.data) 3 = reg m .rdx := by
    auto_ghosts
    exact Fixed.rdx hO.fixed
  have c25 : carveG cO cR 26 riX (cO.envAt k g st.data) 25 = g 25 := by auto_ghosts
  have hi58 : (g 25).toNat < 58 := by unfold iN at hi; omega
  have F1 : (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BinOp.apply .and .W32 (UnOp.apply .trunc .W32
      (carveG cO cR 26 riX (cO.envAt k g st.data) 3)) (BitVec.ofNat 64 63))).toNat = 2 ^ nOf m := by
    rw [c3, kS_val _ hn', EqTableSerial.ofNatTo (reg m .rdx), shlB _ (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have h2 : 2 ^ (reg m .rdx).toNat ≤ 2 ^ 58 := Nat.pow_le_pow_right (by decide) hn'
    have h58 : (2 : Nat) ^ 58 = 288230376151711744 := by decide
    unfold nOf
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.one_mul]
  have F2 : (BinOp.apply .shl .W64 (BitVec.ofNat 64 2) (carveG cO cR 26 riX (cO.envAt k g st.data) 25)).toNat =
      2 * 2 ^ iN g := by
    rw [c25, EqTableSerial.ofNatTo (g 25), shlB _ (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have h2 : 2 ^ (g 25).toNat ≤ 2 ^ 58 := Nat.pow_le_pow_right (by decide) (by omega)
    have h58 : (2 : Nat) ^ 58 = 288230376151711744 := by decide
    unfold iN
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have F3 : (carveG cO cR 26 riX (cO.envAt k g st.data) 25).toNat = iN g := by rw [c25]
  have hpw : 2 * 2 ^ iN g ≤ 2 ^ nOf m := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show iN g + 1 ≤ nOf m by omega)
    rw [Nat.pow_succ] at this
    omega
  exact ⟨F1, F2, F3, hpw, hi58⟩

theorem oStep (hp : Placed code k) (hpre : PreH m) {g : Nat → BitVec 64} {st : MachineState}
    (hO : At2H k m 96 (O0 m) cO (InvO m) g st) :
    Eventually (stepX) (fun st' => ∃ g', At2H k m 96 (O0 m) cI (InvI m) g' st' ∧ iN g' = iN g ∧ tN g' = 0) st := by
  obtain ⟨hL, hi, hT⟩ := id hO.p
  have hH := heapAt (k := k) hpre (c := cO) rfl hL.1.1 st.data
  have hn := hpre.n58
  have hn' : (reg m .rdx).toNat ≤ 58 := hn
  have hrn := hpre.rNw
  unfold NoWrap at hrn
  have h19 := hL.1.1.2.1
  have hR := At2H.carveH hO 26 16 0 riX riOk (B := cR) (P' := InvR m) (by rw [hH]; rfl)
    (by
      auto_ghosts
      rw [h19]
      unfold Within
      simp only [iN] at hi ⊢
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      have := (g 25).isLt
      constructor <;> omega)
    ⟨InvO.congr (by simp only [List.map_cons, List.map_nil]; auto_ghosts) hO.p, by
      unfold iN
      auto_ghosts
      rw [h19]
      simp only [iN] at hi ⊢
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      have := (g 25).isLt
      omega⟩
  refine hR.walk hp wR (by walk_ret) ?_
  auto_leaves
    (auto_no []
     obtain ⟨F1, F2, F3, hpw, hi58⟩ := oF hpre hO
     have h59 : (BitVec.ofNat 64 59).toNat = 59 := rfl
     omega)
    (first
      | (auto_no []
         obtain ⟨F1, F2, F3, hpw, hi58⟩ := oF hpre hO
         have h59 : (BitVec.ofNat 64 59).toNat = 59 := rfl
         have hcB := hc.2.1
         omega)
      | (refine leafToH hR (σ0 := σI) (B := cI) (P' := InvI m) innerOk fun st' hm hc =>
           ⟨fun q hq => (by rw [show cI.hregs = [] from rfl] at hq; simp at hq), ?_,
             fun hB' => ⟨_, hB', by unfold iN; auto_ghosts, by unfold tN; auto_ghosts; rfl⟩⟩
         obtain ⟨-, -, -, -, hi58⟩ := oF hpre hO
         have hRp := hR.p
         have hHR := heapAt (k := k) hpre (c := cR) rfl hRp.1.1.1.1 st.data
         have hb1 : (cR.regions (carveG cO cR 26 riX (cO.envAt k g st.data)))[1]? = some (outOf m, 24) := by
           rw [Cut.regions_get]
           exact congrArg (fun x => some (x, 24)) (Fixed.rdi hR.fixed)
         obtain ⟨hLp', hT'⟩ := lp_keep hR hm hHR hb1 (by decide +kernel) (by decide +kernel) hRp.1.1
           (g' := edgeG σI cR cI wR.S4 (cR.envAt k (carveG cO cR 26 riX (cO.envAt k g st.data)) st.data))
           (by simp only [List.map_cons, List.map_nil]; auto_ghosts) hRp.1.2.2
         have hb2 : (cR.regions (carveG cO cR 26 riX (cO.envAt k g st.data)))[2]? =
             some (carveG cO cR 26 riX (cO.envAt k g st.data) 26, 16) := by
           rw [Cut.regions_get]
           rfl
         have hm2 : Mapped st.data.dmem (carveG cO cR 26 riX (cO.envAt k g st.data) 26) 16 :=
           hR.wf.mapped 2 _ _ hb2
         have hiR : iN (carveG cO cR 26 riX (cO.envAt k g st.data)) = iN g := by unfold iN; auto_ghosts
         have e26 := hRp.2
         rw [hiR] at e26
         have hiO := hO.p.2.1
         have l0 := ev_load (k := k) (d := st.data) (o := 0) hb2 hm2 (by decide)
         have l8 := ev_load (k := k) (d := st.data) (o := 8) hb2 hm2 (by decide)
         rw [e26, rWord hpre hRp.1.1.1 hiO (by decide)] at l0 l8
         have hv25 : (cR.envAt k (carveG cO cR 26 riX (cO.envAt k g st.data)) st.data).vars 25 =
             BitVec.ofNat 64 (iN g) := by
           rw [vars_envAt]
           auto_ghosts
           exact EqTableSerial.ofNatTo _
         have hc29 := cT_eval hv25 (by omega)
         unfold InvI iN tN
         auto_ghosts
         refine ⟨hLp', hiO, Nat.two_pow_pos _, ?_, ?_, hc29, ?_⟩
         · rw [l0]
           rfl
         · rw [l8]
           rfl
         · rw [show midT (rV m) (g 25).toNat (0#64).toNat = eqT (rV m) (g 25).toNat from
             funext (EqTableSerial.midT_zero _ _)]
           rw [hiR] at hT'
           exact hT'))
    (fail "no call")
    (auto_no []
     obtain ⟨F1, F2, F3, hpw, hi58⟩ := oF hpre hO
     first
       | (simp only [F1, F2] at hc; omega)
       | (have h := congrArg BitVec.toNat hc.1; unfold iN at hi58; simp only [BitVec.toNat_ofNat] at h; omega))

end

end

end X86.Auto.ETS
