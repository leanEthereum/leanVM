module

public import X86.Auto.ETSH
public meta import X86.Auto.ETSWalks
public meta import X86.Sym

/-!
# `Multilinear_eq_table_serial_5b3c2f89`: the product added to `eq[t]`

`eq[t]` carved again, the product XORed into it (`midT r i (t + 1)`); the inner head at `t + 1`, else the outer
head at `i + 1`, else the return.
-/

namespace X86.Auto.ETS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Multilinear_eq_table_serial_5b3c2f89 X86.Pilot
open X86.Pilot.MallocKit (Stk)
open X86.Pilot.EqTableSerial (outOf rP nOf rV lenOf szOf blk eqT midT TblAt El mulEl kS_val shlB shrB pow_lt)
open X86.Pilot.LayerMulAdd (pxor)

@[expose] public section

/-- The XOR into `eq[t]`. -/
def stL (S : SState) : Bool :=
  loadSym S.mem 2 0 8 == .bin .xor .W64 (.load 2 0 8) (.var 33) &&
    loadSym S.mem 2 8 8 == .bin .xor .W64 (.load 2 8 8) (.var 34) && S.regions[2]? == some 16

theorem stL0 : stL wL.S0 = true := by decide +kernel
theorem stL1 : stL wL.S1 = true := by decide +kernel
theorem stL2 : stL wL.S2 = true := by decide +kernel

/-- Where a turn goes: the inner head at `t + 1`, the outer head at `i + 1`, the return. -/
abbrev NextL [XHostV] [AllocModel] (k : Nat) (m : MachineData) (i t : Nat) (st : MachineState) : Prop :=
  Ret m st ∨ ∃ g', (At2H k m 96 (O0 m) cI (InvI m) g' st ∧ iN g' = i ∧ tN g' = t + 1) ∨
    (At2H k m 96 (O0 m) cO (InvO m) g' st ∧ iN g' = i + 1)

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

omit [XHostV] [AllocModel] in
/-- The inner loop's count after `decq`: zero exactly at the level's last turn. -/
theorem cntE [Labels] {env : Env} {i : Nat} {t : BitVec 64} (h29 : env.vars 29 = BitVec.ofNat 64 (2 ^ i))
    (h31 : env.vars 31 = t) (ht : t.toNat < 2 ^ i) (hi : i < 59) :
    (SBool.cmp .eq .W64 (.bin .sub .W64 (.bin .add .W64 (.var 29) (.bin .mul .W64 (.var 31)
      (.lit 18446744073709551615))) (.lit 1)) (.lit 0)).eval env = decide (t.toNat + 1 = 2 ^ i) := by
  have hp : 2 ^ i < 2 ^ 59 := Nat.pow_lt_pow_right (by decide) hi
  have ht' := t.isLt
  have key : BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ i))
      (BinOp.apply .mul .W64 t (BitVec.ofNat 64 18446744073709551615))) (BitVec.ofNat 64 1) =
      BitVec.ofNat 64 (2 ^ i - t.toNat - 1) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [show Width.W64.bits = 64 from rfl]
    omega_only [hp, ht, ht']
  rw [sev_cmp, ev_bin, ev_bin, ev_bin, ev_var, ev_var, ev_lit, ev_lit, ev_lit, h29, h31, key]
  simp only [CmpOp.apply, low_W64]
  by_cases h : t.toNat + 1 = 2 ^ i
  · rw [decide_eq_true h, show 2 ^ i - t.toNat - 1 = 0 by omega]
    rfl
  · rw [decide_eq_false h]
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    omega

omit [XHostV] [AllocModel] in
/-- The outer loop's end test: `r + 16 (i + 1) = r + 16 n` exactly at the last level. -/
theorem endE [Labels] {env : Env} {r x : BitVec 64} {n : Nat} (h19 : env.vars 19 = r)
    (h38 : env.vars 38 = r + BitVec.ofNat 64 (16 * n)) (hx : x.toNat < n) (hrn : r.toNat + 16 * n ≤ 2 ^ 64)
    (h25 : env.vars 25 = x) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 16) (.bin .add .W64 (.var 19) (.bin .mul .W64 (.var 25) (.lit 16))))
      (.var 38)).eval env = decide (x.toNat + 1 = n) := by
  have := x.isLt
  have := r.isLt
  simp only [sev_cmp, ev_bin, ev_var, ev_lit, h19, h25, h38, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
    omega

omit [XHostV] [AllocModel] in
theorem tbl_ext {d : DataMem} {q : BitVec 64} {f f' : Nat → El} {N : Nat} (h : TblAt d q f N)
    (he : ∀ j < N, f j = f' j) : TblAt d q f' N := fun j hj => by rw [← he j hj]; exact h j hj

/-- **The XOR into `eq[t]`**: the table `midT r i (t + 1)`. -/
theorem tblL (hpre : PreH m) {G : Nat → BitVec 64} {st st' : MachineState}
    (hC : At2H k m 96 (O0 m) cL (InvL m) G st) {S : SState} (hm : Match (cL.envAt k G st.data) S st'.data)
    (hs : stL S = true) (hsz : (limOf S).all (fun q => decide (q.2.2 ≤ sizeAt cL.toCut q.1)) = true) :
    TblAt st'.data.dmem (G 23) (midT (rV m) (iN G) (tN G + 1)) (lenOf m) := by
  obtain ⟨⟨hL, hi, ht, -, -, -, h33, h34, hT⟩, h36⟩ := id hC.p
  have hH := heapAt (k := k) hpre (c := cL) rfl hL.1.1 st.data
  have hpi : 2 ^ iN G ≤ lenOf m := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [stL, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨⟨l0, l8⟩, r2⟩ := hs
  have he : (cL.regions G)[2]? = some (G 23 + BitVec.ofNat 64 (16 * tN G), 16) := by
    rw [Cut.regions_get, ← h36]
    rfl
  have hm2 : Mapped st.data.dmem (G 23 + BitVec.ofNat 64 (16 * tN G)) 16 := hC.wf.mapped 2 _ _ he
  have hTt := hT (tN G) (by omega)
  have hne : tN G ≠ 2 ^ iN G + tN G := by have := Nat.one_le_two_pow (n := iN G); omega
  simp only [midH, hne, ↓reduceIte] at hTt
  have hT' := tbl_store hC hm hsz hH rfl he (by omega) r2 hT
    (v := pxor (midT (rV m) (iN G) (tN G) (tN G)) (prod m G))
    (by rw [l0, ev_bin, ev_load he hm2 (by decide), ev_var, vars_envAt, h33, BitVec.add_zero, hTt.1]; rfl)
    (by rw [l8, ev_bin, ev_load he hm2 (by decide), ev_var, vars_envAt, h34, hTt.2]; rfl)
  refine tbl_ext hT' fun j _ => ?_
  by_cases hj : j = tN G
  · subst hj
    simp only [↓reduceIte]
    exact (EqTableSerial.midT_lo _ ht).symm
  · simp only [hj, ↓reduceIte, midH]
    by_cases hj2 : j = 2 ^ iN G + tN G
    · subst hj2
      simp only [↓reduceIte, prod]
      exact (EqTableSerial.midT_hi _ ht).symm
    · simp only [hj2, ↓reduceIte]
      exact (EqTableSerial.midT_other _ hj hj2).symm

theorem lStep (hp : Placed code k) (hpre : PreH m) {g : Nat → BitVec 64} {st : MachineState}
    (hX : At2H k m 96 (O0 m) cX (InvX m) g st) : Eventually (stepX) (NextL k m (iN g) (tN g)) st := by
  obtain ⟨hL, hi, ht, -, -, -, -, -, -⟩ := id hX.p
  have hH := heapAt (k := k) hpre (c := cX) rfl hL.1.1 st.data
  have hn := hpre.n58
  have hl := lenLt hpre
  have hpi : 2 ^ iN g ≤ lenOf m := Nat.pow_le_pow_right (by decide) (by omega)
  have hqn : (g 23).toNat + szOf m ≤ 2 ^ 64 := hX.hnw (g 23, szOf m) (by rw [hH]; simp)
  have e36 : g 37 + (BitVec.ofNat 64 18446744073709551608 + g 31 * BitVec.ofNat 64 16) =
      g 23 + BitVec.ofNat 64 (16 * tN g) := by
    rw [hL.2.2.1]
    exact addr16 _ _ (by unfold lenOf at *; unfold tN at *; omega)
  have hC := At2H.carveH hX 36 16 1 etX et2Ok (B := cL) (P' := InvL m) (by rw [hH]; rfl)
    (by
      auto_ghosts
      rw [e36]
      unfold Within szOf at *
      rw [toNat_add_ofNat _ _ (by omega)]
      constructor <;> omega)
    ⟨InvX.congr (by simp only [List.map_cons, List.map_nil]; auto_ghosts) hX.p, by
      unfold tN
      auto_ghosts
      exact e36⟩
  obtain ⟨⟨hLX, hiL, htL, h27L, h28L, h29L, -, -, -⟩, -⟩ := id hC.p
  have hHL := heapAt (k := k) hpre (c := cL) rfl hLX.1.1 st.data
  have hb1 : (cL.regions (carveG cX cL 36 etX (cX.envAt k g st.data)))[1]? = some (outOf m, 24) := by
    rw [Cut.regions_get]
    exact congrArg (fun x => some (x, 24)) (Fixed.rdi hC.fixed)
  have hhL : ∀ q ∈ cL.hregs, q.2 = 1 := fun q hq => by
    rw [show cL.hregs = [(2, 1)] from rfl, List.mem_singleton] at hq
    rw [hq]
  have hiG : iN (carveG cX cL 36 etX (cX.envAt k g st.data)) = iN g := by unfold iN; auto_ghosts
  have htG : tN (carveG cX cL 36 etX (cX.envAt k g st.data)) = tN g := by unfold tN; auto_ghosts
  have hiL59 : iN (carveG cX cL 36 etX (cX.envAt k g st.data)) < 59 := by omega
  have hcnt := cntE (env := (cL.envAt k (carveG cX cL 36 etX (cX.envAt k g st.data)) st.data))
    (i := iN (carveG cX cL 36 etX (cX.envAt k g st.data))) (t := (carveG cX cL 36 etX (cX.envAt k g st.data)) 31)
    (by rw [vars_envAt]; exact h29L)
    (by rw [vars_envAt]) htL hiL59
  have hrn := hpre.rNw
  unfold NoWrap at hrn
  have hend := endE (env := (cL.envAt k (carveG cX cL 36 etX (cX.envAt k g st.data)) st.data)) (r := rP m)
    (x := (carveG cX cL 36 etX (cX.envAt k g st.data)) 25) (n := nOf m) (by rw [vars_envAt]; exact hLX.1.1.2.1)
    (by rw [vars_envAt]; exact hLX.2.2.2) hiL hrn (by rw [vars_envAt])
  have hp2 : ∀ {x : Nat}, x < 2 ^ iN (carveG cX cL 36 etX (cX.envAt k g st.data)) → x + 1 < 2 ^ 64 := fun hx => by
    have : 2 ^ iN (carveG cX cL 36 etX (cX.envAt k g st.data)) < 2 ^ 59 := Nat.pow_lt_pow_right (by decide) hiL59
    omega
  refine hC.walk hp wL (by walk_ret) ?_
  auto_leaves
    (auto_retW hC [1]
     have hc1 : _ = _ := hc.1
     have hc2 : _ = _ := hc.2.1
     rw [hend] at hc1
     rw [sev_not, hcnt] at hc2
     have e1 := of_decide_eq_true hc1
     have e2 : tN (carveG cX cL 36 etX (cX.envAt k g st.data)) + 1 = 2 ^ iN (carveG cX cL 36 etX (cX.envAt k g
         st.data)) := by
       have := hc2
       simp only [Bool.not_eq_false', decide_eq_true_eq] at this
       exact this
     have hT := tblL hpre hC hm stL1 (by decide +kernel)
     rw [e2, funext (EqTableSerial.midT_full (rV m) (iN (carveG cX cL 36 etX (cX.envAt k g st.data)))), show iN
         (carveG cX cL 36 etX (cX.envAt k g st.data)) + 1 = nOf m from e1] at hT
     have hLp := lp_store hpre hC hm hHL hb1 hhL (by decide +kernel) hLX (g' := (carveG cX cL 36 etX (cX.envAt k g
         st.data))) rfl
     exact .inl ⟨h1, h2, post_of hpre hLp.1 hLp.2.1 hT (retFrame hHL hb1 h4) h3⟩)
    (first
      | (refine leafToH hC (σ0 := kσ [25]) (B := cO) (P' := InvO m) (Q := NextL k m (iN g) (tN g)) backOOk fun st' hm
          hc =>
           ⟨fun q hq => (by rw [show cO.hregs = [] from rfl] at hq; simp at hq), ?_,
             fun hB' => .inr ⟨_, .inr ⟨hB', ?_⟩⟩⟩
         · have hc1 : _ = _ := hc.1
           have hc2 : _ = _ := hc.2.1
           rw [hend] at hc1
           rw [sev_not, hcnt] at hc2
           have e1 : iN (carveG cX cL 36 etX (cX.envAt k g st.data)) + 1 ≠ nOf m := of_decide_eq_false hc1
           have e2 : tN (carveG cX cL 36 etX (cX.envAt k g st.data)) + 1 = 2 ^ iN (carveG cX cL 36 etX (cX.envAt k g
               st.data)) := by
             have := hc2
             simp only [Bool.not_eq_false', decide_eq_true_eq] at this
             exact this
           have hT := tblL hpre hC hm stL2 (by decide +kernel)
           rw [e2, funext (EqTableSerial.midT_full (rV m) (iN (carveG cX cL 36 etX (cX.envAt k g st.data))))] at hT
           have hLp := lp_store hpre hC hm hHL hb1 hhL (by decide +kernel) hLX
             (g' := edgeG (kσ [25]) cL cO wL.S2 (cL.envAt k (carveG cX cL 36 etX (cX.envAt k g st.data)) st.data)) (by
                 simp only [List.map_cons, List.map_nil]; auto_ghosts)
           have e23 : edgeG (kσ [25]) cL cO wL.S2 (cL.envAt k (carveG cX cL 36 etX (cX.envAt k g st.data)) st.data) 23
               = (carveG cX cL 36 etX (cX.envAt k g st.data)) 23 := by auto_ghosts
           have e25 : (edgeG (kσ [25]) cL cO wL.S2 (cL.envAt k (carveG cX cL 36 etX (cX.envAt k g st.data)) st.data)
               25).toNat = iN (carveG cX cL 36 etX (cX.envAt k g st.data)) + 1 := by
             auto_ghosts
             unfold iN at *
             rw [BitVec.toNat_add, BitVec.toNat_ofNat]
             omega
           unfold InvO
           unfold iN at hiL e1 hT e25 ⊢
           rw [e23, e25]
           exact ⟨hLp, by omega, hT⟩
         · have : iN (carveG cX cL 36 etX (cX.envAt k g st.data)) + 1 < 2 ^ 64 := by omega
           unfold iN at *
           auto_ghosts
           rw [BitVec.toNat_add, BitVec.toNat_ofNat]
           omega)
      | (refine leafToH hC (σ0 := kσ [31]) (B := cI) (P' := InvI m) (Q := NextL k m (iN g) (tN g)) backIOk fun st' hm
          hc =>
           ⟨fun q hq => (by rw [show cI.hregs = [] from rfl] at hq; simp at hq), ?_,
             fun hB' => .inr ⟨_, .inl ⟨hB', ?_, ?_⟩⟩⟩
         · have hc1 : _ = _ := hc.1
           rw [sev_not, hcnt] at hc1
           have e2 : tN (carveG cX cL 36 etX (cX.envAt k g st.data)) + 1 ≠ 2 ^ iN (carveG cX cL 36 etX (cX.envAt k g
               st.data)) := by
             simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc1
             exact hc1
           have hT := tblL hpre hC hm stL0 (by decide +kernel)
           have hLp := lp_store hpre hC hm hHL hb1 hhL (by decide +kernel) hLX
             (g' := edgeG (kσ [31]) cL cI wL.S0 (cL.envAt k (carveG cX cL 36 etX (cX.envAt k g st.data)) st.data)) (by
                 simp only [List.map_cons, List.map_nil]; auto_ghosts)
           have e23 : edgeG (kσ [31]) cL cI wL.S0 (cL.envAt k (carveG cX cL 36 etX (cX.envAt k g st.data)) st.data) 23
               = (carveG cX cL 36 etX (cX.envAt k g st.data)) 23 := by auto_ghosts
           have e25 : edgeG (kσ [31]) cL cI wL.S0 (cL.envAt k (carveG cX cL 36 etX (cX.envAt k g st.data)) st.data) 25
               = (carveG cX cL 36 etX (cX.envAt k g st.data)) 25 := by auto_ghosts
           have e27 : edgeG (kσ [31]) cL cI wL.S0 (cL.envAt k (carveG cX cL 36 etX (cX.envAt k g st.data)) st.data) 27
               = (carveG cX cL 36 etX (cX.envAt k g st.data)) 27 := by auto_ghosts
           have e28 : edgeG (kσ [31]) cL cI wL.S0 (cL.envAt k (carveG cX cL 36 etX (cX.envAt k g st.data)) st.data) 28
               = (carveG cX cL 36 etX (cX.envAt k g st.data)) 28 := by auto_ghosts
           have e29 : edgeG (kσ [31]) cL cI wL.S0 (cL.envAt k (carveG cX cL 36 etX (cX.envAt k g st.data)) st.data) 29
               = (carveG cX cL 36 etX (cX.envAt k g st.data)) 29 := by auto_ghosts
           have e31 : (edgeG (kσ [31]) cL cI wL.S0 (cL.envAt k (carveG cX cL 36 etX (cX.envAt k g st.data)) st.data)
               31).toNat = tN (carveG cX cL 36 etX (cX.envAt k g st.data)) + 1 := by
             have := hp2 htL
             auto_ghosts
             unfold tN at *
             rw [BitVec.toNat_add, BitVec.toNat_ofNat]
             omega
           have hlt : tN (carveG cX cL 36 etX (cX.envAt k g st.data)) + 1 <
               2 ^ iN (carveG cX cL 36 etX (cX.envAt k g st.data)) := by omega
           unfold InvI
           unfold iN at hiL hlt hT h27L h28L h29L ⊢
           unfold tN at hlt hT e31 ⊢
           rw [e23, e25, e27, e28, e29, e31]
           exact ⟨hLp, hiL, hlt, h27L, h28L, h29L, hT⟩
         · unfold iN
           auto_ghosts
         · have := hp2 htL
           unfold tN at *
           auto_ghosts
           rw [BitVec.toNat_add, BitVec.toNat_ofNat]
           omega))
    (fail "no call") (fail "no trap")

end

end

end X86.Auto.ETS
