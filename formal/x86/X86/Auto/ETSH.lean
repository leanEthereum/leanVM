module

public import X86.Auto.ETSS
public meta import X86.Auto.ETSWalks
public meta import X86.Sym

/-!
# `Multilinear_eq_table_serial_5b3c2f89`: the product stored

`eq[2^i + t]` carved, the product stored into it; the cut before the XOR into `eq[t]` (`InvX`).
-/

namespace X86.Auto.ETS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Multilinear_eq_table_serial_5b3c2f89 X86.Pilot
open X86.Pilot.MallocKit (Stk)
open X86.Pilot.EqTableSerial (outOf rP nOf rV lenOf szOf blk eqT midT TblAt El mulEl kS_val shlB shrB pow_lt)

@[expose] public section

/-- The store into `eq[2^i + t]`: the product's words. -/
def stH (S : SState) : Bool :=
  loadSym S.mem 2 0 8 == .var 33 && loadSym S.mem 2 8 8 == .var 34 && S.regions[2]? == some 16

theorem stH0 : stH wH.S0 = true := by decide +kernel

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

omit [XHostV] in
theorem InvK.congr {g g' : Nat → BitVec 64} {d : MachineData}
    (h : [18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 31, 33, 34, 37, 38].map g' =
      [18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 31, 33, 34, 37, 38].map g) (hA : InvK m g d) : InvK m g' d := by
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  obtain ⟨e18, e19, e20, e21, e22, e23, e25, e27, e28, e29, e31, e33, e34, e37, e38⟩ := h
  unfold InvK InvI prod Lp Blk Nm Hdr iN tN at *
  rw [e18, e19, e20, e21, e22, e23, e25, e27, e28, e29, e31, e33, e34, e37, e38]
  exact hA

omit [XHostV] in
theorem InvX.congr {g g' : Nat → BitVec 64} {d : MachineData}
    (h : [18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 31, 33, 34, 37, 38].map g' =
      [18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 31, 33, 34, 37, 38].map g) (hA : InvX m g d) : InvX m g' d := by
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  obtain ⟨e18, e19, e20, e21, e22, e23, e25, e27, e28, e29, e31, e33, e34, e37, e38⟩ := h
  unfold InvX midH prod Lp Blk Nm Hdr iN tN at *
  rw [e18, e19, e20, e21, e22, e23, e25, e27, e28, e29, e31, e33, e34, e37, e38]
  exact hA

omit [XHostV] [AllocModel] in
theorem addrH (q t i : BitVec 64) (hi : i.toNat < 59) (_ht : 16 * (2 ^ i.toNat + t.toNat) < 2 ^ 64) :
    q + BitVec.ofNat 64 8 + (BitVec.ofNat 64 18446744073709551608 +
      (BinOp.apply .shl .W64 (BitVec.ofNat 64 16) i + t * BitVec.ofNat 64 16)) =
      q + BitVec.ofNat 64 (16 * (2 ^ i.toNat + t.toNat)) := by
  rw [EqTableSerial.ofNatTo i, shlB _ (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show i.toNat < 2 ^ 64 by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- **The store**: `eq[2^i + t]` carved, the product stored; the cut before the XOR. -/
theorem hStep (hp : Placed code k) (hpre : PreH m) {g : Nat → BitVec 64} {st : MachineState}
    (hK : At2H k m 96 (O0 m) cK (InvK m) g st) :
    Eventually (stepX) (fun st' => ∃ g', At2H k m 96 (O0 m) cX (InvX m) g' st' ∧ iN g' = iN g ∧ tN g' = tN g)
      st := by
  obtain ⟨⟨hL, hi, ht, -, -, -, -⟩, -, -⟩ := id hK.p
  have hH := heapAt (k := k) hpre (c := cK) rfl hL.1.1 st.data
  have hn := hpre.n58
  have hl := lenLt hpre
  have hp2 : 2 * 2 ^ iN g ≤ lenOf m := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show iN g + 1 ≤ nOf m by omega)
    rw [Nat.pow_succ] at this
    unfold lenOf
    omega
  have hqn : (g 23).toNat + szOf m ≤ 2 ^ 64 := hK.hnw (g 23, szOf m) (by rw [hH]; simp)
  have e35 : g 37 + (BitVec.ofNat 64 18446744073709551608 +
      (BinOp.apply .shl .W64 (BitVec.ofNat 64 16) (g 25) + g 31 * BitVec.ofNat 64 16)) =
      g 23 + BitVec.ofNat 64 (16 * (2 ^ iN g + tN g)) := by
    rw [hL.2.2.1]
    exact addrH _ _ _ (by unfold iN at hi; omega) (by unfold lenOf at *; unfold iN tN at *; omega)
  have hC := At2H.carveH hK 35 16 1 ehX ehOk (B := cH) (P' := InvH m) (by rw [hH]; rfl)
    (by
      auto_ghosts
      rw [e35]
      unfold Within szOf at *
      unfold iN tN at *
      rw [toNat_add_ofNat _ _ (by omega)]
      constructor <;> omega)
    ⟨InvK.congr (by simp only [List.map_cons, List.map_nil]; auto_ghosts) hK.p, by
      unfold iN tN
      auto_ghosts
      exact e35⟩
  obtain ⟨⟨⟨hLC, hiC, htC, h27C, h28C, h29C, hTC⟩, h33C, h34C⟩, h35C⟩ := id hC.p
  have hHC := heapAt (k := k) hpre (c := cH) rfl hLC.1.1 st.data
  have hb1 : (cH.regions (carveG cK cH 35 ehX (cK.envAt k g st.data)))[1]? = some (outOf m, 24) := by
    rw [Cut.regions_get]
    exact congrArg (fun x => some (x, 24)) (Fixed.rdi hC.fixed)
  have he : (cH.regions (carveG cK cH 35 ehX (cK.envAt k g st.data)))[2]? = some ((carveG cK cH 35 ehX (cK.envAt k g
      st.data)) 23 + BitVec.ofNat 64 (16 * (2 ^ iN (carveG cK cH 35 ehX (cK.envAt k g st.data)) + tN (carveG cK cH 35
          ehX (cK.envAt k g st.data)))), 16) := by
    rw [Cut.regions_get, ← h35C]
    rfl
  have hp2C : 2 * 2 ^ iN (carveG cK cH 35 ehX (cK.envAt k g st.data)) ≤ lenOf m := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show iN (carveG cK cH 35 ehX (cK.envAt k g st.data)) + 1 ≤
        nOf m by omega)
    rw [Nat.pow_succ] at this
    unfold lenOf
    omega
  have hst := stH0
  simp only [stH, Bool.and_eq_true, beq_iff_eq] at hst
  obtain ⟨⟨l0, l8⟩, r2⟩ := hst
  refine hC.walk hp wH (by walk_ret) ?_
  auto_leaves (fail "no return")
    (refine leafToH hC (σ0 := kσ []) (B := cX) (P' := InvX m) xOk fun st' hm hc =>
       ⟨fun q hq => (by rw [show cX.hregs = [] from rfl] at hq; simp at hq), ?_,
         fun hB' => ⟨_, hB', by unfold iN; auto_ghosts, by unfold tN; auto_ghosts⟩⟩
     have hLp := lp_store hpre hC hm hHC hb1 (fun q hq => by
       rw [show cH.hregs = [(2, 1)] from rfl, List.mem_singleton] at hq
       rw [hq]) (by decide +kernel) hLC (g' := (carveG cK cH 35 ehX (cK.envAt k g st.data))) rfl
     have hT' := tbl_store hC hm (by decide +kernel) hHC rfl he (by omega) r2 hTC (v := prod m (carveG cK cH 35 ehX
         (cK.envAt k g st.data)))
       (by rw [l0, ev_var, vars_envAt, h33C]) (by rw [l8, ev_var, vars_envAt, h34C])
     exact InvX.congr (by simp only [List.map_cons, List.map_nil]; auto_ghosts)
       ⟨hLp, hiC, htC, h27C, h28C, h29C, h33C, h34C, hT'⟩)
    (fail "no call") (fail "no trap")

end

end

end X86.Auto.ETS
