module

public import X86.Auto.PfFR
public import X86.Pilot.AutoThSVProgram
public import X86.Auto.ViewBytes
public import X86.Auto.PfxMem
public import X86.Pilot.NewCall0SKit14
public import X86.Pilot.NewCall0SKit20
public meta import X86.Auto.PfFCuts
public meta import X86.Sym

/-!
# `Keccak256_path_fold_ec9af614`: the call to `th`
-/

namespace X86.Auto.PfF

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.KeccakF (rcL rcBytes tbl)
open X86.Pilot.ADCallees (Strm vecV hPush)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt dgB)
open X86.Auto.PfFC (cE cH cM cB cD cR cC cR2 cI named vH vB vP vC vI bornC)
open X86.Code.F.Keccak256_path_fold_ec9af614

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

/-- **Back from `th`**: the leaf's block holds the fold over the first `z + 1` entries. -/
def IT (hs : List Strm) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g 18).toNat < 10 ∧ g 19 = pathOf m + BitVec.ofNat 64 (16 * (g 18).toNat) ∧
    g 21 = pkP m ∧ g 22 = idxP m ∧ g 23 = cP m ∧
    HintsV d.dmem (ownS m) (ro m) (hOf m) (hsZ hs m ((g 18).toNat + 1)) ∧
    HintsMov m.dmem d.dmem (hOf m) hs (base, 0) (Fw m) (hsZ hs m ((g 18).toNat + 1)) ∧
    dgAt d.dmem (curOf m) = foldZ m ((g 18).toNat + 1) ∧ Kp m d.dmem ∧
    g 32 = BitVec.ofNat 64 (9 - (g 18).toNat) ∧ g 34 = g 19

/-- **The views at `th`'s call leaf**: the address written. -/
theorem thViews {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState} (hpre : PreV hs m)
    (hA : At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) cI (II hs m) g st)
    (hm : Match (cI.envAt k g st.data) vI.S0 st1.data) :
    HintsV st1.data.dmem (ownS m) (ro m) (hOf m) (hsZ hs m ((g 18).toNat + 1)) ∧
      HintsMov m.dmem st1.data.dmem (hOf m) hs (base, 0) (Fw m) (hsZ hs m ((g 18).toNat + 1)) ∧
      dgAt st1.data.dmem (curOf m) = foldZ m (g 18).toNat ∧ Kp m st1.data.dmem ∧
      (∀ i c, (ownS m)[i]? = some c → i ∉ [0, 1] → SameOn st.data.dmem st1.data.dmem c) ∧
      ∀ c ∈ ro m, SameOn st.data.dmem st1.data.dmem c := by
  obtain ⟨⟨⟨hz, h19, h21, h22, h23, hV, hM, hcur, hK, -⟩, -⟩, -⟩ := id hA.p
  have hfr0 := At2H.leafFr hA rfl hm (by decide +kernel)
  have hso := frameSplit hpre hfr0
  obtain ⟨hV1, hM1, hown, hro, -⟩ := HintsV.leafM hV hM (fwAll hpre) hso (hm.kept hA.wf) (iH := 4) rfl (by decide)
    (fun a h => .inl (fwFm hpre a h))
  have hcnw : NoWrap (curOf m) 16 := hV.sep.nw (curOf m, 16) (by simp [ownS, own])
  exact ⟨hV1, hM1, by rw [dgAt_keep (hown 2 (curOf m, 16) rfl (by decide)) hcnw, hcur],
    Kp.mono hK hown hro (I := [0, 1]) (by decide), hown, hro⟩

/-- **`th`'s arguments at its call leaf**. -/
theorem thRegs {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) cI (II hs m) g st)
    (hm : Match (cI.envAt k g st.data) vI.S0 st1.data) :
    reg st1.data .rdi = curOf m ∧ reg st1.data .rsi = pkP m ∧ reg st1.data .rdx = g 17 + BitVec.ofNat 64 16 ∧
      reg st1.data .rcx = g 17 + BitVec.ofNat 64 112 ∧ reg st1.data .r8 = BitVec.ofNat 64 32 := by
  obtain ⟨⟨⟨hz, h19, h21, h22, h23, -⟩, -⟩, -⟩ := id hA.p
  refine ⟨?_, (At2H.argV hm .rsi 21 (by decide +kernel)).trans h21,
    At2H.argP hm (r := 0) (j := 17) (sz := 240) rfl .rdx 16 (by decide +kernel),
    At2H.argP hm (r := 0) (j := 17) (sz := 240) rfl .rcx 112 (by decide +kernel),
    (hm.regs .r8 (.lit 32) (by decide +kernel)).trans (ev_lit _ _)⟩
  have := At2H.argP hm (r := 1) (j := 4) (sz := 16) rfl .rdi 0 (by decide +kernel)
  rw [Fixed.rsi (m0 := E0 hs m) hA.fixed, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  exact this

/-- `th`'s window with its return slot is the stack's first cell's part. -/
theorem thWin (hp : PreV hs m) {d : MachineData}
    (hr : rspOf d = rspOf m - BitVec.ofNat 64 232 + BitVec.ofNat 64 8) : Wi (HashTh.F d, 1096) (wnd m) := by
  have h' : stack + 1312 ≤ (rspOf m).toNat := hp.sp
  have hrN : (rspOf d).toNat = (rspOf m).toNat - 224 := by
    rw [hr]
    exact (toNat_below_add (x := rspOf m) (c := 232) (o := 8) (by omega_only [h']) (by omega)).trans
      (by omega_only [h'])
  have eF : HashTh.F d = W FR m + BitVec.ofNat 64 stack := by
    apply BitVec.eq_of_toNat_eq
    unfold HashTh.F
    have e1 := toNat_below (x := rspOf d) (c := 1088) (by omega_only [hrN, h'])
    have e2 : (W FR m).toNat = (rspOf m).toNat - (stack + 1312) := toNat_below h'
    have := (rspOf m).isLt
    rw [e1, toNat_add_ofNat _ _ (by omega_only [e2, h', this]), e2, hrN]
    omega_only [h']
  have e2 : (W FR m).toNat = (rspOf m).toNat - (stack + 1312) := toNat_below h'
  have := (rspOf m).isLt
  rw [eF]
  show (W FR m).toNat ≤ (W FR m + BitVec.ofNat 64 stack).toNat ∧
    (W FR m + BitVec.ofNat 64 stack).toNat + 1096 ≤ (W FR m).toNat + (stack + 1096)
  rw [toNat_add_ofNat _ _ (by omega_only [e2, h', this])]
  omega_only [e2, h']

/-- **`th`'s precondition at its call leaf**. -/
theorem thPre {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState} (hpre : PreV hs m)
    (hA : At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) cI (II hs m) g st)
    (hm : Match (cI.envAt k g st.data) vI.S0 st1.data)
    (hr : rspOf st1.data = rspOf (E0 hs m) - BitVec.ofNat 64 232 + BitVec.ofNat 64 8) (hdf : st1.data.df = false) :
    ThS.PreV st1.data := by
  obtain ⟨hV1, hM1, hcur, hK1, hown, hro⟩ := thViews hpre hA hm
  obtain ⟨hrdi, hrsi, hrdx, hrcx, hr8⟩ := thRegs hA hm
  have h' : stack + 1312 ≤ (rspOf m).toNat := hpre.sp
  have hf17 : g 17 = rspOf m - BitVec.ofNat 64 232 := Fixed.frame (m0 := E0 hs m) hA.fixed
  have hrN : (rspOf st1.data).toNat = (rspOf m).toNat - 224 := by
    rw [hr]
    exact (toNat_below_add (x := rspOf m) (c := 232) (o := 8) (by omega_only [h']) (by omega)).trans
      (by omega_only [h'])
  have hfN : ∀ o, o ≤ 232 → (g 17 + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 232 + o := fun o ho => by
    rw [hf17]
    exact toNat_below_add (x := rspOf m) (c := 232) (o := o) (by omega_only [h']) ho
  have eF : HashTh.F st1.data = W FR m + BitVec.ofNat 64 stack := by
    apply BitVec.eq_of_toNat_eq
    unfold HashTh.F
    have e1 := toNat_below (x := rspOf st1.data) (c := 1088) (by omega_only [hrN, h'])
    have e2 : (W FR m).toNat = (rspOf m).toNat - (stack + 1312) := toNat_below h'
    have := (rspOf m).isLt
    rw [e1, toNat_add_ofNat _ _ (by omega_only [e2, h', this]), e2, hrN]
    omega_only [h']
  have hWi' : ∀ o n, 16 ≤ o → o ≤ 232 → o + n ≤ 240 → Wi (g 17 + BitVec.ofNat 64 o, n) (frm m) :=
      fun o n h1 h3 h2 => by
    have e1 := hfN o h3
    have e2 := toNat_below (x := rspOf m) (c := 216) (by omega_only [h'])
    show (rspOf m - BitVec.ofNat 64 216).toNat ≤ (g 17 + BitVec.ofNat 64 o).toNat ∧
      (g 17 + BitVec.ofNat 64 o).toNat + n ≤ (rspOf m - BitVec.ofNat 64 216).toNat + 224
    omega_only [e1, e2, h1, h2, h']
  have hWF : Wi (HashTh.F st1.data, 1096) (wnd m) := by
    have e2 : (W FR m).toNat = (rspOf m).toNat - (stack + 1312) := toNat_below h'
    have := (rspOf m).isLt
    rw [eF]
    show (W FR m).toNat ≤ (W FR m + BitVec.ofNat 64 stack).toNat ∧
      (W FR m + BitVec.ofNat 64 stack).toNat + 1096 ≤ (W FR m).toNat + (stack + 1096)
    rw [toNat_add_ofNat _ _ (by omega_only [e2, h', this])]
    omega_only [e2, h']
  have hS := hV1.sep.sub (I := [0, 2]) (J := [7, 1, 1, (ownS m ++ hintsCells st1.data.dmem (hOf m)
      (hsZ hs m ((g 18).toNat + 1))).length + 1]) (by decide)
    (own' := ThS.own st1.data) (ro' := ThS.ro st1.data)
    (.cons ⟨_, rfl, hWF⟩ (.cons ⟨_, rfl, by
        show Wi (HashTh.outOf st1.data, 16) (curOf m, 16)
        rw [show HashTh.outOf st1.data = curOf m from hrdi]
        exact wi_refl _⟩ .nil))
    (.cons ⟨_, rfl, by
        show Wi (HashTh.pkOf st1.data, 16) (pkP m, 16)
        rw [show HashTh.pkOf st1.data = pkP m from hrsi]
        exact wi_refl _⟩
      (.cons ⟨_, rfl, by
          show Wi (HashTh.adOf st1.data, 32) (frm m)
          rw [show HashTh.adOf st1.data = g 17 + BitVec.ofNat 64 16 from hrdx]
          exact hWi' 16 32 (by omega) (by omega) (by omega)⟩
        (.cons ⟨_, rfl, by
            show Wi (HashTh.msOf st1.data, HashTh.mlOf st1.data) (frm m)
            rw [show HashTh.msOf st1.data = g 17 + BitVec.ofNat 64 112 from hrcx,
              show HashTh.mlOf st1.data = 32 from (congrArg BitVec.toNat hr8).trans rfl]
            exact hWi' 112 32 (by omega) (by omega) (by omega)⟩
          (.cons ⟨(tbl rcL, 192), by
              rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
              rfl, wi_refl _⟩ .nil))))
    (by intro j hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl <;> simp [ownS, own])
  have hlt := (rspOf m).isLt
  have hml : HashTh.mlOf st1.data = 32 := (congrArg BitVec.toNat hr8).trans rfl
  refine ⟨hS, by omega_only [hrN, h'], by omega_only [hrN, h', hpre.al], hdf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show HashTh.pkOf st1.data = pkP m from hrsi]
    exact hpre.pkLt
  · rw [show HashTh.adOf st1.data = g 17 + BitVec.ofNat 64 16 from hrdx, hfN 16 (by omega)]
    omega_only [h', hlt]
  · rw [show HashTh.msOf st1.data = g 17 + BitVec.ofNat 64 112 from hrcx, hfN 112 (by omega), hml]
    omega_only [h', hlt]
  · rw [hml]; omega
  · have hrc : BytesAt m.dmem (tbl rcL) rcBytes := hpre.rcAt
    have hro' := hK1.2.2 (tbl rcL, 192) (by simp [ro])
    have hn := hpre.hv.sep.nw (tbl rcL, 192) (by simp [ro])
    exact fun i hi => (hro' _ (DispatchKit.inRange_self hn (by have := KeccakF.rcBytes_length; omega))).trans
      (hrc i hi)

omit [XHost] [AllocModel] in
theorem be32_congr {a b : Nat} (h : a % 2 ^ 32 = b % 2 ^ 32) : NewCall0SModel.be32 a = NewCall0SModel.be32 b := by
  unfold NewCall0SModel.be32
  have e1 : a / 2 ^ 24 % 256 = b / 2 ^ 24 % 256 := by omega
  have e2 : a / 2 ^ 16 % 256 = b / 2 ^ 16 % 256 := by omega
  have e3 : a / 2 ^ 8 % 256 = b / 2 ^ 8 % 256 := by omega
  have e4 : a % 256 = b % 256 := by omega
  rw [NewCall0SKit14.u8 e1, NewCall0SKit14.u8 e2, NewCall0SKit14.u8 e3, NewCall0SKit14.u8 e4]

omit [XHost] [AllocModel] in
/-- A word shifted to the top of 32 bits: `be32` of its low byte. -/
theorem be32_shl24' (x : BitVec 64) :
    (List.range 4).map (byteOf (BinOp.apply .shl .W32 x (BitVec.ofNat 64 24))) =
      NewCall0SModel.be32 (x.toNat % 256) := by
  have hv : BinOp.apply .shl .W32 x (BitVec.ofNat 64 24) = BinOp.apply .shl .W32 (BitVec.ofNat 64 (x.toNat % 256))
      (BitVec.ofNat 64 24) := by
    apply BitVec.eq_of_toNat_eq
    have h24 : shiftCount .W32 (BitVec.ofNat 64 24) = 24 := by decide
    simp only [BinOp.apply, h24, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  rw [hv]
  exact NewCall0SKit14.be32_shl24 (Nat.mod_lt _ (by decide))

omit [AllocModel] in
/-- **A word a cut's template knows**, as its value (`X86.Auto.V.At2H.knownW` of a later round). -/
theorem knownW' {O : List (BitVec 64 × Nat)} {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {m0 : MachineData} {fsz : Nat}
    (hA : At2H k m0 fsz O A P g st) {w : Write} (hw : w ∈ A.words) {j sz : Nat}
    (hr : A.rs[w.r]? = some (j, sz)) (h8 : w.n = 8) :
    word st.data.dmem (g j + BitVec.ofNat 64 w.off) = w.v.eval (A.envAt k g st.data) := by
  have hb : (A.envAt k g st.data).regions[w.r]? = some (g j, sz) := by
    show (A.regions g)[w.r]? = _
    rw [Cut.regions_get, hr]
    rfl
  have hk := hA.m.known w hw
  rw [Env.base_eq hb] at hk
  show wordN st.data.dmem (g j + BitVec.ofNat 64 w.off) 8 = _
  unfold wordN
  rw [loadInt_of_get? _ _ 8 (fun i => byteOf (w.v.eval (A.envAt k g st.data)) (0 + i)) fun i hi => by
    rw [Nat.zero_add, ← add_ofNat_add]; exact hk i (by omega)]
  rw [ofBytes_byteOf, Option.getD_some, BitVec.ofInt_natCast, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  rw [show (8 * 8 : Nat) = 64 from rfl, Nat.mod_eq_of_lt (BitVec.isLt _), BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **`th`'s message at the call leaf**: the two children. -/
theorem thMsg {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) cI (II hs m) g st)
    (hm : Match (cI.envAt k g st.data) vI.S0 st1.data) :
    bytesOf st1.data.dmem (g 17 + BitVec.ofNat 64 112) 32 =
      dgB (prZ m (g 18).toNat).1 ++ dgB (prZ m (g 18).toNat).2 := by
  obtain ⟨⟨⟨hz, h19, h21, h22, h23, hV, hM, hcur, hK, hb0, hb1, hblk, h32, h34⟩, h35⟩, h25⟩ := id hA.p
  have hb0' : (cI.envAt k g st.data).regions[0]? = some (g 17, 240) := by
    show (cI.regions g)[0]? = _
    rw [Cut.regions_get]
    rfl
  have hnw := hA.wf.noWrap 0 (g 17) 240 hb0'
  have hmap : Mapped st.data.dmem (g 17) 240 := hA.wf.mapped 0 (g 17) 240 hb0'
  have hso := hm.sameOutside_within hA.wf (writesWithin_limOf vI.S0)
  have hall : (limOf vI.S0).all (fun q => q.1 == 0 && decide (q.2.2 ≤ 48)) = true := by decide +kernel
  have hsame : bytesOf st1.data.dmem (g 17 + BitVec.ofNat 64 112) 32 =
      bytesOf st.data.dmem (g 17 + BitVec.ofNat 64 112) 32 := by
    unfold bytesOf
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.mp hi
    refine congrArg (fun x => x.getD 0) (hso _ ?_)
    intro ⟨q, hq, b, sz, hb, h1, h2⟩
    have hq' := List.all_eq_true.mp hall q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
    rw [hq'.1, hb0', Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    unfold NoWrap at hnw
    have ha : (g 17 + BitVec.ofNat 64 112 + BitVec.ofNat 64 i).toNat = (g 17).toNat + 112 + i := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    omega
  rw [hsame, show 32 = 16 + 16 from rfl, X86.Auto.Pfx.bytesOf_add]
  have hm16 : ∀ o, o + 16 ≤ 240 → Mapped st.data.dmem (g 17 + BitVec.ofNat 64 o) 16 := fun o ho =>
    hmap.shift (o := o) (n' := 16) (by omega)
  have kw : ∀ {o : Nat} {t : Sym}, o + 8 ≤ 240 → ({ r := 0, off := o, n := 8, v := t } : Write) ∈ cI.words →
      word st.data.dmem (g 17 + BitVec.ofNat 64 o) = t.eval (cI.envAt k g st.data) := fun ho hw =>
    knownW' hA hw (j := 17) (sz := 240) rfl rfl
  have w112 := kw (o := 112) (t := .var 28) (by omega) (by decide +kernel)
  have w120 := kw (o := 120) (t := .var 29) (by omega) (by decide +kernel)
  have w128 := kw (o := 128) (t := .var 30) (by omega) (by decide +kernel)
  have w136 := kw (o := 136) (t := .var 31) (by omega) (by decide +kernel)
  simp only [ev_var, vars_envAt] at w112 w120 w128 w136
  have e1 : g 17 + BitVec.ofNat 64 112 + BitVec.ofNat 64 16 = g 17 + BitVec.ofNat 64 128 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have e2 : g 17 + BitVec.ofNat 64 112 + BitVec.ofNat 64 8 = g 17 + BitVec.ofNat 64 120 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have e3 : g 17 + BitVec.ofNat 64 128 + BitVec.ofNat 64 8 = g 17 + BitVec.ofNat 64 136 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e1, X86.Auto.Pfx.bytes_dg (hm16 112 (by omega)) (x := (prZ m (g 18).toNat).1) (by
      unfold dgAt; rw [e2, w112, w120]; exact hb0),
    X86.Auto.Pfx.bytes_dg (hm16 128 (by omega)) (x := (prZ m (g 18).toNat).2) (by
      unfold dgAt; rw [e3, w128, w136]; exact hb1)]

omit [XHost] [AllocModel] in
theorem ap_add32 (a b : BitVec 64) :
    (BinOp.apply .add .W32 a b).toNat = (a.toNat % 2 ^ 32 + b.toNat % 2 ^ 32) % 2 ^ 32 := by
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))

/-- **`th`'s address at the call leaf**: the node's `fors_node_adrs`. -/
theorem thAdr {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) cI (II hs m) g st)
    (hm : Match (cI.envAt k g st.data) vI.S0 st1.data) :
    bytesOf st1.data.dmem (g 17 + BitVec.ofNat 64 16) 32 =
      adrsF (idxOf m) (cOf m) ((g 18).toNat + 1) (sOf m >>> ((g 18).toNat + 1)) := by
  obtain ⟨⟨⟨hz, h19, h21, h22, h23, hV, hM, hcur, hK, hb0, hb1, hblk, h32, h34⟩, h35⟩, h25⟩ := id hA.p
  have hS := hV.sep
  have h3 : g 3 = m.regs.get64 .rdx := Fixed.rdx (m0 := E0 hs m) hA.fixed
  have hg1 : (g 18 + BitVec.ofNat 64 1).toNat = (g 18).toNat + 1 := by
    have := (g 18).isLt
    exact toNat_add_ofNat _ _ (by omega)
  have hl := At2H.ldOwnW (k := k) (c := cI) (g := g) hS (x := idxP m) (l := 8) (by simp [ownS, own]) (r := 4) rfl
    (off := 0) (by rw [h25, BitVec.add_zero]) (by omega) (o := 0) (by omega)
  simp only [BitVec.add_zero, Nat.add_zero] at hl
  have hw := (hK.2.1 7 (idxP m, 8) rfl (by omega)).w8
  have hX : (Sym.load 4 0 8).eval (cI.envAt k g st.data) = word m.dmem (idxP m) := hl.trans hw
  leaf_bytes hA hm [f1 := (0, 16, 8), f2 := (0, 24, 8), f3 := (0, 32, 4, .lit 50331648), f4 := (0, 36, 4),
    f5 := (0, 40, 4), f6 := (0, 44, 4)]
  rw [show (32 : Nat) = 8 + (8 + (4 + (4 + (4 + 4)))) from rfl, X86.Auto.Pfx.bytesOf_add, X86.Auto.Pfx.bytesOf_add,
    X86.Auto.Pfx.bytesOf_add, X86.Auto.Pfx.bytesOf_add, X86.Auto.Pfx.bytesOf_add]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, f1, f2, f3, f4, f5, f6]
  have hX : (cI.envAt k g st.data).load 4 0 8 = word m.dmem (idxP m) := hl.trans hw
  have e : ∀ n v, leBytesOf n v = (List.range n).map (byteOf v) := fun _ _ => rfl
  simp only [Sym.eval, hX, e]
  have p5 := NewCall0SBytes.be32_swap (BinOp.apply .add .W64 (g 18) (BitVec.ofNat 64 1))
  have p6 := NewCall0SBytes.be32_swap (BinOp.apply .add .W32 (BinOp.apply .shr .W64 (g 3) (BinOp.apply .add .W64 (g 18)
    (BitVec.ofNat 64 1))) (g 35))
  simp only [ap_add, vars_envAt] at p5 p6 ⊢
  have p2 := NewCall0SKit14.be64_bswap_shl (word m.dmem (idxP m))
  have p4 := be32_shl24' (word m.dmem (idxP m))
  unfold NewCall0XModel.lo8 at p2
  have p1 : (List.range 8).map (byteOf 0#64) = NewCall0SModel.be32 0 ++ [0, 0, 0, 0] := by decide
  have p3 : (List.range 4).map (byteOf 50331648#64) = NewCall0SModel.be32 3 := by decide
  have h3' : g 3 = BitVec.ofNat 64 (sOf m) := by rw [h3]; simp [sOf]
  have p6' : NewCall0SModel.be32
      (BinOp.add.apply Width.W32 (BinOp.shr.apply Width.W64 (g 3) (g 18 + 1#64)) (g 35)).toNat =
      NewCall0SModel.be32 (cOf m * 2 ^ (10 - ((g 18).toNat + 1)) + sOf m >>> ((g 18).toNat + 1)) := by
    apply be32_congr
    have hsh : (BinOp.shr.apply Width.W64 (g 3) (g 18 + 1#64)).toNat = sOf m >>> ((g 18).toNat + 1) := by
      rw [X86.Auto.Pfx.apShr _ _ (by rw [hg1]; omega), hg1, h3]
      rfl
    have hk : 10 - ((g 18).toNat + 1) = 9 - (g 18).toNat := by omega
    have hk64 : (9 - (g 18).toNat) % 64 = 9 - (g 18).toNat := Nat.mod_eq_of_lt (by omega)
    have hb : (g 35).toNat = cOf m * 2 ^ (9 - (g 18).toNat) % 2 ^ 64 := by
      rw [h35, BitVec.toNat_mul, BitVec.toNat_ofNat, hk64, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide)
        (by omega : 9 - (g 18).toNat < 64))]
      rfl
    rw [ap_add32, hsh, hb, hk, Nat.mod_mod_of_dvd _ (show 2 ^ 32 ∣ 2 ^ 64 by decide)]
    generalize cOf m * 2 ^ (9 - (g 18).toNat) = Y
    generalize sOf m >>> ((g 18).toNat + 1) = X
    omega
  rw [p1, p2, p3, p4, p5, p6, p6']
  unfold adrsF NewCall0SModel.adrs
  simp only [List.append_assoc, idxOf, hg1]

/-- **The call to `th`**. -/
theorem stepTh (hp : Placed code k) (hpre : PreV hs m)
    (hth : Spec (Labels.label X86.Code.F.Hash_th_f887c0e6.sym) HashTh.Pre HashTh.Post)
    {J : List (BitVec 64 × Nat)} (hJ : J1 (E0 hs m) J) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) cI (II hs m) g st) :
    Eventually (stepX) (fun st2 => ∃ J', J1 (E0 hs m) J' ∧ ∃ g',
      At2H k (E0 hs m) 232 (allocO m 232 cW ++ J') PfFC.cT (IT hs m) g' st2 ∧ g' 18 = g 18) st := by
  have hal : (rspOf (E0 hs m) - BitVec.ofNat 64 232).toNat % 2 ^ 4 = 0 := halF (m := m) hpre
  refine At2H.walkA hp hA rfl hal vI (by walk_ret) ?_
  auto_leaves (fail "no ret") (fail "no cut")
    (intro st1 hl
     refine (At2H.callOJL hA hJ (allocWinE hpre) hth (σ0 := []) (res := []) (resM := [])
       (clim := [(0, 0, 8), (1, 0, 16)]) (o := 8) (K := 1088) PfFC.okTh rfl (by decide)
       (by show 1088 ≤ stack + 1080 + 8; omega)
       (fun st1' hm hk hso hdf hr hK0 hWm hWn hWg => ?_)
       (fun st1' st2 hm hfoot hq => ?_) st1 hl).mono fun st2 ⟨J', hJ', h⟩ => ⟨J', hJ', _, h, by auto_ghosts⟩
     · exact ThS.preV (thPre hpre hA hm hr (hdf.trans hpre.df))
     · obtain ⟨hV1, hM1, hcur1, hK1, hown, hro⟩ := thViews hpre hA hm
       obtain ⟨hrdi, hrsi, hrdx, hrcx, hr8⟩ := thRegs hA hm
       obtain ⟨⟨⟨hz, h19, h21, h22, h23, -, -, -, -, hb0, hb1, hblk, h32, h34⟩, h35⟩, h25⟩ := id hA.p
       have hf17 : g 17 = rspOf m - BitVec.ofNat 64 232 := Fixed.frame (m0 := E0 hs m) hA.fixed
       have hrsp := At2H.rsp_callAt hA hm (by decide +kernel : frameCallAt cI.toCut vI.S0 232 8 = true)
       have hWF0 := thWin hpre hrsp
       have hWF : Wi (HashTh.F st1'.data, 1088) (wnd m) :=
         ⟨hWF0.1, by have := hWF0.2; dsimp only at this ⊢; omega⟩
       have hout : HashTh.outOf st1'.data = curOf m := hrdi
       have hF : All2 (WIn (ownS m)) [0, 2] [(HashTh.F st1'.data, 1088), (HashTh.outOf st1'.data, 16)] :=
         .cons ⟨_, rfl, hWF⟩ (.cons ⟨_, rfl, by rw [hout]; exact wi_refl _⟩ .nil)
       have hso : SameOutside st1'.data.dmem st2.data.dmem fun a =>
           ∃ c ∈ [(HashTh.F st1'.data, 1088), (HashTh.outOf st1'.data, 16)], In c a :=
         hq.2.2.1.mono fun a h => by
           rcases h with h | h
           · exact ⟨(HashTh.outOf st1'.data, 16), List.mem_cons_of_mem _ (List.mem_singleton_self _), h⟩
           · exact ⟨(HashTh.F st1'.data, 1088), List.mem_cons_self .., h⟩
       obtain ⟨hV2, hM2, hown2, hro2, -⟩ := HintsV.leafM hV1 hM1 hF hso hq.2.2.2.2.1 (iH := 4) rfl (by decide)
         (fun a ⟨c, hc, h⟩ => by
           rcases List.mem_cons.mp hc with rfl | hc
           · exact .inl (wndFm hpre hWF a h)
           · rw [List.mem_singleton.mp hc, hout] at h
             exact .inl ⟨(curOf m, 16), by simp [Fw], h⟩)
       have hK2 := Kp.mono hK1 hown2 hro2 (I := [0, 2]) (by decide)
       have hpost := (ThS.postV hq).1
       have hpk : bytesOf st1'.data.dmem (HashTh.pkOf st1'.data) 16 = pkB m := by
         rw [show HashTh.pkOf st1'.data = pkP m from hrsi]
         unfold bytesOf pkB
         refine List.map_congr_left fun i hi => ?_
         exact congrArg (fun x => x.getD 0) (hK1.2.1 6 (pkP m, 16) rfl (by omega) _ (in_off _ (List.mem_range.mp hi)))
       have hcur2 : dgAt st2.data.dmem (curOf m) = foldZ m ((g 18).toNat + 1) := by
         rw [show HashTh.outOf st1'.data = curOf m from hrdi, hpk,
           show HashTh.adOf st1'.data = g 17 + BitVec.ofNat 64 16 from hrdx,
           show HashTh.msOf st1'.data = g 17 + BitVec.ofNat 64 112 from hrcx,
           show HashTh.mlOf st1'.data = 32 from (congrArg BitVec.toNat hr8).trans rfl,
           thAdr hA hm, thMsg hA hm] at hpost
         exact hpost
       refine ⟨hq.2.2.1.mono fun a h => ?_, hq.2.2.2.1, fun q _ h => hq.2.2.2.2.1 q h, hq.2.2.2.2.2, ?_⟩
       · rcases h with h | h
         · refine .inl (At2H.inLimR hA (r := 1) (j := 4) (sz := 16) rfl (clim := [(0, 0, 8), (1, 0, 16)])
             (lo := 0) (hi := 16) (by simp) (by omega) ?_)
           rw [show g 4 = curOf m from Fixed.rsi (m0 := E0 hs m) hA.fixed, show BitVec.ofNat 64 0 = 0#64 from rfl,
             BitVec.add_zero, Nat.sub_zero, ← hout]
           exact h
         · exact .inr (.inl h)
       · unfold IT
         auto_ghosts
         exact ⟨hz, h19, h21, h22, h23, hV2, hM2, hcur2, hK2, h32, h34⟩)
    (fail "no trap")

end

end

end X86.Auto.PfF
