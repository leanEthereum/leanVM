module

public import X86.Auto.FRecTh1A
public import X86.Auto.FRecFr
public import X86.Auto.ThSV
public import X86.Auto.HintsPieces
public meta import X86.Auto.FRecCuts
public meta import X86.Sym

/-!
# `fors_recover`: the leaf's `th` call, its precondition

`th`'s cells as pieces of the caller's: its window (and the callees' return slot) and its output are pieces of the
stack cell, the address a piece of the frame, the message a piece of the opening, the seed the seed's cell.
-/

namespace X86.Auto.FRec

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt dgB)
open X86.Auto.PfF (adrsF)
open X86.Pilot.KeccakF (rcL rcBytes tbl)
open X86.Auto.FRecC (cE cH cS cC cL cP cK vC vL vP vK)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

/-- The output of the leaf's `th`: the leaf's block in the frame. -/
def curA (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 448

/-- **Back from the leaf's `th`**: the leaf's block holds tree `c`'s leaf, `R15` its index. -/
def IL (hs : List Strm) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  InvH hs m g d ∧ dgAt d.dmem (curA m) = leafF m (g 18).toNat ∧ g 20 = BitVec.ofNat 64 (sF m (g 18).toNat)

omit [XHostV] [AllocModel] in
/-- The checks of `th`'s pieces over the cells' sizes. -/
theorem thPieces_ok {ns : List Nat} {s c hl : Nat} (hc : c < 24) (h0 : ns.getD 0 0 = s + 1880) (h3 : ns.getD 3 0 = 16)
    (h5 : ns.getD 5 0 = 4224) (hr : ns.getD (6 + hl + 1) 0 = 192) (hlen : 6 + hl + 2 ≤ ns.length) :
    piecesOk ns 6 [(0, s + 224, 1096), (0, s + 1424, 16)]
      [(3, 0, 16), (0, s + 1344, 32), (5, 176 * c + 160, 16), (6 + hl + 1, 0, 192)] = true := by
  simp only [piecesOk, pwB, pcAp, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq, Bool.or_eq_true, List.cons_append, List.nil_append]
  omega

omit [XHostV] [AllocModel] in
theorem mul_ofNat176 (x : BitVec 64) :
    x * BitVec.ofNat 64 176 = BitVec.ofNat 64 (176 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mul_comm]

/-- **`th`'s arguments at the leaf's call**. -/
theorem thRegs1 {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cC (IC hs m) g st)
    (hm : Match (cC.envAt k g st.data) vC.S0 st1.data) :
    reg st1.data .rdi = g 17 + BitVec.ofNat 64 112 ∧ reg st1.data .rsi = pkF m ∧
      reg st1.data .rdx = g 17 + BitVec.ofNat 64 32 ∧
      reg st1.data .rcx = opF m + BitVec.ofNat 64 (176 * (g 18).toNat +
        160) ∧ reg st1.data .r8 = BitVec.ofNat 64 16 := by
  refine ⟨At2H.argP hm (r := 0) (j := 17) (sz := 568) rfl .rdi 112 (by decide +kernel),
    (At2H.argV hm .rsi 4 (by decide +kernel)).trans (Fixed.rsi (m0 := E0 hs m) hA.fixed),
    At2H.argP hm (r := 0) (j := 17) (sz := 568) rfl .rdx 32 (by decide +kernel), ?_,
    (hm.regs .r8 (.lit 16) (by decide +kernel)).trans (ev_lit _ _)⟩
  have h := hm.regs .rcx (.bin .add .W64 (.bin .add .W64 (.var 8) (.bin .mul .W64 (.var 18) (.lit 176))) (.lit 160))
    (by decide +kernel)
  rw [reg, h]
  simp only [ev_bin, ev_var, ev_lit, vars_envAt, ap_add, ap_mul]
  rw [Fixed.r8 (m0 := E0 hs m) hA.fixed, mul_ofNat176 (g 18), BitVec.add_assoc, ← BitVec.ofNat_add]
  rfl

/-- An address of the stack cell: `o` bytes above its start is `x` bytes below the entry's RSP. -/
theorem w_add (hp : PreV hs m) {o x : Nat} (h : o + x = stack + 1872) :
    W FRF m + BitVec.ofNat 64 o = rspOf m - BitVec.ofNat 64 x := by
  have h' : stack + 1872 ≤ (rspOf m).toNat := hp.sp
  have hn := hp.hv.sep.nw (W FRF m, stack + FRF + 8) (by simp [own])
  unfold NoWrap at hn
  dsimp only at hn
  have e1 : (W FRF m).toNat = (rspOf m).toNat - (stack + 1872) := toNat_below h'
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by omega_only [hn, e1, h', h]), toNat_below (by omega_only [h', h])]
  omega_only [e1, h, h']

/-- **`th`'s cells at the leaf's call**, as pieces of the caller's. -/
theorem thSep1 (hp : PreV hs m) {c : Nat} (hc : c < 24) {d : MachineData} {hsC : List Strm}
    (hV : HintsV d.dmem (own m) (ro m) (hF m) hsC) (hrsp : rspOf d = rspOf m - BitVec.ofNat 64 560)
    (hdi : reg d .rdi = rspOf m - BitVec.ofNat 64 448) (hsi : reg d .rsi = pkF m)
    (hdx : reg d .rdx = rspOf m - BitVec.ofNat 64 528)
    (hcx : reg d .rcx = opF m + BitVec.ofNat 64 (176 * c + 160)) (hr8 : reg d .r8 = BitVec.ofNat 64 16) :
    Sep d.dmem (ThS.own d) (ThS.ro d) := by
  have hok := thPieces_ok (s := stack) (c := c) (hl := (hintsCells d.dmem (hF m) hsC).length) hc
    (ns := (own m ++ hintsCells d.dmem (hF m) hsC ++ ro m).map (·.2)) (by simp [own]) (by simp [own]) (by simp [own])
    (by simp only [List.map_append, own, ro, PfF.ro, List.map_cons, List.map_nil, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
        generalize (hintsCells d.dmem (hF m) hsC).length = n
        rw [show 6 + n + 1 - (0 + 1 + 1 + 1 + 1 + 1 + 1 + n) = 1 by omega]
        rfl)
    (by simp [own, ro, PfF.ro]; omega)
  have h := hV.sepPieces hok
  have hF : HashTh.F d = W FRF m + BitVec.ofNat 64 (stack + 224) := by
    have h' : stack + 1872 ≤ (rspOf m).toNat := hp.sp
    rw [w_add hp (o := stack + 224) (x := 1648) (by omega)]
    unfold HashTh.F
    rw [hrsp]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by rw [toNat_below (by omega_only [h'])]; omega_only [h']), toNat_below (by omega_only [h']),
      toNat_below (by omega_only [h'])]
    omega_only [h']
  have hO : HashTh.outOf d = W FRF m + BitVec.ofNat 64 (stack + 1424) := by
    rw [w_add hp (o := stack + 1424) (x := 448) (by omega)]
    exact hdi
  have hA : HashTh.adOf d = W FRF m + BitVec.ofNat 64 (stack + 1344) := by
    rw [w_add hp (o := stack + 1344) (x := 528) (by omega)]
    exact hdx
  have hL : HashTh.mlOf d = 16 := by unfold HashTh.mlOf; exact congrArg BitVec.toNat hr8
  refine h.congr ?_ ?_
  · simp only [List.map_cons, List.map_nil, ThS.own, hF, hO]
    rfl
  · simp only [List.map_cons, List.map_nil, ThS.ro, hA, hL, show HashTh.pkOf d = pkF m from hsi,
      show HashTh.msOf d = opF m + BitVec.ofNat 64 (176 * c + 160) from hcx]
    simp only [List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [pc, own]
    · simp [pc, own]
    · simp [pc, own]
    · unfold pc
      rw [List.getElem?_append_right (by simp [own]; omega)]
      simp only [List.length_append, own, List.length_cons, List.length_nil]
      rw [show ∀ n : Nat, 6 + n + 1 - (0 + 1 + 1 + 1 + 1 + 1 + 1 + n) = 1 from fun n => by omega]
      simp [ro, PfF.ro]

/-- **The head's invariant at the leaf's call**: the frame written. -/
theorem thInv1 (hpre : PreV hs m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cC (IC hs m) g st)
    (hm : Match (cC.envAt k g st.data) vC.S0 st1.data) : InvH hs m g st1.data := by
  have h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 := hm.regs .r14 (.reg .r14) (by decide +kernel)
  have hrs := rootsSame hA rfl hm (by decide +kernel)
  rw [rootA_eq hA.fixed.base (rfl : rspOf (E0 hs m) = rspOf m)] at hrs
  have hfr := At2H.leafFr hA rfl hm (by decide +kernel)
  exact InvH.step hpre hA.p.1 hfr (hm.kept hA.wf) hrs h14

/-- **`th`'s precondition at the leaf's call**. -/
theorem thPre1 (hpre : PreV hs m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cC (IC hs m) g st)
    (hm : Match (cC.envAt k g st.data) vC.S0 st1.data)
    (hr : rspOf st1.data = rspOf (E0 hs m) - BitVec.ofNat 64 560) (hdf : st1.data.df = false) :
    ThS.PreV st1.data := by
  have hI := thInv1 hpre hA hm
  obtain ⟨hdi, hsi, hdx, hcx, hr8⟩ := thRegs1 hA hm
  have hf17 : g 17 = rspOf m - BitVec.ofNat 64 560 := Fixed.frame (m0 := E0 hs m) hA.fixed
  have hz := hI.1
  have h' : stack + 1872 ≤ (rspOf m).toNat := hpre.sp
  have hr' : rspOf st1.data = rspOf m - BitVec.ofNat 64 560 := hr
  have e448 : g 17 + BitVec.ofNat 64 112 = rspOf m - BitVec.ofNat 64 448 := by
    rw [hf17, ← w_add hpre (o := stack + 1424) (x := 448) (by omega), ← w_add hpre (o := stack + 1312) (x := 560)
      (by omega)]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have e528 : g 17 + BitVec.ofNat 64 32 = rspOf m - BitVec.ofNat 64 528 := by
    rw [hf17, ← w_add hpre (o := stack + 1344) (x := 528) (by omega), ← w_add hpre (o := stack + 1312) (x := 560)
      (by omega)]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e448] at hdi
  rw [e528] at hdx
  have hS := hI.2.1.sep
  have hon := hS.nw (opF m, 4224) (by simp [own])
  have hrN : (rspOf st1.data).toNat = (rspOf m).toNat - 560 := by
    rw [hr']
    exact toNat_below (by omega_only [h'])
  refine ⟨thSep1 hpre hz hI.2.1 hr' hdi hsi hdx hcx hr8, by omega_only [hrN, h'], by omega_only [hrN, h', hpre.al],
    hdf, ?_, ?_, ?_, ?_, ?_⟩
  · show (st1.data.regs.get64 .rsi).toNat + 16 < 2 ^ 64
    rw [show st1.data.regs.get64 .rsi = pkF m from hsi]
    exact hpre.pkLt
  · show (st1.data.regs.get64 .rdx).toNat + 32 < 2 ^ 64
    rw [show st1.data.regs.get64 .rdx = rspOf m - BitVec.ofNat 64 528 from hdx, toNat_below (by omega_only [h'])]
    have := (rspOf m).isLt
    omega_only [this, h']
  · have hml : HashTh.mlOf st1.data = 16 := congrArg BitVec.toNat hr8
    rw [hml]
    show (st1.data.regs.get64 .rcx).toNat + 16 < 2 ^ 64
    rw [show st1.data.regs.get64 .rcx = opF m + BitVec.ofNat 64 (176 * (g 18).toNat + 160) from hcx,
      toNat_add_ofNat _ _ (by have := hpre.opLt; omega_only [this, hz])]
    have := hpre.opLt
    omega_only [this, hz]
  · have hml : HashTh.mlOf st1.data = 16 := congrArg BitVec.toNat hr8
    rw [hml]
    omega
  · have hrc : BytesAt m.dmem (tbl rcL) rcBytes := hpre.rcAt
    have hro' := hI.2.2.2.2.2.2 (tbl rcL, 192) (by simp [ro, PfF.ro])
    have hn := hpre.hv.sep.nw (tbl rcL, 192) (by simp [ro, PfF.ro])
    exact fun i hi => (hro' _ (DispatchKit.inRange_self hn (by have := KeccakF.rcBytes_length; omega))).trans (hrc i hi)

end

end

end X86.Auto.FRec
