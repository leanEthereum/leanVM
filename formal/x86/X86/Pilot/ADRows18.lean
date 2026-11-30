module

public import X86.Pilot.ADRows17
import all X86.Pilot.ADRw
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s rows: the copy's head (421 to 435)

`L435 t`: the copy loop with rows `3 P..3 P + t` copied from the buffer. The walk `v421` (the bounds check and the
empty slice refuted): `L435 0`.
-/

namespace X86.Pilot.ADRows

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.ADHigh X86.Pilot.ADLR X86.Pilot.ADWt X86.Pilot.SampleVecModel
open X86.Pilot.ADRw X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [AllocModel] in
/-- The model's rows below the live ones are zero. -/
theorem rows0_lo {n r : Nat} (hr : r < 3 * per m) : (rows0 gS (inOf m) n).getD r 0 = 0 := by
  unfold rows0 rowsV
  by_cases h : r < (inOf m).nW / blk
  · rw [← gd (by rw [List.length_map, List.length_range]; exact h), List.getElem_map, List.getElem_range,
      ite_eq_right (by unfold rowsLo per at *; rw [inOf_nW]; omega)]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_map, List.length_range]; omega)]
    rfl

omit [AllocModel] in
theorem rows0_len (n : Nat) : (rows0 gS (inOf m) n).length = nW m / 2 ^ 10 := by
  unfold rows0 rowsV; rw [List.length_map, List.length_range, inOf_nW]; rfl

/-- **The copy's head** (435) after `t` rows: the rows' elements `3 P..3 P + t` the model's, the others zero. -/
structure L435 (k K : Nat) (m : MachineData) (n : Nat) (P : BitVec 64) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 435)
  rc : RC K m n st
  hp : Heap K m st.data.dmem (hs6 m) [(P, 208 * per m)]
  p0 : P ≠ 0
  pm : Mapped st.data.dmem P (208 * per m)
  pn : NoWrap P (208 * per m)
  le : vecV st.data.dmem (fa m 208) = eqT gS (rlo gS (inOf m) n 10).2.1
  tl : t < 13 * per m
  rl : lenAt st.data.dmem (fa m 128) = 16 * per m
  rows : ∀ r < 16 * per m, word128 st.data.dmem (ptrAt st.data.dmem (fa m 128) + BitVec.ofNat 64 (16 * r)) =
    if r < 3 * per m + t then (rows0 gS (inOf m) n).getD r 0 else 0
  dots : ∀ i < 13 * per m,
    word128 st.data.dmem (P + BitVec.ofNat 64 (16 * i)) = (rows0 gS (inOf m) n).getD (3 * per m + i) 0
  rcx : st.data.regs.get64 .rcx = P + BitVec.ofNat 64 (16 * t)
  rax : st.data.regs.get64 .rax = ptrAt st.data.dmem (fa m 128) + BitVec.ofNat 64 (16 * (3 * per m + t))
  r13 : st.data.regs.get64 .r13 = P + BitVec.ofNat 64 (208 * per m)
  r12 : st.data.regs.get64 .r12 = ptrAt st.data.dmem (fa m 128) + BitVec.ofNat 64 (256 * per m)
  rbx : st.data.regs.get64 .rbx = P
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (16 * per m)
  ws : WordsAt st.data.dmem (G m) [(0, BitVec.ofNat 64 (13 * per m)), (32, ptrAt st.data.dmem (fa m 208))]

/-- **To the copy** (421 to 435). -/
theorem step421 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {n : Nat} {P : BitVec 64} {st : MachineState}
    (hA : B421 k K m n P st) : Eventually stepX (L435 k K m n P 0) st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨eN, p8, p26, -⟩ := per_facts hpre
  have hR := r0_map hpre hA.rc.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 435)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.rc.bd.rsp.trans (r0_8 m).symm
  have hm : Match E T421 st.data := by match_with using [T421] [hrsp] []
  ok_split v421_ok with c0 k0 si0 sp0 m0 rg0 c1 k1 ax1 si1 sp1 m1 rg1 k2 ax2 cx2 si2 sp2 r122 r132 m2 rg2
  have hrl : lenAt st.data.dmem (fa m 128) = 16 * per m := by
    rw [← vecV_len, hA.rw, List.length_replicate]; unfold per; omega
  have l144 : E.load 0 144 8 = ptrAt st.data.dmem (fa m 128) := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 136) rfl]; unfold ptrAt; rw [fa_off]
  have l152 : E.load 0 152 8 = BitVec.ofNat 64 (16 * per m) := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 144) rfl]
    unfold lenAt at hrl
    rw [fa_off] at hrl
    exact BitVec.eq_of_toNat_eq (by rw [hrl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have e3 : BinOp.apply .add .W64 (st.data.regs.get64 .rbp)
      (BinOp.apply .mul .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 2)) = BitVec.ofNat 64 (3 * per m) := by
    rw [hA.rbp, mulN, addN]; congr 1; omega
  refine walk_then hp v421 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · exfalso
    have h := hc1.1
    change (!(CmpOp.apply .ult .W64 (st.data.regs.get64 .r12) (E.load 0 152 8)) &&
      !(CmpOp.apply .eq .W64 (st.data.regs.get64 .r12) (E.load 0 152 8))) = true at h
    rw [hA.r12, l152] at h
    simp [CmpOp.apply] at h
  · exfalso
    have h := hc1.1
    change CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .rbp)
      (BinOp.apply .mul .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 2))) (st.data.regs.get64 .r12) = true at h
    rw [e3, hA.r12, eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h
    simp at h; omega
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf m2
  have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp2).trans ((eval_ptr rfl 8).trans (r0_8 m))
  have hrc := hA.rc.same hpre (pc := st1.pc) hd hm1.df hsp1
  refine .done _ ⟨hpc1, hrc, by rw [hd]; exact hA.hp, hA.p0, by rw [hd]; exact hA.pm, hA.pn, by rw [hd]; exact hA.le,
    by omega, by rw [hd]; exact hrl, fun r hr => ?_, by rw [hd]; exact hA.dots, ?_, ?_, ?_, ?_,
    (reg_all hm1 k2 (by simp)).trans hA.rbx, (reg_of hm1 si2).trans l152, by rw [hd]; exact hA.ws⟩
  · rw [hd]
    have hz := vecV_get (d := st.data.dmem) (v := fa m 128) (t := r) (by omega)
    have h0 : (List.replicate (nW m / 2 ^ 10) (0 : V)).getD r 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
    rw [hA.rw, h0] at hz
    rw [← hz]
    by_cases h3 : r < 3 * per m + 0
    · rw [ite_eq_left h3, rows0_lo (by omega)]
    · rw [ite_eq_right h3]
  · refine (reg_of hm1 cx2).trans ?_
    show st.data.regs.get64 .rbx = _
    rw [hA.rbx]; simp
  · refine (reg_of hm1 ax2).trans ?_
    show BinOp.apply .add .W64 (E.load 0 144 8) (BinOp.apply .shl .W64 (BinOp.apply .add .W64
      (st.data.regs.get64 .rbp) (BinOp.apply .mul .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 4)) = _
    rw [e3, l144, shl4 _ (by omega), hd]
    simp only [BinOp.apply, low_W64, ext_W64]
    congr 2 <;> omega
  · refine (reg_of hm1 r132).trans ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (st.data.regs.get64 .r13) = _
    rw [hA.rbx, hA.r13]
    simp only [BinOp.apply, low_W64, ext_W64]
  · refine (reg_of hm1 r122).trans ?_
    show BinOp.apply .add .W64 (E.load 0 144 8) (BinOp.apply .shl .W64 (st.data.regs.get64 .r12)
      (BitVec.ofNat 64 4)) = _
    rw [l144, hA.r12, shl4 _ (by omega), hd]
    simp only [BinOp.apply, low_W64, ext_W64]
    congr 2 <;> omega

end

end

end X86.Pilot.ADRows
