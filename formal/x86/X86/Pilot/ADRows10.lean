module

public import X86.Pilot.ADRows9
import all X86.Pilot.ADRw
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s rows: the dot products' buffer (378 to 403)

The walk `v378` (the length check and the empty case refuted), `__rust_alloc(16 * 13 P, 8)`: `B398`; the walk `v398`
(the null case refuted, the capacity stored at frame offset 0): `B403`.
-/

namespace X86.Pilot.ADRows

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.ADHigh X86.Pilot.ADLR X86.Pilot.ADWt X86.Pilot.SampleVecModel
open X86.Pilot.ADRw X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

theorem ule_or {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) ||
      CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = decide (a ≤ b) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Width.bits, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]
  by_cases h : a < b
  · simp [h, Nat.le_of_lt h]
  · by_cases e : a = b
    · subst e; simp
    · have : ¬a ≤ b := by omega
      simp only [h, this, decide_false, Bool.false_or, beq_eq_false_iff_ne]
      intro he
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      exact e this

theorem shl4 (a : Nat) (h : a < 2 ^ 59) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * a) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
  show a * 2 ^ 4 % 2 ^ 64 = 16 * a % 2 ^ 64
  rw [Nat.mul_comm]

theorem hs6_256 {m : MachineData} : ∀ v ∈ hs6 m, v = sv m ∨ ∃ o, v = fa m o ∧ o + 24 ≤ 256 := fun v hv => by
  rcases hs6_cases v hv with h | h | h | h | h | h
  · exact .inl h
  · exact .inr ⟨232, h, by decide⟩
  · exact .inr ⟨56, h, by decide⟩
  · exact .inr ⟨104, h, by decide⟩
  · exact .inr ⟨128, h, by decide⟩
  · exact .inr ⟨208, h, by decide⟩

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **The dot products' buffer** (398): `P`, `16 * 13 P` fresh bytes, an extra block. -/
structure B398 (k K : Nat) (m : MachineData) (n : Nat) (P : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 398)
  rc : RC K m n st
  hp : Heap K m st.data.dmem (hs6 m) [(P, 208 * per m)]
  p0 : P ≠ 0
  pm : Mapped st.data.dmem P (208 * per m)
  pn : NoWrap P (208 * per m)
  le : vecV st.data.dmem (fa m 208) = eqT gS (rlo gS (inOf m) n 10).2.1
  rw : vecV st.data.dmem (fa m 128) = List.replicate (nW m / 2 ^ 10) 0
  rax : st.data.regs.get64 .rax = P
  rbx : st.data.regs.get64 .rbx = ptrAt st.data.dmem (fa m 208)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (13 * per m)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (208 * per m)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (per m)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (13312 * per m)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (3072 * per m)
  ws : WordsAt st.data.dmem (G m) [(80, BitVec.ofNat 64 1024), (184, ptrAt st.data.dmem (fa m 208)),
    (192, BitVec.ofNat 64 1024)]

/-- **The buffer** (378 to 398): the walk, `__rust_alloc`. -/
theorem step378 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {n : Nat} {st : MachineState}
    (hA : B378 k K m n st) : Eventually stepX (fun st' => ∃ P, B398 k K m n P st') st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  obtain ⟨eN, p8, p26, hM⟩ := per_facts hpre
  have hR := r0_map hpre hA.rc.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 398)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.rc.bd.rsp.trans (r0_8 m).symm
  have hm : Match E T378 st.data := by match_with using [T378] [hrsp] []
  ok_split v378_ok with k0 ax0 bx0 si0 di0 sp0 r130 r140 ra0 ww0 rg0 k1 ax1 bx1 sp1 r131 r141 l81 ww1 rg1 k2 ax2 sp2
    r142 m2 rg2
  have c1 := ule_or (a := 1024) (b := 13312 * per m) (by decide) (by omega)
  have c2 := ule_or (a := 13 * per m) (b := 576460752303423487) (by omega) (by decide)
  refine walk_then hp v378 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  rotate_left
  · exfalso
    have h := hc1.1
    change (CmpOp.apply .ult .W64 (E.regs .rcx) (E.regs .r12) || CmpOp.apply .eq .W64 (E.regs .rcx) (E.regs .r12)) =
      false at h
    rw [show E.regs .rcx = _ from hA.rcx, show E.regs .r12 = _ from hA.r12, c1] at h
    simp at h; omega
  · exfalso
    have h := hc1.1
    change (CmpOp.apply .ult .W64 (E.regs .rax) (BitVec.ofNat 64 576460752303423487) ||
      CmpOp.apply .eq .W64 (E.regs .rax) (BitVec.ofNat 64 576460752303423487)) = false at h
    rw [show E.regs .rax = _ from hA.rax, c2] at h
    simp at h; omega
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) := frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 sp0).trans (ptr0 rfl)
  have hko1 : KeptOut m.dmem st1.data.dmem (InRange (sBlk m).1 (sBlk m).2) := hA.rc.bd.ko.trans hk1
  have hsh : (Sym.bin .shl .W64 (.reg .rax) (.lit 4)).eval E = BitVec.ofNat 64 (208 * per m) := by
    show BinOp.apply .shl .W64 (E.regs .rax) (BitVec.ofNat 64 4) = _
    rw [show E.regs .rax = _ from hA.rax, shl4 _ (by omega)]
    congr 1; omega
  have hdi1 : reg st1.data .rdi = BitVec.ofNat 64 (208 * per m) := (reg_of hm1 di0).trans hsh
  have hdN : (reg st1.data .rdi).toNat = 208 * per m := by
    rw [hdi1, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine call_leaf hpc1 hc.ra (ra_pre hpre (win_map hpre hko1) (by rw [hm1.df]; exact hA.rc.bd.df.trans hpre.df) hsp1
    ((reg_of hm1 si0).trans rfl)) fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hB2, hH2, hP0, hPm, hPn, -, hvk, hfrk, hcs2, -⟩ := ra_gen hpre hA.rc.bd hs6_256 hA.hp hf1 hk1 hm1.df hsp1
    hsp2 (by rw [hdN]; omega) hq
  rw [hdN] at hH2 hPm hPn
  have hrc : RC K m n st2 := RC.keep hpre hA.rc hB2
    (fun v hv => hvk v (List.mem_append_left _ (List.mem_append_left _ hv))) fun q hq => by
      unfold InFr at hq; exact hfrk q (by omega) (by omega)
  have hwd : ∀ o, o + 8 ≤ 1000 → word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho =>
    word_congr fun j hj => by
      have e := faI_nat hpre (o := o) (i := j) (by omega)
      exact hfrk _ (by omega) (by omega)
  have hp208 : ptrAt st2.data.dmem (fa m 208) = ptrAt st.data.dmem (fa m 208) := by
    unfold ptrAt; rw [fa_off]; exact hwd 216 (by decide)
  refine ⟨_, hpc2, hrc, hH2, hP0, hPm, hPn,
    (hvk (fa m 208) (List.mem_append_right _ (List.mem_singleton_self _))).trans hA.le,
    (hvk (fa m 128) (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))).trans hA.rw, rfl,
    ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp208]; exact (hcs2 .rbx rfl).trans ((reg_of hm1 bx0).trans hA.rdi)
  · exact (hcs2 .r14 rfl).trans ((reg_of hm1 r140).trans hA.rax)
  · exact (hcs2 .r13 rfl).trans ((reg_of hm1 r130).trans hsh)
  · exact (hcs2 .rbp rfl).trans ((reg_all hm1 k0 (by simp)).trans hA.rbp)
  · exact (hcs2 .r12 rfl).trans ((reg_all hm1 k0 (by simp)).trans hA.r12)
  · exact (hcs2 .r15 rfl).trans ((reg_all hm1 k0 (by simp)).trans hA.r15)
  · rw [hp208]
    intro p hp
    rw [← hA.ws p hp]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact hwd _ (by dsimp only; omega)

end

end

end X86.Pilot.ADRows
