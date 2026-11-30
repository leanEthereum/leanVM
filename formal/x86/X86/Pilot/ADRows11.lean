module

public import X86.Pilot.ADRows10
import all X86.Pilot.ADRw
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s rows: the buffer checked (398 to 403)

The walk `v398`: the null pointer's trap refuted, the capacity `13 P` stored at frame offset 0: `B403`.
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

/-- **Before `dispatch`** (403): the buffer in RBX, its capacity at frame offset 0. -/
structure B403 (k K : Nat) (m : MachineData) (n : Nat) (P : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 403)
  rc : RC K m n st
  hp : Heap K m st.data.dmem (hs6 m) [(P, 208 * per m)]
  p0 : P ≠ 0
  pm : Mapped st.data.dmem P (208 * per m)
  pn : NoWrap P (208 * per m)
  le : vecV st.data.dmem (fa m 208) = eqT gS (rlo gS (inOf m) n 10).2.1
  rw : vecV st.data.dmem (fa m 128) = List.replicate (nW m / 2 ^ 10) 0
  rbx : st.data.regs.get64 .rbx = P
  rdi : st.data.regs.get64 .rdi = ptrAt st.data.dmem (fa m 208)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (13 * per m)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (208 * per m)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (per m)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (13312 * per m)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (3072 * per m)
  ws : WordsAt st.data.dmem (G m) [(0, BitVec.ofNat 64 (13 * per m)), (80, BitVec.ofNat 64 1024),
    (184, ptrAt st.data.dmem (fa m 208)), (192, BitVec.ofNat 64 1024)]

/-- **The buffer checked** (398 to 403). -/
theorem step398 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {n : Nat} {P : BitVec 64} {st : MachineState}
    (hA : B398 k K m n P st) : Eventually stepX (B403 k K m n P) st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  have hR := r0_map hpre hA.rc.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 403)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.rc.bd.rsp.trans (r0_8 m).symm
  have hm : Match E T398 st.data := by match_with using [T398] [hrsp] []
  ok_split v398_ok with k0 bx0 di0 sp0 l80 ww0 rg0
  refine walk_then hp v398 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · exfalso
    have h := hc1.1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .rax) (E.regs .rax)) (BitVec.ofNat 64 0) = true at h
    rw [show E.regs .rax = _ from hA.rax] at h
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
    exact hA.p0 h
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 8, 16)]) := frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hlim : ∀ q, InLim m [(0, 8, 16)] q → (R0 m).toNat + 8 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 16 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp0).trans ((eval_ptr rfl 8).trans (r0_8 m))
  have hB1 : Body K m st1 := body_lo hpre hA.rc.bd hf1 (lim_lo hpre (by decide)) hk1 hm1.df hsp1
  have hhd : ∀ v ∈ hs6 m, ∀ i < 24, ¬InLim m [(0, 8, 16)] (v + BitVec.ofNat 64 i) := fun v hv i hi hx => by
    have hq := hlim _ hx
    rcases hs6_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact sv_win hpre (q := sv m + BitVec.ofNat 64 i) ⟨by omega, by omega⟩ i hi rfl
    all_goals rw [faI_nat hpre (by omega)] at hq; omega
  have hel : ∀ v ∈ hs6 m, ∀ i < 16 * lenAt st.data.dmem v,
      ¬InLim m [(0, 8, 16)] (ptrAt st.data.dmem v + BitVec.ofNat 64 i) := fun v hv i hi hx => by
    obtain ⟨-, -, hout⟩ := elem_ok hpre hA.hp hv hi
    have := hlim _ hx
    omega
  have hvk : ∀ v ∈ hs6 m, vecV st1.data.dmem v = vecV st.data.dmem v := fun v hv =>
    vecV_keep hf1 (hhd v hv) (hel v hv)
  have hH1 := heap_lo hpre hA.hp hf1 (fun q h => by have := hlim q h; omega) hhd hk1
  have hrc : RC K m n st1 := RC.keep hpre hA.rc hB1 (fun v hv => hvk v (List.mem_append_left _
    (List.mem_append_left _ hv))) fun q hq => hf1 q fun hx => by unfold InFr at hq; have := hlim q hx; omega
  have hwd : ∀ o, 8 ≤ o → o + 8 ≤ 1000 → word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho ho' =>
    hf1.word fun i hi hx => by have := hlim _ hx; rw [faI_nat hpre (by omega)] at this; omega
  have hp208 : ptrAt st1.data.dmem (fa m 208) = ptrAt st.data.dmem (fa m 208) := by
    unfold ptrAt; rw [fa_off]; exact hwd 216 (by decide) (by decide)
  have hPm := hA.pm
  have exb : ∀ i < 208 * per m, st1.data.dmem.get? (P + BitVec.ofNat 64 i) =
      st.data.dmem.get? (P + BitVec.ofNat 64 i) := fun i hi => hf1 _ fun hx => by
    obtain ⟨-, hout⟩ := ex_ok hpre hA.hp (x := (P, 208 * per m)) (List.mem_singleton_self _) hA.pn hi
    have := hlim _ hx
    dsimp only at hout
    omega
  refine .done _ ⟨hpc1, hrc, hH1, hA.p0, fun i hi => by rw [exb i hi]; exact hPm i hi, hA.pn,
    (hvk (fa m 208) (List.mem_append_right _ (List.mem_singleton_self _))).trans hA.le,
    (hvk (fa m 128) (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))).trans hA.rw,
    (reg_of hm1 bx0).trans hA.rax, ?_, (reg_all hm1 k0 (by simp)).trans hA.r14,
    (reg_all hm1 k0 (by simp)).trans hA.r13, (reg_all hm1 k0 (by simp)).trans hA.rbp,
    (reg_all hm1 k0 (by simp)).trans hA.r12, (reg_all hm1 k0 (by simp)).trans hA.r15, ?_⟩
  · rw [hp208]; exact (reg_of hm1 di0).trans hA.rbx
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · show word st1.data.dmem (fa m 0) = _
      rw [← r0_add m 0, hm1.word hwf (r := 0) (sz' := 1032) (by rw [rg0]; rfl) rfl (by decide), l80]
      exact hA.r14
    · exact (hwd 80 (by decide) (by decide)).trans (hA.ws (80, _) (by simp))
    · rw [hp208]; exact (hwd 184 (by decide) (by decide)).trans (hA.ws (184, _) (by simp))
    · exact (hwd 192 (by decide) (by decide)).trans (hA.ws (192, _) (by simp))

end

end

end X86.Pilot.ADRows
