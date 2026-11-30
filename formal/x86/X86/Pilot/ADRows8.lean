module

public import X86.Pilot.ADRows7
import all X86.Pilot.ADRw
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s rows: the division (377 to 378)

`DIV` of the slice's words by `low_eq.len() = 1024`: RAX the `13 P` live rows. `B378`.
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

/-- `RC` at a point with the same memory, DF and RSP. -/
theorem RC.same (hpre : Pre K Kc m) {n : Nat} {st : MachineState} (h : RC K m n st) {d' : MachineData} {pc : Int64}
    (hd : d'.dmem = st.data.dmem) (hdf : d'.df = st.data.df) (hsp : rspOf d' = G m) : RC K m n ⟨d', pc⟩ :=
  RC.keep hpre h (body_lo hpre h.bd (X := fun _ => False) (fun q _ => by rw [hd]) (fun _ h => h.elim)
    (by rw [hd]; exact Kept.refl _) hdf hsp) (fun v _ => by dsimp only; rw [hd]) fun q _ => by dsimp only; rw [hd]

/-- **The live rows counted** (378): RAX `13 P`. -/
structure B378 (k K : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 378)
  rc : RC K m n st
  hp : Heap K m st.data.dmem (hs6 m) []
  le : vecV st.data.dmem (fa m 208) = eqT gS (rlo gS (inOf m) n 10).2.1
  rw : vecV st.data.dmem (fa m 128) = List.replicate (nW m / 2 ^ 10) 0
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (13 * per m)
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 1024
  rdi : st.data.regs.get64 .rdi = ptrAt st.data.dmem (fa m 208)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (per m)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (13312 * per m)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (3072 * per m)
  ws : WordsAt st.data.dmem (G m) [(80, BitVec.ofNat 64 1024), (184, ptrAt st.data.dmem (fa m 208)),
    (192, BitVec.ofNat 64 1024)]

/-- **The division** (377 to 378). -/
theorem stepDiv {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {n : Nat} {st : MachineState}
    (hA : B377 k K m n st) : Eventually stepX (B378 k K m n) st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨eN, p8, p26, hM⟩ := per_facts hpre
  have hR := r0_map hpre hA.rc.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 378)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.rc.bd.rsp.trans (r0_8 m).symm
  have hm : Match E T377 st.data := by match_with using [T377] [hrsp] []
  ok_split v377_div with hd k0 ax0 sp0 m0 rg0
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp hd
  have hdp : (divD .W64 .rcx :: code.drop 378).IsInfixAt Host.prog (k + 377) :=
    List.IsInfixAt.trans (show (divD .W64 .rcx :: code.drop 378).IsInfixAt code 377 from ⟨[], by decide +kernel⟩) hp.1
      (List.cons_ne_nil _ _)
  rcases st with ⟨d0, pc0⟩
  have hpc0 : pc0 = Host.addrOf (k + 377) := hA.pc
  subst hpc0
  refine Eventually.bind (div_ok rfl hdp hwf hm hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => .done _ ?_
  · rw [get_low64]; show (d0.regs.get64 .rdx).toNat = 0; rw [hA.rdx]; rfl
  · rw [get_low64]; show (d0.regs.get64 .rcx).toNat ≠ 0; rw [hA.rcx]; decide
  have hD : D377 = S' := by unfold D377; rw [hS']; rfl
  rw [← hD] at hm2
  have hd2 : st2.data.dmem = d0.dmem := hm2.dmem_eq hwf m0
  have hsp2 : rspOf st2.data = G m := (reg_of hm2 sp0).trans ((eval_ptr rfl 8).trans (r0_8 m))
  have hkp : ∀ r ∈ [Reg64.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
      st2.data.regs.get64 r = d0.regs.get64 r := fun r hr => reg_all hm2 k0 hr
  have hrax : st2.data.regs.get64 .rax = BitVec.ofNat 64 (13 * per m) := by
    refine (reg_of hm2 ax0).trans ?_
    show BinOp.apply .udiv .W64 (d0.regs.get64 .rax) (d0.regs.get64 .rcx) = _
    rw [hA.rax, hA.rcx]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Width.bits]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hpc2' : st2.pc = Host.addrOf (k + 378) := hpc2
  rcases st2 with ⟨d2, pc2⟩
  dsimp only at hd2 hsp2 hkp hrax hpc2'
  refine ⟨hpc2', hA.rc.same hpre hd2 (hm2.df) hsp2, by rw [hd2]; exact hA.hp, by rw [hd2]; exact hA.le,
    by rw [hd2]; exact hA.rw, hrax, (hkp .rcx (by simp)).trans hA.rcx, ?_, (hkp .rbp (by simp)).trans hA.rbp,
    (hkp .r12 (by simp)).trans hA.r12, (hkp .r15 (by simp)).trans hA.r15, ?_⟩
  · rw [hd2]; exact (hkp .rdi (by simp)).trans hA.rdi
  · rw [hd2]; exact hA.ws

end

end

end X86.Pilot.ADRows
