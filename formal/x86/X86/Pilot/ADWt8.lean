module

public import X86.Pilot.ADWt7
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s weights: the loop's foot (497 to 472 or 514) and `weightOk`
-/

namespace X86.Pilot.ADWt

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.SampleVecModel X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

/-- The foot's test: the next claim's offset against the claims' end. -/
theorem c497 [Labels] (E : Env) {i c : Nat} (hc : 40 * c < 2 ^ 64) (hi : 40 * (i + 1) < 2 ^ 64)
    (hbp : E.regs .rbp = BitVec.ofNat 64 (40 * i)) (h13 : E.regs .r13 = BitVec.ofNat 64 (40 * c)) {b : Bool}
    (h : (SBool.not (.cmp .eq .W64 (.reg .r13) (.bin .add .W64 (.lit 40) (.reg .rbp)))).eval E = b) :
    b = !decide (c = i + 1) := by
  simp only [SBool.eval, Sym.eval, hbp, h13, addN, eqN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc] at h
  rw [← h, Nat.mod_eq_of_lt (by omega)]
  congr 1
  exact decide_eq_decide.mpr (by omega)

theorem rhi0 (g : V) (I : In) (n : Nat) : (rhi g I n 0).1 = [] ∧ (rhi g I n 0).2.1 = [] ∧
    (rhi g I n 0).2.2.2.2 = wtsTo g I (rlo g I n 10).2.2.2.2 I.nc := ⟨rfl, rfl, rfl⟩

theorem rhi0' (g : V) (I : In) (n : Nat) : (rhi g I n 0).2.2.1 = (rlo g I n 10).2.2.1 ∧
    (rhi g I n 0).2.2.2.1 = rows0 g I n := by
  simp only [rhi, roundsM, and_self]

theorem ult11 : ∀ v < 41, 17 ≤ v → CmpOp.apply .ult .W32 (BitVec.ofNat 64 v) (BitVec.ofNat 64 11) = false := by
  decide +kernel

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [AllocModel] in
theorem inOf_nc (m : MachineData) : (inOf m).nc = nc m := by simp only [inOf]

/-- **The weights' foot** (497 to 472, or past the last claim 514). -/
theorem step497 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {n i : Nat} {st : MachineState}
    (hA : A497 k K m n i st) :
    Eventually stepX (fun st' => C5 k K m n (i + 1) st' ∨ (i + 1 = nc m ∧ C6 k K m n 0 st')) st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 497)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hm : Match E S497 st.data := by match_with using [S497] [hrsp] []
  ok_split w497_ok with k0 bp0 sp0 r120 m0 rg0 k1 ax1 cx1 bp1 sp1 r121 m1 rg1 k2 ax2 bx2 cx2 bp2 sp2 r122 r132 r142
    r152 m2 rg2
  have hi := hA.lt
  have hnc := hpre.c2
  have hnp := hpre.n32
  have hv17 := hpre.v17
  have hv40 := hpre.v40
  have hl168 : E.load 0 168 8 = BitVec.ofNat 64 (vars m) := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 160) rfl]
    exact hA.ws (160, BitVec.ofNat 64 (vars m)) (by simp [ws5])
  have hcnd := fun {b : Bool} => c497 E (b := b) (i := i) (c := nc m) (by omega) (by omega) hA.rbp hA.r13
  have hkeep : ∀ (st1 : MachineState), st1.data.dmem = st.data.dmem → st1.data.df = st.data.df →
      rspOf st1.data = G m → Body K m st1 := fun st1 hd hdf hsp =>
    body_lo (pc := st1.pc) hpre hA.bd (X := fun _ => False) (fun q _ => by rw [hd]) (fun _ h => h.elim)
      (by rw [hd]; exact Kept.refl _) hdf hsp
  refine walk_then hp w497 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · have hne : nc m ≠ i + 1 := fun h => by have := hcnd hc1.1; simp [h] at this
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf m0
    have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp0).trans ((eval_ptr rfl 8).trans (r0_8 m))
    refine .done _ (.inl ⟨hpc1, hkeep st1 hd hm1.df hsp1, hA.nonce, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩) <;> (try rw [hd])
    · rw [reg_of hm1 bp0]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 40) (st.data.regs.get64 .rbp) = _
      rw [hA.rbp, addN]; congr 1; omega
    · rw [reg_of hm1 r120]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .r12) = _
      rw [hA.r12]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    · rw [reg_all hm1 k0 (by simp)]; exact hA.r13
    · exact hA.ws
    · exact hA.fs
    · exact hA.hp
    · exact hA.ms
    · exact hA.cs
    · exact hA.lo
    · exact hA.rw
    · exact hA.wt
  · exfalso
    have h := hc1.1
    simp only [SBool.eval, Sym.eval, hl168] at h
    rw [ult11 (vars m) (by omega) hv17] at h
    exact absurd h (by decide)
  · have he : nc m = i + 1 := by
      have := hcnd hc1.2.1; exact Decidable.byContradiction fun h => by simp [h] at this
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf m2
    have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp2).trans ((eval_ptr rfl 8).trans (r0_8 m))
    refine .done _ (.inr ⟨he.symm, hpc1, hkeep st1 hd hm1.df hsp1, hA.nonce, by omega, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩) <;> (try rw [hd])
    · rw [reg_of hm1 ax2]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551606) (E.load 0 168 8) = _
      rw [hl168, addN]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, Nat.reducePow]
      omega
    · exact (reg_of hm1 bx2).trans ((eval_ptr rfl 496).trans (r0_fa m rfl))
    · exact (reg_of hm1 r142).trans ((eval_ptr rfl 240).trans (r0_fa m rfl))
    · exact (reg_of hm1 r152).trans ((eval_ptr rfl 64).trans (r0_fa m rfl))
    · exact (reg_of hm1 r122).trans ((eval_ptr rfl 136).trans (r0_fa m rfl))
    · exact (reg_of hm1 r132).trans ((eval_ptr rfl 88).trans (r0_fa m rfl))
    · intro p hp
      simp only [ws6, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact hA.ws _ (by simp [ws5])
      · exact hA.ws _ (by simp [ws5])
      · exact hA.ws _ (by simp [ws5, wsU])
    · rw [(rhi0' gS (inOf m) n).1]; exact hA.fs
    · exact hA.hp
    · rw [hA.ms, (rhi0 gS (inOf m) n).1, List.append_nil]
    · rw [hA.cs, (rhi0 gS (inOf m) n).2.1, List.append_nil]
    · exact hA.lo
    · rw [(rhi0' gS (inOf m) n).2]; exact hA.rw
    · rw [(rhi0 gS (inOf m) n).2.2, inOf_nc, he]; exact hA.wt

/-- **A weight** (472 to 472 or 514). -/
theorem weightOk {k : Nat} : WeightOk k K Kc D := fun hp hc _ hpre _ _ _ hC =>
  Eventually.bind (step472 hp hc hpre hC) fun _ h1 => Eventually.bind (step485 hp hc hpre h1) fun _ h2 =>
    Eventually.bind (step493 hp hc hpre h2) fun _ h3 => step497 hp hpre h3

end

end

end X86.Pilot.ADWt
