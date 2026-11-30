module

public import X86.Pilot.ExecScalarsKStep1
public import X86.Pilot.ExecScalarsBackStep4
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the `KECCAK` arm's copy of the words read

`km_step`: from the last read's return (`KR 12`), `wR12` stores its word, copies the thirteen to 64 and calls
`memcpy(1072, 64, 208)` (`mc_call`), to `KM`.
-/

namespace X86.Pilot.ExecScalarsK

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsHeadStep X86.Pilot.ExecScalarsKW X86.Pilot.ExecScalarsRowDefs
open X86.Code.F.Execute_execute_scalars

@[expose] public section

/-- `KK`'s ranges as numbers. -/
theorem kkR_mem {p : Nat × Nat} (hp : p ∈ kkR) : p.1 + p.2 ≤ 1744 ∧ (p.1 + p.2 ≤ 272 ∨ 416 ≤ p.1) ∧
    (p.1 + p.2 ≤ 1072 ∨ 1280 ≤ p.1) ∧ (p.1 + p.2 ≤ 1280 ∨ 1480 ≤ p.1) := by
  simp only [kkR, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h <;> subst h <;> decide

variable [AllocModel] [XHost] {S : Sem}

theorem km_step (GR : GRep S) {kk : Nat} (hp : Placed code kk) (hmc : MemcpySpec) {m : MachineData} {s : StW S.G}
    {k : KOp} {st : MachineState} (hR : KR GR kk m s k 12 st) : Eventually stepX (KM GR kk m s k) st := by
  have bd := hR.bd
  have hs := bd.stk
  have kp := hR.kp
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (kk + 600)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E (SR 12) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp8.trans (eval_ptr rfl 8).symm, hR.rbp, trivial⟩ trivial trivial trivial
  walk_open hp wR12 hwf hR.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf := wR12_f
  unfold r12Leaf at hf
  ok_split hf with g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hkp : ∀ q ∈ [Reg64.rbx, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g11 q hq))
  have w1 : ∀ o, o + 8 ≤ 1744 → word st1.data.dmem (at' (Fr m) o) = (loadSym wR12.S0.mem 0 (8 + o) 8).eval E :=
    fun o h0 => by rw [← f8_at hs o, Match.word hm1 hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl (by omega)]
  refine mc_call hmc bd hR.dec (by decide) hf1 hk1 hm1.df hrsp1
    ((reg_of hm1 g7).trans ((eval_ptr rfl 1080).trans (f8_at hs 1072)))
    ((reg_of hm1 g8).trans ((eval_ptr rfl 72).trans (f8_at hs 64))) (reg_of hm1 g9) hpc1
    fun st2 hpc2 b2 d2 hcs hcp ag => .done _ ?_
  refine ⟨hpc2, b2, kp.mv (fun p hp => ?_) ?_, d2, ?_, ?_, ?_, fun c hc => ?_⟩
  · obtain ⟨h0, -, h2, -⟩ := kkR_mem hp
    exact ag p.1 p.2 h0 (by simp [kkR] at hp; rcases hp with h | h | h | h | h | h | h | h <;> rw [h] <;> decide) h2
  · rw [reg, hcs .r14 rfl, hkp .r14 (by simp)]
  · rw [reg, hcs .r12 rfl]
    exact (reg_of hm1 g10).trans ((eval_ptr rfl 1080).trans (f8_at hs 1072))
  · rw [reg, hcs .rbx rfl, hkp .rbx (by simp)]
    exact hR.rbx
  · rw [reg, hcs .r15 rfl, hkp .r15 (by simp)]
    exact hR.r15
  · have e1 := hcp (2 * c) (by omega)
    have e2 := hcp (2 * c + 1) (by omega)
    rw [show 1072 + 8 * (2 * c) = 1072 + 16 * c by omega, show 64 + 8 * (2 * c) = 64 + 16 * c by omega,
      w1 _ (by omega), show 8 + (64 + 16 * c) = 72 + 16 * c by omega] at e1
    rw [show 1072 + 8 * (2 * c + 1) = 1080 + 16 * c by omega, show 64 + 8 * (2 * c + 1) = 72 + 16 * c by omega,
      w1 _ (by omega), show 8 + (72 + 16 * c) = 80 + 16 * c by omega] at e2
    rw [e1, e2]
    by_cases h12 : c < 12
    · have hv := List.all_eq_true.mp g4 c (List.mem_range.mpr h12)
      simp only [Bool.and_eq_true, beq_iff_eq] at hv
      rw [hv.1, hv.2]
      obtain ⟨v1, v2⟩ := hR.vals c h12
      refine ⟨?_, ?_⟩
      · show E.load 0 (1488 + 16 * c) 8 = _
        rw [load_eq (r := 0) rfl hF8.1 (by omega), show 1488 + 16 * c = 8 + (1480 + 16 * c) by omega, f8_at hs]
        exact v1
      · show E.load 0 (1496 + 16 * c) 8 = _
        rw [load_eq (r := 0) rfl hF8.1 (by omega), show 1496 + 16 * c = 8 + (1488 + 16 * c) by omega, f8_at hs]
        exact v2
    · obtain rfl : c = 12 := by omega
      rw [g5, g6]
      exact ⟨hR.rax, hR.rdx⟩

end

end X86.Pilot.ExecScalarsK
