module

public import X86.Pilot.PWitPut2
public import X86.Pilot.PWitEntry

/-!
# Pilot: `cpu::execute::put_witness`

`put_witness(m, advice, name, base, len)` (`crates/stable_prover/lean_vm_core/src/cpu/execute.rs`): the entry
(`entry`), the search (`search`: the outer loop over the streams at `H22` measured by the streams left, the name
comparison at `H27` by the bytes left), the match (`step42`: the counter bumped), then the `put` loop at `H65`
(measured by the values left): `step65b` calls `put`, `step74` goes back to the head, `step65e` returns. `spec`: the
contract, given `Mem::put`'s (`ExecScalarsMemSpec.PutSpec`).
-/

namespace X86.Pilot.PWit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Pilot.Put X86.Pilot.PBits X86.Pilot.PWitWalks
  X86.Code.F.Execute_put_witness

@[expose] public section

theorem add32 {a : Nat} (ha : a < 2 ^ 32) :
    BinOp.apply .add .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 1) = BitVec.ofNat 64 ((a + 1) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits,
    Nat.reducePow]
  omega

theorem sub16 {n : Nat} (h1 : 1 ≤ n) (h2 : n < 2 ^ 32) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551600) (BitVec.ofNat 64 (16 * n)) =
      BitVec.ofNat 64 (16 * (n - 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]
  omega

variable [AllocModel] [XHost]

theorem step74 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat}
    {st : MachineState} {j : Nat} (hA : A74 k m i st j) : Eventually (stepX) (fun s => H65 k m i s (j + 1)) st := by
  have hM := hpre.mem
  obtain ⟨mw, hmw, he⟩ := hA.eff
  have mF := fr_map hM he.kept
  have hlt := hA.lt
  have hl32 : lOf m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  let E := Env.ofMachine st.data [(B m, 136)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [mF] []
  have hm : Match E S74 st.data := by match_with using [S74] [hA.fr.rsp] []
  ok_split w74_ok with k0 cx0 sp0 r120 r140 mem0 rg0 k1 bx1 cx1 bp1 sp1 r121 r131 r141 r151 mem1 rg1
  have hax : E.regs .rax = 0 := hA.rax
  walk_open hp w74 hwf hA.pc hm [hax] [] as st1 hm1 hc1 hpc1
  · have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    refine .done _ ⟨hpc1, hA.fr.keep (by reg_fast [B] []) hd1 hm1.df,
      (show st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx by reg_fast [] []).trans hA.rbx, ?_, ?_,
      (show st1.data.regs.get64 .r13 = st.data.regs.get64 .r13 by reg_fast [] []).trans hA.r13, ?_, hlt,
      by rw [hd1]; exact hA.cnt, ⟨mw, hmw, by rw [hd1]; exact he⟩⟩
    · show st1.data.regs.get64 _ = _
      rw [reg_of hm1 cx0]
      exact hA.r15
    · show st1.data.regs.get64 _ = _
      rw [reg_of hm1 r120]
      simp only [Sym.eval]
      rw [show E.regs .r12 = _ from hA.r12, add32 (Nat.mod_lt _ (by decide))]
      congr 1
      omega
    · show st1.data.regs.get64 _ = _
      rw [reg_of hm1 r140]
      simp only [Sym.eval]
      rw [show E.regs .r14 = _ from hA.r14, sub16 (by omega) (by omega)]
      congr 2
  · have hc := hc1.1
    simp only [SBool.eval, Sym.eval, hax, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self] at hc
    exact absurd hc (by decide)

/-- **The `put` loop**: from its head, a return. -/
theorem putLoop {k : Nat} (hp : Placed code k) (hput : PutSpec) {m : MachineData} (hpre : Pre m) {i : Nat}
    (hfi : Fits m i) : ∀ {μ : Nat} {st : MachineState}, (∃ j, μ = lOf m - j ∧ H65 k m i st j) →
      Eventually (stepX) (Ret m) st :=
  Sym.loop (fun μ st => ∃ j, μ = lOf m - j ∧ H65 k m i st j) fun μ st ⟨j, hμ, hH⟩ => by
    have hle := hH.le
    rcases Nat.lt_or_ge j (lOf m) with hj | hj
    · exact (step65b hp hput hpre hfi hH hj).bind fun s1 hA =>
        (step74 hp hpre hA).mono fun s h => .inr ⟨lOf m - (j + 1), by omega, j + 1, rfl, h⟩
    · exact (step65e hp hpre hfi hH (by omega)).mono fun s h => .inl h

/-- **The name comparison**: from its head, the next stream or the match. -/
theorem cmpLoop {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (hfi : Fits m i)
    {i' : Nat} : ∀ {μ : Nat} {st : MachineState}, (∃ j, μ = (nL m).toNat - j ∧ H27 k m i st i' j) →
      Eventually (stepX) (fun s => H22 k m i s (i' + 1) ∨ H42 k m i s) st :=
  Sym.loop (fun μ st => ∃ j, μ = (nL m).toNat - j ∧ H27 k m i st i' j) fun μ st ⟨j, hμ, hH⟩ => by
    have hle := hH.jle
    rcases Nat.lt_or_ge j (nL m).toNat with hj | hj
    · exact (step27b hp hpre hfi hH hj).mono fun s h => by
        rcases h with h | h
        · exact .inr ⟨(nL m).toNat - (j + 1), by omega, j + 1, rfl, h⟩
        · exact .inl (.inl h)
    · exact (step27e hp hpre hfi hH (by omega)).mono fun s h => .inl (.inr h)

/-- **The search**: from the outer loop's head, the match. -/
theorem search {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (hfi : Fits m i) :
    ∀ {μ : Nat} {st : MachineState}, (∃ i', μ = (wL m).toNat - i' ∧ H22 k m i st i') →
      Eventually (stepX) (H42 k m i) st :=
  Sym.loop (fun μ st => ∃ i', μ = (wL m).toNat - i' ∧ H22 k m i st i') fun μ st ⟨i', hμ, hH⟩ => by
    have hle := hH.le
    have hlt := hfi.found.1
    refine (step22 hp hpre hfi hH).bind fun s1 h => ?_
    rcases h with h | h
    · exact .done _ (.inr ⟨(wL m).toNat - (i' + 1), by omega, i' + 1, rfl, h⟩)
    · exact (cmpLoop hp hpre hfi ⟨_, rfl, h⟩).mono fun s h' => by
        rcases h' with h' | h'
        · exact .inr ⟨(wL m).toNat - (i' + 1), by omega, i' + 1, rfl, h'⟩
        · exact .inl h'

/-- **`put_witness`' contract**, given `Mem::put`'s. -/
theorem spec {k : Nat} (hp : Placed code k) (hput : PutSpec) : Spec (Host.addrOf k) Pre Post := fun _ hpre => by
  obtain ⟨i, hfi⟩ := hpre.fits
  exact (entry hp hpre hfi).bind fun _ hH => (search hp hpre hfi ⟨0, rfl, hH⟩).bind fun _ h42 =>
    (step42 hp hpre hfi h42).bind fun _ h65 => putLoop hp hput hpre hfi ⟨0, rfl, h65⟩

end

end X86.Pilot.PWit
