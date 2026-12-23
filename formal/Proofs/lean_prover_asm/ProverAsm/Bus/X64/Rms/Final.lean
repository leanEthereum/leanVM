module

public import ProverAsm.Bus.X64.Rms.Search
public import ProverAsm.Bus.X64.Rms.Exit
public import ProverAsm.Bus.X64.ProductsInto.Kernel.Stage

/-!
# `round_message_scalar`'s window: the final store and the return

From `f923` with the totals the window's message (`QF`), the store and the return reach the
contract's return (`f923_step`): the message at RDI, memory changed only in the message and the
stack, the callee-saved registers kept.
-/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.ProductsInto (inBytes_getElem? flatMap_length_uniform)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk lwk_eq)
open ProverX64V3Clmul.Bus.RoundMessageScalarClosure1 (code)

set_option Elab.async false

public section

/-- The message's limb `m` of element `e`'s ghost. -/
theorem msgW_tot {q : Nat × Nat} (hq : q ∈ msgW) :
    (q.1, q.2 / 24, q.2 % 24 / 8) ∈ totAt ∧ q.2 % 8 = 0 ∧ q.2 < 96 := by
  simp only [msgW, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem msgW_find : ∀ o < 12, (msgW.find? (·.2 == 8 * o)).isSome := by decide

theorem msgW_cover {o : Nat} (ho : o < 12) : ∃ q ∈ msgW, q.2 = 8 * o := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (msgW_find o ho)
  exact ⟨q, List.mem_of_find?_eq_some hq, by simpa using List.find?_some hq⟩

section
variable [Host] {k S R fullPairs index : Nat} {identity : List (Nat × Nat)} {eq : SplitEq}
  {values : Array E} {m0 : MachineData}

/-- **The final store and the return.** -/
theorem f923_step (hp : Placed code k) (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtR k S m0 f923 (QF (rmsWindow R fullPairs identity eq values index)) g st) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      TaskPost S [(reg m0 .rdi, 96)]
        (fun d ↦ MsgAt d (reg m0 .rdi) (rmsWindow R fullPairs identity eq values index)) m0 st'.data) st := by
  obtain ⟨⟨hdf, hmem⟩, hQ⟩ := hA.p
  refine At2.walk hp hA (cuts := []) (jt := jt) w923 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hok := exit923
  obtain ⟨h1, h2, h3, -⟩ := hA.exit hm hpc hok
  have hww : writesWithin w923.S0 (dirtyB ++ [(1, 0, 96)]) = true := by
    simp only [exitOk, Bool.and_eq_true] at hok; exact hok.2
  have hso := hm.sameOutside_within hA.wf hww
  have b0 : (f923.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 728, 736) := by
    show (f923.regions g)[0]? = _
    rw [Cut.regions_get]; simp only [f923, baseRs, List.getElem?_cons_zero, Option.map_some]
    rw [hA.fixed.base_eq]
  have b1 : (f923.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 96) := by
    show (f923.regions g)[1]? = _
    rw [Cut.regions_get]; simp only [f923, baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
    rw [show (5 : Nat) = Reg64.rdi.idx from rfl, hA.fixed.regs]
  have hmn := hI.msgOff.1
  unfold NoWrap at hmn
  have hst := stack_facts hI
  have h728 := rsp_sub hI hS
  refine .done _ ⟨h1, h2, hm.df.trans hdf, h3, fun a ha => ?_, ?_⟩
  · -- memory: as at the entry outside the message and the stack
    have e2 := hmem a fun hw => ha (hw.elim (fun h => .inr h) fun h => .inl ⟨_, List.mem_singleton_self _, h⟩)
    rw [← e2]
    refine hso a fun h => ha ?_
    obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := h
    simp only [dirtyB, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [b0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      dsimp only at hlo hhi
      rw [h728] at hlo hhi
      exact .inr ((scratch_iff hI).mpr ⟨by omega, by omega⟩)
    · rw [b1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact .inl ⟨_, List.mem_singleton_self _, (inRange_iff hmn).mpr ⟨by omega, by omega⟩⟩
  · -- the message
    refine ⟨by unfold NoWrap; simp only [List.length_ofFn]; omega, fun i hi => ?_⟩
    rw [flatMap_length_uniform _ ProverAsm.Bus.X64.ProductsInto.E.toBytes_length] at hi
    simp only [List.length_ofFn] at hi
    obtain ⟨q, hq, hq2⟩ := msgW_cover (o := i / 8) (by omega)
    obtain ⟨ht, h8, h96⟩ := msgW_tot hq
    have hw : ∀ t < 8, findWrite 1 (q.2 + t) w923.S0.mem = some (.var q.1, t) := fun t ht' => by
      have := List.all_eq_true.mp (List.all_eq_true.mp store923 q hq) t (List.mem_range.mpr ht')
      simpa using this
    have hb := word_at hm b1 (by omega) hw (i % 8) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hq2, show 8 * (i / 8) + i % 8 = i by omega] at hb
    rw [hb]
    have he : i = 24 * (i / 24) + (8 * (i % 24 / 8) + i % 8) := by omega
    have key := inBytes_getElem? (List.ofFn (rmsWindow R fullPairs identity eq values index))
      (e := i / 24) (k := i % 24 / 8) (t := i % 8) (by simp; omega) (by omega) (by omega)
    rw [← he, List.getElem?_eq_getElem hi, Option.some.injEq] at key
    refine congrArg some (Eq.trans ?_ key.symm)
    have hv := hQ _ ht
    have e1 : q.2 / 24 = i / 24 := by omega
    have e2 : q.2 % 24 / 8 = i % 24 / 8 := by omega
    simp only [e1, e2] at hv
    show Sym.byteOf (g q.1) (i % 8) = _
    rw [hv, lwk_eq (by omega)]
    simp only [List.getElem_ofFn]
    congr 3
    ext; simp only [Fin.val_ofNat]; omega

end

end

end ProverAsm.Bus.X64.Rms
