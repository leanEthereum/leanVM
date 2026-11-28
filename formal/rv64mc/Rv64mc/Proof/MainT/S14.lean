/-
  Rv64mc.Proof.MainT.S14

  `main`'s part `S14` (labels 14 to 27): the input's first word `n`, checked against the length, the reader set past
  the `n` bytecode words, `Bytecode::new` on them, then `I28`. Cut at label 25 (`I25`), after the reader's two stores,
  so that the call's part reads the reader from a memory variable (`s14a`, `s14b`).

  ## Main definitions

  * `I25`

  ## Main results

  * `readerB_of`, `wordsAt_self`, `newPre`, `s14a`, `s14b`, `s14`
-/

import Rv64mc.Proof.MainT.Cuts

namespace Rv64mc.Proof.MainT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

/-- **A reader `ReaderB`** from its two words. -/
theorem readerB_of {a q l : Word} {M : MachineState} (hlo : env.stackLimit.toNat ≤ a.toNat) (hal : a.toNat % 8 = 0)
    (hhi : a.toNat + 16 ≤ 0xc0000000) (hp : M.getMem a = q) (hl : M.getMem (a + 8#64) = l)
    (hq : 0x10000000 ≤ q.toNat) (hq8 : q.toNat % 8 = 0) (hql : q.toNat + 8 * l.toNat ≤ 0x20000000)
    (hheap : 0x20000000 ≤ env.heapEnd.toNat) : Runtime.InputDigestT.ReaderB env a M := by
  have e1 : inputPtrAt a = a := by simp [inputPtrAt]
  have e2 : inputLenAt a = a + 8#64 := by simp [inputLenAt]
  simp only [Runtime.InputDigestT.ReaderB, Runtime.InputDigestT.ReaderT, Runtime.InputWordT.WordPreT, WordPre,
    Layouts.Input.byteSize, e1, e2, hp, hl]
  exact ⟨⟨⟨hlo, by omega⟩, hal, hhi, fun _ => ⟨hq, hq8, by omega⟩⟩, hq, hq8, hql⟩


/-- A memory's own words from `a` hold. -/
theorem wordsAt_self (M : MachineState) (a : Word) (n : Nat) (h : a.toNat + 8 * n < 2 ^ 64) :
    WordsAt M a (List.ofFn fun k : Fin n => M.getMem (a + BitVec.ofNat 64 (8 * k.val))) :=
  ⟨by simpa using h, fun k hk => by simp⟩

/-- `Bytecode::new`'s precondition at `main`'s call: the result at `sp + 0xe8`, the `n` words after the input's
first. -/
theorem newPre {top n : Word} {R : Reg → Word} {M : MachineState} (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (h2 : R .x2 = top + 18446744073709551200#64)
    (h10 : R .x10 = top + 18446744073709551432#64) (h11 : R .x11 = 268435464#64) (h12 : R .x12 = n)
    (hn : n.toNat ≤ 2 ^ 25 - 1) (hnx : 0x20000000 ≤ (env.next M).toNat) : NewPreE env R M := by
  have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨_, ?_, ?_, ?_, ⟨?_, wordsAt_self M _ n.toNat ?_⟩, ?_, ?_, ?_⟩
  · rw [h2, h10]; exact ⟨.inr (by omega), by omega⟩
  · rw [h10]; exact .inr ⟨by omega, by omega⟩
  · rw [h10]; omega
  · rw [h12]; simp
  · rw [h11]; simp only [BitVec.toNat_ofNat]; omega
  · unfold Env.Live; rw [h11]; simp only [List.length_ofFn, BitVec.toNat_ofNat]; omega
  · rw [h11]; decide
  · rw [h11]; decide


/-- Label 25 (pc 50), the reader stored: the stack pointer, `a1` the bytecode's first word's address, `a2` its
    number of words, the saved slots, the reader `ReaderB`, `NEXT` at or above the heap's start. -/
def I25 : Inv := fun env ret top regs m R M =>
  R .x2 = sp top ∧ R .x11 = 268435464#64 ∧ (R .x12).toNat ≤ 2 ^ 25 - 1 ∧ Mem env ret top regs m M ∧
    Runtime.InputDigestT.ReaderB env (top + 18446744073709551272#64) M ∧ 0x20000000 ≤ (env.next M).toNat

/-- **`S14` to label 25**: the input's first word, its check, the reader's stores. -/
theorem s14a (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need : Nat} (hn : 416 ≤ need) (hhalt : Aborts env p L.halt.idx 0) :
    MPart env p i need 28 I14 [(50, I25)] := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g25 : Goes env p i Q ret top rest regs m 50 I25 := houts (50, I25) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨words, ⟨h10, hcap, -, hnx⟩, hend⟩ := hC
  obtain ⟨hR, hR10, hM⟩ := hI
  have hRR : R .x2 = top + 18446744073709551200#64 ∧ R .x10 = regs .x10 := ⟨hR, hR10⟩
  clear hR hR10 houts
  have hlay := env.layout
  have htop := hW.top_le
  have hst : env.Static M := hM.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hW' : Windows env (top + 18446744073709551200#64) M :=
    (hW.after hM.2.1 hM.1.1).callee (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  rv_introT hRR
  rv_symT hp stop [50] with [hL, hlim] using [hhalt]
  have hcap' : words.length ≤ 2 ^ 25 := hcap
  have hL0 : words.length ≠ 0 := fun h0 => hc_1 (by rw [h10, h0])
  have hLe : (regs .x10 + 18446744073709551615#64).toNat = words.length - 1 := by
    rw [h10, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hn : (M.getMem 268435456#64).toNat ≤ words.length - 1 := by rw [← hLe]; exact BitVec.le_def.1 hc
  have e272 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e280 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e8 : top + 18446744073709551272#64 + 8#64 = top + 18446744073709551280#64 := by rw [BitVec.add_assoc]; rfl
  have hne : top + 18446744073709551280#64 ≠ top + 18446744073709551272#64 := Tactic.ne_of_toNat (by omega)
  obtain ⟨hM1, hn1⟩ := hM.slot slots (F := 416) (a := top + 18446744073709551272#64)
    (v := M.getMem 268435456#64 <<< 3 + 268435464#64) hlim (by omega) (by omega)
  obtain ⟨hM2, hn2⟩ := hM1.slot slots (F := 416) (a := top + 18446744073709551280#64)
    (v := regs .x10 + 18446744073709551615#64 - M.getMem 268435456#64) hlim (by omega) (by omega)
  have hq : (M.getMem 268435456#64 <<< 3 + 268435464#64).toNat = (M.getMem 268435456#64).toNat * 8 + 268435464 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  have hl : (regs .x10 + 18446744073709551615#64 - M.getMem 268435456#64).toNat =
      words.length - 1 - (M.getMem 268435456#64).toNat := by
    rw [BitVec.toNat_sub, hLe]; omega
  have hnm : (env.next m).toNat = 0x20000000 := by rw [hnx]; rfl
  have hnM := hM.1.1
  refine g25 _ _ ⟨rfl, rfl, by rw [Tactic.rf_get_x12]; omega, hM2, readerB_of (by omega) (by omega) (by omega)
    (by rw [MachineState.getMem_setMem_ne hne.symm, MachineState.getMem_setMem_eq])
    (by rw [e8, MachineState.getMem_setMem_eq]) (by omega) (by omega) (by omega) (by rw [hend]; decide),
    by rw [hn2, hn1]; omega⟩

/-- **`S14` from label 25**: `Bytecode::new`, then `I28`. -/
theorem s14b (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN : Nat} (hnN : 416 + needN ≤ need) (hnew : Bytecode.BytecodeNewT.SpecT env p L.new.idx needN) :
    MPart env p i need 50 I25 [(56, I28)] := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g28 : Goes env p i Q ret top rest regs m 56 I28 := houts (56, I28) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hnew' := newEx hnew
  obtain ⟨hR, h11, h12, hM, hRB, hnx⟩ := hI
  have hRR : R .x2 = top + 18446744073709551200#64 ∧ R .x11 = 268435464#64 := ⟨hR, h11⟩
  clear hR h11 houts hC
  have hlay := env.layout
  have htop := hW.top_le
  have hst : env.Static M := hM.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hW' : Windows env (top + 18446744073709551200#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  rv_introT hRR
  rv_symT hp stop [56] with [hL, hlim] using [hnew']
  · exact newPre hlim htop hal rfl rfl rfl rfl h12 hnx
  · have hout : ∀ a : Word, Spec.Whir.SretOut 64 (Tactic.rf (R .x0) (R .x1) (top + 18446744073709551200#64)
        (R .x3) (R .x4) (R .x5) (R .x6) (R .x7) (R .x8) (R .x9) (top + 18446744073709551432#64) (268435464#64)
        (R .x12) (R .x13) (R .x14) (R .x15) (R .x16) (R .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23)
        (R .x24) (R .x25) (R .x26) (R .x27) (R .x28) (R .x29) (R .x30) (R .x31)) M a →
        top.toNat - 184 ≤ a.toNat ∧ a.toNat < top.toNat - 120 := fun a ha => by
      unfold Spec.Whir.SretOut InRange at ha
      rw [Tactic.rf_get_x10, BitVec.toNat_add, BitVec.toNat_ofNat] at ha
      omega
    obtain ⟨hM3, rd⟩ := hM.call_at slots (F := 416) (by decide) hlim esp hret1_14
      (fun a ha => by have := hout a ha; omega)
      (fun a ha ho => hret1_14.getMem_above (by omega) (BitVec.le_def.1 ha) ho) hret1_17 hret1_15
    have e1 : inputPtrAt (top + 18446744073709551272#64) = top + 18446744073709551272#64 := by simp [inputPtrAt]
    have e2 : inputLenAt (top + 18446744073709551272#64) = top + 18446744073709551280#64 := by
      simp only [inputLenAt, Layouts.Input.f0, Layouts.SliceE.len]; rw [BitVec.add_assoc]; rfl
    have e272 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e280 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hRB3 := hRB.of_eq (m := M) (M := m1)
      (by rw [e1]; exact rd _ (by omega) fun ho => by have := hout _ ho; omega)
      (by rw [e2]; exact rd _ (by omega) fun ho => by have := hout _ ho; omega)
    exact g28 _ _ ⟨rfl, hM3, hRB3, hret1_16.imp id fun h => ⟨h.1, h.2.1⟩⟩

/-- **`S14`**: from `I14`, the bytecode's words, `Bytecode::new`, then `I28`, or the abort. -/
theorem s14 (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN : Nat} (hnN : 416 + needN ≤ need)
    (hnew : Bytecode.BytecodeNewT.SpecT env p L.new.idx needN) (hhalt : Aborts env p L.halt.idx 0) :
    S14 env p i need := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts
  exact s14a p i L hp hL (by omega) hhalt hstop hstk hal hW h2 hC fun o ho => by
    simp only [List.mem_singleton] at ho
    subst ho
    exact s14b p i L hp hL hnN hnew hstop hstk hal hW h2 hC houts

end Rv64mc.Proof.MainT

/-- info: 'Rv64mc.Proof.MainT.s14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainT.s14
