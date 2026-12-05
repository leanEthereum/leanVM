/-
  Rv64mcFaithful.ProofF.Main.P2Loop

  **The stream's loop** (labels 123 to 135, back-edge 134 to 123): at `M2` with `k` scalars left, one scalar read
  from two input words and stored at the buffer's next slot; on to `M2` with `k - 1` left, or past the last to the
  boundary `X136`. A short input halts at 123 or 124 (`InputStop`).

  ## Main results

  * `loop123`: `K123` from `K136`
-/

import Rv64mcFaithful.ProofF.Main.P2Defs

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
  LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Rv64mc.MainDecode
open Rv64mc.ProofF.Main.Cut
open Rv64mc.GenF.Main (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

/-- **One scalar stored**: the input's words at `pos` and `pos + 1` written to the buffer's slot `acc.length`; the
bytecode, the public input, the heap and the scalars before kept, the reader moved past the two words. -/
theorem step123 (hO : Ok V L need) {bc : List K} {pi : Digest} {b : Model.BytecodeRust} {bbs bst lv : List Hole}
    {acc : List E} {k pos S : Nat} {r : Reg → Word} {M : MachineState}
    (hd : Hd V.env V.words V.R0 V.m0 r M bc pi b bbs) (hheap : HeapM V.env lv M (bbs ++ bst) S)
    (hbuf : BufPre GenF.Layouts.E.byteSize (fun M a e eb => EAtH M a (limbsW e) ∧ eb = []) M (r .x22)
      (acc.length + (k + 1)) acc bst)
    (hT : Tracks V.words (.stream bc pi (k + 1) acc) (V.words.drop pos)) (hp2 : pos + 2 ≤ V.words.length) :
    (∀ regs : Reg → Word, regs .x2 = V.sp → regs .x20 = allocW V.env →
      Hd V.env V.words V.R0 V.m0 regs ((M.setMem (r .x22 + BitVec.ofNat 64 (16 * acc.length))
        (M.getMem (inputBase + BitVec.ofNat 64 (8 * pos)))).setMem (r .x22 + BitVec.ofNat 64 (16 * acc.length) + 8#64)
        (M.getMem (inputBase + BitVec.ofNat 64 (8 * pos) + 8#64))) bc pi b bbs) ∧
    BufPre GenF.Layouts.E.byteSize (fun M a e eb => EAtH M a (limbsW e) ∧ eb = [])
      ((M.setMem (r .x22 + BitVec.ofNat 64 (16 * acc.length))
        (M.getMem (inputBase + BitVec.ofNat 64 (8 * pos)))).setMem (r .x22 + BitVec.ofNat 64 (16 * acc.length) + 8#64)
        (M.getMem (inputBase + BitVec.ofNat 64 (8 * pos) + 8#64))) (r .x22) (acc.length + (k + 1))
      (acc ++ [scalarOf (M.getMem (inputBase + BitVec.ofNat 64 (8 * pos)))
        (M.getMem (inputBase + BitVec.ofNat 64 (8 * pos) + 8#64))]) bst ∧
    HeapM V.env lv ((M.setMem (r .x22 + BitVec.ofNat 64 (16 * acc.length))
        (M.getMem (inputBase + BitVec.ofNat 64 (8 * pos)))).setMem (r .x22 + BitVec.ofNat 64 (16 * acc.length) + 8#64)
        (M.getMem (inputBase + BitVec.ofNat 64 (8 * pos) + 8#64))) (bbs ++ bst) S ∧
    Tracks V.words (.stream bc pi k (acc ++ [scalarOf (M.getMem (inputBase + BitVec.ofNat 64 (8 * pos)))
        (M.getMem (inputBase + BitVec.ofNat 64 (8 * pos) + 8#64))])) (V.words.drop (pos + 2)) := by
  have hfr := hd.fr
  have hw := hO.win
  unfold WinFacts at hw
  have hfrn := hO.frn
  have hi := hO.img
  unfold ImgFacts at hi
  obtain ⟨_, ebs, -, -, hn64, hB, -, -, -, hbst⟩ := id hbuf
  rcases hB with ⟨h0, -⟩ | ⟨-, blk, rfl, hba, hbs⟩
  · simp only [GenF.Layouts.E.byteSize] at h0; omega
  have hbm : blk ∈ bbs ++ bst := by rw [hbst]; simp
  have hbI := hheap.heap blk hbm
  unfold InHeapB at hbI
  have hsz := le_alignSize (GenF.Layouts.E.byteSize * (acc.length + (k + 1)))
  simp only [GenF.Layouts.E.byteSize] at hsz hn64
  rw [← hbs] at hsz
  have hnb : blk ∉ bbs := fun h => by
    have hnd := hheap.nodup
    rw [hbst] at hnd
    exact List.disjoint_of_nodup_append hnd h (by simp)
  have eA : ∀ j ≤ acc.length, (r .x22 + BitVec.ofNat 64 (16 * j)).toNat = blk.addr + 16 * j := fun j hj => by
    rw [toNat_add_ofNat (by omega), hba]
  have eA8 : ∀ j ≤ acc.length, (r .x22 + BitVec.ofNat 64 (16 * j) + 8#64).toNat = blk.addr + 16 * j + 8 :=
    fun j hj => by rw [toNat_add_ofNat (k := 8) (by rw [eA j hj]; omega), eA j hj]
  have ne01 : r .x22 + BitVec.ofNat 64 (16 * acc.length) ≠ r .x22 + BitVec.ofNat 64 (16 * acc.length) + 8#64 :=
    fun h => by have := congrArg BitVec.toNat h; rw [eA _ le_rfl, eA8 _ le_rfl] at this; omega
  have hf : FrameW (fun a => blk.Mem a.toNat) M ((M.setMem (r .x22 + BitVec.ofNat 64 (16 * acc.length))
      (M.getMem (inputBase + BitVec.ofNat 64 (8 * pos)))).setMem (r .x22 + BitVec.ofNat 64 (16 * acc.length) + 8#64)
      (M.getMem (inputBase + BitVec.ofNat 64 (8 * pos) + 8#64))) :=
    ((FrameW.refl _ M).setMem (by show blk.Mem _; rw [eA _ le_rfl]; unfold Hole.Mem Hole.stop; omega)).setMem
      (by show blk.Mem _; rw [eA8 _ le_rfl]; unfold Hole.Mem Hole.stop; omega)
  have hI0 := hO.input hfr (i := pos) (by omega)
  have hI1 := hO.input hfr (i := pos + 1) (by omega)
  have eI1 : inputBase + BitVec.ofNat 64 (8 * pos) + 8#64 = inputBase + BitVec.ofNat 64 (8 * (pos + 1)) :=
    inputAddr_add pos 1
  refine ⟨fun regs h2' h20' => ?_, ?_, ?_, ?_⟩
  · refine hO.hd_keep hd (fun x hx => hheap.heap x (List.mem_append_left _ hx)) hf (fun a ha => ?_)
      (by simp only [code_setMem']) (h2'.trans hfr.sp.symm) (h20'.trans hfr.alloc.symm)
    unfold Hole.Mem Hole.stop at ha
    refine ⟨by unfold MW; omega, by omega, fun x hx hxm => ?_⟩
    have hdj := Rv64mc.ProofF.Main.HeapM.disj hheap (List.mem_append_left _ hx) hbm (fun h => hnb (h ▸ hx))
    unfold Disj Hole.stop at hdj
    unfold Hole.Mem Hole.stop at hxm
    omega
  · refine bufE_push hbuf (by omega) (fun j hj => ⟨?_, ?_⟩) ?_ MachineState.getMem_setMem_eq
    · rw [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_ne] <;>
        exact fun h => by
          have := congrArg BitVec.toNat h
          first | rw [eA j hj.le, eA _ le_rfl] at this | rw [eA j hj.le, eA8 _ le_rfl] at this
          omega
    · rw [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_ne] <;>
        exact fun h => by
          have := congrArg BitVec.toNat h
          first | rw [eA8 j hj.le, eA _ le_rfl] at this | rw [eA8 j hj.le, eA8 _ le_rfl] at this
          omega
    · rw [MachineState.getMem_setMem_ne ne01, MachineState.getMem_setMem_eq]
  · refine Rv64mc.ProofF.Main.HeapM.keep hheap hf (fun a ha => ?_)
    have hm := ha
    unfold Hole.Mem Hole.stop at hm
    exact ⟨by omega, Or.inr ⟨blk, hbm, ha⟩⟩
  · rw [drop_cons (by omega), drop_cons (by omega)] at hT
    rw [hI0.1, eI1, hI1.1]
    exact hT.next rfl

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option rv_sym.heap true in
/-- **The stream's loop** at `M2`: `K123` from `K136`, by induction on the scalars left. -/
theorem loop123 (hO : Ok V L need) (hX : K136 V) : K123 V := by
  intro bc pi b bbs bst acc k
  induction k generalizing acc with
  | zero => intro lv r M hC; exact absurd hC.count.2.2.1 (Nat.lt_irrefl 0)
  | succ k ih =>
    intro lv r M hC
    obtain ⟨hd, ⟨h24, h25, -, h12, h11⟩, ⟨hbuf, h10⟩, ⟨pos, hptr, hleft, hpos, hT⟩, hheap⟩ := hC
    have hfr := hd.fr
    have h2 : r .x2 = V.sp := hfr.sp
    have h20 := hfr.alloc
    have hp := hO.fx.hp
    have hL := hO.fx.hL
    have hH := hO.callees.halt
    have hWs : WindowsH V.env V.top M := hO.fx.win.after hfr.code
    have hlen : V.words.length < 2 ^ 24 := hfr.len
    have hw := hO.win
    unfold WinFacts at hw
    have hfrn := hO.frn
    have hi := hO.img
    unfold ImgFacts at hi
    -- the buffer's block
    obtain ⟨buf, ebs, -, hcap64, hn64, hB, -, -, -, hbst⟩ := id hbuf
    rcases hB with ⟨h0, -⟩ | ⟨-, blk, rfl, hba, hbs⟩
    · simp only [GenF.Layouts.E.byteSize] at h0; omega
    have hbm : blk ∈ bbs ++ bst := by rw [hbst]; simp
    have hbI := hheap.heap blk hbm
    unfold InHeapB at hbI
    have hsz := le_alignSize (GenF.Layouts.E.byteSize * (acc.length + (k + 1)))
    simp only [GenF.Layouts.E.byteSize] at hsz hn64
    rw [← hbs] at hsz
    have hnb : blk ∉ bbs := fun h => by
      have hnd := hheap.nodup
      rw [hbst] at hnd
      exact List.disjoint_of_nodup_append hnd h (by simp)
    -- the addresses
    have e0 : (r .x22 + BitVec.ofNat 64 (16 * acc.length)).toNat = blk.addr + 16 * acc.length := by
      rw [toNat_add_ofNat (by omega), hba]
    have ea0 : r .x22 + BitVec.ofNat 64 (16 * acc.length + 8) + 18446744073709551608#64 =
        r .x22 + BitVec.ofNat 64 (16 * acc.length) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_lit (k := 8) rfl (by rw [toNat_add_ofNat (by omega)]; omega), e0, toNat_add_ofNat (by omega), hba]
      omega
    have ea1 : r .x22 + BitVec.ofNat 64 (16 * acc.length + 8) =
        r .x22 + BitVec.ofNat 64 (16 * acc.length) + 8#64 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have e1 : (r .x22 + BitVec.ofNat 64 (16 * acc.length) + 8#64).toNat = blk.addr + 16 * acc.length + 8 := by
      rw [← ea1, toNat_add_ofNat (by omega), hba]; omega
    have eI : (inputBase + BitVec.ofNat 64 (8 * pos)).toNat = 0x10000000 + 8 * pos := by
      rw [toNat_add_ofNat (by unfold inputBase; simp; omega)]; rfl
    have eI8 : (inputBase + BitVec.ofNat 64 (8 * pos) + 8#64).toNat = 0x10000000 + 8 * pos + 8 := by
      rw [toNat_add_ofNat (a := inputBase + BitVec.ofNat 64 (8 * pos)) (k := 8) (by omega), eI]
    have hR := And.intro h2 (And.intro h20 (And.intro h10 (And.intro h11 (And.intro h12 (And.intro hptr
      (And.intro hleft (And.intro h24 h25)))))))
    unfold At
    rv_introT hR
    have ea0' : r .x22 + BitVec.ofNat 64 (16 * acc.length) + 8#64 + 18446744073709551608#64 =
        r .x22 + BitVec.ofNat 64 (16 * acc.length) := by rw [← ea1]; exact ea0
    have hk1 : k + 1 < 2 ^ 64 := by omega
    have esub : BitVec.ofNat 64 (k + 1) + 18446744073709551615#64 = BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      have e := toNat_add_lit (t := BitVec.ofNat 64 (k + 1)) (c := 18446744073709551615#64) (k := 1) rfl
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk1]; omega)
      rw [e, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt (by omega)]
      omega
    rv_symTH hp stop [246, 272] with [hL] using [hH]
    all_goals first
      | exact hfr.static
      | (with_reducible show RiscvZkvm.Rv64.noCodeAt _ _ _ = true
         refine WindowsH.noCodeAt_of_code hWs (by simp only [code_setMem']) ?_ (by decide)
         rw [inWindow_iff]; simp only [ea0', ea1, e0, e1]; omega)
      | (rw [inWindow_iff]; simp only [ea0', ea1, e0, e1, eI, eI8]; omega)
      | (simp only [ea0', ea1, e0, e1, eI, eI8]; omega)
      | skip
    · intro fr st r' m' h10 hacc
      have h1 : V.words.length - pos = 1 := by
        have := ofNat_inj (by omega) (by decide) hc; omega
      obtain ⟨w, hw1⟩ := List.length_eq_one_iff.1 (by simp only [List.length_drop]; omega :
        (V.words.drop pos).length = 1)
      rw [hw1] at hT
      exact hO.stop_abort hT rfl h10 hacc
    · intro fr st r' m' h10 hacc
      have h0 : V.words.length - pos = 0 := by
        have := ofNat_inj (by omega) (by decide) hc; omega
      rw [List.drop_eq_nil_of_le (by omega)] at hT
      exact hO.stop_abort hT rfl h10 hacc
    · have h2p : pos + 2 ≤ V.words.length := by
        rcases (by omega : V.words.length - pos = 0 ∨ V.words.length - pos = 1 ∨ pos + 2 ≤ V.words.length)
          with h | h | h
        · exact (hc_2 (by rw [h])).elim
        · exact (hc_1 (by rw [h])).elim
        · exact h
      have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => hc (by rw [esub, h0])
      rw [ea0, ea1]
      obtain ⟨hd', hb', hh', hT'⟩ := step123 hO hd hheap hbuf hT h2p
      have ec : ∀ x : E, (acc ++ [x]).length + k = acc.length + (k + 1) := fun x => by
        simp only [List.length_append, List.length_singleton]; omega
      refine ih _ lv _ _ ⟨hd' _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..), ⟨?_, ?_, hk0, ?_, ?_⟩, ⟨?_, ?_⟩,
        ⟨pos + 2, ?_, ?_, h2p, hT'⟩, ?_⟩
      · rw [Tactic.rf_get_x24, ec]
      · rw [Tactic.rf_get_x25, Tactic.rf_get_x24, h24]
      · rw [Tactic.rf_get_x12, esub]
      · rw [Tactic.rf_get_x11]
      · rw [Tactic.rf_get_x22, ec]; exact hb'
      · rw [Tactic.rf_get_x10, Tactic.rf_get_x22]
        apply BitVec.eq_of_toNat_eq
        simp only [List.length_append, List.length_singleton]
        rw [toNat_add_ofNat (k := 16) (by rw [e1]; omega), e1, toNat_add_ofNat (by omega), hba]
        omega
      · rw [Tactic.rf_get_x23]; exact inputAddr_add pos 2
      · rw [Tactic.rf_get_x18]
        apply BitVec.eq_of_toNat_eq
        have hl64 : V.words.length - pos < 2 ^ 64 := by omega
        rw [toNat_add_lit (k := 2) rfl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]; omega),
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [ec]; exact hh'
    · have hk0 : k = 0 := ofNat_inj (by omega) (by decide) (esub.symm.trans hc)
      subst hk0
      have h2p : pos + 2 ≤ V.words.length := by
        rcases (by omega : V.words.length - pos = 0 ∨ V.words.length - pos = 1 ∨ pos + 2 ≤ V.words.length)
          with h | h | h
        · exact (hc_2 (by rw [h])).elim
        · exact (hc_1 (by rw [h])).elim
        · exact h
      rw [ea0, ea1]
      obtain ⟨hd', hb', hh', hT'⟩ := step123 hO hd hheap hbuf hT h2p
      have ec : ∀ x : E, (acc ++ [x]).length = acc.length + (0 + 1) := fun x => by
        simp only [List.length_append, List.length_singleton]
      refine hX bc pi b bbs bst _ lv _ _ ⟨hd' _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..), ⟨?_, ?_, ?_⟩,
        ⟨pos + 2, ?_, ?_, h2p, hT'.next rfl⟩, ?_⟩
      · rw [Tactic.rf_get_x24, ec]
      · rw [Tactic.rf_get_x25, Tactic.rf_get_x24, h24]
      · rw [Tactic.rf_get_x22, ec]; exact hb'
      · rw [Tactic.rf_get_x23]; exact inputAddr_add pos 2
      · rw [Tactic.rf_get_x18]
        apply BitVec.eq_of_toNat_eq
        have hl64 : V.words.length - pos < 2 ^ 64 := by omega
        rw [toNat_add_lit (k := 2) rfl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]; omega),
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [ec]; exact hh'

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Main.loop123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms loop123

end Rv64mc.ProofF.Main
