/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PDiamond

  **V-P0 .. V-P13**, `verify_layer`'s projected loop's fourteen diamonds (labels 74 to 233): mask `k + 2`'s bit `c`
  selects `mu[k + 2]` into the functional `(x25, x26)`. Each diamond is one executor run of about ten instructions,
  no call, no store: the memory is the head's, the registers but `x10` to `x12`, `x25`, `x26` the head's.

  ## Main results

  * `J.next`, `J.zero`, `and_shl_zero`, `slt_shl`, `limbs_skip`, `limbs_add`, `data_word`, `funcAcc_two_ne`,
    `funcAcc_two_zero`
  * `gP0` to `gP13`: the goals `GP k`; `gP`: all fourteen
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.ModelB
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending

variable {V : Ent}

/-- **A bit of `v` by masking**: `1 << c` and `v` share no bit exactly where `v`'s bit `c` is clear. -/
theorem and_shl_zero {v : Word} {c : Nat} (hc : c < 64) :
    (1#64 <<< c &&& v = 0#64) ↔ Model.bit64 v c = false := by
  rw [Model.bit64_eq]
  constructor
  · intro h
    have := congrArg (fun x : Word => x.getLsbD c) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero] at this
    simpa [hc, BitVec.testBit_toNat] using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    by_cases e : i = c
    · subst e; simp [← BitVec.testBit_toNat, h]
    · simp
      intro _ _ h1; omega

/-- **The next join**: `J` at `k + 1` from `J` at `k`, the registers it reads kept, the functional one more mask. -/
theorem J.next {c k : Nat} {r r' : Reg → Word} {M : MachineState} (h : J V c k r M) (hk : k + 1 < 14)
    (e2 : r' .x2 = r .x2) (e20 : r' .x20 = r .x20) (e16 : r' .x16 = r .x16) (e21 : r' .x21 = r .x21)
    (e17 : r' .x17 = r .x17) (e8 : r' .x8 = r .x8) (e24 : r' .x24 = r .x24)
    (e10 : k + 1 < 13 → r' .x10 = r .x10) (hf : LimbsIn (r' .x25) (r' .x26) (funcAcc V.c.mu c (k + 1 + 3))) :
    J V c (k + 1) r' M := by
  obtain ⟨product, t1, pcap, pptr, bP, hc, -, hB, hT, hPr, hS1, hlog, hMk, h258, hck, h20, h16, h21, h17, hacc,
    h10, -⟩ := h
  refine ⟨product, t1, pcap, pptr, bP, hc, hk, ?_, hT, hPr, hS1, hlog, hMk, h258, hck, by rw [e20, h20],
    by rw [e16, h16], by rw [e21, h21], by rw [e17, h17], by rw [e8, e24]; exact hacc,
    fun h' => by rw [e10 h', h10 (by omega)], hf⟩
  obtain ⟨h2, hrest⟩ := hB
  exact ⟨by rw [e2, h2], hrest⟩

/-- **One mask's step on the limbs**, its bit clear. -/
theorem limbs_skip {mu : List E} {c k : Nat} {lo hi : Word} (h : LimbsIn lo hi (funcAcc mu c k))
    (hb : Model.bit64 (Model.rmfeProjectRust.getD k 0#64) c = false) : LimbsIn lo hi (funcAcc mu c (k + 1)) := by
  unfold LimbsIn at h ⊢; rw [funcAcc_succ_limbs, hb]; exact h

/-- **One mask's step on the limbs**, its bit set: the element's limbs xored in. -/
theorem limbs_add {mu : List E} {c k : Nat} {lo hi : Word} (h : LimbsIn lo hi (funcAcc mu c k))
    (hb : ¬ Model.bit64 (Model.rmfeProjectRust.getD k 0#64) c = false) {x y : Word}
    (hx : x = (Model.limbs (mu.getD k 0)).1) (hy : y = (Model.limbs (mu.getD k 0)).2) :
    LimbsIn (x ^^^ lo) (y ^^^ hi) (funcAcc mu c (k + 1)) := by
  unfold LimbsIn at h ⊢
  have hb' : Model.bit64 (Model.rmfeProjectRust.getD k 0#64) c = true := by simpa using hb
  rw [funcAcc_succ_limbs]
  simp only [hb', ↓reduceIte]
  rw [h.1, h.2, hx, hy]
  exact ⟨BitVec.xor_comm _ _, BitVec.xor_comm _ _⟩

set_option rv_sym.heap true in
/-- **V-P1** (labels 101 to 111): mask 3, from the frame's slot `0x250`. -/
theorem gP1 : GP 1 := by
  intro V L need c r M O hJ hk
  simp only [one_ne_zero, ite_false, Nat.sub_self] at hJ
  replace hk : ∀ r' M', J V c 1 r' M' → At V 222 r' M' := hk
  show At V 202 r M
  have hJ' := hJ
  obtain ⟨product, t1, pcap, pptr, bP, hc, -, hB, -, -, -, -, hMk, -, -, h20, h16, h21, -, -, h10, hfun⟩ := hJ
  simp only [muPtr] at h21
  have h10' := h10 (by omega)
  have hmask : M.getMem (V.sp + 592#64) = Model.rmfeProjectRust.getD 3 0#64 := hMk (0x250, 3) (by simp [maskSlots])
  have hsl := O.slot (off := 592) (w := 8) (by norm_num)
  have hfr := O.fr
  obtain ⟨hm0, hm1, hmw, hmw8, hma⟩ := mu_read O hB (k := 3) (by norm_num)
  simp only [Nat.reduceMul, Nat.reduceAdd] at hm0 hm1 hmw hmw8 hma
  have hp := O.hp
  have hR := And.intro hB.1 (And.intro h10' (And.intro h16 h21))
  unfold At
  rv_introT hR
  rv_symTH hp stop [222]
  · exact hsl.1
  · exact hk _ _ (J.next hJ' (by omega) hR_1.symm rfl hR_3.symm hR_4.symm rfl rfl rfl (fun _ => hR_2.symm)
      (limbs_skip hfun ((and_shl_zero (by omega)).1 (hmask ▸ ‹1#64 <<< c &&& _ = 0#64›))))
  · exact hmw
  · exact hmw8
  · exact hk _ _ (J.next hJ' (by omega) hR_1.symm rfl hR_3.symm hR_4.symm rfl rfl rfl (fun _ => hR_2.symm)
      (limbs_add hfun (fun hb => ‹¬1#64 <<< c &&& _ = 0#64› ((and_shl_zero (by omega)).2 (hmask ▸ hb))) hm0 hm1))

set_option rv_sym.heap true in
/-- **V-P2** (labels 111 to 121): mask 4, from the frame's slot `0x248`. -/
theorem gP2 : GP 2 := by
  intro V L need c r M O hJ hk
  replace hJ : J V c 1 r M := hJ
  replace hk : ∀ r' M', J V c 2 r' M' → At V 242 r' M' := hk
  show At V 222 r M
  have hJ' := hJ
  obtain ⟨product, t1, pcap, pptr, bP, hc, -, hB, -, -, -, -, hMk, -, -, h20, h16, h21, -, -, h10, hfun⟩ := hJ
  simp only [muPtr] at h21
  have h10' := h10 (by omega)
  have hmask : M.getMem (V.sp + 584#64) = Model.rmfeProjectRust.getD 4 0#64 := hMk (0x248, 4) (by simp [maskSlots])
  have hsl := O.slot (off := 584) (w := 8) (by norm_num)
  have hfr := O.fr
  obtain ⟨hm0, hm1, hmw, hmw8, hma⟩ := mu_read O hB (k := 4) (by norm_num)
  simp only [Nat.reduceMul, Nat.reduceAdd] at hm0 hm1 hmw hmw8 hma
  have hp := O.hp
  have hR := And.intro hB.1 (And.intro h10' (And.intro h16 h21))
  unfold At
  rv_introT hR
  rv_symTH hp stop [242]
  · exact hsl.1
  · exact hk _ _ (J.next hJ' (by omega) hR_1.symm rfl hR_3.symm hR_4.symm rfl rfl rfl (fun _ => hR_2.symm)
      (limbs_skip hfun ((and_shl_zero (by omega)).1 (hmask ▸ ‹1#64 <<< c &&& _ = 0#64›))))
  · exact hmw
  · exact hmw8
  · exact hk _ _ (J.next hJ' (by omega) hR_1.symm rfl hR_3.symm hR_4.symm rfl rfl rfl (fun _ => hR_2.symm)
      (limbs_add hfun (fun hb => ‹¬1#64 <<< c &&& _ = 0#64› ((and_shl_zero (by omega)).2 (hmask ▸ hb))) hm0 hm1))

set_option rv_sym.heap true in
/-- **V-P3** (labels 121 to 131): mask 5, from the frame's slot `0x240`. -/
theorem gP3 : GP 3 := by
  intro V L need c r M O hJ hk
  replace hJ : J V c 2 r M := hJ
  replace hk : ∀ r' M', J V c 3 r' M' → At V 262 r' M' := hk
  show At V 242 r M
  have hJ' := hJ
  obtain ⟨product, t1, pcap, pptr, bP, hc, -, hB, -, -, -, -, hMk, -, -, h20, h16, h21, -, -, h10, hfun⟩ := hJ
  simp only [muPtr] at h21
  have h10' := h10 (by omega)
  have hmask : M.getMem (V.sp + 576#64) = Model.rmfeProjectRust.getD 5 0#64 := hMk (0x240, 5) (by simp [maskSlots])
  have hsl := O.slot (off := 576) (w := 8) (by norm_num)
  have hfr := O.fr
  obtain ⟨hm0, hm1, hmw, hmw8, hma⟩ := mu_read O hB (k := 5) (by norm_num)
  simp only [Nat.reduceMul, Nat.reduceAdd] at hm0 hm1 hmw hmw8 hma
  have hp := O.hp
  have hR := And.intro hB.1 (And.intro h10' (And.intro h16 h21))
  unfold At
  rv_introT hR
  rv_symTH hp stop [262]
  · exact hsl.1
  · exact hk _ _ (J.next hJ' (by omega) hR_1.symm rfl hR_3.symm hR_4.symm rfl rfl rfl (fun _ => hR_2.symm)
      (limbs_skip hfun ((and_shl_zero (by omega)).1 (hmask ▸ ‹1#64 <<< c &&& _ = 0#64›))))
  · exact hmw
  · exact hmw8
  · exact hk _ _ (J.next hJ' (by omega) hR_1.symm rfl hR_3.symm hR_4.symm rfl rfl rfl (fun _ => hR_2.symm)
      (limbs_add hfun (fun hb => ‹¬1#64 <<< c &&& _ = 0#64› ((and_shl_zero (by omega)).2 (hmask ▸ hb))) hm0 hm1))

set_option rv_sym.heap true in
/-- **V-P4** (labels 131 to 141): mask 6, from the frame's slot `0x230`. -/
theorem gP4 : GP 4 := by
  intro V L need c r M O hJ hk
  replace hJ : J V c 3 r M := hJ
  replace hk : ∀ r' M', J V c 4 r' M' → At V 282 r' M' := hk
  show At V 262 r M
  have hJ' := hJ
  obtain ⟨product, t1, pcap, pptr, bP, hc, -, hB, -, -, -, -, hMk, -, -, h20, h16, h21, -, -, h10, hfun⟩ := hJ
  simp only [muPtr] at h21
  have h10' := h10 (by omega)
  have hmask : M.getMem (V.sp + 560#64) = Model.rmfeProjectRust.getD 6 0#64 := hMk (0x230, 6) (by simp [maskSlots])
  have hsl := O.slot (off := 560) (w := 8) (by norm_num)
  have hfr := O.fr
  obtain ⟨hm0, hm1, hmw, hmw8, hma⟩ := mu_read O hB (k := 6) (by norm_num)
  simp only [Nat.reduceMul, Nat.reduceAdd] at hm0 hm1 hmw hmw8 hma
  have hp := O.hp
  have hR := And.intro hB.1 (And.intro h10' (And.intro h16 h21))
  unfold At
  rv_introT hR
  rv_symTH hp stop [282]
  · exact hsl.1
  · exact hk _ _ (J.next hJ' (by omega) hR_1.symm rfl hR_3.symm hR_4.symm rfl rfl rfl (fun _ => hR_2.symm)
      (limbs_skip hfun ((and_shl_zero (by omega)).1 (hmask ▸ ‹1#64 <<< c &&& _ = 0#64›))))
  · exact hmw
  · exact hmw8
  · exact hk _ _ (J.next hJ' (by omega) hR_1.symm rfl hR_3.symm hR_4.symm rfl rfl rfl (fun _ => hR_2.symm)
      (limbs_add hfun (fun hb => ‹¬1#64 <<< c &&& _ = 0#64› ((and_shl_zero (by omega)).2 (hmask ▸ hb))) hm0 hm1))

set_option rv_sym.heap true in
/-- **V-P5** (labels 141 to 151): mask 7, from the frame's slot `0x228`. -/
theorem gP5 : GP 5 := by
  intro V L need c r M O hJ hk
  replace hJ : J V c 4 r M := hJ
  replace hk : ∀ r' M', J V c 5 r' M' → At V 302 r' M' := hk
  show At V 282 r M
  have hJ' := hJ
  obtain ⟨product, t1, pcap, pptr, bP, hc, -, hB, -, -, -, -, hMk, -, -, h20, h16, h21, -, -, h10, hfun⟩ := hJ
  simp only [muPtr] at h21
  have h10' := h10 (by omega)
  have hmask : M.getMem (V.sp + 552#64) = Model.rmfeProjectRust.getD 7 0#64 := hMk (0x228, 7) (by simp [maskSlots])
  have hsl := O.slot (off := 552) (w := 8) (by norm_num)
  have hfr := O.fr
  obtain ⟨hm0, hm1, hmw, hmw8, hma⟩ := mu_read O hB (k := 7) (by norm_num)
  simp only [Nat.reduceMul, Nat.reduceAdd] at hm0 hm1 hmw hmw8 hma
  have hp := O.hp
  have hR := And.intro hB.1 (And.intro h10' (And.intro h16 h21))
  unfold At
  rv_introT hR
  rv_symTH hp stop [302]
  · exact hsl.1
  · exact hk _ _ (J.next hJ' (by omega) hR_1.symm rfl hR_3.symm hR_4.symm rfl rfl rfl (fun _ => hR_2.symm)
      (limbs_skip hfun ((and_shl_zero (by omega)).1 (hmask ▸ ‹1#64 <<< c &&& _ = 0#64›))))
  · exact hmw
  · exact hmw8
  · exact hk _ _ (J.next hJ' (by omega) hR_1.symm rfl hR_3.symm hR_4.symm rfl rfl rfl (fun _ => hR_2.symm)
      (limbs_add hfun (fun hb => ‹¬1#64 <<< c &&& _ = 0#64› ((and_shl_zero (by omega)).2 (hmask ▸ hb))) hm0 hm1))

set_option rv_sym.heap true in
/-- **V-P6** (labels 151 to 161): mask 8, from the frame's slot `0x220`. -/
theorem gP6 : GP 6 := by
  intro V L need c r M O hJ hk
  replace hJ : J V c 5 r M := hJ
  replace hk : ∀ r' M', J V c 6 r' M' → At V 322 r' M' := hk
  show At V 302 r M
  have hJ' := hJ
  obtain ⟨product, t1, pcap, pptr, bP, hc, -, hB, -, -, -, -, hMk, -, -, h20, h16, h21, -, -, h10, hfun⟩ := hJ
  simp only [muPtr] at h21
  have h10' := h10 (by omega)
  have hmask : M.getMem (V.sp + 544#64) = Model.rmfeProjectRust.getD 8 0#64 := hMk (0x220, 8) (by simp [maskSlots])
  have hsl := O.slot (off := 544) (w := 8) (by norm_num)
  have hfr := O.fr
  obtain ⟨hm0, hm1, hmw, hmw8, hma⟩ := mu_read O hB (k := 8) (by norm_num)
  simp only [Nat.reduceMul, Nat.reduceAdd] at hm0 hm1 hmw hmw8 hma
  have hp := O.hp
  have hR := And.intro hB.1 (And.intro h10' (And.intro h16 h21))
  unfold At
  rv_introT hR
  rv_symTH hp stop [322]
  · exact hsl.1
  · exact hk _ _ (J.next hJ' (by omega) hR_1.symm rfl hR_3.symm hR_4.symm rfl rfl rfl (fun _ => hR_2.symm)
      (limbs_skip hfun ((and_shl_zero (by omega)).1 (hmask ▸ ‹1#64 <<< c &&& _ = 0#64›))))
  · exact hmw
  · exact hmw8
  · exact hk _ _ (J.next hJ' (by omega) hR_1.symm rfl hR_3.symm hR_4.symm rfl rfl rfl (fun _ => hR_2.symm)
      (limbs_add hfun (fun hb => ‹¬1#64 <<< c &&& _ = 0#64› ((and_shl_zero (by omega)).2 (hmask ▸ hb))) hm0 hm1))

set_option rv_sym.heap true in
/-- **V-P7** (labels 161 to 171): mask 9, from the frame's slot `0x218`. -/
theorem gP7 : GP 7 := by
  intro V L need c r M O hJ hk
  replace hJ : J V c 6 r M := hJ
  replace hk : ∀ r' M', J V c 7 r' M' → At V 342 r' M' := hk
  show At V 322 r M
  have hJ' := hJ
  obtain ⟨product, t1, pcap, pptr, bP, hc, -, hB, -, -, -, -, hMk, -, -, h20, h16, h21, -, -, h10, hfun⟩ := hJ
  simp only [muPtr] at h21
  have h10' := h10 (by omega)
  have hmask : M.getMem (V.sp + 536#64) = Model.rmfeProjectRust.getD 9 0#64 := hMk (0x218, 9) (by simp [maskSlots])
  have hsl := O.slot (off := 536) (w := 8) (by norm_num)
  have hfr := O.fr
  obtain ⟨hm0, hm1, hmw, hmw8, hma⟩ := mu_read O hB (k := 9) (by norm_num)
  simp only [Nat.reduceMul, Nat.reduceAdd] at hm0 hm1 hmw hmw8 hma
  have hp := O.hp
  have hR := And.intro hB.1 (And.intro h10' (And.intro h16 h21))
  unfold At
  rv_introT hR
  rv_symTH hp stop [342]
  · exact hsl.1
  · exact hk _ _ (J.next hJ' (by omega) hR_1.symm rfl hR_3.symm hR_4.symm rfl rfl rfl (fun _ => hR_2.symm)
      (limbs_skip hfun ((and_shl_zero (by omega)).1 (hmask ▸ ‹1#64 <<< c &&& _ = 0#64›))))
  · exact hmw
  · exact hmw8
  · exact hk _ _ (J.next hJ' (by omega) hR_1.symm rfl hR_3.symm hR_4.symm rfl rfl rfl (fun _ => hR_2.symm)
      (limbs_add hfun (fun hb => ‹¬1#64 <<< c &&& _ = 0#64› ((and_shl_zero (by omega)).2 (hmask ▸ hb))) hm0 hm1))

set_option rv_sym.heap true in
/-- **V-P11** (labels 204 to 214): mask 13, from the frame's slot `0x210`. -/
theorem gP11 : GP 11 := by
  intro V L need c r M O hJ hk
  replace hJ : J V c 10 r M := hJ
  replace hk : ∀ r' M', J V c 11 r' M' → At V 428 r' M' := hk
  show At V 408 r M
  have hJ' := hJ
  obtain ⟨product, t1, pcap, pptr, bP, hc, -, hB, -, -, -, -, hMk, -, -, h20, h16, h21, -, -, h10, hfun⟩ := hJ
  simp only [muPtr] at h21
  have h10' := h10 (by omega)
  have hmask : M.getMem (V.sp + 528#64) = Model.rmfeProjectRust.getD 13 0#64 := hMk (0x210, 13) (by simp [maskSlots])
  have hsl := O.slot (off := 528) (w := 8) (by norm_num)
  have hfr := O.fr
  obtain ⟨hm0, hm1, hmw, hmw8, hma⟩ := mu_read O hB (k := 13) (by norm_num)
  simp only [Nat.reduceMul, Nat.reduceAdd] at hm0 hm1 hmw hmw8 hma
  have hp := O.hp
  have hR := And.intro hB.1 (And.intro h10' (And.intro h16 h21))
  unfold At
  rv_introT hR
  rv_symTH hp stop [428]
  · exact hsl.1
  · exact hk _ _ (J.next hJ' (by omega) hR_1.symm rfl hR_3.symm hR_4.symm rfl rfl rfl (fun _ => hR_2.symm)
      (limbs_skip hfun ((and_shl_zero (by omega)).1 (hmask ▸ ‹1#64 <<< c &&& _ = 0#64›))))
  · exact hmw
  · exact hmw8
  · exact hk _ _ (J.next hJ' (by omega) hR_1.symm rfl hR_3.symm hR_4.symm rfl rfl rfl (fun _ => hR_2.symm)
      (limbs_add hfun (fun hb => ‹¬1#64 <<< c &&& _ = 0#64› ((and_shl_zero (by omega)).2 (hmask ▸ hb))) hm0 hm1))

/-- **A mask word in the static data**, read at a cut. -/
theorem data_word {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (O : Ok V L need) {a w : Word}
    {ws : List Word} (hd : Rv64mc.ProofF.Shared.DataWords V.env a ws) (hws : ws = [w]) {M : MachineState}
    (hs : V.env.Static M) : M.getMem a = w ∧ inWindow a 8 = true ∧ a.toNat % 8 = 0 := by
  subst hws
  have h := hd 0 (by simp)
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at h
  exact ⟨V.env.static_data M hs _ h, O.pre.2.data_ok _ h⟩

set_option rv_sym.heap true in
/-- **V-P8** (labels 171 to 182): mask 10, from the static data. -/
theorem gP8 : GP 8 := by
  intro V L need c r M O hJ hk
  replace hJ : J V c 7 r M := hJ
  replace hk : ∀ r' M', J V c 8 r' M' → At V 364 r' M' := hk
  show At V 342 r M
  have hJ' := hJ
  obtain ⟨product, t1, pcap, pptr, bP, hc, -, hB, -, -, -, -, -, -, -, h20, h16, h21, -, -, h10, hfun⟩ := hJ
  simp only [muPtr] at h21
  have h10' := h10 (by omega)
  obtain ⟨hmask, hdw, hda⟩ := data_word O O.data.2.2.2.2.2.2.2.2.1 rfl hB.2.2.2.1
  have hfr := O.fr
  obtain ⟨hm0, hm1, hmw, hmw8, hma⟩ := mu_read O hB (k := 10) (by norm_num)
  simp only [Nat.reduceMul, Nat.reduceAdd] at hm0 hm1 hmw hmw8 hma
  have hp := O.hp
  have hL := O.hL
  have hR := And.intro hB.1 (And.intro h10' (And.intro h16 h21))
  unfold At
  rv_introT hR
  have hmask' : M.getMem (L.d_c8_1367658d.hi + L.d_c8_1367658d.lo) = Model.rmfeProjectRust.getD 10 0#64 := by
    rw [hL.d_c8_1367658d, hmask]; rfl
  rv_symTH hp stop [364] with [hL]
  · rw [hL.d_c8_1367658d]; exact hdw
  · exact hk _ _ (J.next hJ' (by omega) hR_1.symm rfl hR_3.symm hR_4.symm rfl rfl rfl (fun _ => hR_2.symm)
      (limbs_skip hfun ((and_shl_zero (by omega)).1 (hmask' ▸ ‹1#64 <<< c &&& _ = 0#64›))))
  · exact hmw
  · exact hmw8
  · exact hk _ _ (J.next hJ' (by omega) hR_1.symm rfl hR_3.symm hR_4.symm rfl rfl rfl (fun _ => hR_2.symm)
      (limbs_add hfun (fun hb => ‹¬1#64 <<< c &&& _ = 0#64› ((and_shl_zero (by omega)).2 (hmask' ▸ hb))) hm0 hm1))

set_option rv_sym.heap true in
/-- **V-P9** (labels 182 to 193): mask 11, from the static data. -/
theorem gP9 : GP 9 := by
  intro V L need c r M O hJ hk
  replace hJ : J V c 8 r M := hJ
  replace hk : ∀ r' M', J V c 9 r' M' → At V 386 r' M' := hk
  show At V 364 r M
  have hJ' := hJ
  obtain ⟨product, t1, pcap, pptr, bP, hc, -, hB, -, -, -, -, -, -, -, h20, h16, h21, -, -, h10, hfun⟩ := hJ
  simp only [muPtr] at h21
  have h10' := h10 (by omega)
  obtain ⟨hmask, hdw, hda⟩ := data_word O O.data.2.2.2.2.2.2.2.2.2.1 rfl hB.2.2.2.1
  have hfr := O.fr
  obtain ⟨hm0, hm1, hmw, hmw8, hma⟩ := mu_read O hB (k := 11) (by norm_num)
  simp only [Nat.reduceMul, Nat.reduceAdd] at hm0 hm1 hmw hmw8 hma
  have hp := O.hp
  have hL := O.hL
  have hR := And.intro hB.1 (And.intro h10' (And.intro h16 h21))
  unfold At
  rv_introT hR
  have hmask' : M.getMem (L.d_c8_31a4ce0e.hi + L.d_c8_31a4ce0e.lo) = Model.rmfeProjectRust.getD 11 0#64 := by
    rw [hL.d_c8_31a4ce0e, hmask]; rfl
  rv_symTH hp stop [386] with [hL]
  · rw [hL.d_c8_31a4ce0e]; exact hdw
  · exact hk _ _ (J.next hJ' (by omega) hR_1.symm rfl hR_3.symm hR_4.symm rfl rfl rfl (fun _ => hR_2.symm)
      (limbs_skip hfun ((and_shl_zero (by omega)).1 (hmask' ▸ ‹1#64 <<< c &&& _ = 0#64›))))
  · exact hmw
  · exact hmw8
  · exact hk _ _ (J.next hJ' (by omega) hR_1.symm rfl hR_3.symm hR_4.symm rfl rfl rfl (fun _ => hR_2.symm)
      (limbs_add hfun (fun hb => ‹¬1#64 <<< c &&& _ = 0#64› ((and_shl_zero (by omega)).2 (hmask' ▸ hb))) hm0 hm1))

set_option rv_sym.heap true in
/-- **V-P10** (labels 193 to 204): mask 12, from the static data. -/
theorem gP10 : GP 10 := by
  intro V L need c r M O hJ hk
  replace hJ : J V c 9 r M := hJ
  replace hk : ∀ r' M', J V c 10 r' M' → At V 408 r' M' := hk
  show At V 386 r M
  have hJ' := hJ
  obtain ⟨product, t1, pcap, pptr, bP, hc, -, hB, -, -, -, -, -, -, -, h20, h16, h21, -, -, h10, hfun⟩ := hJ
  simp only [muPtr] at h21
  have h10' := h10 (by omega)
  obtain ⟨hmask, hdw, hda⟩ := data_word O O.data.2.2.2.2.2.2.2.2.2.2.1 rfl hB.2.2.2.1
  have hfr := O.fr
  obtain ⟨hm0, hm1, hmw, hmw8, hma⟩ := mu_read O hB (k := 12) (by norm_num)
  simp only [Nat.reduceMul, Nat.reduceAdd] at hm0 hm1 hmw hmw8 hma
  have hp := O.hp
  have hL := O.hL
  have hR := And.intro hB.1 (And.intro h10' (And.intro h16 h21))
  unfold At
  rv_introT hR
  have hmask' : M.getMem (L.d_c8_b6a62acd.hi + L.d_c8_b6a62acd.lo) = Model.rmfeProjectRust.getD 12 0#64 := by
    rw [hL.d_c8_b6a62acd, hmask]; rfl
  rv_symTH hp stop [408] with [hL]
  · rw [hL.d_c8_b6a62acd]; exact hdw
  · exact hk _ _ (J.next hJ' (by omega) hR_1.symm rfl hR_3.symm hR_4.symm rfl rfl rfl (fun _ => hR_2.symm)
      (limbs_skip hfun ((and_shl_zero (by omega)).1 (hmask' ▸ ‹1#64 <<< c &&& _ = 0#64›))))
  · exact hmw
  · exact hmw8
  · exact hk _ _ (J.next hJ' (by omega) hR_1.symm rfl hR_3.symm hR_4.symm rfl rfl rfl (fun _ => hR_2.symm)
      (limbs_add hfun (fun hb => ‹¬1#64 <<< c &&& _ = 0#64› ((and_shl_zero (by omega)).2 (hmask' ▸ hb))) hm0 hm1))

set_option rv_sym.heap true in
/-- **V-P12** (labels 214 to 225): mask 14, from the static data. -/
theorem gP12 : GP 12 := by
  intro V L need c r M O hJ hk
  replace hJ : J V c 11 r M := hJ
  replace hk : ∀ r' M', J V c 12 r' M' → At V 450 r' M' := hk
  show At V 428 r M
  have hJ' := hJ
  obtain ⟨product, t1, pcap, pptr, bP, hc, -, hB, -, -, -, -, -, -, -, h20, h16, h21, -, -, h10, hfun⟩ := hJ
  simp only [muPtr] at h21
  have h10' := h10 (by omega)
  obtain ⟨hmask, hdw, hda⟩ := data_word O O.data.2.2.2.2.2.2.2.2.2.2.2.1 rfl hB.2.2.2.1
  have hfr := O.fr
  obtain ⟨hm0, hm1, hmw, hmw8, hma⟩ := mu_read O hB (k := 14) (by norm_num)
  simp only [Nat.reduceMul, Nat.reduceAdd] at hm0 hm1 hmw hmw8 hma
  have hp := O.hp
  have hL := O.hL
  have hR := And.intro hB.1 (And.intro h10' (And.intro h16 h21))
  unfold At
  rv_introT hR
  have hmask' : M.getMem (L.d_c8_709dd58d.hi + L.d_c8_709dd58d.lo) = Model.rmfeProjectRust.getD 14 0#64 := by
    rw [hL.d_c8_709dd58d, hmask]; rfl
  rv_symTH hp stop [450] with [hL]
  · rw [hL.d_c8_709dd58d]; exact hdw
  · exact hk _ _ (J.next hJ' (by omega) hR_1.symm rfl hR_3.symm hR_4.symm rfl rfl rfl (fun _ => hR_2.symm)
      (limbs_skip hfun ((and_shl_zero (by omega)).1 (hmask' ▸ ‹1#64 <<< c &&& _ = 0#64›))))
  · exact hmw
  · exact hmw8
  · exact hk _ _ (J.next hJ' (by omega) hR_1.symm rfl hR_3.symm hR_4.symm rfl rfl rfl (fun _ => hR_2.symm)
      (limbs_add hfun (fun hb => ‹¬1#64 <<< c &&& _ = 0#64› ((and_shl_zero (by omega)).2 (hmask' ▸ hb))) hm0 hm1))

/-- **Mask 15 by the sign**: `(1 << c) << 17` is negative exactly where mask 15's bit `c` is set. -/
theorem slt_shl {c : Nat} (hc : c < 47) :
    (1#64 <<< c <<< 17).slt 0#64 = Model.bit64 (Model.rmfeProjectRust.getD 15 0#64) c := by
  interval_cases c <;> decide

set_option rv_sym.heap true in
/-- **V-P13** (labels 225 to 234): mask 15, `1 << 46`, tested by the sign of `(1 << c) << 17`. -/
theorem gP13 : GP 13 := by
  intro V L need c r M O hJ hk
  replace hJ : J V c 12 r M := hJ
  replace hk : ∀ r' M', J V c 13 r' M' → At V 468 r' M' := hk
  show At V 450 r M
  have hJ' := hJ
  obtain ⟨product, t1, pcap, pptr, bP, hc, -, hB, -, -, -, -, -, -, -, h20, h16, h21, -, -, h10, hfun⟩ := hJ
  simp only [muPtr] at h21
  have h10' := h10 (by omega)
  have hfr := O.fr
  obtain ⟨hm0, hm1, hmw, hmw8, hma⟩ := mu_read O hB (k := 15) (by norm_num)
  simp only [Nat.reduceMul, Nat.reduceAdd] at hm0 hm1 hmw hmw8 hma
  have hp := O.hp
  have hR := And.intro hB.1 (And.intro h10' (And.intro h16 h21))
  have hs := slt_shl hc
  unfold At
  rv_introT hR
  rv_symTH hp stop [468]
  · exact hk _ _ (J.next hJ' (by omega) hR_1.symm rfl hR_3.symm hR_4.symm rfl rfl rfl (fun h => absurd h (by omega))
      (limbs_skip hfun (hs ▸ ‹(1#64 <<< c <<< 17).slt 0#64 = false›)))
  · exact hmw
  · exact hmw8
  · exact hk _ _ (J.next hJ' (by omega) hR_1.symm rfl hR_3.symm hR_4.symm rfl rfl rfl (fun h => absurd h (by omega))
      (limbs_add hfun (by rw [← hs, ‹(1#64 <<< c <<< 17).slt 0#64 = true›]; decide) hm0 hm1))

/-- **The loop's head as the first join**: `C74`'s state with `x10 = 1 << c` and the functional of the first three
masks. -/
theorem J.zero {c : Nat} {r r' : Reg → Word} {M : MachineState} (h : C74 V c r M)
    (e2 : r' .x2 = r .x2) (e20 : r' .x20 = r .x20) (e16 : r' .x16 = r .x16) (e21 : r' .x21 = r .x21)
    (e17 : r' .x17 = r .x17) (e8 : r' .x8 = r .x8) (e24 : r' .x24 = r .x24) (e10 : r' .x10 = 1#64 <<< c)
    (hf : LimbsIn (r' .x25) (r' .x26) (funcAcc V.c.mu c 3)) : J V c 0 r' M := by
  obtain ⟨product, t1, pcap, pptr, bP, hc, hB, hT, hPr, hS1, hlog, hMk, h258, hck, h20, h16, h21, h17, hacc⟩ := h
  refine ⟨product, t1, pcap, pptr, bP, hc, by omega, ?_, hT, hPr, hS1, hlog, hMk, h258, hck, by rw [e20, h20],
    by rw [e16, h16], by rw [e21, h21], by rw [e17, h17], by rw [e8, e24]; exact hacc, fun _ => e10, hf⟩
  obtain ⟨h2, hrest⟩ := hB
  exact ⟨by rw [e2, h2], hrest⟩

/-- The shift amount of label 75: `c & 63` is `c`. -/
theorem and63 {c : Nat} (hc : c < 64) : (BitVec.ofNat 64 c &&& 63#64).toNat = c := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  show c &&& 63 = c
  rw [Nat.and_two_pow_sub_one_eq_mod c 6]; omega

/-- **The first two masks at `c ≠ 0`**: only mask 1's bit is set. -/
theorem funcAcc_two_ne {mu : List E} {c : Nat} (h0 : c ≠ 0) (hc : c < 47) :
    Model.limbs (funcAcc mu c 2) = Model.limbs (mu.getD 1 0) := by
  have b0 : Model.bit64 (Model.rmfeProjectRust.getD 0 0#64) c = false := by
    interval_cases c <;> first | omega | decide
  have b1 : Model.bit64 (Model.rmfeProjectRust.getD 1 0#64) c = true := by interval_cases c <;> decide
  rw [funcAcc_succ, funcAcc_succ]
  simp only [b0, b1, Bool.false_eq_true, ↓reduceIte, funcAcc, List.range_zero, List.filter_nil, List.map_nil,
    sumRust_nil, zero_add]

/-- **The first two masks at `c = 0`**: both bits set. -/
theorem funcAcc_two_zero (mu : List E) :
    Model.limbs (funcAcc mu 0 2) = Model.eAdd (Model.limbs (mu.getD 0 0)) (Model.limbs (mu.getD 1 0)) := by
  rw [funcAcc_succ, funcAcc_succ]
  have b0 : Model.bit64 (Model.rmfeProjectRust.getD 0 0#64) 0 = true := by decide
  have b1 : Model.bit64 (Model.rmfeProjectRust.getD 1 0#64) 0 = true := by decide
  simp only [b0, b1, ↓reduceIte, funcAcc, List.range_zero, List.filter_nil, List.map_nil, sumRust_nil, zero_add,
    Model.eAdd_eq]

set_option maxHeartbeats 390000 in
-- one executor run over three paths, the masks' and `mu`'s reads and the windows in context
set_option rv_sym.heap true in
/-- **V-P0** (labels 74 to 100): the head; masks 0 and 1 by `c = 0` (both) or not (mask 1 only), mask 2 from the
static data. -/
theorem gP0 : GP 0 := by
  intro V L need c r M O hJ hk
  replace hJ : C74 V c r M := hJ
  replace hk : ∀ r' M', J V c 0 r' M' → At V 202 r' M' := hk
  show At V 148 r M
  have hJ' := hJ
  obtain ⟨product, t1, pcap, pptr, bP, hc, hB, -, -, -, -, -, -, -, h20, h16, h21, -, -⟩ := hJ
  simp only [muPtr] at h21
  have hfr := O.fr
  have hp := O.hp
  have hL := O.hL
  obtain ⟨hmask, hdw, hda⟩ := data_word O O.data.2.2.2.2.2.2.2.1 rfl hB.2.2.2.1
  have hmask' : M.getMem (L.d_c8_7de68d47.hi + L.d_c8_7de68d47.lo) = Model.rmfeProjectRust.getD 2 0#64 := by
    rw [hL.d_c8_7de68d47, hmask]; rfl
  rw [← hL.d_c8_7de68d47] at hdw hda
  obtain ⟨u0, u1, w0, w0', a0⟩ := mu_read O hB (k := 0) (by norm_num)
  obtain ⟨v0, v1, w1, w1', a1⟩ := mu_read O hB (k := 1) (by norm_num)
  obtain ⟨x0, x1, w2, w2', a2⟩ := mu_read O hB (k := 2) (by norm_num)
  simp only [Nat.reduceMul, Nat.reduceAdd, BitVec.add_zero] at u0 u1 w0 w0' a0 v0 v1 w1 w1' a1 x0 x1 w2 w2' a2
  have hsh := and63 (c := c) (by omega)
  have hR := And.intro hB.1 (And.intro h20 (And.intro h16 h21))
  unfold At
  rv_introT hR
  have l2 : LimbsIn (M.getMem (M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.mu +
      GenF.Layouts.Vec.ptr)) + 16#64)) (M.getMem (M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.mu +
      GenF.Layouts.Vec.ptr)) + 24#64)) (funcAcc V.c.mu c 2) ∨ c = 0 := by
    by_cases h0 : c = 0
    · exact .inr h0
    · exact .inl (by unfold LimbsIn; rw [funcAcc_two_ne h0 hc]; exact ⟨v0, v1⟩)
  rv_symTH hp stop [202] with [hL]
  all_goals try assumption
  · -- `c = 0`: masks 0, 1 and 2
    have hc0 : c = 0 := by
      have := congrArg BitVec.toNat ‹BitVec.ofNat 64 c = 0#64›
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
    subst hc0
    have l2' : LimbsIn (M.getMem (M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.mu +
        GenF.Layouts.Vec.ptr)) + 16#64) ^^^ M.getMem (M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.mu +
        GenF.Layouts.Vec.ptr))))
        (M.getMem (M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.mu + GenF.Layouts.Vec.ptr)) + 24#64) ^^^
          M.getMem (M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.mu + GenF.Layouts.Vec.ptr)) + 8#64))
        (funcAcc V.c.mu 0 2) := by
      unfold LimbsIn; rw [funcAcc_two_zero, u0, u1, v0, v1]
      exact ⟨BitVec.xor_comm _ _, BitVec.xor_comm _ _⟩
    exact hk _ _ (J.zero hJ' hR_1.symm hR_2.symm hR_3.symm hR_4.symm rfl rfl rfl
      (show 1#64 <<< (BitVec.ofNat 64 0 &&& 63#64).toNat = _ by rw [hsh])
      (limbs_add l2' (by decide) x0 x1))
  · -- `c ≠ 0`, mask 2's bit clear
    have hc0 : c ≠ 0 := fun h => ‹¬BitVec.ofNat 64 c = 0#64› (by rw [h])
    have hb : Model.bit64 (Model.rmfeProjectRust.getD 2 0#64) c = false := by
      rw [← and_shl_zero (by omega), ← hmask', ← hsh]; exact ‹_ = 0#64›
    exact hk _ _ (J.zero hJ' hR_1.symm hR_2.symm hR_3.symm hR_4.symm rfl rfl rfl
      (show 1#64 <<< (BitVec.ofNat 64 c &&& 63#64).toNat = _ by rw [hsh])
      (limbs_skip (l2.resolve_right hc0) hb))
  · -- `c ≠ 0`, mask 2's bit set
    have hc0 : c ≠ 0 := fun h => ‹¬BitVec.ofNat 64 c = 0#64› (by rw [h])
    have hb : ¬ Model.bit64 (Model.rmfeProjectRust.getD 2 0#64) c = false := by
      rw [← and_shl_zero (by omega), ← hmask', ← hsh]; exact ‹¬_ = 0#64›
    exact hk _ _ (J.zero hJ' hR_1.symm hR_2.symm hR_3.symm hR_4.symm rfl rfl rfl
      (show 1#64 <<< (BitVec.ofNat 64 c &&& 63#64).toNat = _ by rw [hsh])
      (limbs_add (l2.resolve_right hc0) hb x0 x1))

/-- **The fourteen diamonds**, `total_of_parts`' `hP`. -/
theorem gP : ∀ k, k < 14 → GP k := by
  intro k hk
  interval_cases k
  exacts [gP0, gP1, gP2, gP3, gP4, gP5, gP6, gP7, gP8, gP9, gP10, gP11, gP12, gP13]

end Rv64mc.ProofF.Keccak.VerifyLayer

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gP
