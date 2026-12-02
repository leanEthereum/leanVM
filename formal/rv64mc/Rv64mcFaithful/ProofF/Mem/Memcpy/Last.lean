/-
  Rv64mcFaithful.ProofF.Mem.Memcpy.Last

  The last destination doubleword of a misaligned source. From label 85 (program counter 170) the first `o` bytes of
  the next source doubleword are copied into the stack slot, a word, a halfword and a byte as `o`'s bits say, so that
  no byte past the source is read (`partial_ok`, `partW_ok`, `partH0_ok`, `partH_ok`, `bit0_ok`, `lastByte_ok`); then
  the doubleword is reassembled from the previous source doubleword and the slot (label 99, program counter 198,
  `extractByte_shr_or_shl`) and stored, then the last bytes (`tail_ok`). Each part runs the executor with only the
  facts its accesses need in the context (`hide`): the others slow every `omega` it runs.

  ## Main definitions

  * `LastC`: what the parts share

  ## Main results

  * `slot_addr`, `lastWord_ok`, `lastByte_ok`, `bit0_ok`, `partH_ok`, `partH0_ok`, `partW_ok`, `partial_ok`
-/

import Rv64mcFaithful.ProofF.Mem.Memcpy.Tail

namespace Rv64mc.ProofF.Mem.Memcpy

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Tactic Rv64mc.ProofF.Shared
open Rv64mc.Proof.Runtime.CopyT (bat extractByte_getMem extractByte_shr_or_shl shamt or_eq_add extractByte_load
  and1_zero and2_zero)
open Rv64mc.GenF.CompilerBuiltins.Mem.Memcpy (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState}

theorem slot_addr {top : Word} {r : Reg → Word} (hx2 : r .x2 = top + 0xfffffffffffffff0#64)
    (hroom : 16 ≤ top.toNat) : (r .x2 + 8#64).toNat = top.toNat - 8 := by
  rw [hx2, BitVec.add_assoc, BitVec.toNat_add,
    show (18446744073709551600#64 + 8#64 : Word).toNat = 18446744073709551608 by decide]; omega

/-- **What the parts of the last doubleword share**, `j` bytes copied and `o` the source's misalignment: `x14` the
last destination doubleword, `x5` the previous source doubleword (its bytes from `o` on), `x17 = 8 * o`, and what the
last bytes need (`x11 + x15`, `x12`). -/
structure LastC (regs : Reg → Word) (m : MachineState) (j o : Nat) (r : Reg → Word) : Prop where
  ho1 : 0 < o
  ho8 : o < 8
  h14 : (r .x14).toNat = (regs .x10).toNat + j
  ha14 : (r .x14).toNat % 8 = 0
  h13 : (r .x13).toNat = (regs .x10).toNat + j + 8
  hj : j + 8 ≤ (regs .x12).toNat
  hoj : o ≤ (regs .x11).toNat + j
  h5 : ∀ t, o ≤ t → t < 8 → extractByte (r .x5) t = bat m ((regs .x11).toNat + j - o + t)
  h17 : (r .x17).toNat = 8 * o
  h11 : (r .x11).toNat + (r .x15).toNat = (regs .x11).toNat + j + 8
  h12 : (r .x12).toNat % 8 = (regs .x12).toNat - (j + 8)
  h11o : (r .x11).toNat % 8 = o

theorem LastC.upd {j o : Nat} {r : Reg → Word} (h : LastC regs m j o r) {d : Reg}
    (hd : d ∈ [.x6, .x7, .x16, .x28, .x29]) (v : Word) : LastC regs m j o (updReg r d v) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> cases h <;> constructor <;>
    (try simp only [Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]) <;> assumption

/-- `LastC` through the parts' writes of scratch registers. -/
scoped macro "lastc_ok " h:term : tactic => `(tactic| ((repeat (apply LastC.upd _ (by decide))) <;> exact $h))

/-- The last doubleword of a misaligned source: `x5` holds the bytes from `o` on of the previous source doubleword,
the stack slot the first `o` bytes of the next. -/
theorem lastWord_ok (hp : p[i]? = some (tmpl L)) (F : Fx env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j o : Nat} {r : Reg → Word} {M : MachineState}
    (hR : Regs ret top regs r) (hI : CopyInv env top (regs .x10) (regs .x11) (regs .x12).toNat m M j)
    (C : LastC regs m j o r)
    (hS : ∀ t, t < o → bat M (top.toNat - 8 + t) = bat m ((regs .x11).toNat + j + 8 - o + t)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 198, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1
  have hN := F.nums
  have hs8 := slot_addr hR.2.1 (by omega)
  have h14 := C.h14
  have ha14 := C.ha14
  have hj := C.hj
  have hoj := C.hoj
  have ho1 := C.ho1
  have ho8 := C.ho8
  obtain ⟨s1, s2⟩ := shamt C.h17 C.ho1 C.ho8
  have hv : ∀ t, t < 8 → extractByte (M.getMem (r .x2 + 8#64) <<< (0#64 - r .x17 &&& 56#64 &&& 63#64).toNat |||
      r .x5 >>> (r .x17 &&& 63#64).toNat) t = bat m ((regs .x11).toNat + j + t) := by
    intro t ht
    rw [s1, s2, BitVec.or_comm, extractByte_shr_or_shl _ _ o t C.ho1 C.ho8 ht]
    split
    · rw [C.h5 _ (by omega) (by omega)]; congr 1; omega
    · rw [extractByte_getMem (by rw [hs8]; omega) (by omega), hs8, hS _ (by omega)]; congr 1; omega
  have hI' := hI.word F.toCopyFx h14 ha14 hj hv
  clear hv s1 s2 hS hoj ho1 ho8
  hide hG := [hR, hI, C, hN]
  rv_symTH hp stop [212]
  obtain ⟨hR, hI, C, hN⟩ := hG trivial
  refine tail_ok hp F hk hsp (j := j + 8) (by regs_ok hR) hI' ?_ ?_ ?_ hj
  · have := C.h13; tnorm; omega
  · have := C.h11; tnorm; omega
  · have := C.h12; tnorm; omega

/-- The last byte of the slot's copy, at `x7 = o - 1`; `x6` the next source doubleword. -/
theorem lastByte_ok (hp : p[i]? = some (tmpl L)) (F : Fx env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j o : Nat} {r : Reg → Word} {M : MachineState}
    (hR : Regs ret top regs r) (hI : CopyInv env top (regs .x10) (regs .x11) (regs .x12).toNat m M j)
    (C : LastC regs m j o r) (h6 : (r .x6).toNat + o = (regs .x11).toNat + j + 8) (h7 : (r .x7).toNat + 1 = o)
    (hS : ∀ t, t < o - 1 → bat M (top.toNat - 8 + t) = bat m ((r .x6).toNat + t)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 188, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1
  have hN := F.nums
  have hs8 := slot_addr hR.2.1 (by omega)
  have hj := C.hj
  have ho8 := C.ho8
  have hX : r .x2 + 8#64 ||| r .x7 = BitVec.ofNat 64 (top.toNat - 8 + (o - 1)) := by
    rw [or_eq_add (by rw [hs8]; omega) (by omega)]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hs8, BitVec.toNat_ofNat]; omega
  have hY : (r .x6 + r .x7).toNat = (r .x6).toNat + (o - 1) := by rw [BitVec.toNat_add]; omega
  obtain ⟨hI', hS'⟩ := slot_copy (w := .b1) (X := r .x2 + 8#64 ||| r .x7)
    (v := Tactic.loadVal .b1 M (r .x6 + r .x7)) F hI (by omega) hS
    (by rw [hX, BitVec.toNat_ofNat]; omega) (Nat.mod_one _) (by show _ + 1 ≤ 8; omega)
    (fun u hu => by
      have hb1 : Width.b1.bytes = 1 := rfl
      rw [show Tactic.loadVal .b1 M (r .x6 + r .x7) = if false then (UnOp.sext .b1).eval
        (Tactic.loadVal .b1 M (r .x6 + r .x7)) else Tactic.loadVal .b1 M (r .x6 + r .x7) from rfl,
        extractByte_load false (Nat.mod_one _) hu, hY]
      exact F.read hI (by omega) (by omega) (by omega))
  have hXw : inWindow (r .x2 + 8#64 ||| r .x7) 1 = true := by
    rw [hX]; exact hW.stack (by rw [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_ofNat]; omega)
  have hXc : RiscvZkvm.Rv64.noCodeAt M (r .x2 + 8#64 ||| r .x7) 1 = true :=
    WindowsH.noCodeAt_of_code hW hcode hXw (by decide)
  clear hX hS
  hide hG := [hR, hI, C, hN, hdw, hs8, hroom, hk, F, hS', hI']
  rv_symTH hp stop [198]
  all_goals first
    | exact hXw
    | exact hXc
    | (obtain ⟨hR, hI, C, hN, hdw, hs8, hroom, hk, F, hS', hI'⟩ := hG trivial
       refine lastWord_ok hp F hk hsp (j := j) (o := o) (by regs_ok hR) hI' (by lastc_ok C) fun t ht => ?_
       have hb1 : Width.b1.bytes = 1 := rfl
       exact (hS' t (by omega)).trans (by congr 1; omega))

/-- The slot's copy at its last chunk: a byte if `o` is odd, `x7 = o / 2 * 2` bytes already copied. -/
theorem bit0_ok (hp : p[i]? = some (tmpl L)) (F : Fx env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j o : Nat} {r : Reg → Word} {M : MachineState}
    (hR : Regs ret top regs r) (hI : CopyInv env top (regs .x10) (regs .x11) (regs .x12).toNat m M j)
    (C : LastC regs m j o r) (h6 : (r .x6).toNat + o = (regs .x11).toNat + j + 8) (h7 : (r .x7).toNat = o / 2 * 2)
    (hS : ∀ t, t < o / 2 * 2 → bat M (top.toNat - 8 + t) = bat m ((r .x6).toNat + t)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, r, M⟩ := by
  hide hG := [hR, hI, C, h6, h7, hS, F, hk]
  rv_symTH hp stop [188, 198]
  all_goals obtain ⟨hR, hI, C, h6, h7, hS, F, hk⟩ := hG trivial
  all_goals have := C.h11o
  all_goals first
    | (have := (and1_zero _).1 hc
       refine lastWord_ok hp F hk hsp (j := j) (o := o) (by regs_ok hR) hI (by lastc_ok C) fun t ht => ?_
       exact (hS t (by omega)).trans (by congr 1; omega))
    | (have : ¬ (r .x11).toNat % 2 = 0 := mt (and1_zero _).2 hc
       refine lastByte_ok hp F hk hsp (j := j) (o := o) (by regs_ok hR) hI (by lastc_ok C) ?_ ?_ ?_
       · tnorm; exact h6
       · tnorm; omega
       · intro t ht; tnorm; exact hS t (by omega))

/-- The slot's halfword at byte `c` (0 or 4) when `o % 4 ≥ 2`, then the last byte or the reassembly. -/
theorem partH_ok (hp : p[i]? = some (tmpl L)) (F : Fx env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j o c : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r) (hI : CopyInv env top (regs .x10) (regs .x11) (regs .x12).toNat m M j)
    (C : LastC regs m j o r) (h6 : (r .x6).toNat + o = (regs .x11).toNat + j + 8) (ha6 : (r .x6).toNat % 8 = 0)
    (h7 : (r .x7).toNat = c) (hcv : c = o / 4 * 4) (ho2 : 2 ≤ o % 4)
    (hS : ∀ t, t < c → bat M (top.toNat - 8 + t) = bat m ((r .x6).toNat + t)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 246, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1
  have hN := F.nums
  have hs8 := slot_addr hR.2.1 (by omega)
  have hj := C.hj
  have ho8 := C.ho8
  have hb2 : Width.b2.bytes = 2 := rfl
  have hX : r .x2 + 8#64 ||| r .x7 = BitVec.ofNat 64 (top.toNat - 8 + c) := by
    rw [or_eq_add (by rw [hs8]; omega) (by omega)]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hs8, BitVec.toNat_ofNat]; omega
  have hXn : (r .x2 + 8#64 ||| r .x7).toNat = top.toNat - 8 + c := by rw [hX, BitVec.toNat_ofNat]; omega
  have hY : (r .x6 + r .x7).toNat = (r .x6).toNat + c := by rw [BitVec.toNat_add]; omega
  obtain ⟨hI', hS'⟩ := slot_copy (w := .b2) (X := r .x2 + 8#64 ||| r .x7) (i := c) (B := (r .x6).toNat)
    (v := (UnOp.sext .b2).eval (Tactic.loadVal .b2 M (r .x6 + r .x7))) F hI (by omega) hS hXn
    (by rw [hXn, hb2]; omega) (by rw [hb2]; omega)
    (fun u hu => by
      have := extractByte_load (M := M) (x := r .x6 + r .x7) (u := u) true (by rw [hY, hb2]; omega) hu
      simp only [↓reduceIte] at this
      rw [this, hY]
      exact F.read hI (by omega) (by rw [hb2] at hu; omega) (by rw [hb2] at hu; omega))
  have hXw : inWindow (r .x2 + 8#64 ||| r .x7) 2 = true := by
    rw [hX]; exact hW.stack (by rw [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_ofNat]; omega)
  have hXa : (r .x2 + 8#64 ||| r .x7).toNat % 2 = 0 := by rw [hXn]; omega
  have hXc : RiscvZkvm.Rv64.noCodeAt M (r .x2 + 8#64 ||| r .x7) 2 = true :=
    WindowsH.noCodeAt_of_code hW hcode hXw (by decide)
  have h7' := sext_add2 (x := r .x7) (by omega)
  have hco : c + 2 ≤ o := by omega
  have hc2 : c % 2 = 0 := by omega
  clear hX hXn hS
  hide hG := [hR, hI, C, hN, hdw, hs8, hroom, hk, F, hS', hI', h7', hcv, ho2]
  rv_symTH hp stop [188, 198]
  all_goals first
    | exact hXw
    | exact hXc
    | (obtain ⟨hR, hI, C, hN, hdw, hs8, hroom, hk, F, hS', hI', h7', hcv, ho2⟩ := hG trivial
       have := C.h11o
       first
        | (have := (and1_zero _).1 hc
           refine lastWord_ok hp F hk hsp (j := j) (o := o) (by regs_ok hR) hI' (by lastc_ok C) fun t ht => ?_
           exact (hS' t (by rw [hb2]; omega)).trans (by congr 1; omega))
        | (have : ¬ (r .x11).toNat % 2 = 0 := mt (and1_zero _).2 hc
           refine lastByte_ok hp F hk hsp (j := j) (o := o) (by regs_ok hR) hI' (by lastc_ok C) ?_ ?_ ?_
           · tnorm; exact h6
           · tnorm; rw [h7']; omega
           · intro t ht; tnorm; exact hS' t (by rw [hb2]; omega)))

/-- No word in the slot (`o < 4`): a halfword if `o`'s bit 1 is set, else the last chunk. -/
theorem partH0_ok (hp : p[i]? = some (tmpl L)) (F : Fx env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j o : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r) (hI : CopyInv env top (regs .x10) (regs .x11) (regs .x12).toNat m M j)
    (C : LastC regs m j o r) (h6 : (r .x6).toNat + o = (regs .x11).toNat + j + 8) (ha6 : (r .x6).toNat % 8 = 0)
    (h7 : (r .x7).toNat = 0) (ho4 : o < 4) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 180, ret, top⟩ :: rest, r, M⟩ := by
  hide hG := [hR, hI, C, h6, ha6, h7, ho4, F, hk]
  rv_symTH hp stop [184, 246]
  all_goals obtain ⟨hR, hI, C, h6, ha6, h7, ho4, F, hk⟩ := hG trivial
  all_goals have := C.h11o
  all_goals first
    | (have := (and2_zero _).1 hc
       refine bit0_ok hp F hk hsp (j := j) (o := o) (by regs_ok hR) hI (by lastc_ok C) ?_ ?_ fun t ht => ?_
       · tnorm; exact h6
       · tnorm; omega
       · omega)
    | (have : ¬ (r .x11).toNat % 4 < 2 := mt (and2_zero _).2 hc
       refine partH_ok hp F hk hsp (j := j) (o := o) (c := 0) (by regs_ok hR) hI (by lastc_ok C) ?_ ?_ ?_
         (by omega) (by omega) fun t ht => absurd ht (Nat.not_lt_zero _)
       · tnorm; exact h6
       · tnorm; exact ha6
       · tnorm; exact h7)

/-- A word in the slot (`o ≥ 4`): the source doubleword's first four bytes, then a halfword or the last chunk. -/
theorem partW_ok (hp : p[i]? = some (tmpl L)) (F : Fx env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j o : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r) (hI : CopyInv env top (regs .x10) (regs .x11) (regs .x12).toNat m M j)
    (C : LastC regs m j o r) (h6 : (r .x6).toNat + o = (regs .x11).toNat + j + 8) (ha6 : (r .x6).toNat % 8 = 0)
    (ho4 : 4 ≤ o) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 236, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1
  have hN := F.nums
  have hs8 := slot_addr hR.2.1 (by omega)
  have hj := C.hj
  have ho8 := C.ho8
  have hb4 : Width.b4.bytes = 4 := rfl
  obtain ⟨hI', hS'⟩ := slot_copy (w := .b4) (X := r .x2 + 8#64) (i := 0) (B := (r .x6).toNat)
    (v := (UnOp.sext .b4).eval (Tactic.loadVal .b4 M (r .x6))) F hI (by omega)
    (fun t ht => absurd ht (Nat.not_lt_zero _)) (by rw [hs8]; rfl) (by rw [hs8, hb4]; omega) (by rw [hb4]; omega)
    (fun u hu => by
      have := extractByte_load (M := M) (x := r .x6) (u := u) true (by rw [hb4]; omega) hu
      simp only [↓reduceIte] at this
      rw [this, Nat.add_zero]
      exact F.read hI (by omega) (by rw [hb4] at hu; omega) (by rw [hb4] at hu; omega))
  hide hG := [hR, hI, C, hN, hdw, hk, F, hS', hI']
  rv_symTH hp stop [184, 246]
  all_goals obtain ⟨hR, hI, C, hN, hdw, hk, F, hS', hI'⟩ := hG trivial
  all_goals have := C.h11o
  all_goals first
    | (have := (and2_zero _).1 hc
       refine bit0_ok hp F hk hsp (j := j) (o := o) (by regs_ok hR) hI' (by lastc_ok C) ?_ ?_ fun t ht => ?_
       · tnorm; exact h6
       · tnorm; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
       · exact (hS' t (by rw [hb4]; omega)).trans (by tnorm))
    | (have : ¬ (r .x11).toNat % 4 < 2 := mt (and2_zero _).2 hc
       refine partH_ok hp F hk hsp (j := j) (o := o) (c := 4) (by regs_ok hR) hI' (by lastc_ok C) ?_ ?_ ?_
         (by omega) (by omega) fun t ht => ?_
       · tnorm; exact h6
       · tnorm; exact ha6
       · tnorm; rfl
       · exact (hS' t (by rw [hb4]; omega)).trans (by tnorm))

/-- The slot cleared and `x6` moved to the next source doubleword; a word into the slot if `o ≥ 4`. -/
theorem partial_ok (hp : p[i]? = some (tmpl L)) (F : Fx env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j o : Nat} {r : Reg → Word} {M : MachineState}
    (hR : Regs ret top regs r) (hI : CopyInv env top (regs .x10) (regs .x11) (regs .x12).toNat m M j)
    (C : LastC regs m j o r) (h6 : (r .x6).toNat + o = (regs .x11).toNat + j) (ha6 : (r .x6).toNat % 8 = 0)
    (h16 : (r .x16).toNat = o) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 170, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1
  have hN := F.nums
  have hs8 := slot_addr hR.2.1 (by omega)
  have hj := C.hj
  have h6' : (r .x6 + 8#64).toNat = (r .x6).toNat + 8 := toNat_add_ofNat (by omega)
  have hI1 := hI.slot (w := .b8) (x := r .x2 + 8#64) (v := 0#64) F.toCopyFx (by omega) (by rw [hs8]; omega)
    (by rw [hs8]; show _ + 8 ≤ _; omega) (by rw [hs8]; show _ % 8 = 0; omega)
  hide hG := [hR, hI, C, hN, hdw, hsw, hk, F, hI1, h6, ha6, h16, h6', hj]
  rv_symTH hp stop [180, 236]
  all_goals obtain ⟨hR, hI, C, hN, hdw, hsw, hk, F, hI1, h6, ha6, h16, h6', hj⟩ := hG trivial
  all_goals first
    | (have ho4 : 4 ≤ o := by have := BitVec.le_def.1 hc; rw [h16] at this; exact this
       refine partW_ok hp F hk hsp (j := j) (o := o) (by regs_ok hR) hI1 (by lastc_ok C) ?_ ?_ ho4
       · tnorm; omega
       · tnorm; omega)
    | (have ho4 : o < 4 := by have := BitVec.lt_def.1 hc; rw [h16] at this; exact this
       refine partH0_ok hp F hk hsp (j := j) (o := o) (by regs_ok hR) hI1 (by lastc_ok C) ?_ ?_ ?_ ho4
       · tnorm; omega
       · tnorm; omega
       · tnorm; rfl)

end Rv64mc.ProofF.Mem.Memcpy
