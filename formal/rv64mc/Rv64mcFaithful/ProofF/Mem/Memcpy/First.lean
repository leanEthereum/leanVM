/-
  Rv64mcFaithful.ProofF.Mem.Memcpy.First

  The first source doubleword of a misaligned source: its bytes from `o` on (the source's first `8 - o` bytes after
  the destination's alignment) copied into the stack slot at byte `o`, a byte, a halfword and a word as the bits of
  `8 - o` say, so that no byte before the source is read. From label 22 (program counter 44) the slot is cleared
  (`endPartial_ok`); the byte (label 52, `endByte_ok`), the test of bit 1 (label 30, `endBit1_ok`), the halfword
  (label 57, `endHalf_ok`), the test of bit 2 (label 32, `endBit2_ok`) and the word (label 64, `endWord_ok`) follow,
  then the doublewords (`prev_ok`). Each part runs the executor with only the facts its accesses need (`hide`).

  ## Main results

  * `endWord_ok`, `endBit2_ok`, `endHalf_ok`, `endBit1_ok`, `endByte_ok`, `endPartial_ok`
-/

import Rv64mcFaithful.ProofF.Mem.Memcpy.Loop

namespace Rv64mc.ProofF.Mem.Memcpy

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Tactic Rv64mc.ProofF.Shared
open Rv64mc.Proof.Runtime.CopyT (bat extractByte_load or_eq_add and1_zero and2_zero and4_zero)
open Rv64mc.GenF.CompilerBuiltins.Mem.Memcpy (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState}

/-- The slot's word: its last four bytes, `c` bytes copied before them from `o` on. -/
theorem endWord_ok (hp : p[i]? = some (tmpl L)) (F : Fx env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j o N c : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r) (hI : CopyInv env top (regs .x10) (regs .x11) (regs .x12).toNat m M j)
    (C : FirstC regs j o N r) (h6 : (r .x6).toNat = top.toNat - 8 + o) (h17 : (r .x17).toNat = c)
    (hS : ∀ t, o ≤ t → t < o + c → bat M (top.toNat - 8 + t) = bat m ((regs .x11).toNat + j - o + t))
    (hc4 : o + c + 4 = 8) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 128, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1
  have hN := F.nums
  have h11 := C.h11
  have h11o := C.h11o
  have hjN := C.hjN
  have hNk := C.hNk
  have hb4 : Width.b4.bytes = 4 := rfl
  have hA : (r .x11 + r .x17).toNat = (regs .x11).toNat + j + c := by rw [BitVec.toNat_add]; omega
  have hX : (r .x6 + r .x17).toNat = top.toNat - 8 + (o + c) := by rw [BitVec.toNat_add]; omega
  have hAa : (r .x11 + r .x17).toNat % 4 = 0 := by rw [hA]; omega
  have hXa : (r .x6 + r .x17).toNat % 4 = 0 := by rw [hX]; omega
  obtain ⟨hI', hS'⟩ := slot_copy_from (w := .b4) (lo := o) (i := o + c) (B := (regs .x11).toNat + j - o)
    (X := r .x6 + r .x17) (v := (UnOp.sext .b4).eval (Tactic.loadVal .b4 M (r .x11 + r .x17))) F hI
    (by omega) hS hX (by rw [hX, hb4]; omega) (by rw [hb4]; omega) (fun u hu => by
      have := extractByte_load (M := M) (x := r .x11 + r .x17) (u := u) true (by rw [hA, hb4]; omega) hu
      simp only [↓reduceIte] at this
      rw [this, hA]
      exact (F.read hI (by omega) (by omega) (by omega)).trans (by congr 1; omega))
  clear hS
  hide hG := [hR, hI, C, h6, h17, hk, F, hN, hdw, hS', hI', h11, h11o]
  rv_symTH hp stop [136]
  obtain ⟨hR, hI, C, h6, h17, hk, F, hN, hdw, hS', hI', h11, h11o⟩ := hG trivial
  exact prev_ok hp F hk hsp (.inr rfl) (j := j) (o := o) (N := N) (by regs_ok hR) hI' (by firstc_ok C)
    fun t ht1 ht2 => hS' t ht1 (by rw [hb4]; omega)

/-- The slot's copy at its word: `x5 = 8 - o`, `c = (8 - o) % 4` bytes copied from `o` on. -/
theorem endBit2_ok (hp : p[i]? = some (tmpl L)) (F : Fx env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j o N c : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r) (hI : CopyInv env top (regs .x10) (regs .x11) (regs .x12).toNat m M j)
    (C : FirstC regs j o N r) (h6 : (r .x6).toNat = top.toNat - 8 + o) (h17 : (r .x17).toNat = c)
    (hS : ∀ t, o ≤ t → t < o + c → bat M (top.toNat - 8 + t) = bat m ((regs .x11).toNat + j - o + t))
    (h5 : (r .x5).toNat = 8 - o) (hcv : c = (8 - o) % 4) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 64, ret, top⟩ :: rest, r, M⟩ := by
  have ho8 := C.ho8
  have ho1 := C.ho1
  hide hG := [hR, hI, C, h6, h17, hS, hk, F, hcv]
  rv_symTH hp stop [68, 128]
  all_goals obtain ⟨hR, hI, C, h6, h17, hS, hk, F, hcv⟩ := hG trivial
  all_goals first
    | (have := (and4_zero _).1 hc
       exact prev_ok hp F hk hsp (.inl rfl) (j := j) (o := o) (N := N) (by regs_ok hR) hI (by firstc_ok C)
         fun t ht1 ht2 => hS t ht1 (by omega))
    | (have : ¬ (r .x5).toNat % 8 < 4 := mt (and4_zero _).2 hc
       refine endWord_ok hp F hk hsp (j := j) (o := o) (N := N) (c := c) (by regs_ok hR) hI (by firstc_ok C) ?_ ?_
         hS (by omega)
       · tnorm; exact h6
       · tnorm; exact h17)

/-- The slot's halfword at byte `o + c` (`c`, 0 or 1, bytes copied before it), when bit 1 of `8 - o` is set. -/
theorem endHalf_ok (hp : p[i]? = some (tmpl L)) (F : Fx env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j o N c : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r) (hI : CopyInv env top (regs .x10) (regs .x11) (regs .x12).toNat m M j)
    (C : FirstC regs j o N r) (h6 : (r .x6).toNat = top.toNat - 8 + o) (h17 : (r .x17).toNat = c)
    (hS : ∀ t, o ≤ t → t < o + c → bat M (top.toNat - 8 + t) = bat m ((regs .x11).toNat + j - o + t))
    (h5 : (r .x5).toNat = 8 - o) (hcv : c = (8 - o) % 2) (hb1 : 2 ≤ (8 - o) % 4) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1
  have hN := F.nums
  have h11 := C.h11
  have h11o := C.h11o
  have hjN := C.hjN
  have hNk := C.hNk
  have ho8 := C.ho8
  have ho1 := C.ho1
  have hb2 : Width.b2.bytes = 2 := rfl
  have hA : (r .x11 + r .x17).toNat = (regs .x11).toNat + j + c := by rw [BitVec.toNat_add]; omega
  have hX : (r .x6 + r .x17).toNat = top.toNat - 8 + (o + c) := by rw [BitVec.toNat_add]; omega
  have hAa : (r .x11 + r .x17).toNat % 2 = 0 := by rw [hA]; omega
  have hXa : (r .x6 + r .x17).toNat % 2 = 0 := by rw [hX]; omega
  obtain ⟨hI', hS'⟩ := slot_copy_from (w := .b2) (lo := o) (i := o + c) (B := (regs .x11).toNat + j - o)
    (X := r .x6 + r .x17) (v := (UnOp.sext .b2).eval (Tactic.loadVal .b2 M (r .x11 + r .x17))) F hI
    (by omega) hS hX (by rw [hX, hb2]; omega) (by rw [hb2]; omega) (fun u hu => by
      have := extractByte_load (M := M) (x := r .x11 + r .x17) (u := u) true (by rw [hA, hb2]; omega) hu
      simp only [↓reduceIte] at this
      rw [this, hA]
      exact (F.read hI (by omega) (by rw [hb2] at hu; omega) (by rw [hb2] at hu; omega)).trans (by congr 1; omega))
  have h17' := sext_add2 (x := r .x17) (by omega)
  have hc2 : o + c + 2 ≤ 8 := by omega
  clear hS
  hide hG := [hR, hI, C, h6, h17, hk, F, hN, hdw, hS', hI', h11, h11o, h5, hcv, hb1, h17']
  rv_symTH hp stop [68, 128]
  all_goals obtain ⟨hR, hI, C, h6, h17, hk, F, hN, hdw, hS', hI', h11, h11o, h5, hcv, hb1, h17'⟩ := hG trivial
  all_goals first
    | (have := (and4_zero _).1 hc
       exact prev_ok hp F hk hsp (.inl rfl) (j := j) (o := o) (N := N) (by regs_ok hR) hI' (by firstc_ok C)
         fun t ht1 ht2 => hS' t ht1 (by rw [hb2]; omega))
    | (have : ¬ (r .x5).toNat % 8 < 4 := mt (and4_zero _).2 hc
       refine endWord_ok hp F hk hsp (j := j) (o := o) (N := N) (c := c + 2) (by regs_ok hR) hI' (by firstc_ok C)
         ?_ ?_ (fun t ht1 ht2 => hS' t ht1 (by rw [hb2]; omega)) (by omega)
       · tnorm; exact h6
       · tnorm; rw [h17', h17])

/-- The test of bit 1 of `8 - o`, even, with nothing copied yet. -/
theorem endBit1_ok (hp : p[i]? = some (tmpl L)) (F : Fx env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j o N : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r) (hI : CopyInv env top (regs .x10) (regs .x11) (regs .x12).toNat m M j)
    (C : FirstC regs j o N r) (h6 : (r .x6).toNat = top.toNat - 8 + o) (h17 : (r .x17).toNat = 0)
    (h5 : (r .x5).toNat = 8 - o) (hev : (8 - o) % 2 = 0) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 60, ret, top⟩ :: rest, r, M⟩ := by
  have ho8 := C.ho8
  have ho1 := C.ho1
  hide hG := [hR, hI, C, h6, h17, hk, F, h5, hev]
  rv_symTH hp stop [64, 114]
  all_goals obtain ⟨hR, hI, C, h6, h17, hk, F, h5, hev⟩ := hG trivial
  all_goals first
    | (have := (and2_zero _).1 hc
       refine endBit2_ok hp F hk hsp (j := j) (o := o) (N := N) (c := 0) (by regs_ok hR) hI (by firstc_ok C) ?_ ?_
         (fun t ht1 ht2 => absurd ht2 (by omega)) ?_ (by omega)
       · tnorm; exact h6
       · tnorm; exact h17
       · tnorm; exact h5)
    | (have : ¬ (r .x5).toNat % 4 < 2 := mt (and2_zero _).2 hc
       refine endHalf_ok hp F hk hsp (j := j) (o := o) (N := N) (c := 0) (by regs_ok hR) hI (by firstc_ok C) ?_ ?_
         (fun t ht1 ht2 => absurd ht2 (by omega)) ?_ (by omega) (by omega)
       · tnorm; exact h6
       · tnorm; exact h17
       · tnorm; exact h5)

/-- The byte at slot byte `o`, `8 - o` odd: the source's first byte. -/
theorem endByte_ok (hp : p[i]? = some (tmpl L)) (F : Fx env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j o N : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r) (hI : CopyInv env top (regs .x10) (regs .x11) (regs .x12).toNat m M j)
    (C : FirstC regs j o N r) (h6 : (r .x6).toNat = top.toNat - 8 + o) (h5 : (r .x5).toNat = 8 - o)
    (hodd : (8 - o) % 2 = 1) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1
  have hN := F.nums
  have h11 := C.h11
  have hjN := C.hjN
  have hNk := C.hNk
  have ho8 := C.ho8
  have ho1 := C.ho1
  have hb1 : Width.b1.bytes = 1 := rfl
  obtain ⟨hI', hS'⟩ := slot_copy_from (w := .b1) (lo := o) (i := o) (B := (regs .x11).toNat + j - o)
    (X := r .x6) (v := Tactic.loadVal .b1 M (r .x11)) F hI (by omega) (fun t h1 h2 => absurd h2 (by omega)) h6
    (Nat.mod_one _) (by rw [hb1]; omega) (fun u hu => by
      have := extractByte_load (M := M) (x := r .x11) (u := u) false (Nat.mod_one _) hu
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      rw [this, h11]
      exact (F.read hI (by omega) (by omega) (by omega)).trans (by congr 1; omega))
  hide hG := [hR, hI, C, hk, F, hN, hdw, hS', hI', h5, hodd]
  rv_symTH hp stop [64, 114]
  all_goals obtain ⟨hR, hI, C, hk, F, hN, hdw, hS', hI', h5, hodd⟩ := hG trivial
  all_goals first
    | (have := (and2_zero _).1 hc
       refine endBit2_ok hp F hk hsp (j := j) (o := o) (N := N) (c := 1) (by regs_ok hR) hI' (by firstc_ok C) ?_ ?_
         (fun t ht1 ht2 => hS' t ht1 (by rw [hb1]; omega)) ?_ (by omega)
       · tnorm; exact h6
       · tnorm; rfl
       · tnorm; exact h5)
    | (have : ¬ (r .x5).toNat % 4 < 2 := mt (and2_zero _).2 hc
       refine endHalf_ok hp F hk hsp (j := j) (o := o) (N := N) (c := 1) (by regs_ok hR) hI' (by firstc_ok C) ?_ ?_
         (fun t ht1 ht2 => hS' t ht1 (by rw [hb1]; omega)) ?_ (by omega) (by omega)
       · tnorm; exact h6
       · tnorm; rfl
       · tnorm; exact h5)

/-- The slot cleared, `x6` its byte `o`, `x5 = 8 - o`: a byte first if `8 - o` is odd. -/
theorem endPartial_ok (hp : p[i]? = some (tmpl L)) (F : Fx env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j o N : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r) (hI : CopyInv env top (regs .x10) (regs .x11) (regs .x12).toNat m M j)
    (C : FirstC regs j o N r) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 44, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1
  have hN := F.nums
  have hs8 := slot_addr hR.2.1 (by omega)
  have h16 := C.h16
  have ho8 := C.ho8
  have ho1 := C.ho1
  have hjN := C.hjN
  have hNk := C.hNk
  have hX6 : r .x2 + 8#64 ||| r .x16 = BitVec.ofNat 64 (top.toNat - 8 + o) := by
    rw [or_eq_add (by rw [hs8]; omega) (by omega)]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hs8, BitVec.toNat_ofNat]; omega
  have h6 : (r .x2 + 8#64 ||| r .x16).toNat = top.toNat - 8 + o := by rw [hX6, BitVec.toNat_ofNat]; omega
  have h5 : (8#64 - r .x16).toNat = 8 - o := by rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hI1 := hI.slot (w := .b8) (x := r .x2 + 8#64) (v := 0#64) F.toCopyFx (by omega) (by rw [hs8]; omega)
    (by rw [hs8]; show _ + 8 ≤ _; omega) (by rw [hs8]; show _ % 8 = 0; omega)
  clear hX6
  hide hG := [hR, hI, C, hk, F, hN, hdw, hsw, hI1, h6, h5, h16, hjN, hNk]
  rv_symTH hp stop [60, 104]
  all_goals obtain ⟨hR, hI, C, hk, F, hN, hdw, hsw, hI1, h6, h5, h16, hjN, hNk⟩ := hG trivial
  all_goals first
    | (have : (8#64 - r .x16).toNat % 2 = 0 := (and1_zero _).1 hc
       refine endBit1_ok hp F hk hsp (j := j) (o := o) (N := N) (by regs_ok hR) hI1 (by firstc_ok C) ?_ ?_ ?_
         (by omega)
       · tnorm; exact h6
       · tnorm; rfl
       · tnorm; exact h5)
    | (have : ¬ (8#64 - r .x16).toNat % 2 = 0 := mt (and1_zero _).2 hc
       refine endByte_ok hp F hk hsp (j := j) (o := o) (N := N) (by regs_ok hR) hI1 (by firstc_ok C) ?_ ?_
         (by omega)
       · tnorm; exact h6
       · tnorm; exact h5)

end Rv64mc.ProofF.Mem.Memcpy
