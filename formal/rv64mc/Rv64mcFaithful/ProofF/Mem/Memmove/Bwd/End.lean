/-
  Rv64mcFaithful.ProofF.Mem.Memmove.Bwd.End

  `memmove`'s backward copy of a misaligned source, at its last doubleword: `load_aligned_end_partial` reads the
  source's bytes from `jw % 8` up to the next source doubleword into the scratch doubleword from byte `o` on
  (`endB_ok`, from program counter 288: a byte, `byteB_ok` at its store 501, a halfword, `halfB_ok` at its store 515,
  and a word, `Tail.lean`'s `endBit2B_ok` and `endWordB_ok`, as the bits of `8 - o` say), then `Tail.lean`'s
  `lastB_ok`. The legacy proof's `endB_ok` (`Proof/Runtime/MemmoveBwdT.lean`), cut at the scratch doubleword's
  stores, which `slot_store` steps.

  ## Main results

  * `halfB_ok`, `byteB_ok`, `endB_ok`
-/

import Rv64mcFaithful.ProofF.Mem.Memmove.Bwd.Tail

namespace Rv64mc.ProofF.Mem.Memmove

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime.CopyT (bat extractByte_load or_eq_add and1_zero and2_zero and4_zero)
open Rv64mc.Proof.Runtime.MoveT (Regs Regs.upd slot_addr extractByte_zext_getByte)
open scoped Rv64mc.Proof.Runtime.MoveT
open Rv64mc.GenF.CompilerBuiltins.Mem.Memmove (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState}

set_option maxRecDepth 4000 in -- the instruction at program counter 515, found by `rfl`
set_option maxHeartbeats 240000 in -- one executor run, both exits
/-- `load_aligned_end_partial`'s halfword, at its store: the two bytes after the `c` copied (`c` one if `8 - o` is
odd), then the word if `8 - o` has its bit 2. -/
theorem halfB_ok (hp : p[i]? = some (tmpl L)) (F : FxB env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : Cont env p Q ret top rest regs m) (hsp : regs .x2 = top) {jw o c : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r) (hM : Mid regs r jw)
    (hI : BInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M (jw % 8 + 8))
    (ho1 : 0 < o) (ho8 : o < 8) (hso : ((regs .x11).toNat + jw) % 8 = o)
    (h11 : (r .x11).toNat = (regs .x10).toNat + jw % 8 + 8) (h7 : (r .x7).toNat = 8 * o)
    (hP : ∀ t, t < o → extractByte (r .x28) t = bat m ((regs .x11).toNat + jw % 8 + 8 - o + t))
    (h6 : (r .x6).toNat = (regs .x11).toNat + jw % 8) (h12 : (r .x12).toNat = c)
    (h17 : (r .x17).toNat = top.toNat - 16 + o) (h30 : (r .x30).toNat = top.toNat - 16 + (o + c))
    (hv : ∀ u, u < 2 → extractByte (r .x29) u = bat m ((regs .x11).toNat + jw % 8 - o + (o + c) + u))
    (hS : ∀ t, o ≤ t → t < o + c → bat M (top.toNat - 16 + t) = bat m ((regs .x11).toNat + jw % 8 - o + t))
    (h5 : (r .x5).toNat = 8 - o) (hcv : c = (8 - o) % 2) (hb1 : (8 - o) % 4 / 2 = 1) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 515, ret, top⟩ :: rest, r, M⟩ := by
  fx_facts F hI
  have hx2 := hR.2.1
  have hb2 : Width.b2.bytes = 2 := rfl
  obtain ⟨hI', hS'⟩ := bslot_copy_from (w := .b2) (lo := o) (i := o + c) (B := (regs .x11).toNat + jw % 8 - o)
    (X := r .x30) (v := r .x29) hI F.toFx hS h30 (by rw [h30, hb2]; omega) (by rw [hb2]; omega) hv
  refine slot_store (r .x30) (r .x29) hp rfl (by tnorm) rfl hW hcode (by omega)
    (by rw [h30, hb2]; omega) (by rw [h30, hb2]; omega) ?_
  have hX12 := toNat_sext4_add (k := 2) h12 (by omega)
  rv_symTH hp stop [316, 324] with [hx2]
  all_goals first
    | (have := (and4_zero _).1 hc
       refine lastB_ok hp F hk hsp (jw := jw) (o := o) (by regs_ok hR) (by mid_ok hM) hI' ho1 ho8 ?_ ?_ ?_ ?_
       any_goals (tnorm; assumption)
       intro t ht1 ht2; exact hS' t ht1 (by rw [hb2]; omega))
    | (have : ¬ (r .x5).toNat % 8 < 4 := mt (and4_zero _).2 hc
       refine endWordB_ok hp F hk hsp (jw := jw) (o := o) (c := (8 - o) % 4) (by regs_ok hR) (by mid_ok hM) hI'
         ho1 ho8 hso ?_ ?_ ?_ ?_ ?_ ?_ (fun t ht1 ht2 => hS' t ht1 (by rw [hb2]; omega)) (by omega)
       all_goals first | (tnorm; assumption) | (tnorm; rw [hX12]; omega))

set_option maxRecDepth 4000 in -- the instruction at program counter 510, found by `rfl`
set_option maxHeartbeats 370000 in -- one executor run through a halfword load
/-- `load_aligned_end_partial`'s halfword, at its load from `x29`, the source's byte after the `c` copied. -/
theorem halfLoadB_ok (hp : p[i]? = some (tmpl L)) (F : FxB env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : Cont env p Q ret top rest regs m) (hsp : regs .x2 = top) {jw o c : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r) (hM : Mid regs r jw)
    (hI : BInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M (jw % 8 + 8))
    (ho1 : 0 < o) (ho8 : o < 8) (hso : ((regs .x11).toNat + jw) % 8 = o)
    (h11 : (r .x11).toNat = (regs .x10).toNat + jw % 8 + 8) (h7 : (r .x7).toNat = 8 * o)
    (hP : ∀ t, t < o → extractByte (r .x28) t = bat m ((regs .x11).toNat + jw % 8 + 8 - o + t))
    (h6 : (r .x6).toNat = (regs .x11).toNat + jw % 8) (h12 : (r .x12).toNat = c)
    (h17 : (r .x17).toNat = top.toNat - 16 + o) (h29 : (r .x29).toNat = (regs .x11).toNat + jw % 8 + c)
    (hS : ∀ t, o ≤ t → t < o + c → bat M (top.toNat - 16 + t) = bat m ((regs .x11).toNat + jw % 8 - o + t))
    (h5 : (r .x5).toNat = 8 - o) (hcv : c = (8 - o) % 2) (hb1 : (8 - o) % 4 / 2 = 1) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 510, ret, top⟩ :: rest, r, M⟩ := by
  fx_facts F hI
  have hx2 := hR.2.1
  have hjn := hM.2.2.2.2.2.2
  have hjw8 := hM.2.2.2.2.2.1
  have _h29z : (r .x29 + 0#64).toNat = (regs .x11).toNat + jw % 8 + c := by rw [BitVec.add_zero, h29]
  rv_symTH hp stop [515] with [hx2]
  refine halfB_ok hp F hk hsp (jw := jw) (o := o) (c := c) (by regs_ok hR) (by mid_ok hM) hI ho1 ho8 hso ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ hS ?_ hcv hb1
  all_goals first
    | (tnorm; assumption)
    | (tnorm; rw [BitVec.toNat_add]; omega)
    | (intro u hu
       tnorm
       refine (extractByte_lh (A := (regs .x11).toNat + jw % 8 + c) ?_ (by omega) hu).trans ?_
       · omega
       · exact (F.read hI (by omega) (by omega) (by omega)).trans (by congr 1; omega))

set_option maxRecDepth 4000 in -- the instruction at program counter 501, found by `rfl`
/-- `load_aligned_end_partial`'s byte, at its store: the byte at `o` if `8 - o` is odd, then the halfword or not. -/
theorem byteB_ok (hp : p[i]? = some (tmpl L)) (F : FxB env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : Cont env p Q ret top rest regs m) (hsp : regs .x2 = top) {jw o : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r) (hM : Mid regs r jw)
    (hI : BInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M (jw % 8 + 8))
    (ho1 : 0 < o) (ho8 : o < 8) (hso : ((regs .x11).toNat + jw) % 8 = o)
    (h11 : (r .x11).toNat = (regs .x10).toNat + jw % 8 + 8) (h7 : (r .x7).toNat = 8 * o)
    (hP : ∀ t, t < o → extractByte (r .x28) t = bat m ((regs .x11).toNat + jw % 8 + 8 - o + t))
    (h6 : (r .x6).toNat = (regs .x11).toNat + jw % 8) (h17 : (r .x17).toNat = top.toNat - 16 + o)
    (hv : extractByte (r .x12) 0 = bat m ((regs .x11).toNat + jw % 8))
    (h5 : (r .x5).toNat = 8 - o) (hodd : (8 - o) % 2 = 1) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 501, ret, top⟩ :: rest, r, M⟩ := by
  fx_facts F hI
  have hx2 := hR.2.1
  have hjn := hM.2.2.2.2.2.2
  have hjw8 := hM.2.2.2.2.2.1
  have hb1 : Width.b1.bytes = 1 := rfl
  obtain ⟨hI', hS'⟩ := bslot_copy_from (w := .b1) (lo := o) (i := o) (B := (regs .x11).toNat + jw % 8 - o)
    (X := r .x17) (v := r .x12) hI F.toFx (fun t h1 h2 => absurd h2 (by omega)) h17
    (by rw [hb1]; omega) (by rw [hb1]; omega) (fun u hu => by
      rw [hb1] at hu; rw [show u = 0 by omega, hv]; congr 1; omega)
  refine slot_store (r .x17) (r .x12) hp rfl (by tnorm) rfl hW hcode
    (by omega) (by rw [h17, hb1]; omega) (by rw [hb1]; exact Nat.mod_one _) ?_
  generalize Tactic.storeMem .b1 M (r .x17) (r .x12) = M1 at hI' hS' ⊢
  have hA : (r .x6 + 1#64).toNat = (regs .x11).toNat + jw % 8 + 1 := by rw [toNat_add_ofNat (by omega), h6]
  have hX : (r .x17 + 1#64).toNat = top.toNat - 16 + (o + 1) := by rw [toNat_add_ofNat (by omega), h17]; omega
  rv_symTH hp stop [312, 510] with [hx2]
  · have := (and2_zero _).1 hc
    refine endBit2B_ok hp F hk hsp (jw := jw) (o := o) (c := 1) (by regs_ok hR) (by mid_ok hM) hI' ho1 ho8 hso
      ?_ ?_ ?_ ?_ ?_ ?_ (fun t ht1 ht2 => hS' t ht1 (by rw [hb1]; omega)) ?_ (by omega)
    · tnorm; exact h11
    · tnorm; exact h7
    · tnorm; exact hP
    · tnorm; exact h6
    · rfl
    · tnorm; exact h17
    · tnorm; exact h5
  · have : ¬ (r .x5).toNat % 4 < 2 := mt (and2_zero _).2 hc
    refine halfLoadB_ok hp F hk hsp (jw := jw) (o := o) (c := 1) (by regs_ok hR) (by mid_ok hM) hI' ho1 ho8 hso
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun t ht1 ht2 => hS' t ht1 (by rw [hb1]; omega)) ?_ (by omega) (by omega)
    · tnorm; exact h11
    · tnorm; exact h7
    · tnorm; exact hP
    · tnorm; exact h6
    · rfl
    · tnorm; exact h17
    · tnorm; exact hA
    · tnorm; exact h5

set_option maxHeartbeats 250000 in -- two executor runs, three exits
/-- `load_aligned_end_partial`: the source's bytes from `jw % 8` up to the next source doubleword into the scratch
doubleword from byte `o` on, a byte, a halfword and a word as the bits of `8 - o` say. -/
theorem endB_ok (hp : p[i]? = some (tmpl L)) (F : FxB env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : Cont env p Q ret top rest regs m) (hsp : regs .x2 = top) {jw o : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r) (hM : Mid regs r jw)
    (hI : BInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M (jw % 8 + 8))
    (ho1 : 0 < o) (ho8 : o < 8) (hso : ((regs .x11).toNat + jw) % 8 = o)
    (h11 : (r .x11).toNat = (regs .x10).toNat + jw % 8 + 8) (h7 : (r .x7).toNat = 8 * o)
    (hP : ∀ t, t < o → extractByte (r .x28) t = bat m ((regs .x11).toNat + jw % 8 + 8 - o + t))
    (h29 : (r .x29).toNat + o = (regs .x11).toNat + jw % 8 + 8) (h6 : (r .x6).toNat = o) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 288, ret, top⟩ :: rest, r, M⟩ := by
  fx_facts F hI
  have hx2 := hR.2.1
  have hs16 := slot_addr hx2 (by omega)
  have hjn := hM.2.2.2.2.2.2
  have hjw8 := hM.2.2.2.2.2.1
  have hb1 : Width.b1.bytes = 1 := rfl
  have hb8 : Width.b8.bytes = 8 := rfl
  have hor : r .x2 ||| r .x6 = r .x2 + r .x6 := or_eq_add (by rw [hs16]; omega) (by omega)
  have hX6 : (r .x2 + r .x6).toNat = top.toNat - 16 + o := by rw [BitVec.toNat_add, hs16]; omega
  have h5 : (8#64 - r .x6).toNat = 8 - o := by rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hY : (r .x29 + r .x6 + 0xfffffffffffffff8#64).toNat = (regs .x11).toNat + jw % 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hY1 : (r .x29 + r .x6 + 0xfffffffffffffff8#64 + 0#64).toNat = (regs .x11).toNat + jw % 8 := by
    rw [BitVec.add_zero, hY]
  have hI1 := hI.slot (w := .b8) (x := r .x2) (v := 0#64) F.toFx (by omega) (by rw [hb8]; omega)
    (by rw [hs16]; show _ % 8 = 0; omega)
  rv_symTH hp stop [303] with [hx2]
  refine slot_store (r .x2) 0#64 hp rfl (by tnorm) rfl hW hcode (by omega)
    (by rw [hs16]; show _ + 8 ≤ _; omega) (by rw [hs16]; show _ % 8 = 0; omega) ?_
  generalize Tactic.storeMem .b8 M (r .x2) 0#64 = M1 at hI1 ⊢
  rv_symTH hp stop [312, 501, 510] with [hx2]
  -- `8 - o` odd: the byte
  · rw [and1_zero, h5] at hc
    refine byteB_ok hp F hk hsp (jw := jw) (o := o) (by regs_ok hR) (by mid_ok hM) hI1 ho1 ho8 hso ?_ ?_ ?_ ?_ ?_
      ?_ ?_ (by omega)
    · tnorm; exact h11
    · tnorm; exact h7
    · tnorm; exact hP
    · tnorm; exact hY
    · tnorm; rw [hor]; exact hX6
    · tnorm; rw [extractByte_zext_getByte, hY]; exact F.read hI1 (by omega) (by omega) (by omega)
    · tnorm; exact h5
  -- `8 - o` even with its bit 1: the halfword
  · rw [and1_zero, h5] at hc_1
    rw [and2_zero, h5] at hc
    refine halfLoadB_ok hp F hk hsp (jw := jw) (o := o) (c := 0) (by regs_ok hR) (by mid_ok hM) hI1 ho1 ho8 hso
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun t h1 h2 => absurd h2 (by omega)) ?_ (by omega) (by omega)
    · tnorm; exact h11
    · tnorm; exact h7
    · tnorm; exact hP
    · tnorm; exact hY
    · rfl
    · tnorm; rw [hor]; exact hX6
    · tnorm; exact hY
    · tnorm; exact h5
  -- `8 - o` a multiple of 4: the word or nothing
  · rw [and1_zero, h5] at hc_1
    rw [and2_zero, h5] at hc
    refine endBit2B_ok hp F hk hsp (jw := jw) (o := o) (c := 0) (by regs_ok hR) (by mid_ok hM) hI1 ho1 ho8 hso
      ?_ ?_ ?_ ?_ ?_ ?_ (fun t ht1 ht2 => absurd ht2 (by omega)) ?_ (by omega)
    · tnorm; exact h11
    · tnorm; exact h7
    · tnorm; exact hP
    · tnorm; exact hY
    · rfl
    · tnorm; rw [hor]; exact hX6
    · tnorm; exact h5

end Rv64mc.ProofF.Mem.Memmove
