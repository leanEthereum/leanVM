/-
  Rv64mcFaithful.ProofF.Mem.Memmove.Bwd.Mis

  `memmove`'s backward copy of the doublewords of a source misaligned by `o` bytes, from the end: the source's `o`
  bytes before its `jw`-th read into the scratch doubleword (`load_aligned_partial`: `misB_ok` from program counter
  56, a word `wordMB_ok` at 242, a halfword `halfMB_ok` at 252, then `bit0B_ok` at 70 or 264 and a byte
  `lastByteB_ok` at 268), the scratch doubleword loaded (`prevB_ok` at 74 or 278, the same code twice), and the loop
  reassembling each destination doubleword from two source doublewords (`loopH_ok`, at its head 90) until one is left
  (`End.lean`'s `endB_ok`). The legacy proof's parts (`Proof/Runtime/MemmoveBwdT.lean`), cut at the scratch
  doubleword's stores, which `slot_store` steps.

  ## Main definitions

  * `HInv`

  ## Main results

  * `loopH_ok`, `prevB_ok`, `lastByteB_ok`, `bit0B_ok`, `halfMB_ok`, `wordMB_ok`, `misB_ok`
-/

import Rv64mcFaithful.ProofF.Mem.Memmove.Bwd.End

namespace Rv64mc.ProofF.Mem.Memmove

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.ProofF.Shared
open Rv64mc.Proof.Runtime.CopyT (bat extractByte_getMem extractByte_shr_or_shl extractByte_load shamt or_eq_add
  and1_zero and2_zero and4_zero toNat_shl3)
open Rv64mc.Proof.Runtime.MoveT (Regs Regs.upd slot_addr toNat_top8)
open scoped Rv64mc.Proof.Runtime.MoveT
open Rv64mc.GenF.CompilerBuiltins.Mem.Memmove (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState}

/-- The misaligned doublewords' loop at its head, the bytes from `j` on copied: `x29 + x5` the source doubleword
    `x28` was loaded from, `o` bytes below the source's `j`-th byte, `x17 + x5` the destination's `j`-th byte, `x5`
    minus the prefix's `nt` bytes. -/
def HInv (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (jw o nt j : Nat) (r : Reg → Word)
    (M : MachineState) : Prop :=
  Regs ret top regs r ∧ Mid regs r jw ∧ BInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M j ∧
    (r .x29).toNat + o = (regs .x11).toNat + j + nt ∧ (r .x17).toNat = (regs .x10).toNat + j + nt ∧
    r .x5 = 0#64 - BitVec.ofNat 64 nt ∧ nt < 8 ∧
    (∀ t, t < o → extractByte (r .x28) t = bat m ((regs .x11).toNat + j - o + t)) ∧
    (r .x30).toNat = (regs .x10).toNat + jw % 8 + 8 ∧ (r .x7).toNat = 8 * o ∧
    (r .x12 &&& 63#64).toNat = 64 - 8 * o ∧ (r .x6).toNat = o ∧ jw % 8 + 16 ≤ j ∧ j ≤ jw ∧ (jw - j) % 8 = 0

set_option maxHeartbeats 600000 in -- one executor run: the loop body, its load and store stepped by hand
/-- The doublewords of a misaligned source, from the end, each reassembled from two source doublewords. -/
theorem loopH_ok (hp : p[i]? = some (tmpl L)) (F : FxB env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {jw o nt : Nat} (ho1 : 0 < o) (ho8 : o < 8)
    (hso : ((regs .x11).toNat + jw) % 8 = o) :
    ∀ j r M, HInv env ret top regs m jw o nt j r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 90, ret, top⟩ :: rest, r, M⟩ := by
  refine Total.loop (I := rvIsa) (HInv env ret top regs m jw o nt)
    fun j r M hH ih => ?_
  obtain ⟨hR, hM, hI, h29, h17, -, hnt, hP, h30, h7, h12, h6, hj0, hjw, hj8⟩ := id hH
  copy_facts F hI.1.1
  have hx2 := hR.2.1
  have hM' := hM
  obtain ⟨h13, h14, h15, h16, hd8, hjw8, hjn⟩ := hM'
  have hnt' : (BitVec.ofNat 64 nt).toNat = nt := by rw [BitVec.toNat_ofNat]; omega
  have hA : (r .x29 + r .x5 + 0xfffffffffffffff8#64).toNat = (regs .x11).toNat + j - o - 8 := by
    rw [BitVec.toNat_add, hH.2.2.2.2.2.1, toNat_add_neg (by omega), hnt']; simp only [BitVec.toNat_ofNat]; omega
  have hD : (r .x17 + r .x5 + 0xfffffffffffffff8#64).toNat = (regs .x10).toNat + (j - 8) := by
    rw [BitVec.toNat_add, hH.2.2.2.2.2.1, toNat_add_neg (by omega), hnt']; simp only [BitVec.toNat_ofNat]; omega
  have hD' : (r .x17 + 0xfffffffffffffff8#64 + r .x5).toNat = (regs .x10).toNat + (j - 8) := by
    rw [BitVec.add_assoc, BitVec.add_comm 0xfffffffffffffff8#64, ← BitVec.add_assoc, hD]
  have hS' : (r .x29 + 0xfffffffffffffff8#64 + r .x5).toNat = (regs .x11).toNat + j - o - 8 := by
    rw [BitVec.add_assoc, BitVec.add_comm 0xfffffffffffffff8#64, ← BitVec.add_assoc, hA]
  have hA8 : (r .x29 + r .x5 + 0xfffffffffffffff8#64).toNat % 8 = 0 := by rw [hA]; omega
  clear h13 h14 h15 h16
  have s1 := (shamt h7 ho1 ho8).1
  have hcur : ∀ t, t < 8 → extractByte (M.getMem (r .x29 + r .x5 + 0xfffffffffffffff8#64)) t =
      bat m ((regs .x11).toNat + (j - 8) - o + t) := by
    intro t ht
    rw [extractByte_getMem hA8 ht, hA, show (regs .x11).toNat + j - o - 8 + t = (regs .x11).toNat + (j - 8) - o + t
      by omega]
    exact F.read hI (by omega) (by omega) (by omega)
  have hv : ∀ t, t < 8 → extractByte (M.getMem (r .x29 + r .x5 + 0xfffffffffffffff8#64) >>>
      (r .x7 &&& 63#64).toNat |||
      r .x28 <<< (r .x12 &&& 63#64).toNat) t = bat m ((regs .x11).toNat + (j - 8) + t) := by
    intro t ht
    rw [s1, h12, extractByte_shr_or_shl _ _ o t ho1 ho8 ht]
    split
    · rw [hcur _ (by omega)]; exact bat_eq (by omega)
    · rw [hP _ (by omega)]; exact bat_eq (by omega)
  have hI0 : BInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M (j - 8 + 8) := by
    rwa [Nat.sub_add_cancel (by omega)]
  have hI' := hI0.word F.toCopyFx hD (by omega) (by omega) hv
  have h5 : True → r .x5 = 0#64 - BitVec.ofNat 64 nt := fun _ => hH.2.2.2.2.2.1
  have hcur' : True → _ := fun _ => hcur
  clear hI0 hH hv hcur
  have hR' : True → Regs ret top regs r := fun _ => hR
  have hM'' : True → Mid regs r jw := fun _ => hM
  clear hR hM
  have hwA : inWindow (r .x29 + r .x5 + 0xfffffffffffffff8#64) 8 = true := by
    rw [inWindow_iff, hA]; omega
  have hwD : inWindow (r .x17 + r .x5 + 0xfffffffffffffff8#64) 8 = true := by
    rw [inWindow_iff, hD]; omega
  rv_symTH hp stop [94, 288] with [hx2]
  refine TotalRv.label hp rfl ?_
  refine TotalRv.ld8 hp rfl (by tnorm; exact hwA) (by tnorm; exact hA8) ?_
  tnorm
  rv_symTH hp stop [109]
  refine Tactic.stepT_sd (r .x17 + r .x5 + 0xfffffffffffffff8#64)
    (M.getMem (r .x29 + r .x5 + 0xfffffffffffffff8#64) >>> (r .x7 &&& 63#64).toNat |||
      r .x28 <<< (r .x12 &&& 63#64).toNat) hp rfl rfl rfl hwD (by rw [hD]; omega)
    (hW.noCodeAt_of_code hcode hwD (by decide)) ?_
  rv_symTH hp stop [288]
  · have hc' := BitVec.lt_def.1 hc
    rw [hD'] at hc'
    clear hc
    have hR := hR' trivial
    have hM := hM'' trivial
    refine ih (j - 8) _ _ (by omega) ⟨by regs_ok hR, by mid_ok hM, hI', ?_, ?_, ?_, hnt, ?_, ?_, ?_, ?_, ?_,
      by omega, by omega, by omega⟩
    · tnorm; rw [toNat_top8 (by omega)]; omega
    · tnorm; rw [toNat_top8 (by omega)]; omega
    · tnorm; exact h5 trivial
    · tnorm; intro t ht; rw [hcur' trivial t (by omega)]
    all_goals tnorm
    exacts [h30, h7, h12, h6]
  · have hc' := BitVec.le_def.1 hc
    rw [hD'] at hc'
    clear hc
    have hR := hR' trivial
    have hM := hM'' trivial
    have e : j - 8 = jw % 8 + 8 := by clear * - hc' h30 hj0 hj8 hjw; omega
    rw [e] at hI'
    refine endB_ok hp F hk hsp (jw := jw) (o := o) (by regs_ok hR) (by mid_ok hM) hI' ho1 ho8 hso ?_ ?_ ?_ ?_ ?_
    · tnorm; rw [hD']; omega
    · tnorm; exact h7
    · tnorm; intro t ht; rw [hcur' trivial t (by omega)]; exact bat_eq (by omega)
    · tnorm; rw [hS']; omega
    · tnorm; exact h6

/-- After `load_aligned_partial`: the scratch doubleword holds the source's `o` bytes up to its `jw`-th; to the
    loop over the destination's doublewords, or with one doubleword only, to its last. -/
theorem prevB_ok (hp : p[i]? = some (tmpl L)) (F : FxB env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {jw o nt : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r) (hM : Mid regs r jw)
    (hI : BInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M jw)
    (ho1 : 0 < o) (ho8 : o < 8) (hso : ((regs .x11).toNat + jw) % 8 = o)
    (h7 : (r .x7).toNat = (regs .x10).toNat + jw % 8) (h6 : (r .x6).toNat = o)
    (h11 : (r .x11).toNat = (regs .x11).toNat) (h12 : (r .x12).toNat = (regs .x12).toNat)
    (h17 : (r .x17).toNat = (regs .x10).toNat + jw + nt) (h5 : r .x5 = 0#64 - BitVec.ofNat 64 nt) (hnt : nt < 8)
    (hn : jw + nt = (regs .x12).toNat) (h29 : (r .x29).toNat + o = (regs .x11).toNat + jw)
    (hS : ∀ t, t < o → bat M (top.toNat - 16 + t) = bat m ((regs .x11).toNat + jw - o + t)) {pc : Nat}
    (hpc : pc = 74 ∨ pc = 278) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1.1
  have hx2 := hR.2.1
  have hs16 := slot_addr hx2 (by omega)
  have hM' := hM
  obtain ⟨h13, h14, h15, h16, hd8, hjw8, hjn⟩ := hM'
  have h8o := toNat_shl3 (x := r .x6) (by omega)
  rw [h6] at h8o
  have s2 := (shamt h8o ho1 ho8).2
  have h30 : (r .x7 + 8#64).toNat = (regs .x10).toNat + jw % 8 + 8 := by rw [BitVec.toNat_add]; simp; omega
  have h29' : (r .x11 + (r .x12 - r .x6)).toNat + o = (regs .x11).toNat + jw + nt := by
    rw [BitVec.toNat_add, BitVec.toNat_sub]; omega
  have hP : ∀ t, t < o → extractByte (M.getMem (r .x2)) t = bat m ((regs .x11).toNat + jw - o + t) := by
    intro t ht
    rw [extractByte_getMem (by rw [hs16]; omega) (by omega), hs16]; exact hS t ht
  have hR' : True → Regs ret top regs r := fun _ => hR
  have hM'' : True → Mid regs r jw := fun _ => hM
  clear hR hM h16 h14 h15
  rcases hpc with rfl | rfl
  · rv_symTH hp stop [75] with [hx2]
    refine slot_load (r .x2) hp (by body_at) (by tnorm) hW (by omega) (by omega) (by omega) ?_
    rv_symTH hp stop [90, 288] through [82]
    · have hc' := BitVec.le_def.1 hc
      rw [h30] at hc'
      clear hc
      have e : jw = jw % 8 + 8 := by clear * - hc' h13 hjw8; omega
      rw [e] at hI
      have hR := hR' trivial
      have hM := hM'' trivial
      refine endB_ok hp F hk hsp (jw := jw) (o := o) (by regs_ok hR) (by mid_ok hM) hI ho1 ho8 hso ?_ ?_ ?_ ?_ ?_
      · tnorm; omega
      · tnorm; exact h8o
      · tnorm; intro t ht; rw [hP t ht]; exact bat_eq (by omega)
      · tnorm; omega
      · tnorm; exact h6
    · have hc' := BitVec.lt_def.1 hc
      rw [h30] at hc'
      clear hc
      have hR := hR' trivial
      have hM := hM'' trivial
      refine loopH_ok hp F hk hsp (jw := jw) (o := o) (nt := nt) ho1 ho8 hso jw _ _ ⟨by regs_ok hR,
        by mid_ok hM, hI, ?_, ?_, ?_, hnt, ?_, ?_, ?_, ?_, ?_, by omega, le_rfl, by simp⟩
      · tnorm; exact h29'
      · tnorm; exact h17
      · tnorm; exact h5
      · tnorm; exact hP
      · tnorm; exact h30
      · tnorm; exact h8o
      · tnorm; exact s2
      · tnorm; exact h6
  · rv_symTH hp stop [279] with [hx2]
    refine slot_load (r .x2) hp (by body_at) (by tnorm) hW (by omega) (by omega) (by omega) ?_
    rv_symTH hp stop [90, 288] through [82]
    · have hc' := BitVec.lt_def.1 hc
      rw [h30] at hc'
      clear hc
      have hR := hR' trivial
      have hM := hM'' trivial
      refine loopH_ok hp F hk hsp (jw := jw) (o := o) (nt := nt) ho1 ho8 hso jw _ _ ⟨by regs_ok hR,
        by mid_ok hM, hI, ?_, ?_, ?_, hnt, ?_, ?_, ?_, ?_, ?_, by omega, le_rfl, by simp⟩
      · tnorm; exact h29'
      · tnorm; exact h17
      · tnorm; exact h5
      · tnorm; exact hP
      · tnorm; exact h30
      · tnorm; exact h8o
      · tnorm; exact s2
      · tnorm; exact h6
    · have hc' := BitVec.le_def.1 hc
      rw [h30] at hc'
      clear hc
      have e : jw = jw % 8 + 8 := by clear * - hc' h13 hjw8; omega
      rw [e] at hI
      have hR := hR' trivial
      have hM := hM'' trivial
      refine endB_ok hp F hk hsp (jw := jw) (o := o) (by regs_ok hR) (by mid_ok hM) hI ho1 ho8 hso ?_ ?_ ?_ ?_ ?_
      · tnorm; omega
      · tnorm; exact h8o
      · tnorm; intro t ht; rw [hP t ht]; exact bat_eq (by omega)
      · tnorm; omega
      · tnorm; exact h6

/-- The last byte of `load_aligned_partial`, at `x28 = o - 1`. -/
theorem lastByteB_ok (hp : p[i]? = some (tmpl L)) (F : FxB env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {jw o nt : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r) (hM : Mid regs r jw)
    (hI : BInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M jw)
    (ho1 : 0 < o) (ho8 : o < 8) (hso : ((regs .x11).toNat + jw) % 8 = o)
    (h7 : (r .x7).toNat = (regs .x10).toNat + jw % 8) (h6 : (r .x6).toNat = o)
    (h11 : (r .x11).toNat = (regs .x11).toNat) (h12 : (r .x12).toNat = (regs .x12).toNat)
    (h17 : (r .x17).toNat = (regs .x10).toNat + jw + nt) (h5 : r .x5 = 0#64 - BitVec.ofNat 64 nt) (hnt : nt < 8)
    (hn : jw + nt = (regs .x12).toNat) (h29 : (r .x29).toNat + o = (regs .x11).toNat + jw)
    (h28 : (r .x28).toNat + 1 = o)
    (hS : ∀ t, t < o - 1 → bat M (top.toNat - 16 + t) = bat m ((regs .x11).toNat + jw - o + t)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 268, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1.1
  have hx2 := hR.2.1
  have hs16 := slot_addr hx2 (by omega)
  have hb1 : Width.b1.bytes = 1 := rfl
  have hjn := hM.2.2.2.2.2.2
  have hjw8 := hM.2.2.2.2.2.1
  have hor : r .x2 ||| r .x28 = r .x2 + r .x28 := or_eq_add (by rw [hs16]; omega) (by omega)
  have hXn : (r .x2 + r .x28).toNat = top.toNat - 16 + (o - 1) := by rw [BitVec.toNat_add, hs16]; omega
  have hY : (r .x29 + r .x28).toNat = (regs .x11).toNat + jw - o + (o - 1) := by rw [BitVec.toNat_add]; omega
  obtain ⟨hI', hS'⟩ := bslot_copy_from (w := .b1) (lo := 0) (i := o - 1) (B := (regs .x11).toNat + jw - o)
    (X := r .x2 + r .x28) (v := Tactic.loadVal .b1 M (r .x29 + r .x28)) hI F.toCopyFx (fun t _ ht => hS t ht) hXn
    (by rw [hXn]; exact Nat.mod_one _) (by rw [hb1]; omega) (fun u hu => by
      have := extractByte_load (M := M) (x := r .x29 + r .x28) (u := u) false (Nat.mod_one _) hu
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      rw [this, hY]
      have hu0 : u = 0 := by rw [hb1] at hu; omega
      subst hu0
      exact (F.read hI hjn (by omega) (by omega)).trans (bat_eq (by omega)))
  have hR' : True → Regs ret top regs r := fun _ => hR
  have hM'' : True → Mid regs r jw := fun _ => hM
  clear hR hM
  rv_symTH hp stop [277] with [hx2]
  refine slot_store (r .x2 + r .x28) (Tactic.loadVal .b1 M (r .x29 + r .x28)) hp (by body_at)
    (by tnorm; exact hor) (by rfl) hW hcode (by omega) (by rw [hXn, hb1]; omega) (by rw [hXn]; exact Nat.mod_one _) ?_
  have hR := hR' trivial
  have hM := hM'' trivial
  refine prevB_ok hp F hk hsp (jw := jw) (o := o) (nt := nt) (by regs_ok hR) (by mid_ok hM) hI' ho1 ho8 hso
    ?_ ?_ ?_ ?_ ?_ ?_ hnt hn ?_ (fun t ht => hS' t (Nat.zero_le _) (by rw [hb1]; omega)) (.inr rfl)
  all_goals tnorm
  exacts [h7, h6, h11, h12, h17, h5, h29]

/-- `load_aligned_partial` at its last chunk, at either of its two copies: a byte if `o` is odd, the bytes below
`o`'s low bit copied. -/
theorem bit0B_ok (hp : p[i]? = some (tmpl L)) (F : FxB env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {jw o nt : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r) (hM : Mid regs r jw)
    (hI : BInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M jw)
    (ho1 : 0 < o) (ho8 : o < 8) (hso : ((regs .x11).toNat + jw) % 8 = o)
    (h7 : (r .x7).toNat = (regs .x10).toNat + jw % 8) (h6 : (r .x6).toNat = o)
    (h11 : (r .x11).toNat = (regs .x11).toNat) (h12 : (r .x12).toNat = (regs .x12).toNat)
    (h17 : (r .x17).toNat = (regs .x10).toNat + jw + nt) (h5 : r .x5 = 0#64 - BitVec.ofNat 64 nt) (hnt : nt < 8)
    (hn : jw + nt = (regs .x12).toNat) (h29 : (r .x29).toNat + o = (regs .x11).toNat + jw)
    (h28 : (r .x28).toNat = o / 2 * 2)
    (hS : ∀ t, t < o / 2 * 2 → bat M (top.toNat - 16 + t) = bat m ((regs .x11).toNat + jw - o + t)) {pc : Nat}
    (hpc : pc = 70 ∨ pc = 264) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩ := by
  have hx2 := hR.2.1
  have h14 := hM.2.1
  rcases hpc with rfl | rfl <;> rv_symTH hp stop [74, 268] with [hx2]
  all_goals first
    | (have := (and1_zero _).1 hc
       refine prevB_ok hp F hk hsp (jw := jw) (o := o) (nt := nt) (by regs_ok hR) (by mid_ok hM) hI ho1 ho8 hso
         ?_ ?_ ?_ ?_ ?_ ?_ hnt hn ?_ (fun t ht => hS t (by omega)) (.inl rfl)
       all_goals tnorm
       exacts [h7, h6, h11, h12, h17, h5, h29])
    | (have : ¬ (r .x14).toNat % 2 = 0 := mt (and1_zero _).2 hc
       refine lastByteB_ok hp F hk hsp (jw := jw) (o := o) (nt := nt) (by regs_ok hR) (by mid_ok hM) hI ho1 ho8
         hso ?_ ?_ ?_ ?_ ?_ ?_ hnt hn ?_ ?_ (fun t ht => hS t (by omega))
       all_goals tnorm
       exacts [h7, h6, h11, h12, h17, h5, h29, by omega])

/-- `load_aligned_partial`'s halfword, at its store: the two bytes after the `c` copied (`c` four if `o` is at least
4), then the byte or not. -/
theorem halfStB_ok (hp : p[i]? = some (tmpl L)) (F : FxB env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {jw o nt c : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r) (hM : Mid regs r jw)
    (hI : BInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M jw)
    (ho1 : 0 < o) (ho8 : o < 8) (hso : ((regs .x11).toNat + jw) % 8 = o)
    (h7 : (r .x7).toNat = (regs .x10).toNat + jw % 8) (h6 : (r .x6).toNat = o)
    (h11 : (r .x11).toNat = (regs .x11).toNat) (h12 : (r .x12).toNat = (regs .x12).toNat)
    (h17 : (r .x17).toNat = (regs .x10).toNat + jw + nt) (h5 : r .x5 = 0#64 - BitVec.ofNat 64 nt) (hnt : nt < 8)
    (hn : jw + nt = (regs .x12).toNat) (h29 : (r .x29).toNat + o = (regs .x11).toNat + jw)
    (h28 : (r .x28).toNat = c) (h31 : (r .x31).toNat = top.toNat - 16 + c)
    (hv : ∀ u, u < 2 → extractByte (r .x30) u = bat m ((regs .x11).toNat + jw - o + c + u))
    (hS : ∀ t, t < c → bat M (top.toNat - 16 + t) = bat m ((regs .x11).toNat + jw - o + t))
    (hc4 : c = o / 4 * 4) (hb1 : o % 4 / 2 = 1) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 261, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1.1
  have hx2 := hR.2.1
  have hb2 : Width.b2.bytes = 2 := rfl
  obtain ⟨hI', hS'⟩ := bslot_copy_from (w := .b2) (lo := 0) (i := c) (B := (regs .x11).toNat + jw - o)
    (X := r .x31) (v := r .x30) hI F.toCopyFx (fun t _ ht => hS t ht) h31 (by rw [h31, hb2]; omega)
    (by rw [hb2]; omega) hv
  refine slot_store (r .x31) (r .x30) hp (by body_at) (by tnorm) (by rfl) hW hcode
    (by omega) (by rw [h31, hb2]; omega) (by rw [h31, hb2]; omega) ?_
  have hX28 := toNat_sext4_add (k := 2) h28 (by omega)
  rv_symTH hp stop [264] with [hx2]
  refine bit0B_ok hp F hk hsp (jw := jw) (o := o) (nt := nt) (by regs_ok hR) (by mid_ok hM) hI' ho1 ho8 hso
    ?_ ?_ ?_ ?_ ?_ ?_ hnt hn ?_ ?_ (fun t ht => hS' t (Nat.zero_le _) (by rw [hb2]; omega)) (.inr rfl)
  all_goals first | (tnorm; assumption) | (tnorm; rw [hX28]; omega)

/-- `load_aligned_partial`'s halfword: `x28 = c` bytes copied, `o`'s bit 1 set. -/
theorem halfMB_ok (hp : p[i]? = some (tmpl L)) (F : FxB env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {jw o nt c : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r) (hM : Mid regs r jw)
    (hI : BInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M jw)
    (ho1 : 0 < o) (ho8 : o < 8) (hso : ((regs .x11).toNat + jw) % 8 = o)
    (h7 : (r .x7).toNat = (regs .x10).toNat + jw % 8) (h6 : (r .x6).toNat = o)
    (h11 : (r .x11).toNat = (regs .x11).toNat) (h12 : (r .x12).toNat = (regs .x12).toNat)
    (h17 : (r .x17).toNat = (regs .x10).toNat + jw + nt) (h5 : r .x5 = 0#64 - BitVec.ofNat 64 nt) (hnt : nt < 8)
    (hn : jw + nt = (regs .x12).toNat) (h29 : (r .x29).toNat + o = (regs .x11).toNat + jw)
    (h28 : (r .x28).toNat = c)
    (hS : ∀ t, t < c → bat M (top.toNat - 16 + t) = bat m ((regs .x11).toNat + jw - o + t))
    (hc4 : c = o / 4 * 4) (hb1 : o % 4 / 2 = 1) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 252, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1.1
  have hx2 := hR.2.1
  have hs16 := slot_addr hx2 (by omega)
  have hjn := hM.2.2.2.2.2.2
  have hjw8 := hM.2.2.2.2.2.1
  have hY : (r .x29 + r .x28).toNat = (regs .x11).toNat + jw - o + c := by
    rw [BitVec.toNat_add]; omega
  have hR' : True → Regs ret top regs r := fun _ => hR
  have hM'' : True → Mid regs r jw := fun _ => hM
  clear hR hM
  rv_symTH hp stop [261] with [hx2]
  have hR := hR' trivial
  have hM := hM'' trivial
  refine halfStB_ok hp F hk hsp (jw := jw) (o := o) (nt := nt) (c := c) (by regs_ok hR) (by mid_ok hM) hI ho1 ho8
    hso ?_ ?_ ?_ ?_ ?_ ?_ hnt hn ?_ ?_ ?_ ?_ hS hc4 hb1
  any_goals (tnorm; assumption)
  · tnorm; rw [toNat_or_low (by rw [hs16]; omega) (by omega), hs16]; omega
  · have hpar : ((regs .x11).toNat + jw - o + c) % 2 = 0 := by omega
    intro u hu
    tnorm
    rw [extractByte_lh hY hpar hu]
    exact (F.read hI hjn (by omega) (by omega)).trans (bat_eq (by omega))

/-- `load_aligned_partial`'s word, `o` at least 4: the first four of the source's `o` bytes, at its store. -/
theorem wordMB_ok (hp : p[i]? = some (tmpl L)) (F : FxB env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {jw o nt : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r) (hM : Mid regs r jw)
    (hI : BInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M jw)
    (ho1 : 0 < o) (ho8 : o < 8) (hso : ((regs .x11).toNat + jw) % 8 = o) (ho4 : 4 ≤ o)
    (h7 : (r .x7).toNat = (regs .x10).toNat + jw % 8) (h6 : (r .x6).toNat = o)
    (h11 : (r .x11).toNat = (regs .x11).toNat) (h12 : (r .x12).toNat = (regs .x12).toNat)
    (h17 : (r .x17).toNat = (regs .x10).toNat + jw + nt) (h5 : r .x5 = 0#64 - BitVec.ofNat 64 nt) (hnt : nt < 8)
    (hn : jw + nt = (regs .x12).toNat) (h29 : (r .x29).toNat + o = (regs .x11).toNat + jw) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 242, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1.1
  have hx2 := hR.2.1
  have hs16 := slot_addr hx2 (by omega)
  have hjn := hM.2.2.2.2.2.2
  have hjw8 := hM.2.2.2.2.2.1
  have h14 := hM.2.1
  have hb4 : Width.b4.bytes = 4 := rfl
  obtain ⟨hI', hS'⟩ := bslot_copy_from (w := .b4) (lo := 0) (i := 0) (B := (regs .x11).toNat + jw - o)
    (X := r .x2) (v := (UnOp.sext .b4).eval (Tactic.loadVal .b4 M (r .x29))) hI F.toCopyFx
    (fun t _ ht => absurd ht (Nat.not_lt_zero _)) (by rw [hs16]; rfl) (by rw [hs16, hb4]; omega)
    (by rw [hb4]; omega) (fun u hu => by
      have := extractByte_load (M := M) (x := r .x29) (u := u) (w := .b4) true (by rw [hb4]; omega) hu
      simp only [↓reduceIte] at this
      rw [hb4] at hu
      rw [this]
      exact (F.read hI hjn (by omega) (by omega)).trans (bat_eq (by omega)))
  have hR' : True → Regs ret top regs r := fun _ => hR
  have hM'' : True → Mid regs r jw := fun _ => hM
  clear hR hM
  rv_symTH hp stop [245] with [hx2]
  refine slot_store (r .x2) ((UnOp.sext .b4).eval (Tactic.loadVal .b4 M (r .x29))) hp (by body_at)
    (by tnorm) (by rfl) hW hcode (by omega) (by rw [hs16, hb4]; omega) (by rw [hs16, hb4]; omega) ?_
  rv_symTH hp stop [70, 252] with [hx2]
  all_goals have hR := hR' trivial
  all_goals have hM := hM'' trivial
  all_goals first
    | (have ho2 := (and2_zero _).1 hc
       refine bit0B_ok hp F hk hsp (jw := jw) (o := o) (nt := nt) (by regs_ok hR) (by mid_ok hM) hI' ho1 ho8 hso
         ?_ ?_ ?_ ?_ ?_ ?_ hnt hn ?_ ?_ (fun t ht => hS' t (Nat.zero_le _) (by rw [hb4]; omega)) (.inl rfl)
       all_goals first | (tnorm; assumption) | tlit)
    | (have ho2 : ¬ (r .x14).toNat % 4 < 2 := mt (and2_zero _).2 hc
       refine halfMB_ok hp F hk hsp (jw := jw) (o := o) (nt := nt) (c := 4) (by regs_ok hR) (by mid_ok hM) hI' ho1
         ho8 hso ?_ ?_ ?_ ?_ ?_ ?_ hnt hn ?_ ?_ (fun t ht => hS' t (Nat.zero_le _) (by rw [hb4]; omega))
         (by omega) (by omega)
       all_goals (tnorm; assumption))

/-- `load_aligned_partial`: the source's `o` bytes up to its `jw`-th into the scratch doubleword, a word, a halfword
and a byte as `o`'s bits say. -/
theorem misB_ok (hp : p[i]? = some (tmpl L)) (F : FxB env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {jw o nt : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r) (hM : Mid regs r jw)
    (hI : BInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M jw)
    (ho1 : 0 < o) (ho8 : o < 8) (hso : ((regs .x11).toNat + jw) % 8 = o)
    (h7 : (r .x7).toNat = (regs .x10).toNat + jw % 8) (h6 : (r .x6).toNat = o)
    (h11 : (r .x11).toNat = (regs .x11).toNat) (h12 : (r .x12).toNat = (regs .x12).toNat)
    (h17 : (r .x17).toNat = (regs .x10).toNat + jw + nt) (h5 : r .x5 = 0#64 - BitVec.ofNat 64 nt) (hnt : nt < 8)
    (hn : jw + nt = (regs .x12).toNat) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 56, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1.1
  have hx2 := hR.2.1
  have hs16 := slot_addr hx2 (by omega)
  have hjn := hM.2.2.2.2.2.2
  have hjw8 := hM.2.2.2.2.2.1
  have h14 := hM.2.1
  have hb8 : Width.b8.bytes = 8 := rfl
  have hY : (r .x14 - r .x6).toNat = (regs .x11).toNat + jw - o := by rw [BitVec.toNat_sub]; omega
  have hI1 := hI.slot (w := .b8) (x := r .x2) (v := 0#64) F.toCopyFx (by omega) (by rw [hb8]; omega)
    (by rw [hs16]; show _ % 8 = 0; omega)
  have hR' : True → Regs ret top regs r := fun _ => hR
  have hM'' : True → Mid regs r jw := fun _ => hM
  clear hR hM
  rv_symTH hp stop [63] with [hx2]
  refine slot_store (r .x2) 0#64 hp (by body_at) (by tnorm) (by rfl) hW hcode (by omega)
    (by rw [hs16]; show _ + 8 ≤ _; omega) (by rw [hs16]; show _ % 8 = 0; omega) ?_
  rv_symTH hp stop [70, 242, 252] with [hx2]
  all_goals have hR := hR' trivial
  all_goals have hM := hM'' trivial
  all_goals first
    -- `o` at least 4: the word
    | (have ho4 : 4 ≤ o := by have := BitVec.le_def.1 hc; rw [h6] at this; exact this
       refine wordMB_ok hp F hk hsp (jw := jw) (o := o) (nt := nt) (by regs_ok hR) (by mid_ok hM) hI1 ho1 ho8 hso
         ho4 ?_ ?_ ?_ ?_ ?_ ?_ hnt hn ?_
       all_goals first | (tnorm; assumption) | (tnorm; rw [hY]; omega))
    -- `o` below 4 with its bit 1: the halfword
    | (have ho4 : o < 4 := by have := BitVec.lt_def.1 hc_1; rw [h6] at this; exact this
       have ho2 : ¬ (r .x14).toNat % 4 < 2 := mt (and2_zero _).2 hc
       refine halfMB_ok hp F hk hsp (jw := jw) (o := o) (nt := nt) (c := 0) (by regs_ok hR) (by mid_ok hM) hI1 ho1
         ho8 hso ?_ ?_ ?_ ?_ ?_ ?_ hnt hn ?_ ?_ (fun t ht => absurd ht (Nat.not_lt_zero _)) (by omega) (by omega)
       all_goals first | (tnorm; assumption) | (tnorm; rw [hY]; omega) | (tnorm; rfl))
    -- `o` one: the byte alone
    | (have ho4 : o < 4 := by have := BitVec.lt_def.1 hc_1; rw [h6] at this; exact this
       have ho2 := (and2_zero _).1 hc
       refine bit0B_ok hp F hk hsp (jw := jw) (o := o) (nt := nt) (by regs_ok hR) (by mid_ok hM) hI1 ho1 ho8 hso
         ?_ ?_ ?_ ?_ ?_ ?_ hnt hn ?_ ?_ (fun t ht => absurd ht (by omega)) (.inl rfl)
       all_goals first | (tnorm; assumption) | (tnorm; rw [hY]; omega) | tlit)

end Rv64mc.ProofF.Mem.Memmove
