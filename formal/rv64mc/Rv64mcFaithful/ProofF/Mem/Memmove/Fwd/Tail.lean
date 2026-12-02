/-
  Rv64mcFaithful.ProofF.Mem.Memmove.Fwd.Tail

  `memmove`'s forward copy after its doublewords' loops: the last bytes one at a time (`loopD_ok`, from the loop's
  head at program counter 480, and `tail_ok`, from 472), the aligned doublewords' loop (`loopC_ok`, at 230), and the
  last doubleword of a misaligned source (`partial_ok`, at 430): the first `o` bytes of the last source doubleword
  read into the scratch doubleword as a word, a halfword and a byte as `o`'s bits say (`load_aligned_partial`,
  `bit0_ok`, `lastByte_ok`), then reassembled with the previous one (`lastWord_ok`). The legacy proof's parts
  (`Proof/Runtime/MemmoveFwdT.lean`) at the faithful template's program counters, over `Defs.lean`'s invariants.

  ## Main definitions

  * `DInv`, `CInv`

  ## Main results

  * `loopD_ok`, `tail_ok`, `loopC_ok`, `lastWord_ok`, `lastByte_ok`, `bit0_ok`, `partial_ok`
-/

import Rv64mcFaithful.ProofF.Mem.Memmove.Defs

namespace Rv64mc.ProofF.Mem.Memmove

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.ProofF.Shared
open Rv64mc.Proof.Runtime.CopyT (bat extractByte_getMem extractByte_shr_or_shl extractByte_load shamt or_eq_add
  and1_zero and2_zero and4_zero ofNat_toNat')
open Rv64mc.Proof.Runtime.MoveT (Regs Regs.upd toNat_dec extractByte_zext_getByte slot_addr)
open scoped Rv64mc.Proof.Runtime.MoveT
open Rv64mc.GenF.CompilerBuiltins.Mem.Memmove (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState}

/-- The last bytes' loop at its head: `c` left, `x13` and `x11` the next byte of each range. -/
def DInv (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (c : Nat) (r : Reg → Word)
    (M : MachineState) : Prop :=
  Regs ret top regs r ∧
    FInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M ((regs .x12).toNat - c) ∧
    (r .x13).toNat = (regs .x10).toNat + ((regs .x12).toNat - c) ∧
    (r .x11).toNat = (regs .x11).toNat + ((regs .x12).toNat - c) ∧ (r .x12).toNat = c ∧ 0 < c ∧
    c ≤ (regs .x12).toNat

/-- The last bytes, one at a time. -/
theorem loopD_ok (hp : p[i]? = some (tmpl L)) (F : FxF env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) :
    ∀ c r M, DInv env ret top regs m c r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 480, ret, top⟩ :: rest, r, M⟩ := by
  refine Total.loop (I := rvIsa) (DInv env ret top regs m) fun c r M ⟨hR, hI, h13, h11, h12, hc0, hcn⟩ ih => ?_
  copy_facts F hI.1.1
  have hx13 : r .x13 = BitVec.ofNat 64 ((regs .x10).toNat + ((regs .x12).toNat - c)) := by
    rw [← h13, ofNat_toNat']
  have hv : extractByte ((M.getByte (r .x11)).zeroExtend 64) 0 =
      bat m ((regs .x11).toNat + ((regs .x12).toNat - c)) := by
    rw [extractByte_zext_getByte, h11]; exact F.read hI (by omega) (by omega)
  have hI' := hI.byte F.toCopyFx (x := r .x13) (by omega) (by omega) hv
  have h12' := toNat_dec (a := r .x12) (by omega)
  rv_symTH hp stop [492]
  · refine ih (c - 1) _ _ (by omega) ⟨by regs_ok hR, ?_, ?_, ?_, ?_, ?_, by omega⟩
    · rw [show (regs .x12).toNat - (c - 1) = (regs .x12).toNat - c + 1 by omega]; exact hI'
    · tnorm; rw [toNat_add_ofNat (by omega)]; omega
    · tnorm; rw [toNat_add_ofNat (by omega)]; omega
    · tnorm; omega
    · have : (r .x12 + 0xffffffffffffffff#64).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
      omega
  · have : (r .x12 + 0xffffffffffffffff#64).toNat = 0 := by rw [hc]; rfl
    refine ret_ok hp F.toCopyFx hk hsp (by regs_ok hR) ?_
    rw [show (regs .x12).toNat - c + 1 = (regs .x12).toNat by omega] at hI'; exact hI'

/-- After the doublewords: `j` bytes copied, `x13` the next byte of the destination, `x11 + x15` of the source, and
    `x12 % 8` bytes left. -/
theorem tail_ok (hp : p[i]? = some (tmpl L)) (F : FxF env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j : Nat} {r : Reg → Word} {M : MachineState}
    (hR : Regs ret top regs r) (hI : FInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M j)
    (h13 : (r .x13).toNat = (regs .x10).toNat + j) (h11 : (r .x11).toNat + (r .x15).toNat = (regs .x11).toNat + j)
    (h12 : (r .x12).toNat % 8 = (regs .x12).toNat - j) (hj : j ≤ (regs .x12).toNat) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 472, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1.1
  have h7 := Proof.Runtime.Alloc.and7 (r .x12)
  have h11' : (r .x11 + r .x15).toNat = (regs .x11).toNat + j := by rw [BitVec.toNat_add]; omega
  have h14 : (r .x13 + (r .x12 &&& 7#64)).toNat = (regs .x10).toNat + (regs .x12).toNat := by
    rw [BitVec.toNat_add, h7]; omega
  rv_symTH hp stop [480, 492]
  · have hc' := BitVec.le_def.1 hc
    rw [h14, h13] at hc'
    refine ret_ok hp F.toCopyFx hk hsp (by regs_ok hR) ?_
    rw [show j = (regs .x12).toNat by omega] at hI; exact hI
  · have hc' := BitVec.lt_def.1 hc
    rw [h14, h13] at hc'
    refine loopD_ok hp F hk hsp ((regs .x12).toNat - j) _ _ ⟨by regs_ok hR, ?_, ?_, ?_, ?_, by omega, by omega⟩
    · rw [show (regs .x12).toNat - ((regs .x12).toNat - j) = j by omega]; exact hI
    · tnorm; omega
    · tnorm; omega
    · tnorm; omega

/-- The aligned doublewords' loop at its head, `k` bytes of them left: `x14` and `x16` the next doubleword of each
    range, both 8-byte aligned, `j` bytes copied. -/
def CInv (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (r : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ j, Regs ret top regs r ∧ FInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M j ∧
    (r .x14).toNat = (regs .x10).toNat + j ∧ (r .x16).toNat = (regs .x11).toNat + j ∧
    (r .x13).toNat = (regs .x10).toNat + j + k ∧ k % 8 = 0 ∧ 0 < k ∧ (r .x14).toNat % 8 = 0 ∧
    (r .x16).toNat % 8 = 0 ∧ (r .x11).toNat + (r .x15).toNat = (regs .x11).toNat + j + k ∧
    (r .x12).toNat % 8 = (regs .x12).toNat - (j + k) ∧ j + k ≤ (regs .x12).toNat

/-- The doublewords, the source as aligned as the destination. -/
theorem loopC_ok (hp : p[i]? = some (tmpl L)) (F : FxF env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) :
    ∀ k r M, CInv env ret top regs m k r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 230, ret, top⟩ :: rest, r, M⟩ := by
  refine Total.loop (I := rvIsa) (CInv env ret top regs m)
    fun k r M ⟨j, hR, hI, h14, h16, h13, hk8, hk0, ha14, ha16, h11, h12, hjk⟩ ih => ?_
  copy_facts F hI.1.1
  have hv : ∀ t, t < 8 → extractByte (M.getMem (r .x16)) t = bat m ((regs .x11).toNat + j + t) := by
    intro t ht
    rw [extractByte_getMem ha16 ht, h16]; exact F.read hI (by omega) (by omega)
  have hI' := hI.word F.toCopyFx (x := r .x14) h14 ha14 (by omega) hv
  have h14' : (r .x14 + 8#64).toNat = (r .x14).toNat + 8 := toNat_add_ofNat (by omega)
  have h16' : (r .x16 + 8#64).toNat = (r .x16).toNat + 8 := toNat_add_ofNat (by omega)
  rv_symTH hp stop [472]
  · have hc' := BitVec.lt_def.1 hc
    rw [h14', h14, h13] at hc'
    refine ih (k - 8) _ _ (by omega) ⟨j + 8, by regs_ok hR, hI', ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_,
      by omega⟩ <;> tnorm <;> omega
  · have hc' := BitVec.le_def.1 hc
    rw [h14', h14, h13] at hc'
    refine tail_ok hp F hk hsp (j := j + 8) (by regs_ok hR) hI' ?_ ?_ ?_ (by omega) <;> tnorm <;> omega

/-- The last doubleword of a misaligned source: `x5` holds the bytes from `o` on of the previous source doubleword, the
    stack slot the first `o` bytes of the next. -/
theorem lastWord_ok (hp : p[i]? = some (tmpl L)) (F : FxF env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j o : Nat} {r : Reg → Word} {M : MachineState}
    (hR : Regs ret top regs r) (hI : FInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M j)
    (ho1 : 0 < o) (ho8 : o < 8) (h14 : (r .x14).toNat = (regs .x10).toNat + j) (ha14 : (r .x14).toNat % 8 = 0)
    (h13 : (r .x13).toNat = (regs .x10).toNat + j + 8) (hj : j + 8 ≤ (regs .x12).toNat)
    (hoj : o ≤ (regs .x11).toNat + j)
    (h5 : ∀ t, o ≤ t → t < 8 → extractByte (r .x5) t = bat m ((regs .x11).toNat + j - o + t))
    (hS : ∀ t, t < o → bat M (top.toNat - 16 + t) = bat m ((regs .x11).toNat + j + 8 - o + t))
    (h17 : (r .x17).toNat = 8 * o) (h11 : (r .x11).toNat + (r .x15).toNat = (regs .x11).toNat + j + 8)
    (h12 : (r .x12).toNat % 8 = (regs .x12).toNat - (j + 8)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 458, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1.1
  have hx2 := hR.2.1
  have hs8 := slot_addr hx2 (by omega)
  obtain ⟨s1, s2⟩ := shamt h17 ho1 ho8
  have hv : ∀ t, t < 8 → extractByte (M.getMem (r .x2) <<< (0#64 - r .x17 &&& 56#64 &&& 63#64).toNat |||
      r .x5 >>> (r .x17 &&& 63#64).toNat) t = bat m ((regs .x11).toNat + j + t) := by
    intro t ht
    rw [s1, s2, BitVec.or_comm, extractByte_shr_or_shl _ _ o t ho1 ho8 ht]
    split
    · rw [h5 _ (by omega) (by omega)]; congr 1; omega
    · rw [extractByte_getMem (by rw [hs8]; omega) (by omega), hs8, hS _ (by omega)]; congr 1; omega
  have hI' := hI.word F.toCopyFx h14 ha14 hj hv
  rv_symTH hp stop [472] with [hx2]
  refine tail_ok hp F hk hsp (j := j + 8) (by regs_ok hR) hI' ?_ ?_ ?_ hj <;> tnorm <;> omega

/-- The last byte of `load_aligned_partial`, at `x7 = o - 1`. -/
theorem lastByte_ok (hp : p[i]? = some (tmpl L)) (F : FxF env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j o : Nat} {r : Reg → Word} {M : MachineState}
    (hR : Regs ret top regs r) (hI : FInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M j)
    (ho1 : 0 < o) (ho8 : o < 8) (h14 : (r .x14).toNat = (regs .x10).toNat + j) (ha14 : (r .x14).toNat % 8 = 0)
    (h13 : (r .x13).toNat = (regs .x10).toNat + j + 8) (hj : j + 8 ≤ (regs .x12).toNat)
    (hoj : o ≤ (regs .x11).toNat + j)
    (h5 : ∀ t, o ≤ t → t < 8 → extractByte (r .x5) t = bat m ((regs .x11).toNat + j - o + t))
    (h17 : (r .x17).toNat = 8 * o) (h11 : (r .x11).toNat + (r .x15).toNat = (regs .x11).toNat + j + 8)
    (h12 : (r .x12).toNat % 8 = (regs .x12).toNat - (j + 8))
    (h6 : (r .x6).toNat + o = (regs .x11).toNat + j + 8) (h7 : (r .x7).toNat + 1 = o)
    (hS : ∀ t, t < o - 1 → bat M (top.toNat - 16 + t) = bat m ((r .x6).toNat + t)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 448, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1.1
  have hx2 := hR.2.1
  have hs8 := slot_addr hx2 (by omega)
  have hor : r .x2 ||| r .x7 = r .x2 + r .x7 := or_eq_add (by rw [hs8]; omega) (by omega)
  have hXn : (r .x2 + r .x7).toNat = top.toNat - 16 + (o - 1) := by rw [BitVec.toNat_add, hs8]; omega
  have hY : (r .x6 + r .x7).toNat = (r .x6).toNat + (o - 1) := by rw [BitVec.toNat_add]; omega
  have hdn := F.dn
  obtain ⟨hI', hS'⟩ := fslot_copy (w := .b1) (X := r .x2 + r .x7)
    (v := Tactic.loadVal .b1 M (r .x6 + r .x7)) hI F.toCopyFx (by omega) hS
    hXn (Nat.mod_one _) (by show _ + 1 ≤ 8; omega)
    (fun u hu => by
      have hb1 : Width.b1.bytes = 1 := rfl
      rw [show Tactic.loadVal .b1 M (r .x6 + r .x7) = if false then (UnOp.sext .b1).eval
        (Tactic.loadVal .b1 M (r .x6 + r .x7)) else Tactic.loadVal .b1 M (r .x6 + r .x7) from rfl,
        extractByte_load false (Nat.mod_one _) hu, hY]
      exact F.read hI (by omega) (by omega))
  rv_symTH hp stop [457] with [hx2]
  refine slot_store (r .x2 + r .x7) (Tactic.loadVal .b1 M (r .x6 + r .x7)) hp (by body_at)
    (by tnorm; exact hor) (by tnorm; rfl) hW hcode (by omega) (by rw [hXn]; show _ + 1 ≤ _; omega)
    (by rw [hXn]; exact Nat.mod_one _) ?_
  · refine lastWord_ok hp F hk hsp (j := j) (o := o) (by regs_ok hR) hI' ho1 ho8 ?_ ?_ ?_ hj hoj ?_ ?_ ?_ ?_ ?_
    any_goals (tnorm; assumption)
    intro t ht
    have hb1 : Width.b1.bytes = 1 := rfl
    exact (hS' t (by omega)).trans (by congr 1; omega)

/-- `load_aligned_partial` at its last chunk: a byte if `o` is odd, the bytes below `o`'s low bit copied. -/
theorem bit0_ok (hp : p[i]? = some (tmpl L)) (F : FxF env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j o : Nat} {r : Reg → Word} {M : MachineState}
    (hR : Regs ret top regs r) (hI : FInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M j)
    (ho1 : 0 < o) (ho8 : o < 8) (h14 : (r .x14).toNat = (regs .x10).toNat + j) (ha14 : (r .x14).toNat % 8 = 0)
    (h13 : (r .x13).toNat = (regs .x10).toNat + j + 8) (hj : j + 8 ≤ (regs .x12).toNat)
    (hoj : o ≤ (regs .x11).toNat + j)
    (h5 : ∀ t, o ≤ t → t < 8 → extractByte (r .x5) t = bat m ((regs .x11).toNat + j - o + t))
    (h17 : (r .x17).toNat = 8 * o) (h11 : (r .x11).toNat + (r .x15).toNat = (regs .x11).toNat + j + 8)
    (h12 : (r .x12).toNat % 8 = (regs .x12).toNat - (j + 8)) (h11o : (r .x11).toNat % 8 = o)
    (h6 : (r .x6).toNat + o = (regs .x11).toNat + j + 8) (h7 : (r .x7).toNat = o / 2 * 2)
    (hS : ∀ t, t < o / 2 * 2 → bat M (top.toNat - 16 + t) = bat m ((r .x6).toNat + t)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 444, ret, top⟩ :: rest, r, M⟩ := by
  have hx2 := hR.2.1
  rv_symTH hp stop [448, 458] with [hx2]
  · have := (and1_zero _).1 hc
    refine lastWord_ok hp F hk hsp (j := j) (o := o) (by regs_ok hR) hI ho1 ho8 ?_ ?_ ?_ hj hoj ?_ ?_ ?_ ?_ ?_
    any_goals (tnorm; assumption)
    intro t ht; exact (hS t (by omega)).trans (by congr 1; omega)
  · have : ¬ (r .x11).toNat % 2 = 0 := mt (and1_zero _).2 hc
    refine lastByte_ok hp F hk hsp (j := j) (o := o) (by regs_ok hR) hI ho1 ho8 ?_ ?_ ?_ hj hoj ?_ ?_ ?_ ?_ ?_ ?_ ?_
    any_goals (tnorm; assumption)
    · tnorm; omega
    · intro t ht; tnorm; exact hS t (by omega)

set_option maxHeartbeats 460000 in -- one executor run: the six paths of `load_aligned_partial`
/-- The first `o` bytes of the last source doubleword, into the stack slot: a word, a halfword and a byte as `o`'s
    bits say (`load_aligned_partial`). -/
theorem partial_ok (hp : p[i]? = some (tmpl L)) (F : FxF env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j o : Nat} {r : Reg → Word} {M : MachineState}
    (hR : Regs ret top regs r) (hI : FInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M j)
    (ho1 : 0 < o) (ho8 : o < 8) (h14 : (r .x14).toNat = (regs .x10).toNat + j) (ha14 : (r .x14).toNat % 8 = 0)
    (h13 : (r .x13).toNat = (regs .x10).toNat + j + 8) (hj : j + 8 ≤ (regs .x12).toNat)
    (hoj : o ≤ (regs .x11).toNat + j)
    (h6 : (r .x6).toNat + o = (regs .x11).toNat + j) (ha6 : (r .x6).toNat % 8 = 0)
    (h5 : ∀ t, o ≤ t → t < 8 → extractByte (r .x5) t = bat m ((regs .x11).toNat + j - o + t))
    (h16 : (r .x16).toNat = o) (h17 : (r .x17).toNat = 8 * o) (h11o : (r .x11).toNat % 8 = o)
    (h11 : (r .x11).toNat + (r .x15).toNat = (regs .x11).toNat + j + 8)
    (h12 : (r .x12).toNat % 8 = (regs .x12).toNat - (j + 8)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 430, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1.1
  have hx2 := hR.2.1
  have hs8 := slot_addr hx2 (by omega)
  have h6' : (r .x6 + 8#64).toNat = (r .x6).toNat + 8 := toNat_add_ofNat (by omega)
  have hX0 : r .x2 ||| 0#64 = r .x2 := BitVec.or_zero
  have hX4 : r .x2 ||| 4#64 = BitVec.ofNat 64 (top.toNat - 12) := by
    rw [or_eq_add (by rw [hs8]; omega) (by decide)]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hs8, BitVec.toNat_ofNat]; simp only [BitVec.toNat_ofNat]
    omega
  have h4 : (BitVec.ofNat 64 (top.toNat - 12)).toNat = top.toNat - 12 := by rw [BitVec.toNat_ofNat]; omega
  have hb1 : Width.b1.bytes = 1 := rfl
  have hb2 : Width.b2.bytes = 2 := rfl
  have hb4 : Width.b4.bytes = 4 := rfl
  have hb8 : Width.b8.bytes = 8 := rfl
  have hdn := F.dn
  have src : ∀ M', FInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M' j → ∀ u, u < o →
      bat M' ((r .x6).toNat + 8 + u) = bat m ((r .x6).toNat + 8 + u) := fun M' hI' u hu =>
    F.read hI' (by omega) (by omega)
  have hI1 := FInv.slot hI (w := .b8) (x := r .x2) (v := 0#64) F.toCopyFx (by omega)
    (by omega) (by omega) (by rw [hs8]; show _ % 8 = 0; omega)
  have hS0 : ∀ t, t < 0 → bat (Tactic.storeMem .b8 M (r .x2) 0#64) (top.toNat - 16 + t) =
      bat m ((r .x6).toNat + 8 + t) := fun _ h => absurd h (Nat.not_lt_zero _)
  -- the halfword or the word at the slot's start
  have cp0 := fun (w : Width) (hw : w = .b2 ∨ w = .b4) (hwo : w.bytes ≤ o) =>
    fslot_copy (w := w) (X := r .x2) (i := 0)
      (v := (UnOp.sext w).eval (Tactic.loadVal w (Tactic.storeMem .b8 M (r .x2) 0#64) (r .x6 + 8#64)))
      hI1 F.toCopyFx (by omega) hS0 (by rw [hs8]; rfl)
      (by rcases hw with rfl | rfl <;> (rw [hs8]; show _ % _ = 0; simp only [Width.bytes]; omega))
      (by rcases hw with rfl | rfl <;> decide) (fun u hu => by
        have := extractByte_load (M := Tactic.storeMem .b8 M (r .x2) 0#64) (x := r .x6 + 8#64) (u := u) true
          (by rcases hw with rfl | rfl <;> (rw [h6']; simp only [Width.bytes]; omega)) hu
        simp only [↓reduceIte] at this
        rw [this, h6', src _ hI1 u (by omega)])
  -- the halfword at byte 4, after the word
  have h12' : (r .x6 + 12#64).toNat = (r .x6).toNat + 12 := toNat_add_ofNat (by omega)
  have cp4 := fun {M2 : MachineState} (hI2 : FInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M2 j)
      (hS2 : ∀ t, t < 0 + Width.b4.bytes → bat M2 (top.toNat - 16 + t) = bat m ((r .x6).toNat + 8 + t))
      (ho6 : 6 ≤ o) =>
    fslot_copy (w := .b2) (X := BitVec.ofNat 64 (top.toNat - 12)) (i := 4)
      (v := (UnOp.sext .b2).eval (Tactic.loadVal .b2 M2 (r .x6 + 12#64))) hI2 F.toCopyFx (by omega)
      (fun t ht => hS2 t (by omega)) (by rw [h4]; omega) (by rw [h4, hb2]; omega) (by decide)
      (fun u hu => by
        have := extractByte_load (M := M2) (x := r .x6 + 12#64) (u := u) true (by rw [h12', hb2]; omega) hu
        simp only [↓reduceIte] at this
        rw [this, h12', show (r .x6).toNat + 12 + u = (r .x6).toNat + 8 + (u + 4) by omega,
          src _ hI2 _ (by rw [hb2] at hu; omega)])
  rv_symTH hp stop [444, 448, 458] with [hx2]
  all_goals try rw [hX4]
  all_goals try rw [hX0]
  rv_closeT
  -- `o` is 4 or 5: a word
  · have ho4 : 4 ≤ o := by have := BitVec.le_def.1 hc_1; rw [h16] at this; exact this
    have ho2 := (and2_zero _).1 hc
    obtain ⟨hI2, hS2⟩ := cp0 .b4 (.inr rfl) (by rw [hb4]; omega)
    refine bit0_ok hp F hk hsp (j := j) (o := o) (by regs_ok hR) hI2 ho1 ho8 ?_ ?_ ?_ hj hoj ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    any_goals (tnorm; assumption)
    · tlit
    · tlit
    · intro t ht; tnorm; rw [h6']; exact hS2 t (by omega)
  -- `o` is 7: a word, a halfword, then the last byte
  · have ho4 : 4 ≤ o := by have := BitVec.le_def.1 hc_1; rw [h16] at this; exact this
    have ho2 : ¬ (r .x11).toNat % 4 < 2 := mt (and2_zero _).2 hc_2
    have ho0 : ¬ (r .x11).toNat % 2 = 0 := mt (and1_zero _).2 hc
    obtain ⟨hI2, hS2⟩ := cp0 .b4 (.inr rfl) (by rw [hb4]; omega)
    obtain ⟨hI3, hS3⟩ := cp4 hI2 hS2 (by omega)
    refine lastByte_ok hp F hk hsp (j := j) (o := o) (by regs_ok hR) hI3 ho1 ho8 ?_ ?_ ?_ hj hoj ?_ ?_ ?_ ?_ ?_ ?_ ?_
    any_goals (tnorm; assumption)
    · tlit
    · tlit
    · intro t ht; tnorm; rw [h6']; exact hS3 t (by omega)
  -- `o` is 6: a word and a halfword
  · have ho4 : 4 ≤ o := by have := BitVec.le_def.1 hc_1; rw [h16] at this; exact this
    have ho2 : ¬ (r .x11).toNat % 4 < 2 := mt (and2_zero _).2 hc_2
    have ho0 := (and1_zero _).1 hc
    obtain ⟨hI2, hS2⟩ := cp0 .b4 (.inr rfl) (by rw [hb4]; omega)
    obtain ⟨hI3, hS3⟩ := cp4 hI2 hS2 (by omega)
    refine lastWord_ok hp F hk hsp (j := j) (o := o) (by regs_ok hR) hI3 ho1 ho8 ?_ ?_ ?_ hj hoj ?_ ?_ ?_ ?_ ?_
    any_goals (tnorm; assumption)
    · intro t ht; exact (hS3 t (by omega)).trans (by congr 1; omega)
  -- `o` is 3: a halfword, then the last byte
  · have ho4 : o < 4 := by have := BitVec.lt_def.1 hc_1; rw [h16] at this; exact this
    have ho2 : ¬ (r .x11).toNat % 4 < 2 := mt (and2_zero _).2 hc_2
    have ho0 : ¬ (r .x11).toNat % 2 = 0 := mt (and1_zero _).2 hc
    obtain ⟨hI2, hS2⟩ := cp0 .b2 (.inl rfl) (by rw [hb2]; omega)
    refine lastByte_ok hp F hk hsp (j := j) (o := o) (by regs_ok hR) hI2 ho1 ho8 ?_ ?_ ?_ hj hoj ?_ ?_ ?_ ?_ ?_ ?_ ?_
    any_goals (tnorm; assumption)
    · tlit
    · tlit
    · intro t ht; tnorm; rw [h6']; exact hS2 t (by omega)
  -- `o` is 2: a halfword
  · have ho4 : o < 4 := by have := BitVec.lt_def.1 hc_1; rw [h16] at this; exact this
    have ho2 : ¬ (r .x11).toNat % 4 < 2 := mt (and2_zero _).2 hc_2
    have ho0 := (and1_zero _).1 hc
    obtain ⟨hI2, hS2⟩ := cp0 .b2 (.inl rfl) (by rw [hb2]; omega)
    refine lastWord_ok hp F hk hsp (j := j) (o := o) (by regs_ok hR) hI2 ho1 ho8 ?_ ?_ ?_ hj hoj ?_ ?_ ?_ ?_ ?_
    any_goals (tnorm; assumption)
    · intro t ht; exact (hS2 t (by omega)).trans (by congr 1; omega)
  -- `o` is 1: the byte alone
  · have ho4 : o < 4 := by have := BitVec.lt_def.1 hc_1; rw [h16] at this; exact this
    have ho2 := (and2_zero _).1 hc
    refine bit0_ok hp F hk hsp (j := j) (o := o) (by regs_ok hR) hI1 ho1 ho8 ?_ ?_ ?_ hj hoj ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    any_goals (tnorm; assumption)
    · tlit
    · tlit
    · intro t ht; omega


end Rv64mc.ProofF.Mem.Memmove
