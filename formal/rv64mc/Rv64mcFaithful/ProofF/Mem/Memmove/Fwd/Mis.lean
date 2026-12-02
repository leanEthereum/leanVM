/-
  Rv64mcFaithful.ProofF.Mem.Memmove.Fwd.Mis

  `memmove`'s forward copy of the doublewords of a source misaligned by `o` bytes: `load_aligned_end_partial` reads
  the first source doubleword's bytes from `o` on into the scratch doubleword at `top - 16` (`endPartial_ok`, from
  program counter 160: a byte, a halfword and a word as the bits of `8 - o` say, `byteStore_ok`, `halfStore_ok`,
  `endBit2_ok`, `endWord_ok`), the scratch doubleword is loaded (`prev_ok` at 184, `prevW_ok` at 396, the same code
  twice), and the loop reassembles each destination doubleword from two source doublewords (`loopB_ok`, at its head
  410) until one is left (`Tail.lean`'s `partial_ok`). The legacy proof's parts (`Proof/Runtime/MemmoveFwdT.lean`),
  with the scratch doubleword's stores stepped by `slot_store`.

  ## Main definitions

  * `MInv`

  ## Main results

  * `loopB_ok`, `prev_ok`, `prevW_ok`, `endWord_ok`, `endBit2_ok`, `halfStore_ok`, `byteStore_ok`, `endPartial_ok`
-/

import Rv64mcFaithful.ProofF.Mem.Memmove.Fwd.Tail

namespace Rv64mc.ProofF.Mem.Memmove

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.ProofF.Shared
open Rv64mc.Proof.Runtime.CopyT (bat extractByte_getMem extractByte_shr_or_shl extractByte_load shamt or_eq_add
  and1_zero and2_zero and4_zero toNat_shl3 ofNat_toNat')
open Rv64mc.Proof.Runtime.MoveT (Regs Regs.upd slot_addr extractByte_zext_getByte)
open scoped Rv64mc.Proof.Runtime.MoveT
open Rv64mc.GenF.CompilerBuiltins.Mem.Memmove (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState}

/-- The misaligned doublewords' loop at its head, `k` bytes of the destination's doublewords left, at least two of
them: `x6` the source doubleword `x5` was loaded from, `o` bytes below the next source byte. -/
def MInv (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (o k : Nat) (r : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ j, Regs ret top regs r ∧ FInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M j ∧
    (r .x14).toNat = (regs .x10).toNat + j ∧ (r .x14).toNat % 8 = 0 ∧
    (r .x13).toNat = (regs .x10).toNat + j + k ∧ k % 8 = 0 ∧ 16 ≤ k ∧ j + k ≤ (regs .x12).toNat ∧
    (r .x6).toNat + o = (regs .x11).toNat + j ∧ (r .x6).toNat % 8 = 0 ∧
    (∀ t, o ≤ t → t < 8 → extractByte (r .x5) t = bat m ((r .x6).toNat + t)) ∧
    (r .x17).toNat = 8 * o ∧ (r .x7 &&& 63#64).toNat = 64 - 8 * o ∧ (r .x16).toNat = o ∧
    (r .x11).toNat % 8 = o ∧ (r .x11).toNat + (r .x15).toNat = (regs .x11).toNat + j + k ∧
    (r .x12).toNat % 8 = (regs .x12).toNat - (j + k)

/-- The doublewords of a misaligned source, each reassembled from two source doublewords. -/
theorem loopB_ok (hp : p[i]? = some (tmpl L)) (F : FxF env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {o : Nat} (ho1 : 0 < o) (ho8 : o < 8) :
    ∀ k r M, MInv env ret top regs m o k r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 410, ret, top⟩ :: rest, r, M⟩ := by
  refine Total.loop (I := rvIsa) (MInv env ret top regs m o) fun k r M
    ⟨j, hR, hI, h14, ha14, h13, hk8, hk16, hjk, h6, ha6, h5, h17, h7, h16, h11o, h11, h12⟩ ih => ?_
  copy_facts F hI.1.1
  have hx2 := hR.2.1
  have h6' : (r .x6 + 8#64).toNat = (r .x6).toNat + 8 := toNat_add_ofNat (by omega)
  have h14' : (r .x14 + 8#64).toNat = (r .x14).toNat + 8 := toNat_add_ofNat (by omega)
  have h14'' : (r .x14 + 16#64).toNat = (r .x14).toNat + 16 := toNat_add_ofNat (by omega)
  have s1 := (shamt h17 ho1 ho8).1
  have hcur : ∀ t, t < 8 → extractByte (M.getMem (r .x6 + 8#64)) t = bat m ((r .x6).toNat + 8 + t) := by
    intro t ht
    rw [extractByte_getMem (by rw [h6']; omega) ht, h6']; exact F.read hI (by omega) (by omega)
  have hv : ∀ t, t < 8 → extractByte (M.getMem (r .x6 + 8#64) <<< (r .x7 &&& 63#64).toNat |||
      r .x5 >>> (r .x17 &&& 63#64).toNat) t = bat m ((regs .x11).toNat + j + t) := by
    intro t ht
    rw [s1, h7, BitVec.or_comm, extractByte_shr_or_shl _ _ o t ho1 ho8 ht]
    split
    · rw [h5 _ (by omega) (by omega)]; congr 1; omega
    · rw [hcur _ (by omega)]; congr 1; omega
  have hI' := hI.word F.toCopyFx h14 ha14 (by omega) hv
  rv_symTH hp stop [430] with [hx2]
  · have hc' := BitVec.lt_def.1 hc
    rw [h14'', h13] at hc'
    refine ih (k - 8) _ _ (by omega) ⟨j + 8, by regs_ok hR, hI', ?_, ?_, ?_, by omega, by omega, by omega, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    any_goals (tnorm; assumption)
    any_goals (tnorm; omega)
    · intro t ht1 ht2; tnorm; rw [h6']; exact hcur t ht2
  · have hc' := BitVec.le_def.1 hc
    rw [h14'', h13] at hc'
    refine partial_ok hp F hk hsp (j := j + 8) (o := o) (by regs_ok hR) hI' ho1 ho8 ?_ ?_ ?_ (by omega) (by omega)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    any_goals (tnorm; assumption)
    any_goals (tnorm; omega)
    · intro t ht1 ht2; tnorm; rw [hcur t ht2]; congr 1; omega

/-- After `load_aligned_end_partial`: the stack slot holds the bytes from `o` on of the first source doubleword. -/
theorem prev_ok (hp : p[i]? = some (tmpl L)) (F : FxF env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j o N : Nat} {r : Reg → Word} {M : MachineState}
    (hR : Regs ret top regs r) (hI : FInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M j)
    (ho1 : 0 < o) (ho8 : o < 8) (h14 : (r .x14).toNat = (regs .x10).toNat + j) (ha14 : (r .x14).toNat % 8 = 0)
    (h13 : (r .x13).toNat = (regs .x10).toNat + j + N) (hN8 : N % 8 = 0) (hN : 8 ≤ N)
    (hjN : j + N ≤ (regs .x12).toNat) (h11 : (r .x11).toNat = (regs .x11).toNat + j) (h16 : (r .x16).toNat = o)
    (h11o : ((regs .x11).toNat + j) % 8 = o) (h15 : (r .x15).toNat = N)
    (h12 : (r .x12).toNat % 8 = (regs .x12).toNat - (j + N))
    (hS : ∀ t, o ≤ t → t < 8 → bat M (top.toNat - 16 + t) = bat m ((regs .x11).toNat + j - o + t)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1.1
  have hx2 := hR.2.1
  have hs8 := slot_addr hx2 (by omega)
  have h17 := toNat_shl3 (x := r .x16) (by omega)
  rw [h16] at h17
  have h6 : (r .x11 - r .x16).toNat = (regs .x11).toNat + j - o := by rw [BitVec.toNat_sub]; omega
  have h14' : (r .x14 + 8#64).toNat = (r .x14).toNat + 8 := toNat_add_ofNat (by omega)
  have h5 : ∀ t, o ≤ t → t < 8 → extractByte (M.getMem (r .x2)) t =
      bat m ((r .x11 - r .x16).toNat + t) := by
    intro t ht1 ht2
    rw [extractByte_getMem (by rw [hs8]; omega) ht2, hs8, hS t ht1 ht2, h6]
  rv_symTH hp stop [185] with [hx2]
  refine slot_load (r .x2) hp (by body_at) (by tnorm) hW (by omega) (by omega) (by omega) ?_
  rv_symTH hp stop [410, 430]
  all_goals first
    | (have hc' := BitVec.le_def.1 hc
       rw [h14', h13] at hc'
       refine partial_ok hp F hk hsp (j := j) (o := o) (by regs_ok hR) hI ho1 ho8 ?_ ?_ ?_ (by omega) (by omega)
         ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
       any_goals (tnorm; assumption)
       any_goals (tnorm; omega)
       intro t ht1 ht2; tnorm; rw [h5 t ht1 ht2, h6])
    | (have hc' := BitVec.lt_def.1 hc
       rw [h14', h13] at hc'
       have s2 := (shamt h17 ho1 ho8).2
       refine loopB_ok hp F hk hsp ho1 ho8 N _ _ ⟨j, by regs_ok hR, hI, ?_, ?_, ?_, hN8, by omega, hjN, ?_, ?_, ?_,
         ?_,
         ?_, ?_, ?_, ?_, ?_⟩
       any_goals (tnorm; assumption)
       all_goals (tnorm; omega))

/-- `prev_ok` after `load_aligned_end_partial`'s word, the same code at program counter 396. -/
theorem prevW_ok (hp : p[i]? = some (tmpl L)) (F : FxF env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j o N : Nat} {r : Reg → Word} {M : MachineState}
    (hR : Regs ret top regs r) (hI : FInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M j)
    (ho1 : 0 < o) (ho8 : o < 8) (h14 : (r .x14).toNat = (regs .x10).toNat + j) (ha14 : (r .x14).toNat % 8 = 0)
    (h13 : (r .x13).toNat = (regs .x10).toNat + j + N) (hN8 : N % 8 = 0) (hN : 8 ≤ N)
    (hjN : j + N ≤ (regs .x12).toNat) (h11 : (r .x11).toNat = (regs .x11).toNat + j) (h16 : (r .x16).toNat = o)
    (h11o : ((regs .x11).toNat + j) % 8 = o) (h15 : (r .x15).toNat = N)
    (h12 : (r .x12).toNat % 8 = (regs .x12).toNat - (j + N))
    (hS : ∀ t, o ≤ t → t < 8 → bat M (top.toNat - 16 + t) = bat m ((regs .x11).toNat + j - o + t)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 396, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1.1
  have hx2 := hR.2.1
  have hs8 := slot_addr hx2 (by omega)
  have h17 := toNat_shl3 (x := r .x16) (by omega)
  rw [h16] at h17
  have h6 : (r .x11 - r .x16).toNat = (regs .x11).toNat + j - o := by rw [BitVec.toNat_sub]; omega
  have h14' : (r .x14 + 8#64).toNat = (r .x14).toNat + 8 := toNat_add_ofNat (by omega)
  have h5 : ∀ t, o ≤ t → t < 8 → extractByte (M.getMem (r .x2)) t =
      bat m ((r .x11 - r .x16).toNat + t) := by
    intro t ht1 ht2
    rw [extractByte_getMem (by rw [hs8]; omega) ht2, hs8, hS t ht1 ht2, h6]
  rv_symTH hp stop [397] with [hx2]
  refine slot_load (r .x2) hp (by body_at) (by tnorm) hW (by omega) (by omega) (by omega) ?_
  rv_symTH hp stop [410, 430]
  all_goals first
    | (have hc' := BitVec.le_def.1 hc
       rw [h14', h13] at hc'
       refine partial_ok hp F hk hsp (j := j) (o := o) (by regs_ok hR) hI ho1 ho8 ?_ ?_ ?_ (by omega) (by omega)
         ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
       any_goals (tnorm; assumption)
       any_goals (tnorm; omega)
       intro t ht1 ht2; tnorm; rw [h5 t ht1 ht2, h6])
    | (have hc' := BitVec.lt_def.1 hc
       rw [h14', h13] at hc'
       have s2 := (shamt h17 ho1 ho8).2
       refine loopB_ok hp F hk hsp ho1 ho8 N _ _ ⟨j, by regs_ok hR, hI, ?_, ?_, ?_, hN8, by omega, hjN, ?_, ?_, ?_,
         ?_,
         ?_, ?_, ?_, ?_, ?_⟩
       any_goals (tnorm; assumption)
       all_goals (tnorm; omega))

/-- `load_aligned_end_partial`'s word: the last four bytes, `c` bytes copied before them. -/
theorem endWord_ok (hp : p[i]? = some (tmpl L)) (F : FxF env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j o N c : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r)
    (hI : FInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M j)
    (ho1 : 0 < o) (ho8 : o < 8) (h14 : (r .x14).toNat = (regs .x10).toNat + j) (ha14 : (r .x14).toNat % 8 = 0)
    (h13 : (r .x13).toNat = (regs .x10).toNat + j + N) (hN8 : N % 8 = 0) (hN : 8 ≤ N)
    (hjN : j + N ≤ (regs .x12).toNat) (h11 : (r .x11).toNat = (regs .x11).toNat + j) (h16 : (r .x16).toNat = o)
    (h11o : ((regs .x11).toNat + j) % 8 = o) (h15 : (r .x15).toNat = N)
    (h12 : (r .x12).toNat % 8 = (regs .x12).toNat - (j + N))
    (h6 : (r .x6).toNat = top.toNat - 16 + o) (h17 : (r .x17).toNat = c)
    (hS : ∀ t, o ≤ t → t < o + c → bat M (top.toNat - 16 + t) = bat m ((regs .x11).toNat + j - o + t))
    (hc4 : o + c + 4 = 8) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 388, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1.1
  have hx2 := hR.2.1
  have hb4 : Width.b4.bytes = 4 := rfl
  have hA : (r .x11 + r .x17).toNat = (regs .x11).toNat + j + c := by rw [BitVec.toNat_add]; omega
  have hX : (r .x6 + r .x17).toNat = top.toNat - 16 + (o + c) := by rw [BitVec.toNat_add]; omega
  obtain ⟨hI', hS'⟩ := fslot_copy_from (w := .b4) (lo := o) (i := o + c) (B := (regs .x11).toNat + j - o)
    (X := r .x6 + r .x17) (v := (UnOp.sext .b4).eval (Tactic.loadVal .b4 M (r .x11 + r .x17))) hI F.toCopyFx
    (by omega) hS hX (by rw [hX, hb4]; omega) (by rw [hb4]; omega) (fun u hu => by
      have := extractByte_load (M := M) (x := r .x11 + r .x17) (u := u) true (by rw [hA, hb4]; omega) hu
      simp only [↓reduceIte] at this
      rw [this, hA]
      exact (F.read hI (by omega) (by omega)).trans (by congr 1; omega))
  rv_symTH hp stop [395] with [hx2]
  refine slot_store (r .x6 + r .x17) ((UnOp.sext .b4).eval (Tactic.loadVal .b4 M (r .x11 + r .x17))) hp
    (by body_at) (by tnorm) (by rfl) hW hcode (by omega) (by rw [hX, hb4]; omega) (by rw [hX, hb4]; omega) ?_
  refine prevW_ok hp F hk hsp (j := j) (o := o) (N := N) (by regs_ok hR) hI' ho1 ho8 ?_ ?_ ?_ hN8 hN hjN ?_ ?_ h11o
    ?_ ?_ ?_
  any_goals (tnorm; assumption)
  · intro t ht1 ht2; exact hS' t ht1 (by rw [hb4]; omega)

/-- `load_aligned_end_partial` at its word: `x5 = 8 - o`, its bits below 4 copied. -/
theorem endBit2_ok (hp : p[i]? = some (tmpl L)) (F : FxF env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j o N c : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r)
    (hI : FInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M j)
    (ho1 : 0 < o) (ho8 : o < 8) (h14 : (r .x14).toNat = (regs .x10).toNat + j) (ha14 : (r .x14).toNat % 8 = 0)
    (h13 : (r .x13).toNat = (regs .x10).toNat + j + N) (hN8 : N % 8 = 0) (hN : 8 ≤ N)
    (hjN : j + N ≤ (regs .x12).toNat) (h11 : (r .x11).toNat = (regs .x11).toNat + j) (h16 : (r .x16).toNat = o)
    (h11o : ((regs .x11).toNat + j) % 8 = o) (h15 : (r .x15).toNat = N)
    (h12 : (r .x12).toNat % 8 = (regs .x12).toNat - (j + N))
    (h6 : (r .x6).toNat = top.toNat - 16 + o) (h17 : (r .x17).toNat = c)
    (hS : ∀ t, o ≤ t → t < o + c → bat M (top.toNat - 16 + t) = bat m ((regs .x11).toNat + j - o + t))
    (h5 : (r .x5).toNat = 8 - o) (hcv : c = (8 - o) % 4) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 180, ret, top⟩ :: rest, r, M⟩ := by
  have hx2 := hR.2.1
  rv_symTH hp stop [184, 388] with [hx2]
  all_goals first
    | (have : ¬ (r .x5).toNat % 8 < 4 := mt (and4_zero _).2 hc
       refine endWord_ok hp F hk hsp (j := j) (o := o) (N := N) (c := c) (by regs_ok hR) hI ho1 ho8 ?_ ?_ ?_ hN8 hN
         hjN ?_ ?_ h11o ?_ ?_ ?_ ?_ hS (by omega)
       all_goals (tnorm; assumption))
    | (have := (and4_zero _).1 hc
       refine prev_ok hp F hk hsp (j := j) (o := o) (N := N) (by regs_ok hR) hI ho1 ho8 ?_ ?_ ?_ hN8 hN hjN ?_ ?_
         h11o ?_ ?_ ?_
       any_goals (tnorm; assumption)
       intro t ht1 ht2; exact hS t ht1 (by omega))

/-- `load_aligned_end_partial`'s halfword, at its store: the two bytes after the `c` copied, `c` one if `8 - o` is
odd and zero if not, then the word if `8 - o` has its bit 2. -/
theorem halfStore_ok (hp : p[i]? = some (tmpl L)) (F : FxF env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j o N c : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r)
    (hI : FInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M j)
    (ho1 : 0 < o) (ho8 : o < 8) (h14 : (r .x14).toNat = (regs .x10).toNat + j) (ha14 : (r .x14).toNat % 8 = 0)
    (h13 : (r .x13).toNat = (regs .x10).toNat + j + N) (hN8 : N % 8 = 0) (hN : 8 ≤ N)
    (hjN : j + N ≤ (regs .x12).toNat) (h11 : (r .x11).toNat = (regs .x11).toNat + j) (h16 : (r .x16).toNat = o)
    (h11o : ((regs .x11).toNat + j) % 8 = o) (h15 : (r .x15).toNat = N)
    (h12 : (r .x12).toNat % 8 = (regs .x12).toNat - (j + N))
    (h6 : (r .x6).toNat = top.toNat - 16 + o) (h17 : (r .x17).toNat = c)
    (h28 : (r .x28).toNat = top.toNat - 16 + (o + c))
    (hv7 : ∀ u, u < 2 → extractByte (r .x7) u = bat m ((regs .x11).toNat + j - o + (o + c) + u))
    (hS : ∀ t, o ≤ t → t < o + c → bat M (top.toNat - 16 + t) = bat m ((regs .x11).toNat + j - o + t))
    (h5 : (r .x5).toNat = 8 - o) (hcv : c = (8 - o) % 2) (hb1 : (8 - o) % 4 / 2 = 1) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 381, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1.1
  have hx2 := hR.2.1
  have hb2 : Width.b2.bytes = 2 := rfl
  obtain ⟨hI', hS'⟩ := fslot_copy_from (w := .b2) (lo := o) (i := o + c) (B := (regs .x11).toNat + j - o)
    (X := r .x28) (v := r .x7) hI F.toCopyFx (by omega) hS h28 (by rw [h28, hb2]; omega) (by rw [hb2]; omega) hv7
  refine slot_store (r .x28) (r .x7) hp (by body_at) (by tnorm) (by rfl) hW hcode (by omega)
    (by rw [h28, hb2]; omega) (by rw [h28, hb2]; omega) ?_
  have hX17 := toNat_sext4_add (k := 2) h17 (by omega)
  rv_symTH hp stop [184, 388] with [hx2]
  all_goals first
    | (have : ¬ (r .x5).toNat % 8 < 4 := mt (and4_zero _).2 hc
       refine endWord_ok hp F hk hsp (j := j) (o := o) (N := N) (c := (8 - o) % 4) (by regs_ok hR) hI' ho1 ho8
         ?_ ?_ ?_ hN8 hN hjN ?_ ?_ h11o ?_ ?_ ?_ ?_ (fun t ht1 ht2 => hS' t ht1 (by rw [hb2]; omega)) (by omega)
       all_goals first | (tnorm; assumption) | (tnorm; rw [hX17]; omega))
    | (have := (and4_zero _).1 hc
       refine prev_ok hp F hk hsp (j := j) (o := o) (N := N) (by regs_ok hR) hI' ho1 ho8 ?_ ?_ ?_ hN8 hN hjN ?_ ?_
         h11o ?_ ?_ ?_
       any_goals (tnorm; assumption)
       intro t ht1 ht2; exact hS' t ht1 (by rw [hb2]; omega))

/-- `load_aligned_end_partial`'s halfword, at its load from `x7`, the source's byte after the `c` copied. -/
theorem halfLoad_ok (hp : p[i]? = some (tmpl L)) (F : FxF env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j o N c : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r)
    (hI : FInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M j)
    (ho1 : 0 < o) (ho8 : o < 8) (h14 : (r .x14).toNat = (regs .x10).toNat + j) (ha14 : (r .x14).toNat % 8 = 0)
    (h13 : (r .x13).toNat = (regs .x10).toNat + j + N) (hN8 : N % 8 = 0) (hN : 8 ≤ N)
    (hjN : j + N ≤ (regs .x12).toNat) (h11 : (r .x11).toNat = (regs .x11).toNat + j) (h16 : (r .x16).toNat = o)
    (h11o : ((regs .x11).toNat + j) % 8 = o) (h15 : (r .x15).toNat = N)
    (h12 : (r .x12).toNat % 8 = (regs .x12).toNat - (j + N))
    (h6 : (r .x6).toNat = top.toNat - 16 + o) (h17 : (r .x17).toNat = c)
    (h7 : (r .x7).toNat = (regs .x11).toNat + j + c)
    (hS : ∀ t, o ≤ t → t < o + c → bat M (top.toNat - 16 + t) = bat m ((regs .x11).toNat + j - o + t))
    (h5 : (r .x5).toNat = 8 - o) (hcv : c = (8 - o) % 2) (hb1 : (8 - o) % 4 / 2 = 1) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 376, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1.1
  have hx2 := hR.2.1
  have _h7z : (r .x7 + 0#64).toNat = (regs .x11).toNat + j + c := by rw [BitVec.add_zero, h7]
  rv_symTH hp stop [381] with [hx2]
  refine halfStore_ok hp F hk hsp (j := j) (o := o) (N := N) (c := c) (by regs_ok hR) hI ho1 ho8 ?_ ?_ ?_ hN8 hN
    hjN ?_ ?_ h11o ?_ ?_ ?_ ?_ ?_ ?_ hS ?_ hcv hb1
  all_goals first
    | (tnorm; assumption)
    | (tnorm; rw [BitVec.toNat_add]; omega)
    | (intro u hu
       tnorm
       refine (extractByte_lh (A := (regs .x11).toNat + j + c) ?_ (by omega) hu).trans ?_
       · omega
       · exact (F.read hI (by omega) (by omega)).trans (by congr 1; omega))

/-- `load_aligned_end_partial`'s byte, at its store: the byte at `o` if `8 - o` is odd, then the halfword or not. -/
theorem byteStore_ok (hp : p[i]? = some (tmpl L)) (F : FxF env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j o N : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r)
    (hI : FInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M j)
    (ho1 : 0 < o) (ho8 : o < 8) (h14 : (r .x14).toNat = (regs .x10).toNat + j) (ha14 : (r .x14).toNat % 8 = 0)
    (h13 : (r .x13).toNat = (regs .x10).toNat + j + N) (hN8 : N % 8 = 0) (hN : 8 ≤ N)
    (hjN : j + N ≤ (regs .x12).toNat) (h11 : (r .x11).toNat = (regs .x11).toNat + j) (h16 : (r .x16).toNat = o)
    (h11o : ((regs .x11).toNat + j) % 8 = o) (h15 : (r .x15).toNat = N)
    (h12 : (r .x12).toNat % 8 = (regs .x12).toNat - (j + N))
    (h6 : (r .x6).toNat = top.toNat - 16 + o) (hv17 : extractByte (r .x17) 0 = bat m ((regs .x11).toNat + j))
    (h5 : (r .x5).toNat = 8 - o) (hodd : (8 - o) % 2 = 1) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 367, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1.1
  have hx2 := hR.2.1
  have hb1 : Width.b1.bytes = 1 := rfl
  have hb2 : Width.b2.bytes = 2 := rfl
  obtain ⟨hI', hS'⟩ := fslot_copy_from (w := .b1) (lo := o) (i := o) (B := (regs .x11).toNat + j - o)
    (X := r .x6) (v := r .x17) hI F.toCopyFx (by omega) (fun t h1 h2 => absurd h2 (by omega)) h6
    (by rw [hb1]; omega) (by rw [hb1]; omega) (fun u hu => by
      rw [hb1] at hu; rw [show u = 0 by omega, hv17]; congr 1; omega)
  refine slot_store (r .x6) (r .x17) hp (by body_at) (by tnorm) (by rfl) hW hcode (by omega)
    (by rw [h6, hb1]; omega) (by rw [hb1]; exact Nat.mod_one _) ?_
  generalize Tactic.storeMem .b1 M (r .x6) (r .x17) = M1 at hI' hS' ⊢
  have hA : (r .x11 + 1#64).toNat = (regs .x11).toNat + j + 1 := by rw [toNat_add_ofNat (by omega), h11]
  have hX : (r .x6 + 1#64).toNat = top.toNat - 16 + (o + 1) := by rw [toNat_add_ofNat (by omega), h6]; omega
  rv_symTH hp stop [180, 376] with [hx2]
  · have := (and2_zero _).1 hc
    refine endBit2_ok hp F hk hsp (j := j) (o := o) (N := N) (c := 1) (by regs_ok hR) hI' ho1 ho8 ?_ ?_ ?_ hN8 hN
      hjN ?_ ?_ h11o ?_ ?_ ?_ ?_ (fun t ht1 ht2 => hS' t ht1 (by rw [hb1]; omega)) ?_ (by omega)
    all_goals (tnorm; assumption)
  · have : ¬ (r .x5).toNat % 4 < 2 := mt (and2_zero _).2 hc
    refine halfLoad_ok hp F hk hsp (j := j) (o := o) (N := N) (c := 1) (by regs_ok hR) hI' ho1 ho8 ?_ ?_ ?_ hN8
      hN hjN ?_ ?_ h11o ?_ ?_ ?_ ?_ ?_ (fun t ht1 ht2 => hS' t ht1 (by rw [hb1]; omega)) ?_ (by omega) (by omega)
    all_goals (tnorm; assumption)

/-- `load_aligned_end_partial`: the bytes of the first source doubleword from `o` on into the stack slot, a byte, a
halfword and a word as the bits of `8 - o` say. -/
theorem endPartial_ok (hp : p[i]? = some (tmpl L)) (F : FxF env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j o N : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r)
    (hI : FInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M j)
    (ho1 : 0 < o) (ho8 : o < 8) (h14 : (r .x14).toNat = (regs .x10).toNat + j) (ha14 : (r .x14).toNat % 8 = 0)
    (h13 : (r .x13).toNat = (regs .x10).toNat + j + N) (hN8 : N % 8 = 0) (hN : 8 ≤ N)
    (hjN : j + N ≤ (regs .x12).toNat) (h11 : (r .x11).toNat = (regs .x11).toNat + j) (h16 : (r .x16).toNat = o)
    (h11o : ((regs .x11).toNat + j) % 8 = o) (h15 : (r .x15).toNat = N)
    (h12 : (r .x12).toNat % 8 = (regs .x12).toNat - (j + N)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 160, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1.1
  have hx2 := hR.2.1
  have hs8 := slot_addr hx2 (by omega)
  have hb1 : Width.b1.bytes = 1 := rfl
  have hb2 : Width.b2.bytes = 2 := rfl
  have hb8 : Width.b8.bytes = 8 := rfl
  have hor : r .x2 ||| r .x16 = r .x2 + r .x16 := or_eq_add (by rw [hs8]; omega) (by omega)
  have hX6 : (r .x2 + r .x16).toNat = top.toNat - 16 + o := by rw [BitVec.toNat_add, hs8]; omega
  have h5 : (8#64 - r .x16).toNat = 8 - o := by rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hI1 := FInv.slot hI (w := .b8) (x := r .x2) (v := 0#64) F.toCopyFx (by omega)
    (by omega) (by omega) (by rw [hs8]; show _ % 8 = 0; omega)
  rv_symTH hp stop [171] with [hx2]
  refine slot_store (r .x2) 0#64 hp (by body_at) (by tnorm) (by rfl) hW hcode (by omega)
    (by rw [hs8]; show _ + 8 ≤ _; omega) (by rw [hs8]; show _ % 8 = 0; omega) ?_
  generalize Tactic.storeMem .b8 M (r .x2) 0#64 = M1 at hI1 ⊢
  rv_symTH hp stop [180, 367, 376] with [hx2]
  -- `8 - o` odd: the byte
  · rw [and1_zero, h5] at hc
    refine byteStore_ok hp F hk hsp (j := j) (o := o) (N := N) (by regs_ok hR) hI1 ho1 ho8 ?_ ?_ ?_ hN8 hN hjN
      ?_ ?_ h11o ?_ ?_ ?_ ?_ ?_ (by omega)
    · tnorm; exact h14
    · tnorm; exact ha14
    · tnorm; exact h13
    · tnorm; exact h11
    · tnorm; exact h16
    · tnorm; exact h15
    · tnorm; exact h12
    · tnorm; rw [hor]; exact hX6
    · tnorm; rw [extractByte_zext_getByte, h11]; exact F.read hI1 (by omega) (by omega)
    · tnorm; exact h5
  -- `8 - o` even with its bit 1: the halfword
  · rw [and1_zero, h5] at hc_1
    rw [and2_zero, h5] at hc
    refine halfLoad_ok hp F hk hsp (j := j) (o := o) (N := N) (c := 0) (by regs_ok hR) hI1 ho1 ho8 ?_ ?_ ?_ hN8
      hN hjN ?_ ?_ h11o ?_ ?_ ?_ ?_ ?_ (fun t h1 h2 => absurd h2 (by omega)) ?_ (by omega) (by omega)
    · tnorm; exact h14
    · tnorm; exact ha14
    · tnorm; exact h13
    · tnorm; exact h11
    · tnorm; exact h16
    · tnorm; exact h15
    · tnorm; exact h12
    · tnorm; rw [hor]; exact hX6
    · rfl
    · tnorm; exact h11
    · tnorm; exact h5
  -- `8 - o` a multiple of 4: the word or nothing
  · rw [and1_zero, h5] at hc_1
    rw [and2_zero, h5] at hc
    refine endBit2_ok hp F hk hsp (j := j) (o := o) (N := N) (c := 0) (by regs_ok hR) hI1 ho1 ho8 ?_ ?_ ?_ hN8 hN
      hjN ?_ ?_ h11o ?_ ?_ ?_ ?_ (fun t ht1 ht2 => absurd ht2 (by omega)) ?_ (by omega)
    · tnorm; exact h14
    · tnorm; exact ha14
    · tnorm; exact h13
    · tnorm; exact h11
    · tnorm; exact h16
    · tnorm; exact h15
    · tnorm; exact h12
    · tnorm; rw [hor]; exact hX6
    · rfl
    · tnorm; exact h5

end Rv64mc.ProofF.Mem.Memmove
