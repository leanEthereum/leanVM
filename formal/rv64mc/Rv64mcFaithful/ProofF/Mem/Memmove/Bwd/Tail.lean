/-
  Rv64mcFaithful.ProofF.Mem.Memmove.Bwd.Tail

  `memmove`'s backward copy from its destination's first doubleword down: the bytes before the doublewords one at a
  time from their end (`loopS_ok` at the loop's head 350, `sfx_ok` at 344, `after_ok` at 338), the doublewords of a
  source as aligned as the destination (`alB_ok` at 204, `loopG_ok` at the loop's head 212), and a misaligned
  source's last doubleword reassembled from the scratch doubleword and `x28` (`lastB_ok` at 324), the scratch
  doubleword's word copied by `endWordB_ok` (316) after `endBit2B_ok` (312). The legacy proof's parts
  (`Proof/Runtime/MemmoveBwdT.lean`) at the faithful template's program counters, the scratch doubleword's load and
  store stepped by `slot_load` and `slot_store`.

  ## Main definitions

  * `SInv`, `Mid`, `GInv`

  ## Main results

  * `loopS_ok`, `sfx_ok`, `after_ok`, `loopG_ok`, `alB_ok`, `lastB_ok`, `endWordB_ok`, `endBit2B_ok`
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

  {rest : List Frame} {regs : Reg → Word} {m : MachineState}

theorem bat_eq {M : MachineState} {a b : Nat} (h : a = b) : bat M a = bat M b := h ▸ rfl

/-! ## The suffix -/

/-- The suffix's loop at its head, `c` bytes left: `x17` one past the next destination byte, `x14` the next source
    byte, `x11` the destination. -/
def SInv (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (c : Nat) (r : Reg → Word)
    (M : MachineState) : Prop :=
  Regs ret top regs r ∧ BInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M c ∧
    (r .x17).toNat = (regs .x10).toNat + c ∧ (r .x14).toNat + 1 = (regs .x11).toNat + c ∧
    (r .x11).toNat = (regs .x10).toNat ∧ 0 < c ∧ c ≤ (regs .x12).toNat

/-- The suffix, a byte at a time from its end. -/
theorem loopS_ok (hp : p[i]? = some (tmpl L)) (F : FxB env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) :
    ∀ c r M, SInv env ret top regs m c r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 350, ret, top⟩ :: rest, r, M⟩ := by
  refine Total.loop (I := rvIsa) (SInv env ret top regs m) fun c r M ⟨hR, hI, h17, h14, h11, hc0, hcn⟩ ih => ?_
  copy_facts F hI.1.1
  have hx2 := hR.2.1
  have hv : extractByte ((M.getByte (r .x14)).zeroExtend 64) 0 = bat m ((regs .x11).toNat + (c - 1)) := by
    rw [extractByte_zext_getByte, show (r .x14).toNat = (regs .x11).toNat + (c - 1) by omega]
    exact F.read hI (by omega) (by omega) (by omega)
  have h17' : (r .x17 + 0xffffffffffffffff#64).toNat = (regs .x10).toNat + (c - 1) := by
    rw [toNat_dec (by omega)]; omega
  have h14' : (r .x14 + 0xffffffffffffffff#64).toNat = (r .x14).toNat - 1 := toNat_dec (by omega)
  have hI0 : BInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M (c - 1 + 1) := by
    rwa [Nat.sub_add_cancel hc0]
  have hI' := hI0.byte F.toCopyFx h17' (by omega) hv
  rv_symTH hp stop [492] with [hx2]
  · have hc' := BitVec.lt_def.1 hc
    rw [h17'] at hc'
    refine ih (c - 1) _ _ (by omega) ⟨by regs_ok hR, hI', ?_, ?_, ?_, by omega, by omega⟩ <;> tnorm <;> omega
  · have hc' := BitVec.le_def.1 hc
    rw [h17'] at hc'
    refine ret_ok hp F.toCopyFx hk hsp (by regs_ok hR) (BInv.toF ?_)
    rwa [show c - 1 = 0 by omega] at hI'

/-- The suffix, `c` bytes, from its end: `x17` and `x14` one past the destination's and the source's. -/
theorem sfx_ok (hp : p[i]? = some (tmpl L)) (F : FxB env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {c : Nat} {r : Reg → Word} {M : MachineState}
    (hR : Regs ret top regs r) (hI : BInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M c)
    (h17 : (r .x17).toNat = (regs .x10).toNat + c) (h14 : (r .x14).toNat = (regs .x11).toNat + c)
    (h12 : (r .x12).toNat = c) (hcn : c ≤ (regs .x12).toNat) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 344, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1.1
  have hx2 := hR.2.1
  have h11 : (r .x17 - r .x12).toNat = (regs .x10).toNat := by rw [BitVec.toNat_sub]; omega
  rv_symTH hp stop [350, 492] with [hx2]
  · have hc' := BitVec.le_def.1 hc
    rw [h11] at hc'
    refine ret_ok hp F.toCopyFx hk hsp (by regs_ok hR) (BInv.toF ?_)
    rwa [show c = 0 by omega] at hI
  · have hc' := BitVec.lt_def.1 hc
    rw [h11] at hc'
    refine loopS_ok hp F hk hsp c _ _ ⟨by regs_ok hR, hI, ?_, ?_, ?_, by omega, hcn⟩
    · tnorm; omega
    · tnorm; rw [toNat_dec (by omega)]; omega
    · tnorm; omega

/-! ## The doublewords -/

theorem toNat_add_neg {a b : Word} (h : b.toNat ≤ a.toNat) : (a + (0#64 - b)).toNat = a.toNat - b.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

/-- What the doublewords' parts keep, `jw` bytes before the prefix: `x13` and `x14` one past the destination's and
    the source's `jw` bytes, `x15 = jw`, `x16` minus its doublewords' bytes. -/
def Mid (regs r : Reg → Word) (jw : Nat) : Prop :=
  (r .x13).toNat = (regs .x10).toNat + jw ∧ (r .x14).toNat = (regs .x11).toNat + jw ∧ (r .x15).toNat = jw ∧
    r .x16 = 0#64 - BitVec.ofNat 64 (jw - jw % 8) ∧ ((regs .x10).toNat + jw) % 8 = 0 ∧ 8 ≤ jw ∧
    jw ≤ (regs .x12).toNat

theorem Mid.upd {regs r : Reg → Word} {jw : Nat} (h : Mid regs r jw) {d : Reg}
    (hd : d ∈ [.x5, .x6, .x7, .x8, .x11, .x12, .x17, .x28, .x29, .x30, .x31]) (v : Word) :
    Mid regs (updReg r d v) jw := by
  obtain ⟨h13, h14, h15, h16, h1, h2, h3⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  have hne : d ≠ .x13 ∧ d ≠ .x14 ∧ d ≠ .x15 ∧ d ≠ .x16 := by
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨?_, ?_, ?_, ?_, h1, h2, h3⟩ <;>
    simp [updReg_apply, Ne.symm hne.1, Ne.symm hne.2.1, Ne.symm hne.2.2.1, Ne.symm hne.2.2.2, h13, h14, h15, h16]

/-- `Mid` through the body's writes of scratch registers. -/
scoped macro "mid_ok " hm:term : tactic => `(tactic| ((repeat (apply Mid.upd _ (by decide))) <;> exact $hm))

/-- After the doublewords: the suffix, `jw % 8` bytes. -/
theorem after_ok (hp : p[i]? = some (tmpl L)) (F : FxB env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {jw : Nat} {r : Reg → Word} {M : MachineState}
    (hR : Regs ret top regs r) (hM : Mid regs r jw)
    (hI : BInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M (jw % 8)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 338, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨h13, h14, h15, h16, hd8, hj8, hjn⟩ := hM
  have hdn := F.dn
  have hsw := F.swin
  have hx2 := hR.2.1
  have hw : (BitVec.ofNat 64 (jw - jw % 8)).toNat = jw - jw % 8 := by rw [BitVec.toNat_ofNat]; omega
  have hA : (r .x13 + r .x16).toNat = (regs .x10).toNat + jw % 8 := by rw [h16, toNat_add_neg (by omega)]; omega
  have hB : (r .x14 + r .x16).toNat = (regs .x11).toNat + jw % 8 := by rw [h16, toNat_add_neg (by omega)]; omega
  have hC := Proof.Runtime.Alloc.and7 (r .x15)
  rv_symTH hp stop [344] with [hx2]
  refine sfx_ok hp F hk hsp (c := jw % 8) (by regs_ok hR) hI ?_ ?_ ?_ (by omega) <;> tnorm <;> omega

/-- The aligned doublewords' loop at its head, the bytes from `j` on copied: `x12` and `x11 + 8` the destination's
    and the source's `j`-th byte, `x7` the destination's first doubleword. -/
def GInv (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (jw j : Nat) (r : Reg → Word)
    (M : MachineState) : Prop :=
  Regs ret top regs r ∧ Mid regs r jw ∧ BInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M j ∧
    (r .x12).toNat = (regs .x10).toNat + j ∧ (r .x11).toNat + 8 = (regs .x11).toNat + j ∧
    (r .x7).toNat = (regs .x10).toNat + jw % 8 ∧ jw % 8 + 8 ≤ j ∧ j ≤ jw ∧ (jw - j) % 8 = 0 ∧
    ((regs .x11).toNat + jw) % 8 = 0

set_option maxHeartbeats 780000 in -- one executor run: the loop body and its exit
/-- The doublewords of a source as aligned as the destination, from the end. -/
theorem loopG_ok (hp : p[i]? = some (tmpl L)) (F : FxB env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) (jw : Nat) :
    ∀ j r M, GInv env ret top regs m jw j r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 212, ret, top⟩ :: rest, r, M⟩ := by
  refine Total.loop (I := rvIsa) (GInv env ret top regs m jw)
    fun j r M ⟨hR, hM, hI, h12, h11, h7, hj0, hjw, hj8, hs8⟩ ih => ?_
  copy_facts F hI.1.1
  have hx2 := hR.2.1
  have hM' := hM
  obtain ⟨h13, h14, h15, h16, hd8, hjw8, hjn⟩ := hM'
  have ha11 : (r .x11).toNat % 8 = 0 := by omega
  have hv : ∀ t, t < 8 → extractByte (M.getMem (r .x11)) t = bat m ((regs .x11).toNat + (j - 8) + t) := by
    intro t ht
    rw [extractByte_getMem ha11 ht, show (r .x11).toNat + t = (regs .x11).toNat + (j - 8) + t by omega]
    exact F.read hI (by omega) (by omega) (by omega)
  have h12' : (r .x12 + 0xfffffffffffffff8#64).toNat = (regs .x10).toNat + (j - 8) := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have h11' : (r .x11 + 0xfffffffffffffff8#64).toNat = (r .x11).toNat - 8 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hI0 : BInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M (j - 8 + 8) := by
    rwa [Nat.sub_add_cancel (by omega)]
  have hI' := hI0.word F.toCopyFx h12' (by omega) (by omega) hv
  rv_symTH hp stop [338] with [hx2]
  · have hc' := BitVec.lt_def.1 hc
    rw [h12', h7] at hc'
    clear hc
    refine ih (j - 8) _ _ (by omega) ⟨by regs_ok hR, by mid_ok hM, hI', ?_, ?_, ?_, by omega, by omega, by omega,
      hs8⟩ <;> tnorm <;> omega
  · have hc' := BitVec.le_def.1 hc
    rw [h12', h7] at hc'
    clear hc
    have e : j - 8 = jw % 8 := by clear * - hc' hj0; omega
    rw [e] at hI'
    exact after_ok hp F hk hsp (jw := jw) (by regs_ok hR) (by mid_ok hM) hI'

/-- The doublewords of a source as aligned as the destination. -/
theorem alB_ok (hp : p[i]? = some (tmpl L)) (F : FxB env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {jw : Nat} {r : Reg → Word} {M : MachineState}
    (hR : Regs ret top regs r) (hM : Mid regs r jw)
    (hI : BInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M jw)
    (h7 : (r .x7).toNat = (regs .x10).toNat + jw % 8) (h11 : (r .x11).toNat = (regs .x11).toNat)
    (hs8 : ((regs .x11).toNat + jw) % 8 = 0) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 204, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1.1
  have hx2 := hR.2.1
  have hM' := hM
  obtain ⟨h13, h14, h15, h16, hd8, hjw8, hjn⟩ := hM'
  have hA : (r .x15 + r .x11).toNat = (regs .x11).toNat + jw := by rw [BitVec.toNat_add]; omega
  rv_symTH hp stop [212, 338] with [hx2]
  · have hc' := BitVec.le_def.1 hc
    omega
  · refine loopG_ok hp F hk hsp jw jw _ _ ⟨by regs_ok hR, by mid_ok hM, hI, ?_, ?_, ?_, by omega, le_rfl,
      by simp, hs8⟩
    · tnorm; omega
    · tnorm; rw [BitVec.toNat_add, hA]; simp only [BitVec.toNat_ofNat]; omega
    · tnorm; omega

/-! ## A misaligned source's last doubleword -/

/-- The destination's first doubleword, from the scratch doubleword (the bytes from `o` on, the source's from
    `jw % 8`) and `x28` (the first `o` bytes of the source doubleword after them). -/
theorem lastB_ok (hp : p[i]? = some (tmpl L)) (F : FxB env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {jw o : Nat} {r : Reg → Word} {M : MachineState}
    (hR : Regs ret top regs r) (hM : Mid regs r jw)
    (hI : BInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M (jw % 8 + 8))
    (ho1 : 0 < o) (ho8 : o < 8) (h11 : (r .x11).toNat = (regs .x10).toNat + jw % 8 + 8)
    (h7 : (r .x7).toNat = 8 * o)
    (hP : ∀ t, t < o → extractByte (r .x28) t = bat m ((regs .x11).toNat + jw % 8 + 8 - o + t))
    (hS : ∀ t, o ≤ t → t < 8 → bat M (top.toNat - 16 + t) = bat m ((regs .x11).toNat + jw % 8 - o + t)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 324, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1.1
  have hx2 := hR.2.1
  have hs16 := slot_addr hx2 (by omega)
  have hM' := hM
  obtain ⟨h13, h14, h15, h16, hd8, hjw8, hjn⟩ := hM'
  obtain ⟨s1, s2⟩ := shamt h7 ho1 ho8
  have hv : ∀ t, t < 8 → extractByte (M.getMem (r .x2) >>> (r .x7 &&& 63#64).toNat |||
      r .x28 <<< (0#64 - r .x7 &&& 56#64 &&& 63#64).toNat) t = bat m ((regs .x11).toNat + jw % 8 + t) := by
    intro t ht
    rw [s1, s2, extractByte_shr_or_shl _ _ o t ho1 ho8 ht]
    split
    · rw [extractByte_getMem (by rw [hs16]; omega) (by omega), hs16, hS _ (by omega) (by omega)]; congr 1; omega
    · rw [hP _ (by omega)]; congr 1; omega
  have h11' : (r .x11 + 0xfffffffffffffff8#64).toNat = (regs .x10).toNat + jw % 8 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hI' := hI.word F.toCopyFx h11' (by omega) (by omega) hv
  rv_symTH hp stop [325] with [hx2]
  refine slot_load (r .x2) hp (by body_at) (by tnorm) hW (by omega) (by omega) (by omega) ?_
  rv_symTH hp stop [338]
  exact after_ok hp F hk hsp (jw := jw) (by regs_ok hR) (by mid_ok hM) hI'

set_option maxHeartbeats 350000 in -- one executor run and the word into the scratch doubleword
/-- `load_aligned_end_partial`'s word: the last four bytes into the scratch doubleword, `c` copied before them. -/
theorem endWordB_ok (hp : p[i]? = some (tmpl L)) (F : FxB env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {jw o c : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r) (hM : Mid regs r jw)
    (hI : BInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M (jw % 8 + 8))
    (ho1 : 0 < o) (ho8 : o < 8) (hso : ((regs .x11).toNat + jw) % 8 = o)
    (h11 : (r .x11).toNat = (regs .x10).toNat + jw % 8 + 8) (h7 : (r .x7).toNat = 8 * o)
    (hP : ∀ t, t < o → extractByte (r .x28) t = bat m ((regs .x11).toNat + jw % 8 + 8 - o + t))
    (h6 : (r .x6).toNat = (regs .x11).toNat + jw % 8) (h12 : (r .x12).toNat = c)
    (h17 : (r .x17).toNat = top.toNat - 16 + o)
    (hS : ∀ t, o ≤ t → t < o + c → bat M (top.toNat - 16 + t) = bat m ((regs .x11).toNat + jw % 8 - o + t))
    (hc4 : o + c + 4 = 8) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 316, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1.1
  have hx2 := hR.2.1
  have hM' := hM
  obtain ⟨h13, h14, h15, h16, hd8, hjw8, hjn⟩ := hM'
  have hb4 : Width.b4.bytes = 4 := rfl
  have hA : (r .x6 + r .x12).toNat = (regs .x11).toNat + jw % 8 + c := by rw [BitVec.toNat_add]; omega
  have hX : (r .x17 + r .x12).toNat = top.toNat - 16 + (o + c) := by rw [BitVec.toNat_add]; omega
  clear hdw h13 h14 h15 h16 hd8
  obtain ⟨hI', hS'⟩ := bslot_copy_from (w := .b4) (lo := o) (i := o + c) (B := (regs .x11).toNat + jw % 8 - o)
    (X := r .x17 + r .x12) (v := (UnOp.sext .b4).eval (Tactic.loadVal .b4 M (r .x6 + r .x12))) hI F.toCopyFx hS hX
    (by rw [hX, hb4]; omega) (by rw [hb4]; omega) (fun u hu => by
      have := extractByte_load (M := M) (x := r .x6 + r .x12) (u := u) true (by rw [hA, hb4]; omega) hu
      simp only [↓reduceIte] at this
      rw [this, hA]
      exact (F.read hI (by omega) (by omega) (by omega)).trans (by congr 1; omega))
  rv_symTH hp stop [323] with [hx2]
  refine slot_store (r .x17 + r .x12) ((UnOp.sext .b4).eval (Tactic.loadVal .b4 M (r .x6 + r .x12))) hp
    (by body_at) (by tnorm) (by rfl) hW hcode (by omega) (by rw [hX, hb4]; omega)
    (by rw [hX, hb4]; omega) ?_
  refine lastB_ok hp F hk hsp (jw := jw) (o := o) (by regs_ok hR) (by mid_ok hM) hI' ho1 ho8 ?_ ?_ ?_ ?_
  any_goals (tnorm; assumption)
  · intro t ht1 ht2; exact hS' t ht1 (by rw [hb4]; omega)

/-- `load_aligned_end_partial` at its word: `x5 = 8 - o`, its bits below 4 copied. -/
theorem endBit2B_ok (hp : p[i]? = some (tmpl L)) (F : FxB env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {jw o c : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r) (hM : Mid regs r jw)
    (hI : BInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M (jw % 8 + 8))
    (ho1 : 0 < o) (ho8 : o < 8) (hso : ((regs .x11).toNat + jw) % 8 = o)
    (h11 : (r .x11).toNat = (regs .x10).toNat + jw % 8 + 8) (h7 : (r .x7).toNat = 8 * o)
    (hP : ∀ t, t < o → extractByte (r .x28) t = bat m ((regs .x11).toNat + jw % 8 + 8 - o + t))
    (h6 : (r .x6).toNat = (regs .x11).toNat + jw % 8) (h12 : (r .x12).toNat = c)
    (h17 : (r .x17).toNat = top.toNat - 16 + o)
    (hS : ∀ t, o ≤ t → t < o + c → bat M (top.toNat - 16 + t) = bat m ((regs .x11).toNat + jw % 8 - o + t))
    (h5 : (r .x5).toNat = 8 - o) (hcv : c = (8 - o) % 4) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 312, ret, top⟩ :: rest, r, M⟩ := by
  have hx2 := hR.2.1
  rv_symTH hp stop [316, 324] with [hx2]
  · have := (and4_zero _).1 hc
    refine lastB_ok hp F hk hsp (jw := jw) (o := o) (by regs_ok hR) (by mid_ok hM) hI ho1 ho8 ?_ ?_ ?_ ?_
    any_goals (tnorm; assumption)
    · intro t ht1 ht2; exact hS t ht1 (by omega)
  · have : ¬ (r .x5).toNat % 8 < 4 := mt (and4_zero _).2 hc
    refine endWordB_ok hp F hk hsp (jw := jw) (o := o) (c := c) (by regs_ok hR) (by mid_ok hM) hI ho1 ho8 hso
      ?_ ?_ ?_ ?_ ?_ ?_ hS (by omega)
    all_goals (tnorm; assumption)


end Rv64mc.ProofF.Mem.Memmove
