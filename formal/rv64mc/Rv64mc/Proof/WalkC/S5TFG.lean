/-
  Rv64mc.Proof.WalkC.S5TFG

  What the second half of the tail of `walk`'s combined part `S5C` (template labels 440 to 524, the public input's
  two claims pushed) needs besides `WalkB`'s no-abort proof.

  * **`grow_one<ColumnClaim>`** (`gwKC`): `WalkB.gwKB`'s contract with the new buffer fresh and the claims' words
    moved into it, from the same no-abort contract (`GrowOnePostB` holds `Grown`).
  * **A claim's push** (`F7`, its six stores and the length's): the words it reads back (`F7_rd`), the claims kept
    (`keep5N_F7`), `KF` kept (`kf_F7`), the claim at the slot (`ccAt_F7`), and `CCsN` of one more claim
    (`ccsN_F7`).
  * **The joins** `J473C`, `J494C`: `WalkB`'s with `FT`.

  ## Main definitions

  * `GwQC`, `J473C`, `J494C`

  ## Main results

  * `gwKC`, `F7_rd`, `keep5N_F7`, `kf_F7`, `ccAt_F7`, `ccsN_F7`
-/

import Rv64mc.Proof.WalkC.S5TFD1

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Spec.Bus (ColumnClaimAt)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT)
open Rv64mc.Proof.WalkT (Inv tr sp T5 H5 F7 G1 G2 GwP GwQ J473 J494)
open Rv64mc.Proof.WalkW (InvW W5F)
open Rv64mc.Proof.WalkB (GwPB GwQB gwKB J473B J494B cGr5 F7_get)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## `grow_one` -/

/-- After `grow_one`: `GwQB`, the new buffer (header at `sp + 0x3c8`) fresh, the first `l` claims' words moved
    into it. -/
@[irreducible] def GwQC (L : Model.LayoutRust) (n : Nat) (env : Env) (ret top : Word) (regs : Reg → Word)
    (m Ms : MachineState) (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState) (r' : Reg → Word)
    (M' : MachineState) : Prop :=
  GwQB L n env ret top regs m Ms c0 q0 rq rn c q l l0 r M r' M' ∧
    env.Fresh M M' (M'.getMem (top + 18446744073709551328#64))
      ((M'.getMem (top + 18446744073709551320#64)).toNat * 48) ∧
    ∀ j, j < l.toNat → ∀ o, o < 48 → o % 8 = 0 →
      M'.getMem (M'.getMem (top + 18446744073709551328#64) + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 o) =
        M.getMem (q + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 o)

/-- **`grow_one` with no abort, its new buffer fresh and the claims moved**, at labels 454 and 505. -/
theorem gwKC {p : Lprog (Op Reg) Reg} {j needG : Nat} {ret top : Word} {regs : Reg → Word} {m Ms : MachineState}
    {c0 q0 rq rn c q l l0 : Word} {L : Model.LayoutRust} {n : Nat}
    (hgo : HoldsT env p j needG (Runtime.GrowOneB.GrowOnePreB env Layouts.ColumnClaim.byteAlign
        Layouts.ColumnClaim.byteSize)
      (fun regs m r' m' => Runtime.GrowOneB.GrowOnePostB env Layouts.ColumnClaim.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat +
          Runtime.GrowOneB.growOneBudget Layouts.ColumnClaim.byteSize regs m) GrowOut)
    (hC : WalkT.Ctx env top regs m) (hH : H5 env top regs m Ms c0 q0)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needG (GwPB L n env ret top regs m Ms c0 q0 rq rn c q l l0)
      (GwQC L n env ret top regs m Ms c0 q0 rq rn c q l l0) GrowOut := by
  have htl := top.isLt
  have hlay := env.layout
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have e320 : (top + 18446744073709551320#64).toNat = top.toNat - 296 := by tn
  have rc : rvCapAt (top + 18446744073709551320#64) = top + 18446744073709551320#64 := by
    rw [Runtime.GrowOne.rvCapAt_eq]
  have rp : rvPtrAt (top + 18446744073709551320#64) = top + 18446744073709551328#64 := by
    simp only [Runtime.GrowOne.rvPtrAt_eq, BitVec.add_assoc, BitVec.reduceAdd]
  have hsz : Layouts.ColumnClaim.byteSize = 48 := rfl
  have hag : Layouts.ColumnClaim.byteAlign = 8 := rfl
  refine sealP ((gwKB (L := L) (n := n) (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l) (l0 := l0)
    hgo hC hH hlim htop hal).and_both (hgo.mono_stop (Stop' := AbortStop) fun _ _ _ _ _ h => h.elim))
    (fun r M h => ⟨h, ?_⟩) fun r M r' M' hp h => ?_
  · unfold GwPB at h
    obtain ⟨hgp, -, h158, hfit⟩ := h
    unfold GwP at hgp
    obtain ⟨e2, e10, hT, -⟩ := hgp
    obtain ⟨cb, -, c63, -⟩ := hT.st.cl
    rw [hsz, hag]
    unfold Runtime.GrowOneB.GrowOnePreB Runtime.GrowAmortizedT.GrowPreT GrowPre RawVecT Fits
      Runtime.GrowOneB.growOneBudget
    rw [e10, rc, rp, hT.wc, hT.wq]
    refine ⟨⟨⟨⟨.inr (by rw [e2, e320, hsp]; omega), by rw [e320]; simp only [Layouts.RawVecInner.byteSize]; omega⟩,
      by decide, by decide, by decide, ?_, by omega⟩, ?_, by rw [e320]; omega, cb, by omega⟩, by omega, by decide,
      by unfold cGr5 at hfit; omega⟩
    · rcases cb with h0 | ⟨-, h2, -⟩
      · exact .inl h0
      · exact .inr h2
    · unfold InWin; rw [e320]; simp only [Layouts.RawVecInner.byteSize]; right; omega
  · obtain ⟨hq, ⟨⟨hG, -⟩, -⟩, -⟩ := h
    have hq' := hq
    unfold GwQB GwQ at hq'
    obtain ⟨⟨⟨c', q', hT1, -⟩, -, -⟩, -⟩ := hq'
    unfold GwPB GwP at hp
    obtain ⟨⟨-, e10, hT, -⟩, -, -, -⟩ := hp
    unfold GrowOnePost Grown at hG
    rw [e10, rc, rp, hT.wc, hT.wq, hT1.wc, hT1.wq] at hG
    obtain ⟨hcap, hfr, hby⟩ := hG
    simp only [hsz] at hfr hby
    have hl := hT.st.cl.2.1
    unfold GwQC
    rw [hT1.wc, hT1.wq]
    exact ⟨hq, hfr, fun j hj o ho ho8 =>
      WalkB.grown_word hT.st.cl.1 hT1.st.cl.1 (by omega) hby (by omega) (by omega) ho8⟩

/-! ## A claim's push -/

/-- **The words a claim's push stores**, read back. -/
theorem F7_rd {B : MachineState} {top a v16 v24 v32 v40 w : Word} (ha : a.toNat + 48 + 1264 ≤ top.toNat) :
    (F7 B top a v16 v24 v32 v40 w).getMem a = B.getMem (top + 18446744073709551368#64) ∧
      (F7 B top a v16 v24 v32 v40 w).getMem (a + 8#64) = B.getMem (top + 18446744073709551376#64) ∧
      (F7 B top a v16 v24 v32 v40 w).getMem (a + 16#64) = v16 ∧
      (F7 B top a v16 v24 v32 v40 w).getMem (a + 24#64) = v24 ∧
      (F7 B top a v16 v24 v32 v40 w).getMem (a + 32#64) = v32 ∧
      (F7 B top a v16 v24 v32 v40 w).getMem (a + 40#64) = v40 := by
  have htl := top.isLt
  have f : ∀ o : Nat, o + 8 ≤ 48 → (a + BitVec.ofNat 64 o).toNat = a.toNat + o :=
    fun o ho => toNat_add_ofNat (by omega)
  have e336 : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by tn
  have e368 : (top + 18446744073709551368#64).toNat = top.toNat - 248 := by tn
  have e376 : (top + 18446744073709551376#64).toNat = top.toNat - 240 := by tn
  have ne : ∀ b c : Word, b.toNat ≠ c.toNat → b ≠ c := fun b c h => Tactic.ne_of_toNat h
  have f8 := f 8 (by omega)
  have f16 := f 16 (by omega)
  have f24 := f 24 (by omega)
  have f32 := f 32 (by omega)
  have f40 := f 40 (by omega)
  unfold F7 G2 G1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [MachineState.getMem_setMem_ne (ne _ _ (by rw [e336]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [f40]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [f32]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [f24]; omega)), MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne (ne _ _ (by rw [e368, f8]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [e368, f16]; omega))]
  · rw [MachineState.getMem_setMem_ne (ne _ _ (by rw [e336, f8]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [f40, f8]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [f32, f8]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [f24, f8]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [f8]; omega)), MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne (ne _ _ (by rw [e376, f16]; omega))]
  · rw [MachineState.getMem_setMem_ne (ne _ _ (by rw [e336, f16]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [f40, f16]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [f32, f16]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [f24, f16]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [f16]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [f8, f16]; omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (ne _ _ (by rw [e336, f24]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [f40, f24]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [f32, f24]; omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (ne _ _ (by rw [e336, f32]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [f40, f32]; omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (ne _ _ (by rw [e336, f40]; omega)), MachineState.getMem_setMem_eq]

/-- **A claim's push at `a` keeps every word below `NEXT` outside `[a, a + 48)`, and at and above `top`.** -/
theorem keep5N_F7 {B : MachineState} {top a v16 v24 v32 v40 w : Word} {lo hi : Nat}
    (ha : a.toNat + 48 ≤ (env.next B).toNat) (hnB : (env.next B).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hlo : lo ≤ a.toNat) (hhi : a.toNat + 48 ≤ hi) :
    Keep5N env top B (F7 B top a v16 v24 v32 v40 w) lo hi := by
  have hlay := env.layout
  have htl := top.isLt
  have hnl := (env.next B).isLt
  have e336 : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by tn
  have g : ∀ b : Word, (b.toNat < a.toNat ∨ a.toNat + 48 ≤ b.toNat) → b.toNat ≠ top.toNat - 280 →
      (F7 B top a v16 v24 v32 v40 w).getMem b = B.getMem b :=
    fun b hb hl => F7_get (by omega) hb fun e => hl (by rw [e, e336])
  refine ⟨?_, fun b hb ho => g b (by omega) (by omega), fun b hb => g b (by omega) (by omega)⟩
  unfold Env.next
  rw [g _ (by omega) (by omega)]

/-- **`KF` through a claim's push** at `a`, below `NEXT`. -/
theorem kf_F7 {B Ms M1 : MachineState} {top a v16 v24 v32 v40 w : Word} (h : KF top Ms M1 B)
    (ha : a.toNat + 48 + 1264 ≤ top.toNat) : KF top Ms M1 (F7 B top a v16 v24 v32 v40 w) := by
  have htl := top.isLt
  have e336 : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by tn
  refine h.frame fun b hb => F7_get (by omega) (.inr ?_) fun e => ?_
  · unfold W5F TW at hb; omega
  · subst e; unfold W5F TW at hb; rw [e336] at hb; omega

/-- **The claim at the slot `a` after its push**: the column `v24`, the point's header copied from the frame
    (`sp + 0x3f8`, the pointer `P` holding the point, allocated), the length `v16`, the value `(v32, v40)`. -/
theorem ccAt_F7 {B : MachineState} {top a v16 v24 v32 v40 w P capW : Word} {cl : ColumnClaim}
    (ha : a.toNat + 48 ≤ (env.next B).toNat) (hnB : (env.next B).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hpt : EListAt B P (cl.point.map Model.limbs)) (hlv : env.Live B P (16 * cl.point.length))
    (hap : a.toNat + 48 ≤ P.toNat ∨ P.toNat + 16 * cl.point.length ≤ a.toNat)
    (e0 : B.getMem (top + 18446744073709551368#64) = capW) (e8 : B.getMem (top + 18446744073709551376#64) = P)
    (hcap : cl.point.length ≤ capW.toNat) (hcap63 : capW.toNat < 2 ^ 63)
    (h16 : v16 = BitVec.ofNat 64 cl.point.length) (h24 : v24 = BitVec.ofNat 64 cl.column)
    (hcol : cl.column < 2 ^ 64) (h32 : v32 = (Model.limbs cl.value).1) (h40 : v40 = (Model.limbs cl.value).2) :
    ColumnClaimAt env (F7 B top a v16 v24 v32 v40 w) a cl := by
  have hlay := env.layout
  have htl := top.isLt
  have e336 : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by tn
  have hnl := (env.next B).isLt
  obtain ⟨r0, r8, r16, r24, r32, r40⟩ := F7_rd (B := B) (top := top) (a := a) (v16 := v16) (v24 := v24)
    (v32 := v32) (v40 := v40)
    (w := w) (by omega)
  have hK : env.next (F7 B top a v16 v24 v32 v40 w) = env.next B := by
    unfold Env.next
    rw [F7_get (by omega) (.inr (by omega)) fun e => by
      have := congrArg BitVec.toNat e; rw [e336] at this; omega]
  have hvp : vecPtr (F7 B top a v16 v24 v32 v40 w) (a + BitVec.ofNat 64 Layouts.ColumnClaim.point) = P := by
    unfold vecPtr; simp only [Layouts.ColumnClaim.point, Layouts.Vec.ptr, BitVec.add_zero]
    rw [show (BitVec.ofNat 64 8 : Word) = 8#64 from rfl, r8, e8]
  have hl := hpt.1
  simp only [Layouts.E.byteSize, List.length_map] at hl
  refine ⟨?_, hcol, ⟨capW.toNat, ?_⟩, ?_, ?_⟩
  · rw [show (BitVec.ofNat 64 Layouts.ColumnClaim.column : Word) = 24#64 from rfl, r24, h24]
  · refine ⟨rfl, ?_, ?_, by rw [List.length_map]; exact hcap, hcap63, ?_⟩
    · unfold vecCap; simp only [Layouts.ColumnClaim.point, Layouts.Vec.cap, BitVec.add_zero]
      rw [r0, e0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · unfold vecLen; simp only [Layouts.ColumnClaim.point, Layouts.Vec.len, BitVec.add_zero]
      rw [show (BitVec.ofNat 64 16 : Word) = 16#64 from rfl, r16, h16, List.length_map]
    · rw [hvp]
      refine hpt.keep fun b hb => F7_get (by omega) ?_ fun e => ?_
      · unfold InRange at hb; simp only [Layouts.E.byteSize, List.length_map] at hb; omega
      · unfold InRange at hb; simp only [Layouts.E.byteSize, List.length_map] at hb
        unfold Env.Live at hlv
        rw [e, e336] at hb; omega
  · rw [hvp]; unfold Env.Live at hlv ⊢; rw [hK]; simpa only [Layouts.E.byteSize] using hlv
  · simp only [EAt, Layouts.ColumnClaim.value, Layouts.E.c0, Layouts.E.c1, BitVec.add_zero]
    rw [BitVec.add_assoc, show (BitVec.ofNat 64 32 : Word) = 32#64 from rfl,
      show (32#64 : Word) + BitVec.ofNat 64 8 = 40#64 from rfl, r32, r40, h32, h40]
    exact ⟨rfl, rfl⟩

/-- **One more claim after a push** at the claims' length `l` (capacity `c`, pointer `q`), its point at `P`, apart
    from the claims' buffer. -/
theorem ccsN_F7 {B : MachineState} {top a q c l v16 v24 v32 v40 w P capW : Word} {cs : List ColumnClaim}
    {cl : ColumnClaim} (h : CCsN env top B c q l cs) (ha : a = q + BitVec.ofNat 64 (48 * l.toNat))
    (hlc : l.toNat < c.toNat) (hq : q.toNat + 48 * c.toNat ≤ (env.next B).toNat)
    (hnB : (env.next B).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hpt : EListAt B P (cl.point.map Model.limbs)) (hlv : env.Live B P (16 * cl.point.length))
    (hap : q.toNat + 48 * c.toNat ≤ P.toNat ∨ P.toNat + 16 * cl.point.length ≤ q.toNat)
    (e0 : B.getMem (top + 18446744073709551368#64) = capW) (e8 : B.getMem (top + 18446744073709551376#64) = P)
    (hcap : cl.point.length ≤ capW.toNat) (hcap63 : capW.toNat < 2 ^ 63)
    (h16 : v16 = BitVec.ofNat 64 cl.point.length) (h24 : v24 = BitVec.ofNat 64 cl.column)
    (hcol : cl.column < 2 ^ 64) (h32 : v32 = (Model.limbs cl.value).1) (h40 : v40 = (Model.limbs cl.value).2) :
    CCsN env top (F7 B top a v16 v24 v32 v40 w) c q (l + 1#64) (cs ++ [cl]) := by
  have hnl := (env.next B).isLt
  have ea : a.toNat = q.toNat + 48 * l.toNat := by rw [ha]; exact toNat_add_ofNat (by omega)
  have hK := keep5N_F7 (B := B) (top := top) (a := a) (v16 := v16) (v24 := v24) (v32 := v32) (v40 := v40) (w := w)
    (lo := q.toNat + 48 * l.toNat) (hi := q.toNat + 48 * c.toNat) (by omega) hnB hlim (by omega)
    (by omega)
  have hcA := ccAt_F7 (B := B) (top := top) (a := a) (v16 := v16) (v24 := v24) (v32 := v32) (v40 := v40) (w := w)
    (by omega) hnB hlim hpt hlv (by omega) e0 e8 hcap hcap63 h16 h24 hcol h32 h40
  refine (h.keep hK).push hlc (by unfold Env.Live; have := hK.1; omega) fun X hX => ?_
  rw [← ha]
  have hl4 := hcA.2.2.2.1
  refine ccAt_keeps hcA (by omega) (fun b hb => ?_) (fun b hb => ?_) hX.1
  · unfold InRange at hb
    exact hX.2.1 b (by have := hK.1; omega) (.inl (by omega))
  · unfold Env.Live at hl4
    unfold InRange at hb
    simp only [Layouts.E.byteSize] at hl4
    have hvp : vecPtr (F7 B top a v16 v24 v32 v40 w) (a + BitVec.ofNat 64 Layouts.ColumnClaim.point) = P := by
      unfold vecPtr; simp only [Layouts.ColumnClaim.point, Layouts.Vec.ptr, BitVec.add_zero]
      have := (F7_rd (B := B) (a := a) (top := top) (v16 := v16) (v24 := v24) (v32 := v32) (v40 := v40) (w := w)
        (by have := env.layout; omega)).2.1
      rw [show (BitVec.ofNat 64 8 : Word) = 8#64 from rfl, this, e8]
    rw [hvp] at hb hl4
    exact hX.2.1 b (by omega) (by omega)

/-- **After a claim's push**: the claims one more, `KF`, `NEXT` no lower; the header read back at the push's
    memory. -/
theorem pushF {B Ms M1 : MachineState} {top a q c l w v16 v24 v32 v40 P capW : Word} {cs : List ColumnClaim}
    {cl : ColumnClaim} (hcc : CCsN env top B c q l cs) (hKF : KF top Ms M1 B)
    (hn1 : (env.next M1).toNat ≤ (env.next B).toNat) (ha : a = q + BitVec.ofNat 64 (48 * l.toNat))
    (hlc : l.toNat < c.toNat) (hq : q.toNat + 48 * c.toNat ≤ (env.next B).toNat)
    (hnB : (env.next B).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hwc : B.getMem (top + 18446744073709551320#64) = c) (hwq : B.getMem (top + 18446744073709551328#64) = q)
    (hw : w = l + 1#64)
    (hpt : EListAt B P (cl.point.map Model.limbs)) (hlv : env.Live B P (16 * cl.point.length))
    (hap : q.toNat + 48 * c.toNat ≤ P.toNat ∨ P.toNat + 16 * cl.point.length ≤ q.toNat)
    (e0 : B.getMem (top + 18446744073709551368#64) = capW) (e8 : B.getMem (top + 18446744073709551376#64) = P)
    (hcap : cl.point.length ≤ capW.toNat) (hcap63 : capW.toNat < 2 ^ 63)
    (h16 : v16 = BitVec.ofNat 64 cl.point.length) (h24 : v24 = BitVec.ofNat 64 cl.column)
    (hcol : cl.column < 2 ^ 64) (h32 : v32 = (Model.limbs cl.value).1) (h40 : v40 = (Model.limbs cl.value).2) :
    CCsN env top (F7 B top a v16 v24 v32 v40 w)
        ((F7 B top a v16 v24 v32 v40 w).getMem (top + 18446744073709551320#64))
        ((F7 B top a v16 v24 v32 v40 w).getMem (top + 18446744073709551328#64))
        ((F7 B top a v16 v24 v32 v40 w).getMem (top + 18446744073709551336#64)) (cs ++ [cl]) ∧
      KF top Ms M1 (F7 B top a v16 v24 v32 v40 w) ∧
      (env.next M1).toNat ≤ (env.next (F7 B top a v16 v24 v32 v40 w)).toNat := by
  subst hw
  have hlay := env.layout
  have htl := top.isLt
  have hnl := (env.next B).isLt
  have ea : a.toNat = q.toNat + 48 * l.toNat := by rw [ha]; exact toNat_add_ofNat (by omega)
  have e336 : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by tn
  have g : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → b.toNat ≠ top.toNat - 280 →
      (F7 B top a v16 v24 v32 v40 (l + 1#64)).getMem b = B.getMem b :=
    fun b hb hl => F7_get (by omega) (.inr (by omega)) fun e => hl (by rw [e, e336])
  have hK := keep5N_F7 (B := B) (top := top) (a := a) (v16 := v16) (v24 := v24) (v32 := v32) (v40 := v40)
    (w := l + 1#64)
    (lo := 0) (hi := 2 ^ 64) (by omega) hnB hlim (Nat.zero_le _) (by omega)
  have el : (F7 B top a v16 v24 v32 v40 (l + 1#64)).getMem (top + 18446744073709551336#64) = l + 1#64 := by
    unfold F7; rw [MachineState.getMem_setMem_eq]
  rw [g _ (by tn) (by tn), g _ (by tn) (by tn), hwc, hwq, el]
  exact ⟨ccsN_F7 hcc ha hlc hq hnB hlim hpt hlv hap e0 e8 hcap hcap63 h16 h24 hcol h32 h40,
    kf_F7 hKF (by omega), hn1.trans hK.1⟩

/-- **The public point's source `SrcF` through a claim's push.** -/
theorem srcF_F7 {B : MachineState} {top a q c l w v16 v24 v32 v40 P : Word} {ch : E} {nn : Nat}
    (ha : a = q + BitVec.ofNat 64 (48 * l.toNat)) (hlc : l.toNat < c.toNat)
    (hq : q.toNat + 48 * c.toNat ≤ (env.next B).toNat) (hnB : (env.next B).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hwc : B.getMem (top + 18446744073709551320#64) = c) (hwq : B.getMem (top + 18446744073709551328#64) = q)
    (hE : EListAt B P ((pubPt ch nn).map Model.limbs)) (hL : env.Live B P (16 * nn))
    (hap : q.toNat + 48 * c.toNat ≤ P.toNat ∨ P.toNat + 16 * nn ≤ q.toNat) :
    SrcF env top (F7 B top a v16 v24 v32 v40 w) P ch nn := by
  have hlay := env.layout
  have htl := top.isLt
  have hnl := (env.next B).isLt
  have ea : a.toNat = q.toNat + 48 * l.toNat := by rw [ha]; exact toNat_add_ofNat (by omega)
  have e336 : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by tn
  have g : ∀ b : Word, (b.toNat < a.toNat ∨ a.toNat + 48 ≤ b.toNat) → b.toNat ≠ top.toNat - 280 →
      (F7 B top a v16 v24 v32 v40 w).getMem b = B.getMem b :=
    fun b hb hl => F7_get (by omega) hb fun e => hl (by rw [e, e336])
  have hK := keep5N_F7 (B := B) (top := top) (a := a) (v16 := v16) (v24 := v24) (v32 := v32) (v40 := v40) (w := w)
    (lo := 0) (hi := 2 ^ 64) (by omega) hnB hlim (Nat.zero_le _) (by omega)
  unfold Env.Live at hL
  have hlen : ((pubPt ch nn).map Model.limbs).length = nn := by
    unfold pubPt; rw [List.length_map, List.length_set, List.length_replicate]
  unfold SrcF
  rw [g _ (.inr (by tn)) (by tn), g _ (.inr (by tn)) (by tn), hwc, hwq]
  refine ⟨hE.keep fun b hb => g b ?_ ?_, by unfold Env.Live; have := hK.1; omega, .inr (by omega)⟩
  · unfold InRange at hb; simp only [Layouts.E.byteSize, hlen] at hb; omega
  · unfold InRange at hb; simp only [Layouts.E.byteSize, hlen] at hb; omega

theorem pubPt_len (ch : E) (n : Nat) : (pubPt ch n).length = n := by
  unfold pubPt; rw [List.length_set, List.length_replicate]

theorem pubC_take1 (A : List ColumnClaim) (pi : List (BitVec 8)) (ch : E) (nn : Nat) :
    A ++ (pubC pi ch nn).take 0 ++
        [⟨0, pubPt ch nn, pubV (Model.digestHalvesRust pi).1.1 (Model.digestHalvesRust pi).2.1 ch⟩] =
      A ++ (pubC pi ch nn).take 1 := by
  simp [pubC]

theorem pubC_take2 (A : List ColumnClaim) (pi : List (BitVec 8)) (ch : E) (nn : Nat) :
    A ++ (pubC pi ch nn).take 1 ++
        [⟨1, pubPt ch nn, pubV (Model.digestHalvesRust pi).1.2 (Model.digestHalvesRust pi).2.2 ch⟩] =
      A ++ pubC pi ch nn := by
  simp [pubC]

/-! ## The clone's header copied -/

/-- The memory after the clone's header (`sp + 0x458`) is copied to `sp + 0x3f8`. -/
abbrev CP (M : MachineState) (top : Word) : MachineState :=
  ((M.setMem (top + 18446744073709551368#64) (M.getMem (top + 18446744073709551464#64))).setMem
    (top + 18446744073709551376#64) (M.getMem (top + 18446744073709551472#64))).setMem
    (top + 18446744073709551384#64) (M.getMem (top + 18446744073709551480#64))

theorem cp_get {M : MachineState} {top b : Word} (hlim : 1264 ≤ top.toNat)
    (hb : b.toNat < top.toNat - 248 ∨ top.toNat - 224 ≤ b.toNat) : (CP M top).getMem b = M.getMem b := by
  have htl := top.isLt
  have ne : ∀ c : Word, c.toNat ≠ b.toNat → b ≠ c := fun c h e => h (by rw [e])
  unfold CP
  rw [MachineState.getMem_setMem_ne (ne _ (by tn)), MachineState.getMem_setMem_ne (ne _ (by tn)),
    MachineState.getMem_setMem_ne (ne _ (by tn))]

theorem cp_rd {M : MachineState} {top : Word} :
    (CP M top).getMem (top + 18446744073709551368#64) = M.getMem (top + 18446744073709551464#64) ∧
      (CP M top).getMem (top + 18446744073709551376#64) = M.getMem (top + 18446744073709551472#64) ∧
      (CP M top).getMem (top + 18446744073709551384#64) = M.getMem (top + 18446744073709551480#64) := by
  unfold CP
  refine ⟨?_, ?_, ?_⟩ <;>
    simp (config := { decide := true }) only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne,
      ne_eq, BitVec.add_right_inj, not_false_eq_true]

theorem cp_keep {M : MachineState} {top : Word} {lo hi : Nat} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hnM : (env.next M).toNat ≤ env.heapEnd.toNat) : Keep5N env top M (CP M top) lo hi := by
  have hlay := env.layout
  refine ⟨?_, fun b hb _ => cp_get (by omega) (.inl (by omega)), fun b hb => cp_get (by omega) (.inr (by omega))⟩
  unfold Env.next; rw [cp_get (by omega) (.inl (by omega))]

theorem cp_kf {M Ms M1 : MachineState} {top : Word} (h : KF top Ms M1 M) (hlim : 1264 ≤ top.toNat) :
    KF top Ms M1 (CP M top) :=
  h.frame fun b hb => cp_get hlim (by unfold W5F TW at hb; omega)

/-! ## The joins -/

/-- **After the first public claim's push** (label 473): `J473B` with `FT`, one public claim pushed, the challenge's
    limbs in `s8`, `s9`, the halves' high words in `s10`, `s5`, the length in `s11`, the public point's source
    `SrcF` at `s6`. -/
def J473C (Ms : MachineState) (c0 q0 rq rn : Word) (La : Model.LayoutRust) : InvW :=
  fun bc pi pf env ret top regs m R M => J473B Ms c0 q0 rq rn La env ret top regs m R M ∧
    FT env bc pi pf ret top regs m Ms c0 q0 rq rn 1 (fun ch nn =>
      R .x24 = (Model.limbs ch).1 ∧ R .x25 = (Model.limbs ch).2 ∧
      R .x26 = (Model.digestHalvesRust pi).1.2 ∧ R .x21 = (Model.digestHalvesRust pi).2.2 ∧ (R .x27).toNat = nn ∧
      SrcF env top M (R .x22) ch nn) M

/-- **After the second `multilinear_eval::<K>`** (label 494): `J494B` with `FT`, one public claim pushed, the length
    in `s11`, the second line's limbs in `s7`, `s3`, the clone `PtF` of capacity `s11`. -/
def J494C (Ms : MachineState) (c0 q0 rq rn : Word) (La : Model.LayoutRust) : InvW :=
  fun bc pi pf env ret top regs m R M => J494B Ms c0 q0 rq rn La env ret top regs m R M ∧
    FT env bc pi pf ret top regs m Ms c0 q0 rq rn 1 (fun ch nn =>
      (R .x27).toNat = nn ∧
      R .x23 = (Model.limbs (pubV (Model.digestHalvesRust pi).1.2 (Model.digestHalvesRust pi).2.2 ch)).1 ∧
      R .x19 = (Model.limbs (pubV (Model.digestHalvesRust pi).1.2 (Model.digestHalvesRust pi).2.2 ch)).2 ∧
      vecCap M (top + 18446744073709551464#64) = R .x27 ∧ PtF env top M ch nn) M

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.gwKC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.gwKC

/-- info: 'Rv64mc.Proof.WalkC.ccsN_F7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.ccsN_F7
