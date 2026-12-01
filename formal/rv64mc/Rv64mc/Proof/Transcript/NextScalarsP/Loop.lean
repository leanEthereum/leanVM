/-
  Rv64mc.Proof.Transcript.NextScalarsP.Loop

  `next_scalars`' loop, partially: at its head (instruction 52, `LInv`) the vector's header (`sp + 0x38`: capacity,
  pointer, length) holds the scalars `xs` read so far, the iterator's shunt (`sp + 0x50`) has its start at `|xs|`,
  the residual (`sp + 8`) is still `Ok`'s niche, the transcript is at a state `t` `Like` the entry's, and the Model's
  run is `xs` followed by the run of the scalars left from `t` (`ext`). A pass calls the iterator: `None` goes to the
  exit (`fin_ok`) with the Model's run ending there (the range exhausted) or failing (the error in the residual);
  `Some v` stores `v` (`store_ok`, instruction 46, `SInv`), after `Vec::reserve` when the vector is full
  (`res_ok`, instruction 62, `RInv`), and comes back with `xs ++ [v]` (`loop`, by induction on the scalars left).

  ## Main definitions

  * `Hdr`, `LInv`, `SInv`, `RInv`

  ## Main results

  * `store_ok`, `res_ok`, `loop`
-/

import Rv64mc.Proof.Transcript.NextScalarsP.Defs
import Rv64mc.Proof.Runtime.GrownWords
import Rv64mc.Proof.Walk.MainStream
import Rv64mc.Spec.Runtime.VecReserveAligned
import Rv64mc.Spec.Transcript.ScalarsIter
import Rv64mc.Proof.Transcript.NextScalarsT

namespace Rv64mc.Proof.Transcript.NextScalarsP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Transcript.NextScalars
open Rv64mc.Spec.Runtime Rv64mc.Proof.Transcript
open Rv64mc.Gen.Verifier.Transcript.Transcript.NextScalars (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- The vector being built, the shunt and the residual, `len` scalars read: the header at `sp + 0x38` (capacity
    `cap`, pointer `ptr`, length `len`), the shunt at `sp + 0x50` (the transcript, the start `start`, the end
    `count`, the residual's address `sp + 8`), the residual `Ok`'s niche; the buffer 8-aligned, fresh since the entry,
    of fewer than `2^63` bytes. -/
def Hdr (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) (cap : Nat) (ptr : Word) (len start : Nat)
    (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551480#64) = BitVec.ofNat 64 cap ∧ M.getMem (top + 18446744073709551488#64) = ptr ∧
    M.getMem (top + 18446744073709551496#64) = BitVec.ofNat 64 len ∧
    M.getMem (top + 18446744073709551504#64) = regs .x11 ∧
    M.getMem (top + 18446744073709551512#64) = BitVec.ofNat 64 start ∧
    M.getMem (top + 18446744073709551520#64) = regs .x12 ∧
    M.getMem (top + 18446744073709551528#64) = top + 18446744073709551432#64 ∧
    M.getMem (top + 18446744073709551432#64) = 18446744073709551615#64 ∧
    Layouts.E.byteSize * cap < 2 ^ 63 ∧ ptr.toNat % 8 = 0 ∧ env.Fresh m M ptr (Layouts.E.byteSize * cap)

/-- The loop's head (instruction 52): `BaseR`, the pointer in `s1`, the last element's offset in `s2`, the length
    in `s3`; `BaseM`, `Hdr` with the start the length, the transcript at `t`, the Model's run `ext xs` of the scalars
    left from `t`, the scalars `xs` at the pointer. -/
def LInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t0 t : Model.TState) (cap : Nat)
    (ptr : Word) (xs : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  BaseR top regs R ∧ R .x9 = ptr ∧ R .x18 = BitVec.ofNat 64 (16 * (xs.length - 1)) ∧
    R .x19 = BitVec.ofNat 64 xs.length ∧ BaseM env ret top regs m M ∧
    Hdr env top regs m cap ptr xs.length xs.length M ∧ TrM t0 (regs .x11) t M ∧
    ext xs ((Model.TM.nextScalars ((regs .x12).toNat - xs.length)).run t) =
      (Model.TM.nextScalars (regs .x12).toNat).run t0 ∧
    1 ≤ xs.length ∧ xs.length ≤ (regs .x12).toNat ∧ xs.length ≤ cap ∧ EListAt M ptr (xs.map Model.limbs)

/-- The element's store (instruction 46): the scalar `v` read (in `s4`, `s5`), the transcript at `t` after it, the
    start one past the length, which is below the capacity. -/
def SInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t0 t : Model.TState) (v : E)
    (cap : Nat) (ptr : Word) (xs : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  BaseR top regs R ∧ R .x9 = ptr ∧ R .x18 = BitVec.ofNat 64 (16 * (xs.length - 1)) ∧
    R .x19 = BitVec.ofNat 64 xs.length ∧ R .x20 = (Model.limbs v).1 ∧ R .x21 = (Model.limbs v).2 ∧
    BaseM env ret top regs m M ∧ Hdr env top regs m cap ptr xs.length (xs.length + 1) M ∧ TrM t0 (regs .x11) t M ∧
    ext (xs ++ [v]) ((Model.TM.nextScalars ((regs .x12).toNat - (xs.length + 1))).run t) =
      (Model.TM.nextScalars (regs .x12).toNat).run t0 ∧
    1 ≤ xs.length ∧ xs.length + 1 ≤ (regs .x12).toNat ∧ xs.length < cap ∧ EListAt M ptr (xs.map Model.limbs)

/-- Before `reserve` (instruction 62): `SInv`'s facts but the pointer's register, the vector full. -/
def RInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t0 t : Model.TState) (v : E)
    (cap : Nat) (ptr : Word) (xs : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  BaseR top regs R ∧ R .x18 = BitVec.ofNat 64 (16 * (xs.length - 1)) ∧
    R .x19 = BitVec.ofNat 64 xs.length ∧ R .x20 = (Model.limbs v).1 ∧ R .x21 = (Model.limbs v).2 ∧
    BaseM env ret top regs m M ∧ Hdr env top regs m cap ptr xs.length (xs.length + 1) M ∧ TrM t0 (regs .x11) t M ∧
    ext (xs ++ [v]) ((Model.TM.nextScalars ((regs .x12).toNat - (xs.length + 1))).run t) =
      (Model.TM.nextScalars (regs .x12).toNat).run t0 ∧
    1 ≤ xs.length ∧ xs.length + 1 ≤ (regs .x12).toNat ∧ xs.length = cap ∧ EListAt M ptr (xs.map Model.limbs)

set_option rv_sym.heap true in
/-- **The element stored**, the length advanced, back to the loop's head. -/
theorem store_ok (hp : p[i]? = some (tmpl L)) {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t0 : Model.TState} (hstk : env.stackLimit.toNat + 192 ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hC : Ctx env top t0 regs m) {t : Model.TState} {v : E}
    {cap : Nat} {ptr : Word} {xs : List E}
    (ih : ∀ R M, LInv env ret top regs m t0 t cap ptr (xs ++ [v]) R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, SInv env ret top regs m t0 t v cap ptr xs R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 92, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  obtain ⟨-, -, -, -, -, -, hB, hH, hTr, hrun, h1, hlc, hcap, hel⟩ := id hinv
  rv_intro hinv
  rv_sym hp stop [104] with [hstk]
  have hlay := env.layout
  obtain ⟨hcw, hpw, hlw, hTw, hsw, hew, hrw, hres, hc16, hal8, hfr⟩ := hH
  obtain ⟨hF, hS, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := hB
  obtain ⟨hlk, hsp, hso, hsl⟩ := hTr
  obtain ⟨hTt, hTl⟩ := hC.fT
  simp only [Layouts.Transcript.byteSize] at hTl
  have hc16' : 16 * cap < 2 ^ 63 := hc16
  have hfr' : (env.next m).toNat ≤ ptr.toNat ∧ ptr.toNat + 16 * cap ≤ (env.next M).toNat := hfr
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hF.2.1
  have hlim : env.stackLimit.toNat ≤ top.toNat := by omega
  have hq : ptr.toNat + 16 * xs.length + 16 < 2 ^ 64 := by omega
  have e16 : ptr + BitVec.ofNat 64 (16 * (xs.length - 1)) + 16#64 = ptr + BitVec.ofNat 64 (16 * xs.length) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  have e24 : ptr + BitVec.ofNat 64 (16 * (xs.length - 1)) + 24#64 = ptr + BitVec.ofNat 64 (16 * xs.length + 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  have a0 : (ptr + BitVec.ofNat 64 (16 * xs.length)).toNat = ptr.toNat + 16 * xs.length := toNat_add_ofNat (by omega)
  have a8 : (ptr + BitVec.ofNat 64 (16 * xs.length + 8)).toNat = ptr.toNat + 16 * xs.length + 8 :=
    toNat_add_ofNat (by omega)
  have e120 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e16, e24]
  -- the three stores, as `M1`
  have hk3 : ∀ b : Word, b ≠ ptr + BitVec.ofNat 64 (16 * xs.length) → b ≠ ptr + BitVec.ofNat 64 (16 * xs.length + 8) →
      b ≠ top + 18446744073709551496#64 →
      (((M.setMem (ptr + BitVec.ofNat 64 (16 * xs.length)) (Model.limbs v).1).setMem
        (ptr + BitVec.ofNat 64 (16 * xs.length + 8)) (Model.limbs v).2).setMem (top + 18446744073709551496#64)
        (BitVec.ofNat 64 xs.length + 1#64)).getMem b = M.getMem b := fun b h1 h2 h3 => by
    rw [MachineState.getMem_setMem_ne h3, MachineState.getMem_setMem_ne h2, MachineState.getMem_setMem_ne h1]
  have hfar : ∀ b : Word, top.toNat ≤ b.toNat + 56 ∨ b.toNat + 8 ≤ top.toNat - 120 ∨ top.toNat - 120 + 8 ≤ b.toNat →
      (top.toNat - 192 ≤ b.toNat ∨ ptr.toNat + 16 * cap ≤ b.toNat ∨ b.toNat + 8 ≤ ptr.toNat + 16 * xs.length) →
      b ≠ ptr + BitVec.ofNat 64 (16 * xs.length) ∧ b ≠ ptr + BitVec.ofNat 64 (16 * xs.length + 8) ∧
        b ≠ top + 18446744073709551496#64 := fun b h1 h2 =>
    ⟨Tactic.ne_of_toNat (by rw [a0]; omega), Tactic.ne_of_toNat (by rw [a8]; omega),
      Tactic.ne_of_toNat (by rw [e120]; omega)⟩
  have hnx3 : env.next (((M.setMem (ptr + BitVec.ofNat 64 (16 * xs.length)) (Model.limbs v).1).setMem
        (ptr + BitVec.ofNat 64 (16 * xs.length + 8)) (Model.limbs v).2).setMem (top + 18446744073709551496#64)
        (BitVec.ofNat 64 xs.length + 1#64)) = env.next M := by
    have := hfar env.nextAddr (Or.inr (Or.inl (by omega))) (Or.inr (Or.inl (by omega)))
    exact hk3 _ this.1 this.2.1 this.2.2
  have kTop : ∀ b : Word, top.toNat ≤ b.toNat → b.toNat < 2 ^ 64 →
      (((M.setMem (ptr + BitVec.ofNat 64 (16 * xs.length)) (Model.limbs v).1).setMem
        (ptr + BitVec.ofNat 64 (16 * xs.length + 8)) (Model.limbs v).2).setMem (top + 18446744073709551496#64)
        (BitVec.ofNat 64 xs.length + 1#64)).getMem b = M.getMem b := fun b h1 _ => by
    have := hfar b (Or.inl (by omega)) (Or.inl (by omega))
    exact hk3 _ this.1 this.2.1 this.2.2
  have kFr : ∀ c : Nat, 56 ≤ c → c ≤ 192 → (c ≤ 112 ∨ 128 ≤ c) →
      (((M.setMem (ptr + BitVec.ofNat 64 (16 * xs.length)) (Model.limbs v).1).setMem
        (ptr + BitVec.ofNat 64 (16 * xs.length + 8)) (Model.limbs v).2).setMem (top + 18446744073709551496#64)
        (BitVec.ofNat 64 xs.length + 1#64)).getMem (top + BitVec.ofNat 64 (2 ^ 64 - c)) =
        M.getMem (top + BitVec.ofNat 64 (2 ^ 64 - c)) := fun c h1 h2 h3 => by
    have e : (top + BitVec.ofNat 64 (2 ^ 64 - c)).toNat = top.toNat - c := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have := hfar (top + BitVec.ofNat 64 (2 ^ 64 - c)) (by rw [e]; omega) (Or.inl (by rw [e]; omega))
    exact hk3 _ this.1 this.2.1 this.2.2
  have kSlot : ∀ c : Nat, 0 < c → c ≤ 56 →
      (((M.setMem (ptr + BitVec.ofNat 64 (16 * xs.length)) (Model.limbs v).1).setMem
        (ptr + BitVec.ofNat 64 (16 * xs.length + 8)) (Model.limbs v).2).setMem (top + 18446744073709551496#64)
        (BitVec.ofNat 64 xs.length + 1#64)).getMem (top + BitVec.ofNat 64 (2 ^ 64 - c)) =
        M.getMem (top + BitVec.ofNat 64 (2 ^ 64 - c)) := fun c h1 h2 => by
    have e : (top + BitVec.ofNat 64 (2 ^ 64 - c)).toNat = top.toNat - c := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have := hfar (top + BitVec.ofNat 64 (2 ^ 64 - c)) (Or.inl (by rw [e]; omega)) (Or.inl (by rw [e]; omega))
    exact hk3 _ this.1 this.2.1 this.2.2
  have hlen : (xs ++ [v]).length = xs.length + 1 := by simp
  refine ih _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hc16, hal8, ?_⟩, ⟨hlk, ?_, ?_, hsl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show BitVec.ofNat 64 (16 * (xs.length - 1)) + 16#64 = _
    rw [hlen]; apply BitVec.eq_of_toNat_eq; simp; omega
  · show BitVec.ofNat 64 xs.length + 1#64 = _
    rw [hlen, ofNat_succ]
  · have n0 : ptr + BitVec.ofNat 64 (16 * xs.length) ≠ env.nextAddr := Tactic.ne_of_toNat (by rw [a0]; omega)
    exact Tactic.frame_slot (Tactic.frame_fresh (Tactic.frame_fresh hF rfl (by rw [a0]; omega) (by rw [a0]; omega))
      (Tactic.next_setMem n0) (by rw [a8]; omega) (by rw [a8]; omega)) (by rw [e120]; omega) (by rw [e120]; omega)
  · exact Tactic.static_store (Tactic.static_store (Tactic.static_store hS (Or.inl (by rw [a0]; omega)))
      (Or.inl (by rw [a8]; omega))) (Or.inr (by rw [e120]; omega))
  · exact (kSlot 8 (by omega) (by omega)).trans hs1
  · exact (kSlot 16 (by omega) (by omega)).trans hs2
  · exact (kSlot 24 (by omega) (by omega)).trans hs3
  · exact (kSlot 32 (by omega) (by omega)).trans hs4
  · exact (kSlot 40 (by omega) (by omega)).trans hs5
  · exact (kSlot 48 (by omega) (by omega)).trans hs6
  · exact (kSlot 56 (by omega) (by omega)).trans hs7
  · exact (kFr 136 (by omega) (by omega) (by omega)).trans hcw
  · exact (kFr 128 (by omega) (by omega) (by omega)).trans hpw
  · rw [MachineState.getMem_setMem_eq, hlen, ofNat_succ]
  · exact (kFr 112 (by omega) (by omega) (by omega)).trans hTw
  · rw [hlen]; exact (kFr 104 (by omega) (by omega) (by omega)).trans hsw
  · exact (kFr 96 (by omega) (by omega) (by omega)).trans hew
  · exact (kFr 88 (by omega) (by omega) (by omega)).trans hrw
  · exact (kFr 184 (by omega) (by omega) (by omega)).trans hres
  · exact ⟨hfr'.1, by rw [hnx3]; exact hfr'.2⟩
  · exact hsp.keep (by simpa using (by omega : (regs .x11).toNat + 328 < 2 ^ 64)) fun b hb => kTop b (by
      unfold InRange at hb; simp only [Layouts.Transcript.sponge, BitVec.add_zero] at hb; omega) b.isLt
  · exact (kTop _ (by simp only [Layouts.Transcript.stream_offset]; rw [toNat_add_ofNat (by omega)]; omega)
      (BitVec.isLt _)).trans hso
  · rw [hlen]; exact hrun
  · simp
  · rw [hlen]; exact hlc
  · rw [hlen]; omega
  · have hs := Walk.Main.EListAt.snoc (es := xs.map Model.limbs) (e := Model.limbs v) (v0 := (Model.limbs v).1)
      (v1 := (Model.limbs v).2) hel (by simp only [List.length_map]; omega) rfl rfl
    simp only [List.length_map] at hs
    rw [List.map_append, List.map_singleton]
    refine hs.keep fun b hb => ?_
    unfold InRange at hb
    simp only [List.length_append, List.length_map, List.length_singleton, Layouts.E.byteSize] at hb
    exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e120]; omega))

/-- **A grown buffer holds its elements** at its new pointer, both pointers 8-aligned. -/
theorem elist_grown {m m' : MachineState} {a : Word} {need : Nat} {es : List (Word × Word)}
    (hg : Grown env m m' a need 16) (hq : (m.getMem (rvPtrAt a)).toNat % 8 = 0)
    (hq' : (m'.getMem (rvPtrAt a)).toNat % 8 = 0) (hle : es.length ≤ (m.getMem (rvCapAt a)).toNat)
    (hb : (m.getMem (rvPtrAt a)).toNat + (m.getMem (rvCapAt a)).toNat * 16 < 2 ^ 64)
    (hb' : (m'.getMem (rvPtrAt a)).toNat + (m.getMem (rvCapAt a)).toNat * 16 < 2 ^ 64)
    (he : EListAt m (m.getMem (rvPtrAt a)) es) : EListAt m' (m'.getMem (rvPtrAt a)) es := by
  obtain ⟨-, he⟩ := he
  refine ⟨by simp only [Layouts.E.byteSize]; omega, fun k hk => ?_⟩
  obtain ⟨e0, e1⟩ := he k hk
  simp only [EAt, Layouts.E.byteSize, Layouts.E.c0, Layouts.E.c1] at e0 e1 ⊢
  simp only [add_ofNat_lit] at e0 e1 ⊢
  refine ⟨?_, ?_⟩
  · rw [Rv64mc.Proof.Runtime.GrownWords.Grown.word hg hq hq' (o := 16 * k + 0) (by omega) (by omega) hb hb']; exact e0
  · rw [Rv64mc.Proof.Runtime.GrownWords.Grown.word hg hq hq' (o := 16 * k + 8) (by omega) (by omega) hb hb']; exact e1

set_option rv_sym.heap true in
/-- **The vector full**: `reserve(1)` grows it to an aligned block holding its elements, then on to the store. -/
theorem res_ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t0 : Model.TState} {needR : Nat} (hR : ReserveSpecA env 8 16 p L.reserve.idx needR)
    (hstk : env.stackLimit.toNat + 192 + needR ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hhe : env.heapEnd.toNat < 2 ^ 63) (hC : Ctx env top t0 regs m)
    {t : Model.TState} {v : E} {cap : Nat} {ptr : Word} {xs : List E}
    (hS : ∀ cap' ptr' R M, SInv env ret top regs m t0 t v cap' ptr' xs R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 92, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, RInv env ret top regs m t0 t v cap ptr xs R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 124, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  obtain ⟨-, -, -, -, -, hB, hH, hTr, hrun, h1, hlc, hcap, hel⟩ := id hinv
  rv_intro hinv
  rv_sym hp stop [92] with [hL, (by omega : env.stackLimit.toNat + 192 ≤ top.toNat)] using [hR]
  all_goals
    have hlay := env.layout
    obtain ⟨hcw, hpw, hlw, hTw, hsw, hew, hrw, hres, hc16, hal8, hfr⟩ := hH
    have hc16' : 16 * cap < 2 ^ 63 := hc16
    have hfr' : (env.next m).toNat ≤ ptr.toNat ∧ ptr.toNat + 16 * cap ≤ (env.next M).toNat := hfr
    obtain ⟨h1w, h2w, h3w, h4w⟩ := NextScalarsT.hdr_words top
    have hcN : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat]; omega
    have hlN : (BitVec.ofNat 64 xs.length).toNat = xs.length := by rw [BitVec.toNat_ofNat]; omega
    have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.2.1
  · rw [h1w, h2w, hcw, hpw, hcN]; right; unfold Env.Live; omega
  · rw [h1w, hcw, hcN]; omega
  · rw [hlw, hcw, hcN, hlN]; omega
  obtain ⟨hF, hSt, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := hB
  obtain ⟨hlk, hsp, hso, hsl⟩ := hTr
  obtain ⟨hTt, hTl⟩ := hC.fT
  simp only [Layouts.Transcript.byteSize] at hTl
  have hlim : env.stackLimit.toNat ≤ top.toNat := by omega
  have e192 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hnf : ¬ (1#64).toNat ≤ (vecCap M (top + 18446744073709551480#64)).toNat -
      (vecLen M (top + 18446744073709551480#64)).toNat := by
    rw [show (1#64 : Word).toNat = 1 from rfl]; simp only [vecCap, vecLen, h3w, h4w, hcw, hlw, hcN, hlN]; omega
  have hg0 := hret1_18 hnf
  have hg := hg0
  have hA := hret1_19 hnf
  have hl1 := hret1_16
  simp only [vecLen, h4w, hlw] at hl1
  simp only [vecPtr, Layouts.Vec.ptr, BitVec.add_assoc, show (18446744073709551480#64 + 8#64 : Word) =
    18446744073709551488#64 by decide] at hA
  simp only [Grown, vecLen, h1w, h2w, h4w, hcw, hpw, hcN, hlw, hlN, show (1#64 : Word).toNat = 1 from rfl] at hg
  have hF1 := hret1_14
  have kR : ∀ b : Word, top.toNat - 192 ≤ b.toNat →
      (b.toNat + 8 ≤ top.toNat - 136 ∨ top.toNat - 120 ≤ b.toNat) → m1.getMem b = M.getMem b := fun b h1 h2 =>
    hF1.getMem_above (by rw [e192]; omega) (by rw [e192]; omega) fun h => by
      have := NextScalarsT.growOut_hdr (by omega) rfl h; omega
  have kS : ∀ c : Nat, 0 < c → c ≤ 192 → (c ≤ 120 ∨ 144 ≤ c) →
      m1.getMem (top + BitVec.ofNat 64 (2 ^ 64 - c)) = M.getMem (top + BitVec.ofNat 64 (2 ^ 64 - c)) :=
    fun c h1 h2 h3 => by
      have e : (top + BitVec.ofNat 64 (2 ^ 64 - c)).toNat = top.toNat - c := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      exact kR _ (by rw [e]; omega) (by rw [e]; omega)
  obtain ⟨hgc, ⟨hgf1, hgf2⟩, hgb⟩ := hg
  have hn1 : (env.next m1).toNat ≤ env.heapEnd.toNat := hF1.2.1
  refine hS (m1.getMem (top + 18446744073709551480#64)).toNat (m1.getMem (top + 18446744073709551488#64)) _ _
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, ⟨?_, hret1_15, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨by simp, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hA, ?_⟩, ⟨hlk, ?_, ?_, hsl⟩, hrun, h1, hlc, by omega, ?_⟩
  · refine hF.trans hF1 (by rw [e192]; omega) fun a h => Or.inl ?_
    have := NextScalarsT.growOut_hdr (by omega) rfl h
    omega
  · exact (kS 8 (by omega) (by omega) (by omega)).trans hs1
  · exact (kS 16 (by omega) (by omega) (by omega)).trans hs2
  · exact (kS 24 (by omega) (by omega) (by omega)).trans hs3
  · exact (kS 32 (by omega) (by omega) (by omega)).trans hs4
  · exact (kS 40 (by omega) (by omega) (by omega)).trans hs5
  · exact (kS 48 (by omega) (by omega) (by omega)).trans hs6
  · exact (kS 56 (by omega) (by omega) (by omega)).trans hs7
  · exact hl1
  · exact (kS 112 (by omega) (by omega) (by omega)).trans hTw
  · exact (kS 104 (by omega) (by omega) (by omega)).trans hsw
  · exact (kS 96 (by omega) (by omega) (by omega)).trans hew
  · exact (kS 88 (by omega) (by omega) (by omega)).trans hrw
  · exact (kS 184 (by omega) (by omega) (by omega)).trans hres
  · show 16 * _ < 2 ^ 63; omega
  · exact ⟨by omega, by simp only [Layouts.E.byteSize]; omega⟩
  · exact hsp.keep (by simpa using (by omega : (regs .x11).toNat + 328 < 2 ^ 64)) fun b hb => kR b (by
      unfold InRange at hb; simp only [Layouts.Transcript.sponge, BitVec.add_zero] at hb; omega) (by
      unfold InRange at hb; simp only [Layouts.Transcript.sponge, BitVec.add_zero] at hb; omega)
  · exact (kR _ (by simp only [Layouts.Transcript.stream_offset]; rw [toNat_add_ofNat (by omega)]; omega)
      (by simp only [Layouts.Transcript.stream_offset]; rw [toNat_add_ofNat (by omega)]; omega)).trans hso
  · have hE := elist_grown (es := xs.map Model.limbs) hg0 (by rw [h2w, hpw]; exact hal8) (by rw [h2w]; exact hA)
      (by rw [h1w, hcw, hcN, List.length_map]; omega) (by rw [h2w, h1w, hpw, hcw, hcN]; omega)
      (by rw [h2w, h1w, hcw, hcN]; omega) (by rw [h2w, hpw]; exact hel)
    rwa [h2w] at hE

set_option rv_sym.heap true in
/-- **One pass from the loop's head**: the iterator's call, then the exit, the store, or `reserve`. -/
theorem pass_ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t0 : Model.TState} {needI : Nat} (hit : ScalarsIter.spec env p L.next.idx needI)
    (hstk : env.stackLimit.toNat + 192 + needI ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hC : Ctx env top t0 regs m)
    (hfin : ∀ t cap ptr xs R M, FinInv env ret top regs m t0 t cap ptr xs R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 146, ret, top⟩ :: rest, R, M⟩)
    {t : Model.TState} {cap : Nat} {ptr : Word} {xs : List E}
    (hS : ∀ t' v R M, SInv env ret top regs m t0 t' v cap ptr xs R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 92, ret, top⟩ :: rest, R, M⟩)
    (hR : ∀ t' v R M, RInv env ret top regs m t0 t' v cap ptr xs R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 124, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, LInv env ret top regs m t0 t cap ptr xs R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  obtain ⟨-, -, -, -, hB, hH, hTr, hrun, h1, hlc, hcap, hel⟩ := id hinv
  rv_intro hinv
  rv_sym hp stop [92, 124, 146] with [hL, (by omega : env.stackLimit.toNat + 192 ≤ top.toNat)] using [hit t]
  all_goals
    have hlay := env.layout
    obtain ⟨hcw, hpw, hlw, hTw, hsw, hew, hrw, hres, hc16, hal8, hfr⟩ := hH
    have hc16' : 16 * cap < 2 ^ 63 := hc16
    have hfr' : (env.next m).toNat ≤ ptr.toNat ∧ ptr.toNat + 16 * cap ≤ (env.next M).toNat := hfr
    obtain ⟨hF, hSt, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := id hB
    obtain ⟨hTt, hTl⟩ := hC.fT
    obtain ⟨hSt0, hSl0⟩ := hC.fS
    have hST := hC.aST
    have hSP := hC.aSP
    have hPS := hC.pS
    unfold Apart at hST hSP
    unfold ProofSafe at hPS
    unfold proofAddr at hSP hPS
    simp only [Layouts.Transcript.byteSize, Layouts.ResultVecE.byteSize, Layouts.Proof.byteSize,
      Layouts.Transcript.proof] at hTl hSl0 hST hSP hPS
    have hlim : env.stackLimit.toNat ≤ top.toNat := by omega
    have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hF.2.1
    have hnmM : (env.next m).toNat ≤ (env.next M).toNat := hF.1
    have h328 : (regs .x11 + 328#64).toNat = (regs .x11).toNat + 328 := toNat_add_ofNat (by omega)
    have hq328 : M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) :=
      hF.getMem_above hlim (by omega) fun h => by
        simp only [NOut, NextScalar.Out, InRange, Layouts.ResultVecE.byteSize, Layouts.Sponge.byteSize,
          Layouts.Transcript.stream_offset] at h
        rcases h with h | h | h
        · omega
        · omega
        · have := congrArg BitVec.toNat h
          rw [h328, toNat_add_ofNat (by omega)] at this; omega
    have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e112 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e184 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e192 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  -- the iterator's precondition: the transcript, its proof safe and apart from the frame's objects
  · simp only [ScalarsIter.shuntT, hTw]; exact TrM.at hC hB hTr hnx hlim
  · simp only [ScalarsIter.shuntT, proofAddr, Layouts.Transcript.proof, hTw, hq328, Layouts.Proof.byteSize]
    rcases hPS with h | h
    · left; unfold Env.Live at h ⊢; omega
    · right; rw [e192]; omega
  · simp only [ScalarsIter.shuntT, proofAddr, Layouts.Transcript.proof, hTw, hq328, Layouts.Proof.byteSize,
      Layouts.OptionE.byteSize]
    rcases hPS with h | h <;> (try unfold Env.Live at h) <;> omega
  · simp only [ScalarsIter.shuntT, proofAddr, Layouts.Transcript.proof, hTw, hq328, Layouts.Proof.byteSize]
    rcases hPS with h | h <;> (try unfold Env.Live at h) <;> omega
  · simp only [ScalarsIter.shuntT, hTw, hrw, hq328, Layouts.Proof.byteSize]
    rcases hPS with h | h <;> (try unfold Env.Live at h) <;> omega
  all_goals
    simp only [ScalarsIter.shuntT, ScalarsIter.shuntStart, ScalarsIter.shuntEnd, ScalarsIter.shuntRes,
      ScalarsIter.Step, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.add_assoc,
      BitVec.reduceAdd, hTw, hsw, hew, hrw] at hret1_16 hret1_17
  all_goals
    have hF1 := hret1_14
    have hn1 : (env.next m1).toNat ≤ env.heapEnd.toNat := hF1.2.1
    have hnM1 : (env.next M).toNat ≤ (env.next m1).toNat := hF1.1
    have kI : ∀ b : Word, top.toNat - 192 ≤ b.toNat → (b.toNat + 8 ≤ top.toNat - 184 ∨
        (top.toNat - 168 ≤ b.toNat ∧ b.toNat + 8 ≤ top.toNat - 104) ∨
        (top.toNat - 96 ≤ b.toNat ∧ b.toNat + 8 ≤ top.toNat - 80) ∨ (top.toNat - 56 ≤ b.toNat ∧ b.toNat < top.toNat)) →
        m1.getMem b = M.getMem b := fun b h1 h2 =>
      hF1.getMem_above (by rw [e192]; omega) (by rw [e192]; omega) fun h => by
        simp only [ScalarsIter.Out, ScalarsIter.shuntT, ScalarsIter.shuntRes, InRange, Lprog.updReg_apply,
          Tactic.rf, reduceCtorEq, ↓reduceIte, hTw, hrw, Layouts.OptionE.byteSize, Layouts.Sponge.byteSize,
          Layouts.Transcript.stream_offset, BitVec.add_assoc, BitVec.reduceAdd, e80, e184] at h
        rcases h with h | h | h | h | h
        · omega
        · have := congrArg BitVec.toNat h
          rw [show (top + 18446744073709551512#64).toNat = top.toNat - 104 by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega] at this; omega
        · omega
        · have := congrArg BitVec.toNat h
          rw [toNat_add_ofNat (by omega)] at this; omega
        · omega
    have kS : ∀ c : Nat, 0 < c → c ≤ 56 →
        m1.getMem (top + BitVec.ofNat 64 (2 ^ 64 - c)) = M.getMem (top + BitVec.ofNat 64 (2 ^ 64 - c)) :=
      fun c h1 h2 => kI _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (Or.inr (Or.inr (Or.inr ⟨by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
          by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega⟩)))
    have kF : ∀ c : Nat, 56 ≤ c → c ≤ 192 → (c ≤ 96 ∧ 88 ≤ c ∨ 112 ≤ c ∧ c ≤ 168 ∨ 192 ≤ c + 8 ∧ 192 ≤ c) →
        m1.getMem (top + BitVec.ofNat 64 (2 ^ 64 - c)) = M.getMem (top + BitVec.ofNat 64 (2 ^ 64 - c)) :=
      fun c h1 h2 h3 => by
        have e : (top + BitVec.ofNat 64 (2 ^ 64 - c)).toNat = top.toNat - c := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        exact kI _ (by rw [e]; omega) (by rw [e]; omega)
    have hOut : ∀ b, ScalarsIter.Out (updReg (Tactic.rf (R .x0) L.s2.hi (top + 18446744073709551424#64) (R .x3)
        (R .x4) (R .x5) (R .x6) (R .x7) (regs .x10) ptr (top + 18446744073709551536#64)
        (top + 18446744073709551504#64) (R .x12) (R .x13) (R .x14) (R .x15) (R .x16) (R .x17)
        (BitVec.ofNat 64 (16 * (xs.length - 1))) (BitVec.ofNat 64 xs.length) (R .x20) (R .x21) (regs .x22)
        (regs .x23) (regs .x24) (regs .x25) (regs .x26) (regs .x27) (R .x28) (R .x29) (R .x30) (R .x31))
        .x1 (L.base + 224#64)) M b → (top.toNat - 192 ≤ b.toNat ∧ b.toNat < top.toNat) ∨
        NOut regs m b := fun b h => by
      simp only [ScalarsIter.Out, ScalarsIter.shuntT, ScalarsIter.shuntRes, InRange, Lprog.updReg_apply,
        Tactic.rf, reduceCtorEq, ↓reduceIte, hTw, hrw, Layouts.OptionE.byteSize, Layouts.Sponge.byteSize,
        BitVec.add_assoc, BitVec.reduceAdd, e80, e184] at h
      rcases h with h | h | h | h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · rw [h]; exact Or.inl (by rw [show (top + 18446744073709551512#64).toNat = top.toNat - 104 by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]; omega)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inl ⟨by omega, by omega⟩
    have hB1 : BaseM env ret top regs m m1 :=
      ⟨hF.trans hF1 (by rw [e192]; omega) (fun a h => by
          rcases hOut a h with h | h
          · exact Or.inl ⟨by omega, h.2⟩
          · exact Or.inr (Or.inr (Or.inr h))), hret1_15,
        (kS 8 (by omega) (by omega)).trans hs1, (kS 16 (by omega) (by omega)).trans hs2,
        (kS 24 (by omega) (by omega)).trans hs3, (kS 32 (by omega) (by omega)).trans hs4,
        (kS 40 (by omega) (by omega)).trans hs5, (kS 48 (by omega) (by omega)).trans hs6,
        (kS 56 (by omega) (by omega)).trans hs7⟩
    have hh : HeapKept env M m1 := HeapKept.of_frame hF1 hnM fun b h => by
      rcases hOut b h with h | h
      · omega
      · simp only [NOut, NextScalar.Out, InRange, Layouts.ResultVecE.byteSize, Layouts.Sponge.byteSize] at h
        rcases h with h | h | h
        · omega
        · omega
        · rw [h, toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)]; omega
    have hel1 : EListAt m1 ptr (xs.map Model.limbs) :=
      keepEList hh hel (by unfold Env.Live; simp only [List.length_map, Layouts.E.byteSize]; omega)
    have hlN : (BitVec.ofNat 64 xs.length).toNat = xs.length := by rw [BitVec.toNat_ofNat]; omega
    have hcN : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat]; omega
    have hTr1 : ∀ t' : Model.TState, Like t0 t' → TranscriptAt env m1 (regs .x11) t' → TrM t0 (regs .x11) t' m1 :=
      fun t' hl h => TrM.of_at hl h
    have hcnt := hTr.2.2.2
  -- `None`: the range exhausted (the Model's run ends) or the error in the residual (the Model's fails)
  · by_cases hlt : xs.length < (regs .x12).toNat
    · obtain ⟨-, hst⟩ := hret1_16 (by rw [BitVec.lt_def, hlN]; exact hlt)
      rcases hn : Model.TM.nextScalar.run t with _ | ⟨v, t'⟩ <;> rw [hn] at hst
      · obtain ⟨-, hre⟩ := hst
        refine hfin t cap ptr xs _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_,
          (kF 128 (by omega) (by omega) (by omega)).trans hpw, rfl, hB1, fun h => absurd h hre, fun _ => ?_⟩
        · exact (kF 136 (by omega) (by omega) (by omega)).trans hcw
        · rw [← hrun, show (regs .x12).toNat - xs.length = ((regs .x12).toNat - xs.length - 1) + 1 by omega,
            ext_fail hn]
      · simp only [OptionEAt, Layouts.OptionE.tagOffset, Layouts.OptionE.Some.tag, BitVec.add_zero] at hst
        rw [hst.1.1] at hc; exact absurd hc (by decide)
    · obtain ⟨-, hTm, hrk⟩ := hret1_17 (by rw [BitVec.le_def, hlN]; omega)
      have hk0 : (regs .x12).toNat - xs.length = 0 := by omega
      refine hfin t cap ptr xs _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_,
        (kF 128 (by omega) (by omega) (by omega)).trans hpw, rfl, hB1, fun _ => ⟨hTr1 t hTr.1 hTm, ?_, hcap,
          by omega, Or.inr ⟨hfr'.1, by simp only [Layouts.E.byteSize]; omega⟩,
          hel1⟩, fun h => absurd (hrk.trans hres) h⟩
      · exact (kF 136 (by omega) (by omega) (by omega)).trans hcw
      · rw [← hrun, hk0, ext_zero]
  -- `Some v` with room: on to the store
  all_goals
    have hlt : xs.length < (regs .x12).toNat := by
      by_contra hge
      obtain ⟨hnone, -, -⟩ := hret1_17 (by rw [BitVec.le_def, hlN]; omega)
      simp only [OptionEAt, Layouts.OptionE.tagOffset, Layouts.OptionE.None.tag, BitVec.add_zero] at hnone
      exact hc_1 hnone
    obtain ⟨hst1, hst⟩ := hret1_16 (by rw [BitVec.lt_def, hlN]; exact hlt)
    rcases hn : Model.TM.nextScalar.run t with _ | ⟨v, t'⟩ <;> rw [hn] at hst
    · simp only [OptionEAt, Layouts.OptionE.tagOffset, Layouts.OptionE.None.tag, BitVec.add_zero] at hst
      exact absurd hst.1 hc_1
    obtain ⟨⟨-, hv0, hv1⟩, hTm, hrk⟩ := hst
    simp only [Layouts.OptionE.Some.f0, Layouts.E.c0, Layouts.E.c1, BitVec.add_zero, BitVec.add_assoc,
      BitVec.reduceAdd] at hv0 hv1
    have hcap1 : m1.getMem (top + 18446744073709551480#64) = BitVec.ofNat 64 cap :=
      (kF 136 (by omega) (by omega) (by omega)).trans hcw
    have hH1 : Hdr env top regs m cap ptr xs.length (xs.length + 1) m1 :=
      ⟨hcap1, (kF 128 (by omega) (by omega) (by omega)).trans hpw,
        (kF 120 (by omega) (by omega) (by omega)).trans hlw, (kF 112 (by omega) (by omega) (by omega)).trans hTw,
        by rw [hst1, ofNat_succ], (kF 96 (by omega) (by omega) (by omega)).trans hew,
        (kF 88 (by omega) (by omega) (by omega)).trans hrw, hrk.trans hres, hc16, hal8,
        ⟨hfr'.1, by simp only [Layouts.E.byteSize]; omega⟩⟩
    have hrun1 : ext (xs ++ [v]) ((Model.TM.nextScalars ((regs .x12).toNat - (xs.length + 1))).run t') =
        (Model.TM.nextScalars (regs .x12).toNat).run t0 := by
      rw [← hrun, show (regs .x12).toNat - xs.length = ((regs .x12).toNat - (xs.length + 1)) + 1 by omega,
        ext_step hn]
    rw [hcap1] at hc
  · refine hS t' v _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, hv0, hv1, hB1, hH1,
      hTr1 t' (like_step hTr.1 hn) hTm, hrun1, h1, by omega, ?_, hel1⟩
    have : xs.length ≠ cap := fun h => hc (by rw [h])
    omega
  · refine hR t' v _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hv0, hv1, hB1, hH1,
      hTr1 t' (like_step hTr.1 hn) hTm, hrun1, h1, by omega, ?_, hel1⟩
    have := congrArg BitVec.toNat hc
    rw [hlN, hcN] at this
    exact this

/-- **The loop, by induction on the scalars left**: from its head, every path reaches the exit. -/
theorem loop (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t0 : Model.TState} {needI needR : Nat} (hit : ScalarsIter.spec env p L.next.idx needI)
    (hR : ReserveSpecA env 8 16 p L.reserve.idx needR)
    (hstkI : env.stackLimit.toNat + 192 + needI ≤ top.toNat) (hstkR : env.stackLimit.toNat + 192 + needR ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hhe : env.heapEnd.toNat < 2 ^ 63)
    (hC : Ctx env top t0 regs m)
    (hfin : ∀ t cap ptr xs R M, FinInv env ret top regs m t0 t cap ptr xs R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 146, ret, top⟩ :: rest, R, M⟩) :
    ∀ k t cap ptr xs R M, (regs .x12).toNat - xs.length = k → LInv env ret top regs m t0 t cap ptr xs R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩ := by
  have h192 : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  intro k
  induction k with
  | zero =>
    intro t cap ptr xs R M hk hinv
    refine pass_ok hp hL hit hstkI hal hnx hC hfin (fun t' v => store_ok hp h192 hal hC fun R' M' h => ?_)
      (fun t' v => res_ok hp hL hR hstkR hal hhe hC fun cap' ptr' => store_ok hp h192 hal hC fun R' M' h => ?_) R M
      hinv
    · exact absurd h.2.2.2.2.2.2.2.2.2.1 (by simp only [List.length_append, List.length_singleton]; omega)
    · exact absurd h.2.2.2.2.2.2.2.2.2.1 (by simp only [List.length_append, List.length_singleton]; omega)
  | succ k ih =>
    intro t cap ptr xs R M hk hinv
    refine pass_ok hp hL hit hstkI hal hnx hC hfin
      (fun t' v => store_ok hp h192 hal hC fun R' M' h => ih _ _ _ _ _ _ ?_ h)
      (fun t' v => res_ok hp hL hR hstkR hal hhe hC fun cap' ptr' =>
        store_ok hp h192 hal hC fun R' M' h => ih _ _ _ _ _ _ ?_ h) R M hinv
    · simp only [List.length_append, List.length_singleton]; omega
    · simp only [List.length_append, List.length_singleton]; omega

end Rv64mc.Proof.Transcript.NextScalarsP
