/-
  Rv64mc.Proof.Runtime.InputDigestBT

  `Input::digest`'s total contract with a reader invariant that survives an empty slice (`InputDigestBSpecT`):
  `ReaderB` adds to `ReaderT` that the reader's slice starts in the input window, 8-byte aligned, and ends at or
  below the heap's start, whatever its length. `InputDigestT.total`'s `ReaderT` says nothing of the pointer once the
  slice is empty, while `main` needs `DigestPre`'s bound on it at every later call. The proof is `total`'s, with
  `ReaderB` carried across each call (`ReaderB.next`) and each byte store (`byte_okB`) in place of `ReaderT`.

  ## Main definitions

  * `ReaderB`, `InputDigestBSpecT`

  ## Main results

  * `ReaderB.next`, `ReaderB.of_eq`, `totalB`
-/

import Rv64mc.Proof.Runtime.InputDigestT

namespace Rv64mc.Proof.Runtime.InputDigestT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Proof.Runtime
open Rv64mc.Proof.Runtime.InputWordT (WordPreT WordStop InputWordSpecT)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Gen.VerifierRv64.Input.Digest (Link tmpl)

/-- The reader at `a`, `ReaderT`, its slice from the input window's start, 8-byte aligned, ending at or below the
    heap's start. -/
def ReaderB (env : Env) (a : Word) (m : MachineState) : Prop :=
  ReaderT env a m ∧ 0x10000000 ≤ (m.getMem (inputPtrAt a)).toNat ∧ (m.getMem (inputPtrAt a)).toNat % 8 = 0 ∧
    (m.getMem (inputPtrAt a)).toNat + 8 * (m.getMem (inputLenAt a)).toNat ≤ 0x20000000

/-- **The total contract of `Input::digest` with `ReaderB`**: from `DigestPreT` and `ReaderB`, the reader kept
    `ReaderB`, writing at most `DigestOut`, or `a0 = 2`. -/
def InputDigestBSpecT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun regs m => DigestPreT env regs m ∧ ReaderB env (regs .x11) m)
    (fun regs _ _ m' => ReaderB env (regs .x11) m') DigestOut AbortStop

variable {env : Env}

/-- **A word read keeps `ReaderB`**: the pointer advanced by `8`, the length by `-1`, from a nonzero length. -/
theorem ReaderB.next {a : Word} {m m' : MachineState} {r' : Reg → Word} (h : ReaderB env a m)
    (hp : WordPost (fun _ => a) m r' m') : ReaderB env a m' := by
  refine ⟨h.1.next hp, ?_⟩
  obtain ⟨-, h1, h2, h3⟩ := h
  obtain ⟨hl, -, hq, hn⟩ := hp
  change m'.getMem (inputPtrAt a) = m.getMem (inputPtrAt a) + 8 at hq
  change m'.getMem (inputLenAt a) = m.getMem (inputLenAt a) - 1 at hn
  change m.getMem (inputLenAt a) ≠ 0 at hl
  have hl0 : (m.getMem (inputLenAt a)).toNat ≠ 0 := fun h0 => hl (BitVec.eq_of_toNat_eq h0)
  have e1 : (m.getMem (inputPtrAt a) + 8).toNat = (m.getMem (inputPtrAt a)).toNat + 8 :=
    toNat_add_ofNat (k := 8) (by omega)
  have e2 : (m.getMem (inputLenAt a) - 1).toNat = (m.getMem (inputLenAt a)).toNat - 1 := by
    rw [BitVec.toNat_sub]; norm_num; omega
  rw [hq, hn, e1, e2]
  exact ⟨by omega, by omega, by omega⟩

/-- `ReaderB` in a memory that agrees on the reader's two words. -/
theorem ReaderB.of_eq {a : Word} {m M : MachineState} (h : ReaderB env a m)
    (hp : M.getMem (inputPtrAt a) = m.getMem (inputPtrAt a)) (hl : M.getMem (inputLenAt a) = m.getMem (inputLenAt a)) :
    ReaderB env a M := by
  refine ⟨h.1.of_eq hp hl, ?_⟩
  rw [hp, hl]
  exact h.2

/-- **A byte store into the result keeps `Mem` and `ReaderB`**, as `byte_ok`. -/
theorem byte_okB {ret top a : Word} {c : BitVec 8} {regs : Reg → Word} {m M : MachineState}
    (h : Mem env ret top regs m M ∧ ReaderB env (regs .x11) M) (hw : InWin env (regs .x10) 32)
    (hd3 : top.toNat ≤ (regs .x10).toNat)
    (hd5 : ∀ b, InRange (regs .x11) Layouts.Input.byteSize b →
      ¬ InRange (alignToDword (regs .x10)) (Layouts.Digest.byteSize + (regs .x10).toNat % 8) b)
    (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 48 ≤ top.toNat) (ha : InRange (regs .x10) 32 a) :
    Mem env ret top regs m (M.setByte a c) ∧ ReaderB env (regs .x11) (M.setByte a c) := by
  obtain ⟨hM, hR⟩ := h
  have hB := (byte_ok (c := c) ⟨hM, hR.1⟩ hw hd3 hd5 h16 hlim ha).1
  have hal := toNat_alignToDword a
  have hal0 := toNat_alignToDword (regs .x10)
  have hwl := hw.lt
  unfold InRange at ha
  have hsb : Layouts.Digest.byteSize = 32 := rfl
  have hib : Layouts.Input.byteSize = 16 := rfl
  have keep : ∀ y : Word, (alignToDword a).toNat ≠ y.toNat → (M.setByte a c).getMem y = M.getMem y :=
    fun y hy => getMem_setByte_ne (fun he => hy (by rw [he]))
  have hrd : ∀ b, InRange (regs .x11) 16 b → (M.setByte a c).getMem b = M.getMem b := fun b hb =>
    keep b fun he => hd5 b hb (by unfold InRange; omega)
  have hx11 := (regs .x11).isLt
  refine ⟨hB, hR.of_eq (hrd _ ?_) (hrd _ ?_)⟩
  all_goals
    have := hR.1.1.2
    simp only [InRange, inputPtrAt, inputLenAt]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [Layouts.Input.f0, Layouts.SliceE.ptr, Layouts.SliceE.len] at this ⊢
    omega

/-- `byte_okB` at the result's byte `k`. -/
theorem byteKB {ret top : Word} {c : BitVec 8} {regs : Reg → Word} {m M : MachineState} {k : Nat}
    (h : Mem env ret top regs m M ∧ ReaderB env (regs .x11) M) (F : Fx env top regs) (hk : k < 32) :
    Mem env ret top regs m (M.setByte (regs .x10 + BitVec.ofNat 64 k) c) ∧
      ReaderB env (regs .x11) (M.setByte (regs .x10 + BitVec.ofNat 64 k) c) :=
  byte_okB h F.hw F.hd3 F.hd5 F.h16 F.hlim (inRange_add hk F.hw.lt)

/-- `byte_okB` at the result's first byte. -/
theorem byte0B {ret top : Word} {c : BitVec 8} {regs : Reg → Word} {m M : MachineState}
    (h : Mem env ret top regs m M ∧ ReaderB env (regs .x11) M) (F : Fx env top regs) :
    Mem env ret top regs m (M.setByte (regs .x10) c) ∧ ReaderB env (regs .x11) (M.setByte (regs .x10) c) := by
  have := byteKB (k := 0) (c := c) h F (by decide)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- `Mem` and `ReaderB` through the result's byte stores. -/
local macro "bytes_closeB " F:term:max h:term:max : tactic => `(tactic| (
  repeat (first
    | with_reducible refine byte0B ?_ $F
    | with_reducible refine byteKB ?_ $F (by decide))
  exact $h))

set_option rv_sym.heap true in
/-- **The epilogue** (instruction 84), as `epi` with `ReaderB`. -/
theorem epiB (L : Link) (p : Lprog (Op Reg) Reg) (i : Nat) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun regs _ _ m' => ReaderB env (regs .x11) m') DigestOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hlim : env.stackLimit.toNat + 48 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m) :
    ∀ R M, R .x2 = top + 18446744073709551568#64 → Keep regs R →
      Mem env ret top regs m M ∧ ReaderB env (regs .x11) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 168, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h2 hK ⟨hM, hR⟩
  have hI : R .x2 = top + 18446744073709551568#64 ∧ Keep regs R ∧ Mem env ret top regs m M := ⟨h2, hK, hM⟩
  have hpack := PLift.up hR
  clear hR
  rv_introT hI
  rv_symT hp with [hlim]
  all_goals
    obtain ⟨⟨⟨a1, a2⟩, a3, a4, a5⟩, b1, b2, b3⟩ := hpack.down
    first | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact b1 | exact b2 | exact b3

set_option rv_sym.heap true in
/-- **The stores** (instruction 24), as `stores` with `ReaderB`. -/
theorem storesB (L : Link) (p : Lprog (Op Reg) Reg) (i : Nat) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun regs _ _ m' => ReaderB env (regs .x11) m') DigestOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hW : Windows env top m) (F : Fx env top regs) :
    ∀ R M, R .x2 = top + 18446744073709551568#64 → R .x8 = regs .x10 → Keep regs R →
      Mem env ret top regs m M ∧ ReaderB env (regs .x11) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 48, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h2 h8 hK hMR
  have hlim := F.hlim
  have hal := F.h16
  have hw := F.hw
  have hcode := hMR.1.2.1
  have hpack := PLift.up hMR
  clear hMR
  have hI : R .x2 = top + 18446744073709551568#64 ∧ R .x8 = regs .x10 ∧ Keep regs R := ⟨h2, h8, hK⟩
  rv_introT hI
  rv_symT hp stop [168] with [hlim]
  refine epiB L p i hp hk hlim hal hW _ _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
  bytes_closeB F hpack.down

set_option rv_sym.heap true in
/-- **`Input::digest` is total with `ReaderB`**: `total`'s proof, `ReaderB` carried across each call by
    `ReaderB.next`, then the stores. -/
theorem totalB (L : Link) (p : Lprog (Op Reg) Reg) (i : Nat) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needW : Nat} (hnW : 48 + needW ≤ need) (hw : InputWordSpecT env p L.word.idx needW) :
    InputDigestBSpecT env p i need := by
  have hw' : HoldsT env p L.word.idx needW (WordPreT env) WordPost WordOut (Stop := AbortStop) :=
    hw.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [48] with [hL] using [hw']
  all_goals
    have hR : ReaderB env (regs .x11) m :=
      ⟨⟨⟨hpre_19, hpre_20⟩, hpre_21, hpre_22, hpre_23⟩, hpre_24, hpre_25, hpre_26⟩
    have hlim : env.stackLimit.toNat + 48 ≤ top.toNat := by omega
    rw [hpre_2] at hpre_13
    have hib : Layouts.Input.byteSize = 16 := rfl
    have hP := fun (M' : MachineState) (v1 v2 v3 v4 v5 v6 : Word) =>
      rd6 (M := M') (v1 := v1) (v2 := v2) (v3 := v3) (v4 := v4) (v5 := v5) (v6 := v6)
        (o := Layouts.Input.f0 + Layouts.SliceE.ptr) hpre_13 (by omega) (by omega) (by decide)
    have hL' := fun (M' : MachineState) (v1 v2 v3 v4 v5 v6 : Word) =>
      rd6 (M := M') (v1 := v1) (v2 := v2) (v3 := v3) (v4 := v4) (v5 := v5) (v6 := v6)
        (o := Layouts.Input.f0 + Layouts.SliceE.len) hpre_13 (by omega) (by omega) (by decide)
  -- `Input::word`'s precondition at each call: the reader through the prologue, then through each call
  · exact (hR.of_eq (hP _ _ _ _ _ _ _) (hL' _ _ _ _ _ _ _)).1.2.2.2
  · exact (ReaderB.next (hR.of_eq (hP _ _ _ _ _ _ _) (hL' _ _ _ _ _ _ _)) hret1_16).1.2.2.2
  · exact (ReaderB.next (ReaderB.next (hR.of_eq (hP _ _ _ _ _ _ _) (hL' _ _ _ _ _ _ _)) hret1_16) hret2_16).1.2.2.2
  · exact (ReaderB.next (ReaderB.next (ReaderB.next (hR.of_eq (hP _ _ _ _ _ _ _) (hL' _ _ _ _ _ _ _)) hret1_16)
      hret2_16) hret3_16).1.2.2.2
  -- the stores
  · rw [hpre_2] at hpre_8
    have hx : top.toNat ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 16 < 2 ^ 64 := ⟨hpre_13, by omega⟩
    refine storesB L p i hp hk hpre_28 ⟨hpre_12, hpre_8, hpre_10, hpre_27, hlim⟩ _ _ rfl (by rv_closeT)
      ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩
      ⟨call_ok (call_ok (call_ok (call_ok ?m0 hlim hx rfl hret1_14 keep1_1 hret1_17 hret1_15) hlim hx rfl hret2_14
        keep2_1 hret2_17 hret2_15) hlim hx rfl hret3_14 keep3_1 hret3_17 hret3_15) hlim hx rfl hret4_14 keep4_1
        hret4_17 hret4_15,
       ReaderB.next (ReaderB.next (ReaderB.next (ReaderB.next (hR.of_eq (hP _ _ _ _ _ _ _) (hL' _ _ _ _ _ _ _))
        hret1_16) hret2_16) hret3_16) hret4_16⟩
    case m0 => refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT

end Rv64mc.Proof.Runtime.InputDigestT

/-- info: 'Rv64mc.Proof.Runtime.InputDigestT.totalB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.InputDigestT.totalB
