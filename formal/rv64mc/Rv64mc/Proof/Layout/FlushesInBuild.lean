/-
  Rv64mc.Proof.Layout.FlushesInBuild

  The value of the `Flushes` a `flushes_*` builder builds in its frame (`PairW.FlushesIn`), across its parts. It
  starts as `Flushes::default()` (`flushesIn_default`). Between two `Flushes` steps the builder allocates and writes
  blocks above `NEXT` as it was after the last step, so the value is carried as `FlIn env N M a fl`: it held in an
  earlier memory whose `NEXT` was `N`, and `M` agrees with that memory below `N` and on the 48 bytes (`FlIn.keep`);
  it holds again wherever `NEXT` is at least `N` (`FlIn.get`). A call or store keeps a `Form`'s value given its header
  and its region (`formIn_keep'`, `formIn_call`); the final copy to `sret` moves the value (`flushesIn_move`).

  ## Main definitions

  * `FlIn`

  ## Main results

  * `flushesIn_default`, `flushesIn_move`, `FlIn.of`, `FlIn.keep`, `FlIn.get`, `keep_call`, `formIn_keep'`,
    `formIn_call`
-/

import Rv64mc.Proof.Layout.StateDerivedF

namespace Rv64mc.Proof.Layout.FlushesInBuild

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormReprT (vecT_lt)
open Rv64mc.Proof.Layout.FormInKeep (KeepsIn coordsIn_move formIn_keep)
open Rv64mc.Proof.Layout.AddScaledVals (formIn_mono)
open Rv64mc.Proof.Layout.PairW (BufOff HeldIn FlushesIn)
open Rv64mc.Proof.Layout.StateDerivedT (kept48 fkeep)
open Rv64mc.Proof.Layout.StateDerivedF (flushesIn_keep)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-- **`Flushes::default()` holds `{}`**: both lengths `0`. -/
theorem flushesIn_default {M : MachineState} {a : Word} (h16 : M.getMem (a + 16#64) = 0#64)
    (h40 : M.getMem (a + 40#64) = 0#64) : FlushesIn env M a {} := by
  have a16 : a + 24#64 + 16#64 = a + 40#64 := by rw [BitVec.add_assoc]; rfl
  refine ⟨by rw [vecLen_eq, h16]; rfl, by rw [vecLen_eq, a16, h40]; rfl, fun i hi => ?_, fun i hi => ?_⟩ <;>
    simp at hi

/-- `BufOff` read through a copied header. -/
theorem bufOff_move {m M : MachineState} {v w lo hi : Word} (h : BufOff m v lo hi) (h0 : M.getMem w = m.getMem v)
    (h8 : M.getMem (w + 8#64) = m.getMem (v + 8#64)) : BufOff M w lo hi := by
  unfold BufOff at h ⊢
  rwa [vecCap_eq, vecPtr_eq, h0, h8, ← vecCap_eq, ← vecPtr_eq]

/-- **A `Flushes`' value moved**: its 48 bytes copied from `a` in `m` to `d` in `M`, the memory below `NEXT` in `m`
    kept, `NEXT` no lower. -/
theorem flushesIn_move {m M : MachineState} {a d : Word} {fl : Flushes} (hV1 : VecT env m a 24)
    (hV2 : VecT env m (a + 24#64) 24) (h : FlushesIn env m a fl) (hn : (env.next m).toNat ≤ (env.next M).toNat)
    (hk : ∀ x : Word, x.toNat < (env.next m).toNat → M.getMem x = m.getMem x)
    (w0 : M.getMem d = m.getMem a) (w8 : M.getMem (d + 8#64) = m.getMem (a + 8#64))
    (w16 : M.getMem (d + 16#64) = m.getMem (a + 16#64)) (w24 : M.getMem (d + 24#64) = m.getMem (a + 24#64))
    (w32 : M.getMem (d + 32#64) = m.getMem (a + 32#64)) (w40 : M.getMem (d + 40#64) = m.getMem (a + 40#64)) :
    FlushesIn env M d fl := by
  have hlt := vecT_lt hV1
  have a8 : ∀ v : Word, v + 24#64 + 8#64 = v + 32#64 := fun v => by rw [BitVec.add_assoc]; rfl
  have a16 : ∀ v : Word, v + 24#64 + 16#64 = v + 40#64 := fun v => by rw [BitVec.add_assoc]; rfl
  have ep1 : vecPtr M d = vecPtr m a := by rw [vecPtr_eq, vecPtr_eq, w8]
  have el1 : vecLen M d = vecLen m a := by rw [vecLen_eq, vecLen_eq, w16]
  have ep2 : vecPtr M (d + 24#64) = vecPtr m (a + 24#64) := by rw [vecPtr_eq, vecPtr_eq, a8, a8, w32]
  have el2 : vecLen M (d + 24#64) = vecLen m (a + 24#64) := by rw [vecLen_eq, vecLen_eq, a16, a16, w40]
  have held : ∀ (v : Word) (i : Nat) (fs : List Form), VecT env m v 24 → i < (vecLen m v).toNat →
      HeldIn env m a (vecPtr m v + BitVec.ofNat 64 (24 * i)) fs →
      HeldIn env M d (vecPtr m v + BitVec.ofNat 64 (24 * i)) fs := by
    intro v i fs hV hi hH
    obtain ⟨lo, hi', hc, hh, hA, hB⟩ := hH
    obtain ⟨eb, hb⟩ := FromElemVecFormT.buf_word hV hi
    refine ⟨lo, hi', coordsIn_move hc (fun j hj => hk _ ?_) fun x l1 l2 => hk x (by omega), by omega,
      bufOff_move hA w0 w8, bufOff_move hB w24 (by rw [a8, a8]; exact w32)⟩
    have : 24 * i + 24 ≤ 24 * (vecLen m v).toNat := by omega
    rw [toNat_add_ofNat (by omega), eb]
    omega
  obtain ⟨f1, f2, f3, f4⟩ := h
  refine ⟨by rw [el1]; exact f1, by rw [el2]; exact f2, fun i hi => ?_, fun i hi => ?_⟩
  · rw [ep1]; exact held a i _ hV1 (by omega) (f3 i hi)
  · rw [ep2]; exact held (a + 24#64) i _ hV2 (by omega) (f4 i hi)

/-- **The `Flushes` at `a` holds `fl` as of `NEXT = N`**: it held `fl` in a memory whose `NEXT` was `N`, with which
    `M` agrees below `N` and on the 48 bytes. -/
def FlIn (env : Env) (N : Nat) (M : MachineState) (a : Word) (fl : Flushes) : Prop :=
  ∃ M0 : MachineState, FlushesIn env M0 a fl ∧ VecT env M0 a 24 ∧ VecT env M0 (a + 24#64) 24 ∧
    (env.next M0).toNat = N ∧ (∀ x : Word, x.toNat < N → M.getMem x = M0.getMem x) ∧
    ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 48 → M.getMem b = M0.getMem b

theorem FlIn.of {M : MachineState} {a : Word} {fl : Flushes} (h : FlushesIn env M a fl) (hV1 : VecT env M a 24)
    (hV2 : VecT env M (a + 24#64) 24) : FlIn env (env.next M).toNat M a fl :=
  ⟨M, h, hV1, hV2, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem FlIn.keep {M M' : MachineState} {a : Word} {N : Nat} {fl : Flushes} (h : FlIn env N M a fl)
    (hk : ∀ x : Word, x.toNat < N → M'.getMem x = M.getMem x)
    (hs : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 48 → M'.getMem b = M.getMem b) :
    FlIn env N M' a fl := by
  obtain ⟨M0, h0, v1, v2, hN, k1, k2⟩ := h
  exact ⟨M0, h0, v1, v2, hN, fun x hx => (hk x hx).trans (k1 x hx),
    fun b l1 l2 => (hs b l1 l2).trans (k2 b l1 l2)⟩

theorem FlIn.get {M : MachineState} {a : Word} {N : Nat} {fl : Flushes} (h : FlIn env N M a fl)
    (hN : N ≤ (env.next M).toNat) : FlushesIn env M a fl := by
  obtain ⟨M0, h0, v1, v2, rfl, k1, k2⟩ := h
  exact flushesIn_keep v1 v2 h0 hN k1 k2

/-- **A word a call from `t` keeps**: in the caller's stack at or above `t`, or below `NEXT`, and not in `out`. -/
theorem keep_call {t x : Word} {out : Word → Prop} {M M2 : MachineState} (hf : env.Frame t out M M2)
    (hlim : env.stackLimit.toNat ≤ t.toNat) (hx : t.toNat ≤ x.toNat ∨ x.toNat < (env.next M).toNat)
    (ho : ¬ out x) : M2.getMem x = M.getMem x := by
  have hlay := env.layout
  have h1 := hf.1
  have h2 := hf.2.1
  exact fkeep hf (by omega) (by omega) (fun e => by rw [e] at hx; omega) ho

/-- **A `Form`'s value kept** by its header's 24 bytes and its region. -/
theorem formIn_keep' {lo hi b : Word} {M M' : MachineState} {f : Form} (h : FormIn lo hi M b f)
    (hb : b.toNat + 24 < 2 ^ 64)
    (hh : ∀ x : Word, b.toNat ≤ x.toNat → x.toNat < b.toNat + 24 → M'.getMem x = M.getMem x)
    (hk : KeepsIn M M' lo hi) : FormIn lo hi M' b f :=
  formIn_keep h (fun j hj => hh _ (by rw [toNat_add_ofNat (by omega)]; omega)
    (by rw [toNat_add_ofNat (by omega)]; omega)) hk

/-- **A `Form`'s value kept by a call**: its header and its region below `NEXT` kept, the region's end moved up to
    `NEXT` after it. -/
theorem formIn_call {lo b t : Word} {out : Word → Prop} {M M2 : MachineState} {f : Form}
    (h : FormIn lo (env.next M) M b f) (hf : env.Frame t out M M2) (hlim : env.stackLimit.toNat ≤ t.toNat)
    (hb : b.toNat + 24 < 2 ^ 64) (hbt : t.toNat ≤ b.toNat ∨ b.toNat + 24 ≤ (env.next M).toNat)
    (hbo : ∀ x : Word, b.toNat ≤ x.toNat → x.toNat < b.toNat + 24 → ¬ out x)
    (hro : ∀ x : Word, lo.toNat ≤ x.toNat → x.toNat < (env.next M).toNat → ¬ out x) :
    FormIn lo (env.next M2) M2 b f :=
  formIn_mono (formIn_keep' h hb (fun x l1 l2 => keep_call hf hlim (by omega) (hbo x l1 l2))
    fun x l1 l2 => keep_call hf hlim (.inr l2) (hro x l1 l2)) hf.1

end Rv64mc.Proof.Layout.FlushesInBuild
