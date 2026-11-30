/-
  Rv64mc.Proof.Layout.TablesMidF

  The rounds of `tables` (function 175) with values (`TablesT.Mid`'s `round_ok`, `round4_ok` and `al_ok` again). A
  round's builder returns its `Flushes` into the slot `d`, robustly on `[NEXT at its entry, NEXT at its exit)`
  (`FlushesRobust.PostR`), which lies past the block `[B, B + 480)`; `from_elem` fills the `Table`'s `Vec<E>` with
  `widthW k` pairs `(0, 0)` (`FromElemEW.Post`) in fresh memory, also past the block; the copy of the slot into the
  `Table` moves the robust value (`FR.move`). The `Table`s built before are kept: no step writes them, nor below
  `NEXT` off the block (`ccoreF`). At the allocation, the `KECCAK` `Table` (`KV`, its `Flushes` held as of a bound
  `N0` at most the buffer, the buffer below the block) is `TV` (`al_okF`).

  ## Main definitions

  * `EVal`

  ## Main results

  * `chain6_keep`, `tv_new`, `ccoreF`, `round_okF`, `round4_okF`, `al_okF`
-/

import Rv64mc.Proof.Layout.TablesTV
import Rv64mc.Proof.Layout.TablesLoopF
import Rv64mc.Proof.Runtime.FromElemEW

namespace Rv64mc.Proof.Layout.TablesT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecHdrT (vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Layout.FlushesRobust (FR Words6 Above)
open Rv64mc.Proof.Layout.TablesVals (padW widthW flW padW_length)
open Rv64mc.Proof.Layout.TablesBaseT
open LeanVM.Protocol.Verifier (Flushes)

variable {env : Env}

/-- `from_elem`'s values (`FromElemEW.Post`), sealed. -/
@[irreducible] def EVal (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  Runtime.FromElemEW.Post regs m r' m'

/-- **`chain6` writes only `[A0, A0 + 48)`.** -/
theorem chain6_keep {X Y : MachineState} {A0 D0 D8 D16 D24 D32 D40 x : Word} (hA : A0.toNat + 48 < 2 ^ 64)
    (hx : x.toNat < A0.toNat ∨ A0.toNat + 48 ≤ x.toNat) :
    (chain6 X Y A0 (A0 + 8#64) (A0 + 16#64) (A0 + 24#64) (A0 + 32#64) (A0 + 40#64) D0 D8 D16 D24 D32 D40).getMem x =
      X.getMem x := by
  have e8 : (A0 + 8#64).toNat = A0.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (A0 + 16#64).toNat = A0.toNat + 16 := toNat_add_ofNat (by omega)
  have e24 : (A0 + 24#64).toNat = A0.toNat + 24 := toNat_add_ofNat (by omega)
  have e32 : (A0 + 32#64).toNat = A0.toNat + 32 := toNat_add_ofNat (by omega)
  have e40 : (A0 + 40#64).toNat = A0.toNat + 40 := toNat_add_ofNat (by omega)
  unfold chain6; repeat rw [get_ne (by omega)]

/-- **`chain6`'s six words** are `Y`'s from `D0`. -/
theorem chain6_words {X Y : MachineState} {A0 D0 : Word} (hA : A0.toNat + 48 < 2 ^ 64) :
    Words6 (chain6 X Y A0 (A0 + 8#64) (A0 + 16#64) (A0 + 24#64) (A0 + 32#64) (A0 + 40#64) D0 (D0 + 8#64)
      (D0 + 16#64) (D0 + 24#64) (D0 + 32#64) (D0 + 40#64)) A0 Y D0 := by
  have e8 : (A0 + 8#64).toNat = A0.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (A0 + 16#64).toNat = A0.toNat + 16 := toNat_add_ofNat (by omega)
  have e24 : (A0 + 24#64).toNat = A0.toNat + 24 := toNat_add_ofNat (by omega)
  have e32 : (A0 + 32#64).toNat = A0.toNat + 32 := toNat_add_ofNat (by omega)
  have e40 : (A0 + 40#64).toNat = A0.toNat + 40 := toNat_add_ofNat (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold chain6
  · rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
  · rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
  · rw [get_ne (by omega), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_eq]
  · rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega),
      MachineState.getMem_setMem_eq]
  · rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]

/-- **The new `Table` at `T`**: the builder's robust value at `d` (in `M3`) copied into `T + 24`, `from_elem`'s `w`
    pairs `(0, 0)` in its `Vec<E>`, fresh past the block. -/
theorem tv_new {M M3 M4 : MachineState} {B d T : Word} {R4 R4' : Reg → Word} {w : Nat} {fl : Flushes}
    (hF : FR env (Above env M) (env.next M3).toNat M3 d fl) (hBL : B.toNat + 480 ≤ (env.next M).toNat)
    (hn3 : (env.next M).toNat ≤ (env.next M3).toNat) (hn4 : (env.next M3).toNat ≤ (env.next M4).toNat)
    (hXY : ∀ x : Word, x.toNat < (env.next M3).toNat → M4.getMem x = M3.getMem x)
    (p4 : EPost env R4 M3 R4' M4) (v4 : EVal R4 M3 R4' M4) (r10 : R4 .x10 = T) (r11 : R4 .x11 = 0#64)
    (r12 : R4 .x12 = BitVec.ofNat 64 w) (hw0 : 0 < w) (hw : w < 2 ^ 20)
    (hx4 : (env.next M4).toNat ≤ env.heapEnd.toNat) (hTs : env.stackLimit.toNat ≤ T.toNat)
    (hT2 : T.toNat + 72 < 2 ^ 64) :
    TV env B (chain6 M4 M3 (T + 24#64) (T + 24#64 + 8#64) (T + 24#64 + 16#64) (T + 24#64 + 24#64)
      (T + 24#64 + 32#64) (T + 24#64 + 40#64) d (d + 8#64) (d + 16#64) (d + 24#64) (d + 32#64) (d + 40#64)) T
      (List.replicate w (0#64, 0#64)) fl := by
  have eA : (T + 24#64).toNat = T.toNat + 24 := toNat_add_ofNat (by omega)
  have e8 : (T + 8#64).toNat = T.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (T + 16#64).toNat = T.toNat + 16 := toNat_add_ofNat (by omega)
  have kf := fun (x : Word) (hx : x.toNat < (T + 24#64).toNat ∨ (T + 24#64).toNat + 48 ≤ x.toNat) =>
    chain6_keep (X := M4) (Y := M3) (D0 := d) (D8 := d + 8#64) (D16 := d + 16#64) (D24 := d + 24#64)
      (D32 := d + 32#64) (D40 := d + 40#64) (by omega) hx
  have hlay := env.layout
  have hn : env.next (chain6 M4 M3 (T + 24#64) (T + 24#64 + 8#64) (T + 24#64 + 16#64) (T + 24#64 + 24#64)
      (T + 24#64 + 32#64) (T + 24#64 + 40#64) d (d + 8#64) (d + 16#64) (d + 24#64) (d + 32#64) (d + 40#64)) =
      env.next M4 := kf _ (.inl (by have := env.layout; omega))
  unfold EPost Runtime.CloneT.ClonePostT at p4
  unfold EVal Runtime.FromElemEW.Post at v4
  rw [r10, r12] at p4
  rw [r10, r11, r12] at v4
  obtain ⟨-, hl, hfr⟩ := p4
  have ew : (BitVec.ofNat 64 w).toNat = w := by rw [BitVec.toNat_ofNat]; omega
  rw [ew] at v4 hfr
  have ep : ∀ X : MachineState, (∀ x : Word, (x.toNat < (T + 24#64).toNat ∨ (T + 24#64).toNat + 48 ≤ x.toNat) →
      X.getMem x = M4.getMem x) → vecPtr X T = vecPtr M4 T ∧ vecLen X T = vecLen M4 T := fun X hX =>
    ⟨by rw [vecPtr_eq, vecPtr_eq, hX _ (.inl (by omega))], by rw [vecLen_eq, vecLen_eq, hX _ (.inl (by omega))]⟩
  obtain ⟨ep1, el1⟩ := ep _ kf
  rcases hfr with h0 | ⟨f1, f2⟩
  · omega
  refine TV.ofFR (L := (env.next M).toNat) (N := (env.next M3).toNat)
    (hF.move (fun x hx hxN => by rw [kf x (.inl (by omega)), hXY x hxN]) (chain6_words (by omega)))
    (.inl hBL) (by rw [hn]; exact hn4) (by rw [el1, hl, ew, List.length_replicate]) ?_ ?_ ?_
  · rw [ep1]
    exact v4.keep fun b hb => by
      unfold InRange at hb; simp only [Layouts.E.byteSize, List.length_replicate] at hb
      exact kf b (.inl (by omega))
  · rw [ep1, hn, List.length_replicate]; omega
  · rw [ep1, List.length_replicate]; omega

/-- **A round's values**: the builder into `d`, `from_elem` into `T`, the copy of `d` into `T + 24`; the `KECCAK`
    `Table` and the `k` frame `Table`s kept, the new `Table` at `T` holding `w` pairs `(0, 0)` and `fl`. -/
theorem ccoreF {m M M3 M4 : MachineState} {top ret B d T : Word} {regs R3 R4 R4' : Reg → Word} {k w : Nat}
    {fl : Flushes}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat)
    (hG : G env top ret regs m B k M) (hK : TV env B M (top + 18446744073709550696#64) (padOf 5) (flOf 5))
    (hTs : ∀ j, j < k → TV env B M (top + tw j) (padOf j) (flOf j)) (hk4 : k ≤ 4)
    (f3 : env.Frame (top + 18446744073709550688#64) (fun b => InRange (R3 .x10) 48 b) M M3)
    (r3 : R3 .x10 = d) (c3 : M3.code = M.code) (s3 : env.Static M3)
    (p3R : FR env (Above env M) (env.next M3).toNat M3 d fl)
    (f4 : env.Frame (top + 18446744073709550688#64) (SretVecOut R4 M3) M3 M4) (r4 : R4 .x10 = T)
    (c4 : M4.code = M3.code) (s4 : env.Static M4) (p4 : EPost env R4 M3 R4' M4) (v4 : EVal R4 M3 R4' M4)
    (r11 : R4 .x11 = 0#64) (r12 : R4 .x12 = BitVec.ofNat 64 w) (hw0 : 0 < w) (hw : w < 2 ^ 20)
    (hd : top.toNat ≤ d.toNat + 928 ∧ d.toNat + 88 < top.toNat)
    (hT : top.toNat ≤ T.toNat + 928 ∧ T.toNat + 112 ≤ top.toNat)
    (hdP : ∀ x : Word, d.toNat ≤ x.toNat → x.toNat < d.toNat + 48 → ¬ Prot top k x)
    (hTP : ∀ x : Word, T.toNat ≤ x.toNat → x.toNat < T.toNat + 72 → ¬ Prot top k x) :
    (TV env B (chain6 M4 M3 (T + 24#64) (T + 24#64 + 8#64) (T + 24#64 + 16#64) (T + 24#64 + 24#64)
        (T + 24#64 + 32#64) (T + 24#64 + 40#64) d (d + 8#64) (d + 16#64) (d + 24#64) (d + 32#64) (d + 40#64))
        (top + 18446744073709550696#64) (padOf 5) (flOf 5) ∧
      ∀ j, j < k → TV env B (chain6 M4 M3 (T + 24#64) (T + 24#64 + 8#64) (T + 24#64 + 16#64) (T + 24#64 + 24#64)
        (T + 24#64 + 32#64) (T + 24#64 + 40#64) d (d + 8#64) (d + 16#64) (d + 24#64) (d + 32#64) (d + 40#64))
        (top + tw j) (padOf j) (flOf j)) ∧
      TV env B (chain6 M4 M3 (T + 24#64) (T + 24#64 + 8#64) (T + 24#64 + 16#64) (T + 24#64 + 24#64)
        (T + 24#64 + 32#64) (T + 24#64 + 40#64) d (d + 8#64) (d + 16#64) (d + 24#64) (d + 32#64) (d + 40#64)) T
        (List.replicate w (0#64, 0#64)) fl := by
  have hlay := env.layout
  have htl := hW.top_le
  have hx := hG.1.1.2.1
  have hBL := hG.2.2.1
  have q920 := top_sub (top := top) (c := 18446744073709550696#64) (k := 920) rfl (by omega)
  obtain ⟨hM3, kp3⟩ := call_keep hW hlim hG.1 f3 c3 s3 fun a ha => by unfold InRange at ha; rw [r3] at ha; omega
  have hx3 := hM3.1.2.1
  obtain ⟨hM4, kp4⟩ := call_keep hW hlim hM3 f4 c4 s4 fun a ha => by
    unfold SretVecOut InRange at ha; rw [r4] at ha; simp only [Layouts.Vec.byteSize] at ha; omega
  have hx4 := hM4.1.2.1
  have eA : (T + 24#64).toNat = T.toNat + 24 := toNat_add_ofNat (by omega)
  have kf := fun (x : Word) (hx : x.toNat < (T + 24#64).toNat ∨ (T + 24#64).toNat + 48 ≤ x.toNat) =>
    chain6_keep (X := M4) (Y := M3) (D0 := d) (D8 := d + 8#64) (D16 := d + 16#64) (D24 := d + 24#64)
      (D32 := d + 32#64) (D40 := d + 40#64) (by omega) hx
  have hn : (env.next M).toNat ≤ (env.next (chain6 M4 M3 (T + 24#64) (T + 24#64 + 8#64) (T + 24#64 + 16#64)
      (T + 24#64 + 24#64) (T + 24#64 + 32#64) (T + 24#64 + 40#64) d (d + 8#64) (d + 16#64) (d + 24#64)
      (d + 32#64) (d + 40#64))).toNat := by
    unfold Env.next; rw [kf _ (.inl (by omega))]; exact le_trans f3.1 f4.1
  have hk : ∀ x : Word, (Prot top k x ∨ x.toNat < (env.next M).toNat ∧
      (x.toNat < B.toNat ∨ B.toNat + 480 ≤ x.toNat)) →
      (chain6 M4 M3 (T + 24#64) (T + 24#64 + 8#64) (T + 24#64 + 16#64) (T + 24#64 + 24#64) (T + 24#64 + 32#64)
        (T + 24#64 + 40#64) d (d + 8#64) (d + 16#64) (d + 24#64) (d + 32#64) (d + 40#64)).getMem x =
        M.getMem x := fun x hx' => by
    have h1 : x.toNat < T.toNat ∨ T.toNat + 72 ≤ x.toNat ∨ x.toNat < (env.next M).toNat := by
      rcases hx' with hp | hp
      · by_contra hc; exact hTP x (by omega) (by omega) hp
      · omega
    have h2 : x.toNat < d.toNat ∨ d.toNat + 48 ≤ x.toNat := by
      rcases hx' with hp | hp
      · by_contra hc; exact hdP x (by omega) (by omega) hp
      · omega
    have h3 : top.toNat ≤ x.toNat + 928 ∨ x.toNat < (env.next M).toNat := by
      rcases hx' with hp | hp
      · unfold Prot at hp; omega
      · exact .inr hp.1
    rw [kf x (by omega), kp4 x (by have := f3.1; omega) (fun hi => by
      unfold SretVecOut InRange at hi; rw [r4] at hi; simp only [Layouts.Vec.byteSize] at hi; omega),
      kp3 x h3 (fun hi => by unfold InRange at hi; rw [r3] at hi; omega)]
  refine ⟨⟨hK.keep hn (by omega) (fun b l1 l2 => hk b (.inl (.inl ⟨by omega, by omega⟩)))
    (fun x l1 l2 => hk x (.inr ⟨l1, l2⟩)), fun j hj => ?_⟩, ?_⟩
  · have := tw_nat (top := top) (by omega : j < 4) (by omega)
    exact (hTs j hj).keep hn (by omega) (fun b l1 l2 => hk b (.inl (.inr ⟨by omega, by omega⟩)))
      (fun x l1 l2 => hk x (.inr ⟨l1, l2⟩))
  · exact tv_new p3R hBL f3.1 f4.1 (fun x hx' => kp4 x (.inr hx') fun hi => by
      unfold SretVecOut InRange at hi; rw [r4] at hi; simp only [Layouts.Vec.byteSize] at hi; omega)
      p4 v4 r4 r11 r12 hw0 hw hx4 (by omega) (by omega)

theorem widthW_pos {k : Nat} (hk : k < 5) : 0 < widthW k ∧ widthW k < 2 ^ 20 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;> decide

/-- **A round for the `Table` `k < 4` with values**: `round_ok`, the new `Table` at its Model's value. -/
theorem round_okF {m M M3 M4 : MachineState} {top ret B A0 A8 A16 A24 A32 A40 D8 D16 D24 D32 D40 : Word}
    {regs R3 R3' R4 R4' : Reg → Word} {k : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hk : k < 4) (h : GF env top ret regs m B k M)
    (f3 : env.Frame (top + 18446744073709550688#64) (fun b => InRange (R3 .x10) 48 b) M M3)
    (r3 : R3 .x10 = top + 18446744073709550968#64) (c3 : M3.code = M.code) (s3 : env.Static M3)
    (p3 : BPost env R3 M R3' M3) (p3R : FR env (Above env M) (env.next M3).toNat M3 (top + 18446744073709550968#64)
      (flOf k))
    (f4 : env.Frame (top + 18446744073709550688#64) (SretVecOut R4 M3) M3 M4) (r4 : R4 .x10 = top + tw k)
    (c4 : M4.code = M3.code) (s4 : env.Static M4) (p4 : EPost env R4 M3 R4' M4) (v4 : EVal R4 M3 R4' M4)
    (r11 : R4 .x11 = 0#64) (r12 : R4 .x12 = BitVec.ofNat 64 (widthW k))
    (hA : top + tw k + 24#64 = A0)
    (a8 : A0 + 8#64 = A8) (a16 : A0 + 16#64 = A16) (a24 : A0 + 24#64 = A24) (a32 : A0 + 32#64 = A32)
    (a40 : A0 + 40#64 = A40) (d8 : top + 18446744073709550968#64 + 8#64 = D8)
    (d16 : top + 18446744073709550968#64 + 16#64 = D16) (d24 : top + 18446744073709550968#64 + 24#64 = D24)
    (d32 : top + 18446744073709550968#64 + 32#64 = D32) (d40 : top + 18446744073709550968#64 + 40#64 = D40) :
    GF env top ret regs m B (k + 1)
      (chain6 M4 M3 A0 A8 A16 A24 A32 A40 (top + 18446744073709550968#64) D8 D16 D24 D32 D40) := by
  have hG := round_ok hW hlim h16 hk h.1 f3 r3 c3 s3 p3 f4 r4 c4 s4 p4 hA a8 a16 a24 a32 a40 d8 d16 d24 d32 d40
  subst hA a8 a16 a24 a32 a40 d8 d16 d24 d32 d40
  have htl := hW.top_le
  have q648 := top_sub (top := top) (c := 18446744073709550968#64) (k := 648) rfl (by omega)
  have hT := tw_nat (top := top) hk (by omega)
  obtain ⟨⟨hK, hTs⟩, hN⟩ := ccoreF hW hlim h.1 h.2.1 h.2.2 (by omega) f3 r3 c3 s3 p3R f4 r4 c4 s4 p4 v4 r11 r12
    (widthW_pos (by omega)).1 (widthW_pos (by omega)).2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (fun x l1 l2 hp => by unfold Prot at hp; omega) (fun x l1 l2 hp => by unfold Prot at hp; omega)
  refine ⟨hG, hK, fun j hj => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · exact hTs j hj
  · rw [padOf_lt (by omega)]; exact hN

/-- **The last round with values**: `round4_ok`, the `JUMP` `Table` at `top - 648` at its Model's value. -/
theorem round4_okF {m M M3 M4 : MachineState} {top ret B A0 A8 A16 A24 A32 A40 D8 D16 D24 D32 D40 : Word}
    {regs R3 R3' R4 R4' : Reg → Word}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (h : GF env top ret regs m B 4 M)
    (f3 : env.Frame (top + 18446744073709550688#64) (fun b => InRange (R3 .x10) 48 b) M M3)
    (r3 : R3 .x10 = top + 18446744073709551504#64) (c3 : M3.code = M.code) (s3 : env.Static M3)
    (p3 : BPost env R3 M R3' M3) (p3R : FR env (Above env M) (env.next M3).toNat M3 (top + 18446744073709551504#64)
      (flOf 4))
    (f4 : env.Frame (top + 18446744073709550688#64) (SretVecOut R4 M3) M3 M4)
    (r4 : R4 .x10 = top + 18446744073709550968#64)
    (c4 : M4.code = M3.code) (s4 : env.Static M4) (p4 : EPost env R4 M3 R4' M4) (v4 : EVal R4 M3 R4' M4)
    (r11 : R4 .x11 = 0#64) (r12 : R4 .x12 = BitVec.ofNat 64 (widthW 4))
    (hA : top + 18446744073709550968#64 + 24#64 = A0)
    (a8 : A0 + 8#64 = A8) (a16 : A0 + 16#64 = A16) (a24 : A0 + 24#64 = A24) (a32 : A0 + 32#64 = A32)
    (a40 : A0 + 40#64 = A40) (d8 : top + 18446744073709551504#64 + 8#64 = D8)
    (d16 : top + 18446744073709551504#64 + 16#64 = D16) (d24 : top + 18446744073709551504#64 + 24#64 = D24)
    (d32 : top + 18446744073709551504#64 + 32#64 = D32) (d40 : top + 18446744073709551504#64 + 40#64 = D40) :
    GF env top ret regs m B 4
        (chain6 M4 M3 A0 A8 A16 A24 A32 A40 (top + 18446744073709551504#64) D8 D16 D24 D32 D40) ∧
      TV env B (chain6 M4 M3 A0 A8 A16 A24 A32 A40 (top + 18446744073709551504#64) D8 D16 D24 D32 D40)
        (top + 18446744073709550968#64) (padOf 4) (flOf 4) := by
  have hG := round4_ok hW hlim h16 h.1 f3 r3 c3 s3 p3 f4 r4 c4 s4 p4 hA a8 a16 a24 a32 a40 d8 d16 d24 d32 d40
  subst hA a8 a16 a24 a32 a40 d8 d16 d24 d32 d40
  have htl := hW.top_le
  have q648 := top_sub (top := top) (c := 18446744073709550968#64) (k := 648) rfl (by omega)
  have q112 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  obtain ⟨⟨hK, hTs⟩, hN⟩ := ccoreF hW hlim h.1 h.2.1 h.2.2 (le_refl _) f3 r3 c3 s3 p3R f4 r4 c4 s4 p4 v4 r11 r12
    (widthW_pos (by omega)).1 (widthW_pos (by omega)).2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (fun x l1 l2 hp => by unfold Prot at hp; omega) (fun x l1 l2 hp => by unfold Prot at hp; omega)
  exact ⟨⟨hG.1, hK, hTs⟩, by rw [padOf_lt (by omega)]; exact hN⟩

/-- **`alloc` of the block with values**: `al_ok`, and the `KECCAK` `Table` (`KV` with its 25 lanes) at its Model's
    value, everything of it below the block. -/
theorem al_okF {m M M1 : MachineState} {top ret B : Word} {regs : Reg → Word} {N N0 : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (h : H29 env top ret regs m N M) (hKV : KV env top N0 25 M)
    (hf : env.Frame (top + 18446744073709550688#64) (fun _ => False) M M1)
    (hst : env.Static M1) (hc : M1.code = M.code) (h1 : (env.next M).toNat ≤ B.toNat) (h2 : B.toNat % 8 = 0)
    (h3 : B.toNat + (480#64 : Word).toNat = (env.next M1).toNat) :
    GF env top ret regs m B 0 M1 := by
  have hG := al_ok hW hlim h16 h hf hst hc h1 h2 h3
  have htl := hW.top_le
  have hlay := env.layout
  obtain ⟨hp, hl, hE, hF, hN0⟩ := hKV
  obtain ⟨hb, -, -⟩ := buf92 h.2.2.1 h.2.2.2.1
  rw [← hp] at hb
  obtain ⟨-, kp⟩ := call_keep hW hlim h.1 hf hc hst fun _ h => h.elim
  have hn := hf.1
  have q920 := top_sub (top := top) (c := 18446744073709550696#64) (k := 920) rfl (by omega)
  have q896 := top_sub (top := top) (c := 18446744073709550720#64) (k := 896) rfl (by omega)
  have e24 : top + 18446744073709550696#64 + 24#64 = top + 18446744073709550720#64 := by rw [BitVec.add_assoc]; rfl
  have hR := FlushesRobust.FR.ofFlIn hF
  have hTV : TV env B M (top + 18446744073709550696#64) (padOf 5) (flOf 5) := by
    rw [padOf_five, flOf_five]
    refine ⟨⟨_, N0, fun x (hx : x.toNat < N0) _ => .inl (by omega), by omega, by rw [e24]; exact hR⟩,
      by rw [hl, padW_length]; rfl, hE, by rw [padW_length]; omega, .inl (by rw [padW_length]; omega)⟩
  refine ⟨hG, hTV.keep hn (by omega) (fun b l1 l2 => kp b (.inl (by omega)) id)
    (fun x l1 _ => kp x (.inr l1) id), fun j hj => absurd hj (Nat.not_lt_zero _)⟩

end Rv64mc.Proof.Layout.TablesT
