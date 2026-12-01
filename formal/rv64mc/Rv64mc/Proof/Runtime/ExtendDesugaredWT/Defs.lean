/-
  Rv64mc.Proof.Runtime.ExtendDesugaredWT.Defs

  A second contract of `Vec<(StackWeight, E)>::extend_desugared` over `walk`'s `filter_map` of the column claims
  through `ColumnClaim::on_stack` (`specW`), beside `ExtendDesugaredT.specT`: its precondition asks each claim's
  point `OwnSlice` only at the claims (`48 j` from the cursor), where `ExtendDesugaredT.PreT` asks it at every address
  of the slice (which no caller can give: a word inside a claim is not a vector's pointer); its postcondition adds
  `Ex`: the length no lower, the entry's elements' words kept in place, and, if every element at the entry is a
  weight `WeightT`, every element at the return is (each pushed element an `Eq` weight whose point is `on_stack`'s
  vector, copied by `memcpy`; the earlier ones carried across `do_reserve_and_handle`'s move by its `Grown` bytes).
  `specW_specT` gives the first contract from it.

  ## Main definitions

  * `PreW`, `Elems`, `Ex`, `PostW`, `specW`, `SlotOk`

  ## Main results

  * `add_add`, `words_of_bytes`, `vecT_move`, `wt_move`, `wt_new`, `ex_push`, `preW_of`, `specW_specT`
-/

import Rv64mc.Proof.Runtime.ExtendDesugaredT
import Rv64mc.Proof.Whir.EvaluateBasisT
import Rv64mc.Proof.Transcript.Bytes
import Rv64mc.Proof.Bus.GkrT.Base
import Rv64mc.Proof.WalkT.Keep

namespace Rv64mc.Proof.Runtime.ExtendDesugaredWT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Whir.EvaluateBasisT (WeightT)
open Rv64mc.Proof.Runtime.ExtendDesugaredT (Away PreT PostT Out specT)

/-- `ExtendDesugaredT.PreT` but the claims' points: each claim's (at `48 j` from the cursor) `OwnSlice`. -/
def PreW (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  VecT env m (regs .x10) 80 ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧
    InWin env (regs .x11) 24 ∧ (regs .x11).toNat % 8 = 0 ∧ env.Owned m (regs .x2) (regs .x11) 24 ∧
    (m.getMem (regs .x11)).toNat ≤ (m.getMem (regs .x11 + 8#64)).toNat ∧
    ((m.getMem (regs .x11 + 8#64)).toNat - (m.getMem (regs .x11)).toNat) % 48 = 0 ∧
    (m.getMem (regs .x11 + 8#64) = m.getMem (regs .x11) ∨
      InWin env (m.getMem (regs .x11)) ((m.getMem (regs .x11 + 8#64)).toNat - (m.getMem (regs .x11)).toNat) ∧
      (m.getMem (regs .x11)).toNat % 8 = 0 ∧
      env.Owned m (regs .x2) (m.getMem (regs .x11))
        ((m.getMem (regs .x11 + 8#64)).toNat - (m.getMem (regs .x11)).toNat) ∧
      Away m (regs .x10) (m.getMem (regs .x11))
        ((m.getMem (regs .x11 + 8#64)).toNat - (m.getMem (regs .x11)).toNat)) ∧
    (∀ j : Nat, 48 * j + 48 ≤ (m.getMem (regs .x11 + 8#64)).toNat - (m.getMem (regs .x11)).toNat →
      OwnSlice env m (regs .x2) (m.getMem (m.getMem (regs .x11) + BitVec.ofNat 64 (48 * j) + 8#64))
        (m.getMem (m.getMem (regs .x11) + BitVec.ofNat 64 (48 * j) + 16#64)).toNat) ∧
    InWin env (m.getMem (regs .x11 + 16#64)) 192 ∧ (m.getMem (regs .x11 + 16#64)).toNat % 8 = 0 ∧
    env.Owned m (regs .x2) (m.getMem (regs .x11 + 16#64)) 192 ∧
    Away m (regs .x10) (m.getMem (regs .x11 + 16#64)) 192 ∧
    ((m.getMem (m.getMem (regs .x11 + 16#64) + 112#64)).toNat = 0 ∨
      InWin env (m.getMem (m.getMem (regs .x11 + 16#64) + 104#64))
        (24 * (m.getMem (m.getMem (regs .x11 + 16#64) + 112#64)).toNat) ∧
      (m.getMem (m.getMem (regs .x11 + 16#64) + 104#64)).toNat % 8 = 0 ∧
      env.Owned m (regs .x2) (m.getMem (m.getMem (regs .x11 + 16#64) + 104#64))
        (24 * (m.getMem (m.getMem (regs .x11 + 16#64) + 112#64)).toNat))

/-- Every element of the vector at `a` is a weight `WeightT` owned at `top`. -/
def Elems (env : Env) (m : MachineState) (top a : Word) : Prop :=
  ∀ j, j < (vecLen m a).toNat → WeightT env m top (vecPtr m a + BitVec.ofNat 64 (80 * j))

/-- **What the second contract adds**, from the entry's memory `m` to `M`, the vector at `a`: the length no lower; the
    word at every address of the entry's elements kept; if `H0`, every element `WeightT` at `top`. -/
def Ex (env : Env) (top a : Word) (m M : MachineState) (H0 : Prop) : Prop :=
  (vecLen m a).toNat ≤ (vecLen M a).toNat ∧
    (∀ b : Word, (vecPtr m a).toNat ≤ b.toNat → b.toNat < (vecPtr m a).toNat + 80 * (vecLen m a).toNat →
      M.getMem b = m.getMem b) ∧
    (H0 → Elems env M top a)

/-- The second postcondition: `ExtendDesugaredT.PostT` and `Ex` with `H0` the entry's elements `WeightT`. -/
def PostW (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ Ex env (regs .x2) (regs .x10) m m' (Elems env m (regs .x2) (regs .x10))

/-- **The second total contract of `extend_desugared`**: `PreW` to `PostW`, writing at most `Out`, or `a0 = 2`. -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreW env) (PostW env) Out (Stop := AbortStop)

/-- `on_stack`'s result at the slot `s`: `None`, or an `Eq` weight whose point (`s + 8`) is a `Vec<E>`. -/
def SlotOk (env : Env) (M : MachineState) (s : Word) : Prop :=
  M.getMem s = 0xffffffffffffffff#64 ∨ (M.getMem s = 0x8000000000000000#64 ∧ VecT env M (s + 8#64) 16)

theorem add_add (a : Word) (o k : Nat) : a + BitVec.ofNat 64 o + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (o + k) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem add0 (a : Word) : a + BitVec.ofNat 64 0 = a := by
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **Words copied byte by byte**: aligned `N` bytes from `s` in `X` at `d` in `Y` give the words. -/
theorem words_of_bytes {X Y : MachineState} {d s : Word} {N : Nat} (hd : d.toNat % 8 = 0) (hs : s.toNat % 8 = 0)
    (hdn : d.toNat + N < 2 ^ 64) (hsn : s.toNat + N < 2 ^ 64)
    (h : ∀ k, k < N → Y.getByte (d + BitVec.ofNat 64 k) = X.getByte (s + BitVec.ofNat 64 k))
    {c : Nat} (hc : c + 8 ≤ N) (hc8 : c % 8 = 0) :
    Y.getMem (d + BitVec.ofNat 64 c) = X.getMem (s + BitVec.ofNat 64 c) :=
  Transcript.getMem_of_bytes (by rw [toNat_add_ofNat (by omega)]; omega)
    (by rw [toNat_add_ofNat (by omega)]; omega) fun k hk => by
      rw [add_add, add_add]; exact h (c + k) (by omega)

variable {env : Env}

/-- **A `Vec<E>` header moved**: its three words at `w' + o` in `M` those at `w + o` in `m`, `NEXT` no lower. -/
theorem vecT_move {m M : MachineState} {w w' : Word} {o : Nat} (hv : VecT env m (w + BitVec.ofNat 64 o) 16)
    (hw : InWin env w' (o + 24)) (ha : w'.toNat % 8 = 0) (ho8 : o % 8 = 0)
    (hk : ∀ c, o ≤ c → c < o + 24 → c % 8 = 0 → M.getMem (w' + BitVec.ofNat 64 c) = m.getMem (w + BitVec.ofNat 64 c))
    (hn : (env.next m).toNat ≤ (env.next M).toNat) : VecT env M (w' + BitVec.ofNat 64 o) 16 := by
  have hl := hw.lt
  have hok := Bus.GkrT.vecOk_of hv
  have e : (w' + BitVec.ofNat 64 o).toNat = w'.toNat + o := toNat_add_ofNat (by omega)
  refine Bus.GkrT.vecT_of (hw.sub (by omega) (by omega)) (by omega) ?_ ?_ ?_ (hok.mono hn)
  · rw [hk o (by omega) (by omega) (by omega)]
  · rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, add_add, add_add, hk _ (by omega) (by omega) (by omega)]
  · rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, add_add, add_add, hk _ (by omega) (by omega) (by omega)]

/-- **A weight moved**: its eight words at `w'` in `M` those at `w` in `m`, `w'` in a window, aligned, owned, `NEXT`
    no lower. With `w' = w`, a weight kept. -/
theorem wt_move {m M : MachineState} {top w w' : Word} (h : WeightT env m top w)
    (hw : InWin env w' 64) (ha : w'.toNat % 8 = 0) (ho : env.Owned M top w' 64)
    (hk : ∀ c, c < 64 → c % 8 = 0 → M.getMem (w' + BitVec.ofNat 64 c) = m.getMem (w + BitVec.ofNat 64 c))
    (hn : (env.next m).toNat ≤ (env.next M).toNat) : WeightT env M top w' := by
  obtain ⟨-, -, -, he, hr, hpl⟩ := h
  have k0 : M.getMem w' = m.getMem w := by simpa only [add0] using hk 0 (by omega) (by omega)
  have kv : ∀ o, o + 24 ≤ 64 → o % 8 = 0 → VecT env m (w + BitVec.ofNat 64 o) 16 →
      VecT env M (w' + BitVec.ofNat 64 o) 16 := fun o h1 h2 hv =>
    vecT_move hv (hw.sub (Nat.le_refl _) (by omega)) ha h2 (fun c _ h3 h4 => hk c (by omega) h4) hn
  refine ⟨hw, ha, ho, fun h0 => ?_, fun h0 => ?_, fun h1 h2 => ?_⟩
  · rw [k0] at h0
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl,
      hk 16 (by omega) (by omega), hk 24 (by omega) (by omega)]
    exact (he h0).imp_right fun ⟨o1, o2, o3⟩ => ⟨⟨o1.1.imp (fun h => by omega) id, o1.2⟩, o2, o3⟩
  · rw [k0] at h0
    exact ⟨kv 8 (by omega) (by omega) (hr h0).1, kv 32 (by omega) (by omega) (hr h0).2⟩
  · rw [k0] at h1 h2
    refine ⟨?_, kv 24 (by omega) (by omega) (hpl h1 h2).2⟩
    have := kv 0 (by omega) (by omega) (by rw [add0]; exact (hpl h1 h2).1)
    rwa [add0] at this

/-- **A pushed element is a weight**: an `Eq` tag, its point (`d + 8`) a `Vec<E>`, `d` in a window, aligned, owned. -/
theorem wt_new {F : MachineState} {top d : Word} (hw : InWin env d 64) (ha : d.toNat % 8 = 0)
    (ho : env.Owned F top d 64) (h0 : F.getMem d = 0x8000000000000000#64) (hv : VecT env F (d + 8#64) 16)
    (hnx : (env.next F).toNat ≤ env.heapEnd.toNat) : WeightT env F top d := by
  refine ⟨hw, ha, ho, fun _ => ?_, fun h => by rw [h0] at h; exact absurd h (by decide),
    fun h1 _ => absurd h0 h1⟩
  obtain ⟨hb, -, -⟩ := Layout.FormReprT.vecT_buf hv
  have ep : vecPtr F (d + 8#64) = F.getMem (d + 16#64) := by
    rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc]; rfl
  have el : vecLen F (d + 8#64) = F.getMem (d + 24#64) := by
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl
  rw [ep, el] at hb
  exact OwnSlice.of_bufT hb (Nat.le_refl _) hnx

/-- **`Ex` after a push**: from `Ex` at `M` (after `on_stack`, its slot `s` an `Eq` weight), the header before the
    copy in `X` (capacity `c`, pointer `q`, length `n` of `M`, room for one more), the earlier elements' and the
    entry's words of `M` in `X` (`X = M`, or `do_reserve_and_handle`'s move), the slot's words kept, the slot's `80`
    bytes copied to `d = q + 80 n` in `X2` writing nothing else below `NEXT` or in the frame, and the length's store. -/
theorem ex_push {T a s q c n d : Word} {m M X X2 : MachineState} {H0 : Prop}
    (hlim : env.stackLimit.toNat + 144 ≤ T.toNat) (ha : T.toNat ≤ a.toNat) (haw : a.toNat + 24 < 2 ^ 64)
    (hVm : VecT env m a 80) (hnm : (env.next m).toNat ≤ (env.next M).toNat)
    (hEx : Ex env T a m M H0) (hS0 : M.getMem s = 0x8000000000000000#64) (hSv : VecT env M (s + 8#64) 16)
    (hs1 : s.toNat + 136 = T.toNat) (hsal : s.toNat % 8 = 0)
    (hn : M.getMem (a + 16#64) = n) (hq : X.getMem (a + 8#64) = q)
    (hnc : n.toNat + 1 ≤ c.toNat) (hc63 : c.toNat * 80 < 2 ^ 63) (hq1 : 0x10000000 ≤ q.toNat)
    (hq2 : q.toNat + 80 * c.toNat ≤ (env.next X).toNat) (hq3 : q.toNat % 8 = 0)
    (hnMX : (env.next M).toNat ≤ (env.next X).toNat)
    (hG1 : ∀ j, j < n.toNat → ∀ k, k < 80 → k % 8 = 0 →
      X.getMem (q + BitVec.ofNat 64 (80 * j + k)) = M.getMem (vecPtr M a + BitVec.ofNat 64 (80 * j + k)))
    (hG2 : ∀ b : Word, (vecPtr m a).toNat ≤ b.toNat → b.toNat < (vecPtr m a).toNat + 80 * (vecLen m a).toNat →
      X.getMem b = M.getMem b)
    (hG3 : ∀ k, k < 80 → k % 8 = 0 → X.getMem (s + BitVec.ofNat 64 k) = M.getMem (s + BitVec.ofNat 64 k))
    (hG5 : (vecLen m a).toNat = 0 ∨ (vecPtr m a).toNat + 80 * (vecLen m a).toNat ≤ q.toNat + 80 * n.toNat)
    (hd : d = q + BitVec.ofNat 64 (80 * n.toNat))
    (hcp : ∀ k, k < 80 → k % 8 = 0 → X2.getMem (d + BitVec.ofNat 64 k) = X.getMem (s + BitVec.ofNat 64 k))
    (hck : ∀ b : Word, (b.toNat < (env.next X).toNat ∨ T.toNat - 144 ≤ b.toNat) →
      (b.toNat < q.toNat + 80 * n.toNat ∨ q.toNat + 80 * n.toNat + 80 ≤ b.toNat) → X2.getMem b = X.getMem b)
    (hnX2 : (env.next X).toNat ≤ (env.next X2).toNat) (hnX2e : (env.next X2).toNat ≤ env.heapEnd.toNat) :
    Ex env T a m (X2.setMem (a + 16#64) (n + 1#64)) H0 := by
  have hlay := env.layout
  have e16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (by omega)
  have e8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (by omega)
  have ed : d.toNat = q.toNat + 80 * n.toNat := by rw [hd]; exact toNat_add_ofNat (by omega)
  have hnF : env.next (X2.setMem (a + 16#64) (n + 1#64)) = env.next X2 :=
    Tactic.next_setMem (Tactic.next_ne_of_stack (by omega))
  have kF : ∀ b : Word, b.toNat < T.toNat → (X2.setMem (a + 16#64) (n + 1#64)).getMem b = X2.getMem b :=
    fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  have hlF : vecLen (X2.setMem (a + 16#64) (n + 1#64)) a = n + 1#64 := MachineState.getMem_setMem_eq
  have hn1 : (n + 1#64).toNat = n.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  have hpF : vecPtr (X2.setMem (a + 16#64) (n + 1#64)) a = q := by
    rw [Runtime.VecHdrT.vecPtr_eq, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      hck _ (.inr (by omega)) (.inr (by omega)), hq]
  obtain ⟨hl0, hk0, hw0⟩ := hEx
  replace hl0 : (vecLen m a).toNat ≤ n.toNat := by rw [← hn]; exact hl0
  obtain ⟨hbm, hlm, -⟩ := Layout.FormReprT.vecT_buf hVm
  have hlc := hVm.2.2
  refine ⟨by rw [hlF, hn1]; omega, fun b h1 h2 => ?_, fun h0 j hj => ?_⟩
  · have hlm0 : (vecLen m a).toNat ≠ 0 := by omega
    rcases hbm with h | ⟨-, hL, -⟩
    · omega
    unfold Env.Live at hL
    have hle : (vecLen m a).toNat * 80 ≤ (vecCap m a).toNat * 80 := Nat.mul_le_mul_right _ hlc
    rw [kF b (by omega), hck b (.inl (by omega)) (.inl (by omega)), hG2 b h1 h2, hk0 b h1 h2]
  · have hE := hw0 h0
    rw [hlF, hn1] at hj
    rw [hpF]
    have hown : ∀ o, o + 80 ≤ 80 * c.toNat → env.Owned (X2.setMem (a + 16#64) (n + 1#64)) T
        (q + BitVec.ofNat 64 o) 64 := fun o ho =>
      ⟨.inl (by rw [hnF, toNat_add_ofNat (by omega)]; omega), by rw [toNat_add_ofNat (by omega)]; omega⟩
    have hwin : ∀ o, o + 80 ≤ 80 * c.toNat → InWin env (q + BitVec.ofNat 64 o) 64 := fun o ho =>
      .inl ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
    have hal : ∀ o, o % 8 = 0 → o + 80 ≤ 80 * c.toNat → (q + BitVec.ofNat 64 o).toNat % 8 = 0 := fun o h8 ho => by
      rw [toNat_add_ofNat (by omega)]; omega
    rcases Nat.lt_or_ge j n.toNat with hjn | hjn
    · have hjM : j < (vecLen M a).toNat := by rw [Runtime.VecHdrT.vecLen_eq, hn]; exact hjn
      refine wt_move (hE j hjM) (hwin _ (by omega)) (hal _ (by omega) (by omega)) (hown _ (by omega))
        (fun k hk hk8 => ?_) (by rw [hnF]; omega)
      rw [add_add, add_add, kF _ (by rw [toNat_add_ofNat (by omega)]; omega),
        hck _ (.inl (by rw [toNat_add_ofNat (by omega)]; omega)) (.inl (by rw [toNat_add_ofNat (by omega)]; omega)),
        hG1 j hjn k (by omega) hk8]
    · have hjn' : j = n.toNat := by omega
      subst hjn'
      rw [← hd]
      have hd' : (d.toNat) % 8 = 0 := by rw [ed]; omega
      have kd : ∀ k, k < 80 → k % 8 = 0 → (X2.setMem (a + 16#64) (n + 1#64)).getMem (d + BitVec.ofNat 64 k) =
          M.getMem (s + BitVec.ofNat 64 k) := fun k hk hk8 => by
        rw [kF _ (by rw [toNat_add_ofNat (by omega)]; omega), hcp k hk hk8, hG3 k hk hk8]
      refine wt_new (hd ▸ hwin _ (by omega)) hd' (hd ▸ hown _ (by omega)) ?_ ?_ (by rw [hnF]; exact hnX2e)
      · have := kd 0 (by omega) (by omega); rw [add0, add0] at this; rw [this, hS0]
      · have hv := vecT_move (o := 8) (w := s) (w' := d) (M := X2.setMem (a + 16#64) (n + 1#64)) hSv
          (.inl ⟨by omega, by omega⟩) hd' (by omega) (fun k _ h2 h3 => kd k (by omega) h3)
          (by rw [hnF]; omega)
        exact hv

/-- The entry's elements lie below `NEXT`. -/
theorem pre_live {m : MachineState} {a : Word} (hV : VecT env m a 80) (h : (vecLen m a).toNat ≠ 0) :
    (vecPtr m a).toNat + 80 * (vecLen m a).toNat ≤ (env.next m).toNat := by
  obtain ⟨hb, hlc, -⟩ := Layout.FormReprT.vecT_buf hV
  rcases hb with h0 | ⟨-, hL, -⟩
  · omega
  · unfold Env.Live at hL; omega

/-- `Ex` at the entry. -/
theorem ex_refl {T a : Word} {m : MachineState} {H0 : Prop} (h : H0 → Elems env m T a) : Ex env T a m m H0 :=
  ⟨Nat.le_refl _, fun _ _ _ => rfl, h⟩

/-- **`Ex` kept** by a memory agreeing on the header and below `NEXT`, `NEXT` no lower. -/
theorem ex_keep {T a : Word} {m M M' : MachineState} {H0 : Prop} (hEx : Ex env T a m M H0) (hV : VecT env M a 80)
    (hm : (env.next m).toNat ≤ (env.next M).toNat) (hVm : VecT env m a 80)
    (hh : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 24 → M'.getMem b = M.getMem b)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → M'.getMem b = M.getMem b)
    (hn : (env.next M).toNat ≤ (env.next M').toNat) : Ex env T a m M' H0 := by
  have hlt := Layout.FormReprT.vecT_lt hV
  have ep : vecPtr M' a = vecPtr M a := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]
    exact hh _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have el : vecLen M' a = vecLen M a := by
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]
    exact hh _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  obtain ⟨hl0, hk0, hw0⟩ := hEx
  refine ⟨el ▸ hl0, fun b h1 h2 => ?_, fun h0 j hj => ?_⟩
  · have := pre_live hVm (by omega)
    rw [hk b (by omega), hk0 b h1 h2]
  · rw [el] at hj
    rw [ep]
    obtain ⟨e1, e2⟩ := WalkT.elem_lt (s := 80) hV hj
    exact wt_move (hw0 h0 j hj) (hw0 h0 j hj).1 (hw0 h0 j hj).2.1
      ⟨.inl (by rw [e1]; omega), by rw [e1]; omega⟩
      (fun c hc _ => hk _ (by rw [add_add, toNat_add_ofNat (by omega)]; omega)) hn

/-- `ExtendDesugaredT.PreT` gives `PreW`. -/
theorem preW_of {regs : Reg → Word} {m : MachineState} (h : PreT env regs m) : PreW env regs m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun j hj => ?_, h10, h11, h12, h13, h14⟩
  have hl := (m.getMem (regs .x11 + 8#64)).isLt
  have e := toNat_add_ofNat (a := m.getMem (regs .x11)) (k := 48 * j) (by omega)
  exact h9 _ (by omega) (by omega)

/-- **The second contract gives the first.** -/
theorem specW_specT {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specW env p i need) : specT env p i need :=
  Multilinear.OwnSliceT.mono_pre (Isa.TContract.mono h (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨h1, h2, h3, h4⟩, h5⟩ => ⟨⟨h1, h2, h3, h4.1⟩, h5⟩) fun _ _ _ _ _ _ _ h => h)
    fun _ _ h => preW_of h

end Rv64mc.Proof.Runtime.ExtendDesugaredWT
