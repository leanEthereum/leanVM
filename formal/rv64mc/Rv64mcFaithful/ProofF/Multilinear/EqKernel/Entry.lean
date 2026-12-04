/-
  Rv64mcFaithful.ProofF.Multilinear.EqKernel.Entry

  **The entry** (labels 0 to 109, the stubs 26, 27 and 1010, 1011), `EntryGoal`, cut at label 50 (`A50`): the
  prologue, the capacity check (`capacity_overflow` only for `n ≥ 59`, without `Room`), the buffer's allocation
  (`allocate_first_fit` by `AffSpecT`, `halt` on `Err`, `used` raised: `alloc_site`, `alloc_site_err`); then `memset`
  (for `n ≠ 0`), the last element zeroed, the header at the slot, `out[0] = ONE`, the masks, to the first pass
  (`HdAt`, `k = 0`) or for an empty point to the epilogue (`RetAt`).

  ## Main definitions

  * `pro`, `affR`, `A50`

  ## Main results

  * `entry`
-/

import Rv64mcFaithful.ProofF.Multilinear.EqKernel.Head
import Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Cut
import Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Keep
import Rv64mcFaithful.ProofF.Shared.Lemmas.Concat

namespace Rv64mc.ProofF.Multilinear.EqKernel

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Heap (alloc_site alloc_site_err galloc_none_not_room allocAt_keep allocAt_keep' offs_of_image
  hole_free holesOk_of_canon toNat_neg StepW)
open Rv64mc.ProofF.Shared.Contracts (EListAtH ESliceH EqKernelPre eqKernelD eqKernelP)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffPost AffW)

/-! ## The capacity check -/

/-- The check passes only below `59` coordinates. -/
theorem cap_lt {n : Nat} (hn : n < 64)
    (h : BinOp.ult.eval (BitVec.ofNat 64 n &&& 63#64) 60#64 ^^^ 1#64 |||
      BinOp.ult.eval 9223372036854775800#64 (16#64 <<< (BitVec.ofNat 64 n &&& 63#64).toNat) = 0#64) : n < 59 := by
  revert h
  interval_cases n <;> decide

/-- The check fails from `59` coordinates on. -/
theorem cap_ge {n : Nat} (hn : n < 64)
    (h : ¬ BinOp.ult.eval (BitVec.ofNat 64 n &&& 63#64) 60#64 ^^^ 1#64 |||
      BinOp.ult.eval 9223372036854775800#64 (16#64 <<< (BitVec.ofNat 64 n &&& 63#64).toNat) = 0#64) :
    59 ≤ n := by
  revert h
  interval_cases n <;> decide

/-- From `59` coordinates on there is no `Room` for the result's buffer. -/
theorem not_room_ge {ae : AllocEnv} {τ n : Nat} (hn : 59 ≤ n) (ht : ae.top ≤ 2013265920) :
    ¬ Room ae τ (eqKernelP n) := fun h => by
  have h1 := le_alignSize (GenF.Layouts.E.byteSize * 2 ^ n)
  have h2 : 2 ^ 59 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  unfold Room eqKernelP eqKernelD at h
  simp only [GenF.Layouts.E.byteSize] at h h1
  omega

/-- `Room` for the peak gives it for the buffer. -/
theorem room_d {ae : AllocEnv} {τ n : Nat} (h : Room ae τ (eqKernelP n)) : Room ae τ (eqKernelD n) := by
  unfold Room eqKernelP at *; omega

theorem and63 {n : Nat} (hn : n < 64) : BitVec.ofNat 64 n &&& 63#64 = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by rw [amt hn, BitVec.toNat_ofNat]; omega)

/-! ## The allocation -/

/-- The memory at the call of `allocate_first_fit`: the thirteen saves and `A + 8` at `sp + 0x28`. -/
def pro (X : Ctx) (a : Word) : MachineState :=
  (((((((((((((X.m.setMem (X.top + 0xfffffffffffffff8#64) (X.regs .x1)).setMem
    (X.top + 0xfffffffffffffff0#64) (X.regs .x8)).setMem (X.top + 0xffffffffffffffe8#64) (X.regs .x9)).setMem
    (X.top + 0xffffffffffffffe0#64) (X.regs .x18)).setMem (X.top + 0xffffffffffffffd8#64) (X.regs .x19)).setMem
    (X.top + 0xffffffffffffffd0#64) (X.regs .x20)).setMem (X.top + 0xffffffffffffffc8#64) (X.regs .x21)).setMem
    (X.top + 0xffffffffffffffc0#64) (X.regs .x22)).setMem (X.top + 0xffffffffffffffb8#64) (X.regs .x23)).setMem
    (X.top + 0xffffffffffffffb0#64) (X.regs .x24)).setMem (X.top + 0xffffffffffffffa8#64) (X.regs .x25)).setMem
    (X.top + 0xffffffffffffffa0#64) (X.regs .x26)).setMem (X.top + 0xffffffffffffff98#64) (X.regs .x27)).setMem
    (X.top + 0xfffffffffffffe08#64) (a + 8#64)

/-- `allocate_first_fit`'s arguments: the result at `sp + 0x1a0`, the holes, the alignment and the size. -/
def affR (top a : Word) (n : Nat) : Reg → Word
  | .x10 => top + 0xffffffffffffff80#64
  | .x11 => a + 8#64
  | .x12 => 8#64
  | .x13 => 16#64 <<< (BitVec.ofNat 64 n &&& 63#64).toNat
  | _ => 0

/-- **What the entry keeps from label 50 on**: the frame, the point, fewer than `59` coordinates, `n`, the buffer,
the slot and the point in `s3`, `s4`, `s5`, `s8`, the words at `0x20`, `0x28`, `0x38`, the fresh block `bO` of `D`
bytes in use. -/
def Cm (X : Ctx) (bO : Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ In X M ∧ X.n < 59 ∧ r .x19 = BitVec.ofNat 64 X.n ∧ r .x20 = pw bO ∧ r .x21 = X.regs .x10 ∧
    r .x24 = X.regs .x11 ∧ M.getMem (X.at_ 0x20) = 0xa0002008#64 ∧ M.getMem (X.at_ 0x28) = 0xa0002010#64 ∧
    M.getMem (X.at_ 0x38) = BitVec.ofNat 64 X.N ∧
    bO.size = X.D ∧ bO ∉ X.live ∧ bO.stop ≤ X.τ + X.D ∧ bO.addr % 8 = 0 ∧ X.env.alloc.bottom ≤ bO.addr ∧
    bO.addr + X.D ≤ X.env.alloc.top ∧ Hp X M (bO :: X.live) X.D

/-- **After the allocation** (label 50): `n & 63` in `s0`, the buffer's size in `s6`. -/
def A50 (X : Ctx) (bO : Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Cm X bO r M ∧ r .x8 = BitVec.ofNat 64 X.n ∧ r .x10 = pw bO ∧ r .x22 = BitVec.ofNat 64 (16 * X.N)

/-- **The buffer zeroed** (label 60). -/
def A60 (X : Ctx) (bO : Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Cm X bO r M ∧ ∀ j < 2 * X.N, ∀ w : Word, w.toNat = bO.addr + 8 * j → M.getMem w = 0#64

/-- Two stores to different words commute. -/
theorem setMem_swap {s : MachineState} {a b v w : Word} (h : a ≠ b) :
    (s.setMem a v).setMem b w = (s.setMem b w).setMem a v := by
  unfold MachineState.setMem
  congr 1
  funext x
  by_cases hb : x = b <;> by_cases ha : x = a <;> simp_all

/-- **The saves at the call**, read back at the frame's top `104` bytes. -/
theorem fr_of {X : Ctx} {a : Word} {r : Reg → Word} {M : MachineState} (htop : 0x220 ≤ X.top.toNat)
    (h2 : r .x2 = X.sp)
    (hk : ∀ x : Word, X.top.toNat - 104 ≤ x.toNat → x.toNat < X.top.toNat → M.getMem x = (pro X a).getMem x)
    (hF : FrameW X.Wr X.m M) (hS : X.env.Static M) (hc : M.code = X.m.code) : Fr X r M := by
  have hs := sp_toNat (X := X) htop
  refine ⟨h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hF, hS, hc⟩ <;>
    (rw [hk _ (by rw [at_toNat htop (by norm_num)]; omega) (by rw [at_toNat htop (by norm_num)]; omega)]
     simp only [pro, Ctx.at_, Ctx.sp, BitVec.add_assoc, BitVec.reduceAdd]
     rv_mem
     rfl)

/-- **What labels 50 to 59 write**: the callee's stack below the frame, and the buffer's `16 · 2^n` bytes. -/
def BW (X : Ctx) (bO : Hole) (a : Word) : Prop :=
  (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨ (bO.addr ≤ a.toNat ∧ a.toNat < bO.addr + 16 * X.N)

/-- **Eight zero bytes from `memset`** are a zero word. -/
theorem zero_of_bytes {m : MachineState} {P : Word} {n : Nat}
    (h : ∀ k < n, m.getByte (P + BitVec.ofNat 64 k) = 0#8) (hP : P.toNat % 8 = 0)
    {j : Nat} (hj : 8 * j + 8 ≤ n) {w : Word} (hw : w.toNat = P.toNat + 8 * j) : m.getMem w = 0#64 :=
  ScalerNew.getMem_zero (by rw [hw]; omega) fun k hk => by
    rw [show w + BitVec.ofNat 64 k = P + BitVec.ofNat 64 (8 * j + k) from BitVec.eq_of_toNat_eq (by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hw]; omega)]
    exact h _ (by omega)

/-- A store into the buffer's side goals: its window, its alignment, no code there; `e` the address as a number. -/
macro "ob_side" hwin:term:max hcode:term:max e:term:max : tactic => `(tactic| first
  | (rw [inWindow_iff, $e:term] <;> omega)
  | (rw [$e:term] <;> omega)
  | (refine WindowsH.noCodeAt_of_code $hwin ?_ (by rw [inWindow_iff, $e:term] <;> omega) (by decide)
     first | (simp only [MachineState.code_setMem]; exact $hcode) | exact $hcode))

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Multilinear.EqKernel.Link}
  {nN nM need : Nat}

/-- **The point is kept** by a frame inside the entry's write set (`KeptH`, and the slot apart from it). -/
theorem in_of_frame {X : Ctx} {M : MachineState} (hPre : EqKernelPre X.env X.pt X.live [] X.τ X.regs X.m)
    (hF : FrameW X.Wr X.m M) : In X M := by
  refine ExtendClaims.eslice_congr hPre.2.2.1 fun y h1 h2 => hF y fun hw => ?_
  have hK := hPre.2.2.2.1 y h1 (by simpa [GenF.Layouts.E.byteSize] using h2)
  rcases hw with h | h | h | h
  · exact hK (.inl h)
  · unfold SlotOut at h
    rcases hPre.2.2.2.2.1 with hp | hp | hp
    · rw [hp] at h2; simp at h2; omega
    · simp only [GenF.Layouts.Vec.byteSize] at hp h; omega
    · simp only [GenF.Layouts.E.byteSize] at hp; omega
  · exact hK (.inr (.inr (.inl h)))
  · exact hK (.inr (.inr (.inr h)))

/-- **`Cm` kept** by writes to the callee's stack and the buffer. -/
theorem cm_keep {X : Ctx} {bO : Hole} {r r' : Reg → Word} {M M' : MachineState} {ret : Word} (he : X.env = env)
    (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret) (hC : Cm X bO r M) (hF : FrameW (BW X bO) M M')
    (hc : M'.code = M.code) (h2 : r' .x2 = X.sp) (h19 : r' .x19 = r .x19) (h20 : r' .x20 = r .x20)
    (h21 : r' .x21 = r .x21) (h24 : r' .x24 = r .x24) : Cm X bO r' M' := by
  obtain ⟨⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, hFW, hS, hcode⟩, -, hn59, r19, r20, r21, r24,
    w20, w28, w38, hsz, hnl, hstop, hal8, hbot, htopb, h, hA, hhi⟩ := hC
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have htop : 0x220 ≤ X.top.toNat := top_ge F
  have hroom := F.roomD
  rw [← he] at hroom
  obtain ⟨a1, a2, a3, a4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hwin
  have hlay := X.env.layout
  have hs := sp_toNat (X := X) htop
  have hx2 := hE.x2
  have hb16 : bO.addr + 16 * X.N ≤ X.env.alloc.top := by
    have := le_alignSize (GenF.Layouts.E.byteSize * 2 ^ X.n)
    simp only [Ctx.D, eqKernelD, Ctx.N, GenF.Layouts.E.byteSize] at htopb this ⊢; omega
  have hsz16 : 16 * X.N ≤ bO.size := by
    rw [hsz]; simp only [Ctx.D, eqKernelD, Ctx.N, GenF.Layouts.E.byteSize]; exact le_alignSize _
  have kA : ∀ o, o < 0x220 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => hF _ fun hw => by
    rcases hw with hw | hw <;> rw [at_toNat htop ho] at hw <;> omega
  have hW : ∀ a, BW X bO a → X.Wr a := fun a ha => by
    rcases ha with ha | ha
    · exact HeapW.stack ha.1 (by rw [hx2]; omega)
    · refine .inr (.inr (.inr ⟨by omega, by omega, fun ⟨b, hb, _, hbm⟩ => hnl ?_⟩))
      have := hA.1.2.2.1.eq_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ hb))
        (List.mem_append_right _ (List.mem_cons_self ..)) hbm (by simp only [Hole.Mem, Hole.stop]; omega)
      exact this ▸ hb
  have hFW' : FrameW X.Wr X.m M' := hFW.trans hF hW
  refine ⟨⟨h2, (kA _ (by norm_num)).trans f1, (kA _ (by norm_num)).trans f2, (kA _ (by norm_num)).trans f3,
    (kA _ (by norm_num)).trans f4, (kA _ (by norm_num)).trans f5, (kA _ (by norm_num)).trans f6,
    (kA _ (by norm_num)).trans f7, (kA _ (by norm_num)).trans f8, (kA _ (by norm_num)).trans f9,
    (kA _ (by norm_num)).trans f10, (kA _ (by norm_num)).trans f11, (kA _ (by norm_num)).trans f12,
    (kA _ (by norm_num)).trans f13, hFW', ?_, hc.trans hcode⟩, in_of_frame hE.pre hFW', hn59, h19.trans r19,
    h20.trans r20, h21.trans r21, h24.trans r24, (kA _ (by norm_num)).trans w20, (kA _ (by norm_num)).trans w28,
    (kA _ (by norm_num)).trans w38, hsz, hnl, hstop, hal8, hbot, htopb, h, ?_, hhi⟩
  · exact EnvH.static_frameW hS hF fun a ha => by rcases ha with ha | ha <;> omega
  · refine allocAt_keep' hA hF fun a ha => ⟨by rcases ha with ha | ha <;> omega, fun g hg hm => ?_⟩
    have hf := hole_free hA.1 hg hm
    rcases ha with ha | ha
    · omega
    · exact hf.2.2 bO (List.mem_cons_self ..) (by simp only [Hole.Mem, Hole.stop]; omega)

-- The prologue, the allocation's two outcomes and `memset` in one symbolic run.
set_option maxHeartbeats 365000 in
set_option rv_sym.heap true in
/-- **Labels 0 to 49**: the prologue, the capacity check, the allocation, `used` raised; to label 50 (`A50`). -/
theorem seg1 (X : Ctx) (Q : State rvIsa → Prop) (ret : Word) (rest : List Frame) (he : X.env = env)
    (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret) (hst : Stops X p Q)
    (k50 : ∀ bO r M, A50 X bO r M → AtO p i Q ret X.top rest 100 r M) :
    AtO p i Q ret X.top rest 0 X.regs X.m := by
  have hE0 := hE
  obtain ⟨⟨⟨hx1, hx2⟩, hneed, hSt, ⟨hPre, g, hA, -, hτ⟩, hal⟩, hwin⟩ := hE0
  have hn := hE.n_lt
  have h12 : X.regs .x12 = BitVec.ofNat 64 X.n := hPre.2.2.1.1
  have hp := F.hp
  have hL := F.hL
  have htop : 0x220 ≤ X.top.toNat := top_ge F
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomD
  rw [← he] at hroom
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  have hO := offs_of_image hae
  have hDA := F.hDA
  obtain ⟨i1, -, i3, i4, -, i6, -⟩ := imgFacts hae
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = X.env.alloc.heap := by rw [hDA, i1]; rfl
  have eA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = X.env.alloc.heap + 8 := by
    rw [hDA, i1]; rfl
  have hM1 : AllocAt X.env.alloc (pro X (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)) g X.live :=
    allocAt_keep (W := fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat) hA
      (by unfold pro; rv_frameTH) fun a h => ⟨by omega, by omega⟩
  have hHO := holesOk_of_canon hA.1.2.2.1
  rw [hA.1.1, hA.1.2.1] at hHO
  unfold AtO at k50 ⊢
  have hR := And.intro hx2 h12
  rv_introT hR
  rv_symTH hp stop [100] with [hL] using [he ▸ F.hCO, he ▸ F.hA g.list.holes, he ▸ F.hH]
  · have := hM1.2.2.2.2.2.2
    rw [i3, i4, i6] at this
    rw [eA8]; exact this
  · exact hHO.1
  · exact hHO.2
  · exact ⟨1, rfl⟩
  · have := cap_lt hn hc
    have h2 : 2 ^ X.n ≤ 2 ^ 58 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [shl_amt hn (by omega), BitVec.toNat_ofNat]
    simp only [BitVec.toNat_ofNat]
    omega
  -- `halt`: the allocation failed
  · intro fr st r' m' h10 hacc
    have hn59 := cap_lt hn hc_1
    have h2 : 2 ^ X.n ≤ 2 ^ 58 := Nat.pow_le_pow_right (by decide) (by omega)
    have hpost : AffPost g.list.holes (affR X.top (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) X.n)
        (pro X (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)) r1 m1 := hret1_16
    have e80 : (X.top + 0xffffffffffffff80#64).toNat = X.top.toNat - 128 := toNat_neg rfl (by omega)
    have e88 : (X.top + 0xffffffffffffff88#64).toNat = X.top.toNat - 120 := toNat_neg rfl (by omega)
    have hgn := alloc_site_err (s8 := X.top + 0xffffffffffffff88#64) ⟨1, rfl⟩ hpost
      (by show _ = (X.top + 0xffffffffffffff80#64).toNat + 8; omega) hc
    have hnr := galloc_none_not_room hA.1 hτ ⟨1, rfl⟩ hgn
    refine hst fr st r' m' ⟨h10, fun hR => hnr ?_⟩ hacc
    have hR' := room_d hR
    show Room _ _ (alignSize (16#64 <<< (BitVec.ofNat 64 X.n &&& 63#64).toNat).toNat)
    rw [shl_amt hn (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hR'
  · have hn59 := cap_lt hn hc_1
    have h2 : 2 ^ X.n ≤ 2 ^ 58 := Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hwin
    have e16 : 16#64 <<< (BitVec.ofNat 64 X.n &&& 63#64).toNat = BitVec.ofNat 64 (16 * 2 ^ X.n) :=
      shl_amt hn (by omega)
    have e1 : 1#64 <<< (BitVec.ofNat 64 X.n &&& 63#64).toNat = BitVec.ofNat 64 (2 ^ X.n) := by
      rw [shl_amt hn (by omega), Nat.one_mul]
    have hpost : AffPost g.list.holes (affR X.top (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) X.n)
        (pro X (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)) r1 m1 := hret1_16
    have hfr : FrameW (AffW g.list.holes (affR X.top (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) X.n)
        (pro X (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo))) (pro X (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)) m1 := hret1_14
    have e80 : (X.top + 0xffffffffffffff80#64).toNat = X.top.toNat - 128 := toNat_neg rfl (by omega)
    have e88 : (X.top + 0xffffffffffffff88#64).toNat = X.top.toNat - 120 := toNat_neg rfl (by omega)
    have e90 : (X.top + 0xffffffffffffff90#64).toNat = X.top.toNat - 112 := toNat_neg rfl (by omega)
    have e98 : (X.top + 0xffffffffffffff98#64).toNat = X.top.toNat - 104 := toNat_neg rfl (by omega)
    have e28 : (X.top + 0xfffffffffffffe08#64).toNat = X.top.toNat - 504 := toNat_neg rfl (by omega)
    have e38 : (X.top + 0xfffffffffffffe18#64).toNat = X.top.toNat - 488 := toNat_neg rfl (by omega)
    have e20 : (X.top + 0xfffffffffffffe00#64).toNat = X.top.toNat - 512 := toNat_neg rfl (by omega)
    obtain ⟨q, g', -, hq, hAt, hnl, hhi', ⟨hb0, hb1, hb2⟩, hstp⟩ :=
      alloc_site (sp := X.top + 0xffffffffffffff98#64) (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
        (s := X.top + 0xffffffffffffff90#64) hO hM1 hτ
        (by show (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = _; exact eA8)
        (by show _ ≤ (X.top + 0xffffffffffffff80#64).toNat; omega)
        (by show (X.top + 0xffffffffffffff80#64).toNat + 24 ≤ _; omega) ⟨1, rfl⟩ hfr hpost
        (by show _ = (X.top + 0xffffffffffffff80#64).toNat + 8; omega) hc eA
        (by show _ = (X.top + 0xffffffffffffff80#64).toNat + 16; omega) rfl
    have hD : alignSize (affR X.top (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) X.n .x13).toNat = X.D := by
      show alignSize (16#64 <<< (BitVec.ofNat 64 X.n &&& 63#64).toNat).toNat = eqKernelD X.n
      rw [e16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
    rw [hD] at hAt hnl hhi' hb1
    have hq' : (m1.getMem (X.top + 0xffffffffffffff80#64)).toNat = q := hq
    have n20 : X.top + 0xfffffffffffffe00#64 ≠ L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo :=
      Tactic.ne_of_toNat (by rw [eA, e20]; omega)
    have n38 : X.top + 0xfffffffffffffe18#64 ≠ L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo :=
      Tactic.ne_of_toNat (by rw [eA, e38]; omega)
    rw [setMem_swap n20, setMem_swap n38]
    have kS : ∀ x : Word, X.top.toNat - 104 ≤ x.toNat → x.toNat < X.top.toNat →
        (((m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
          m1.getMem (X.top + 0xffffffffffffff90#64))).setMem (X.top + 0xfffffffffffffe18#64)
          (1#64 <<< (BitVec.ofNat 64 X.n &&& 63#64).toNat)).setMem (X.top + 0xfffffffffffffe00#64)
          (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)).getMem x =
        (pro X (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)).getMem x := fun x h1 h2 => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e20]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e38]; omega))]
      refine hstp x fun hw => ?_
      rcases hw with h | h | h | h
      · rw [e98] at h; omega
      · exact h
      · omega
      · omega
    have hFW : FrameW X.Wr X.m
        (((m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
          m1.getMem (X.top + 0xffffffffffffff90#64))).setMem (X.top + 0xfffffffffffffe18#64)
          (1#64 <<< (BitVec.ofNat 64 X.n &&& 63#64).toNat)).setMem (X.top + 0xfffffffffffffe00#64)
          (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)) := by
      have g1 : FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat) X.m
          (pro X (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)) := by unfold pro; rv_frameTH
      have g3 : FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat)
          (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
            m1.getMem (X.top + 0xffffffffffffff90#64)))
          (((m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
            m1.getMem (X.top + 0xffffffffffffff90#64))).setMem (X.top + 0xfffffffffffffe18#64)
            (1#64 <<< (BitVec.ofNat 64 X.n &&& 63#64).toNat)).setMem (X.top + 0xfffffffffffffe00#64)
            (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)) := by rv_frameTH
      have hsW : ∀ a : Word, X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat → X.Wr a :=
        fun a h => HeapW.stack h.1 (by rw [hx2]; exact h.2)
      exact ((g1.mono hsW).trans hstp fun a h => StepW.heapW h (fun b hb _ => hb) (by rw [hx2, e98]; omega)).trans
        g3 hsW
    have hx20 : m1.getMem (X.top + 0xffffffffffffff80#64) = pw ⟨q, X.D⟩ := by
      refine BitVec.eq_of_toNat_eq ?_
      rw [hq']; show q = (BitVec.ofNat 64 q).toNat; rw [BitVec.toNat_ofNat]; omega
    refine k50 ⟨q, X.D⟩ _ _ ⟨⟨fr_of htop rfl kS hFW (by rv_staticTH) (by simp only [MachineState.code_setMem,
      hret1_17]), in_of_frame hPre hFW, hn59, rfl, hx20, rfl, rfl, ?_, ?_, ?_, rfl, hnl, ?_, hb2, hb0, hb1, g', ?_,
      hhi'⟩, and63 hn, hx20, e16⟩
    · simp only [Ctx.at_, Ctx.sp, BitVec.add_assoc, BitVec.reduceAdd]
      rw [MachineState.getMem_setMem_eq]; exact hDA
    · simp only [Ctx.at_, Ctx.sp, BitVec.add_assoc, BitVec.reduceAdd]
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e20, e28]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e38, e28]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA, e28]; omega)), hfr _ ?_]
      · unfold pro; rw [MachineState.getMem_setMem_eq, hDA]; rfl
      · simp only [AffW, affR]
        rintro (hw | hw | hw | hw | ⟨g0, hg0, hm⟩)
        · have := congrArg BitVec.toNat hw; rw [e28, e80] at this; omega
        · have := congrArg BitVec.toNat hw; rw [e28, BitVec.toNat_add, e80] at this; simp at this; omega
        · have := congrArg BitVec.toNat hw; rw [e28, BitVec.toNat_add, e80] at this; simp at this; omega
        · have := congrArg BitVec.toNat hw; rw [e28, BitVec.toNat_add, eA8] at this; simp at this; omega
        · have := (hole_free hA.1 hg0 hm).2.1; rw [e28] at this; omega
    · simp only [Ctx.at_, Ctx.sp, BitVec.add_assoc, BitVec.reduceAdd]
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e20, e38]; omega)), MachineState.getMem_setMem_eq,
        e1]; rfl
    · exact le_trans (hAt.1.2.2.1.stop_le_hi (List.mem_cons_self ..)) hhi'
    · exact allocAt_keep (W := fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat) hAt
        (by rv_frameTH) fun a h => ⟨by omega, by omega⟩
  -- `capacity_overflow`
  · intro fr st r' m' h10 hacc
    exact hst fr st r' m' ⟨h10, not_room_ge (cap_ge hn hc) hwf.2.2.2.2.2.2.1⟩ hacc


set_option rv_sym.heap true in
/-- **Labels 50 to 59**: `memset` of all but the last element (for `n ≠ 0`), the last element zeroed; to label 60
(`A60`). -/
theorem seg2 (X : Ctx) (Q : State rvIsa → Prop) (ret : Word) (rest : List Frame) (he : X.env = env)
    (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret) (bO : Hole) (r : Reg → Word) (M : MachineState)
    (h50 : A50 X bO r M) (k60 : ∀ r' M', A60 X bO r' M' → AtO p i Q ret X.top rest 120 r' M') :
    AtO p i Q ret X.top rest 100 r M := by
  have hp := F.hp
  have hL := F.hL
  have htop : 0x220 ≤ X.top.toNat := top_ge F
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomD
  rw [← he] at hroom
  have hn := hE.n_lt
  obtain ⟨hC, h8, h10, h22⟩ := h50
  have hC0 := hC
  obtain ⟨hFr, hIn, hn59, h19, h20, h21, h24, w20, w28, w38, hsz, hnl, hstop, hal8, hbot, htopb, hHp⟩ := hC0
  have h2 := hFr.1
  have hcode := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpw : (pw bO).toNat = bO.addr := by unfold pw; rw [BitVec.toNat_ofNat]; omega
  have hN1 : 1 ≤ X.N := Nat.one_le_two_pow
  have hN58 : X.N ≤ 2 ^ 58 := Nat.pow_le_pow_right (by decide) (by omega)
  have hb16 : bO.addr + 16 * X.N ≤ X.env.alloc.top := by
    have := le_alignSize (GenF.Layouts.E.byteSize * 2 ^ X.n)
    simp only [Ctx.D, eqKernelD, Ctx.N, GenF.Layouts.E.byteSize] at htopb this ⊢; omega
  have e16N : (BitVec.ofNat 64 (16 * X.N)).toNat = 16 * X.N := by rw [BitVec.toNat_ofNat]; omega
  have ep8 : (pw bO + 8#64).toNat = bO.addr + 8 := by
    rw [BitVec.toNat_add, hpw]; simp only [BitVec.toNat_ofNat]; omega
  have eS : (BitVec.ofNat 64 (16 * X.N) + 18446744073709551600#64).toNat = 16 * X.N - 16 := by
    rw [BitVec.toNat_add, e16N]; simp only [BitVec.toNat_ofNat]; omega
  have ea0 : (pw bO + (BitVec.ofNat 64 (16 * X.N) + 18446744073709551600#64)).toNat = bO.addr + 16 * X.N - 16 := by
    rw [BitVec.toNat_add, hpw, eS]; omega
  have ea8 : (pw bO + (BitVec.ofNat 64 (16 * X.N) + 18446744073709551600#64) + 8#64).toNat =
      bO.addr + 16 * X.N - 8 := by
    rw [BitVec.toNat_add, ea0]; simp only [BitVec.toNat_ofNat]; omega
  have win : ∀ w : Word, bO.addr ≤ w.toNat → w.toNat + 8 ≤ bO.addr + 16 * X.N → inWindow w 8 = true :=
    fun w h1 h2 => inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
  have nca : ∀ (M0 : MachineState) (w : Word), M0.code = X.m.code → bO.addr ≤ w.toNat →
      w.toNat + 8 ≤ bO.addr + 16 * X.N → noCodeAt M0 w 8 = true :=
    fun M0 w hc h1 h2 => WindowsH.noCodeAt_of_code hwin hc (win w h1 h2) (by decide)
  unfold AtO at k60 ⊢
  have hR := And.intro h2 (And.intro h8 (And.intro h10 (And.intro h20 h22)))
  rv_introT hR
  rv_symTH hp stop [120] with [hL] using [he ▸ F.hMs]
  iterate 3 ob_side hwin hcode hpw
  iterate 3 ob_side hwin hcode ep8
  -- `n = 0`: one element
  · have hn0 : X.n = 0 := by
      have := congrArg BitVec.toNat hc; rw [BitVec.toNat_ofNat] at this; simp at this; omega
    have hN : X.N = 1 := by simp only [Ctx.N, hn0]; rfl
    have hF : FrameW (BW X bO) M ((M.setMem (pw bO) 0#64).setMem (pw bO + 8#64) 0#64) :=
      ((FrameW.refl _ _).setMem (.inr ⟨by rw [hpw], by rw [hpw]; omega⟩)).setMem
        (.inr ⟨by rw [ep8]; omega, by rw [ep8]; omega⟩)
    refine k60 _ _ ⟨cm_keep he F hE hC hF (by simp only [MachineState.code_setMem]) rfl rfl h20.symm rfl rfl,
      fun j hj w hw => ?_⟩
    rw [hN] at hj
    have hw' : w = pw bO ∨ w = pw bO + 8#64 := by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · exact .inl (BitVec.eq_of_toNat_eq (by rw [hw, hpw]; omega))
      · exact .inr (BitVec.eq_of_toNat_eq (by rw [hw, ep8]))
    rcases hw' with rfl | rfl
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hpw, ep8]; omega)),
        MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_eq]
  · rw [sp_toNat htop]; omega
  · rw [hpw]; omega
  · show (pw bO).toNat + (BitVec.ofNat 64 (16 * X.N) + 18446744073709551600#64).toNat ≤ _
    rw [hpw, eS]; omega
  · show (pw bO).toNat % 8 = 0
    rw [hpw]; exact hal8
  · show X.sp.toNat % 16 = 0
    rw [sp_toNat htop]; have := F.al; omega
  · exact (hwin.after hcode).callee (show X.sp.toNat ≤ X.top.toNat by rw [sp_toNat htop]; omega)
  iterate 3 ob_side hwin (hret1_17.trans hcode) ea0
  iterate 3 ob_side hwin (hret1_17.trans hcode) ea8
  -- `n ≠ 0`: `memset`, then the last element
  · have hF1 : FrameW (BW X bO) M m1 := fun a ha => hret1_14 a fun hw => ha (by
      rcases hw with hw | hw
      · exact .inl hw
      · unfold BytecodeNew.blkW at hw; rw [hpw, eS] at hw; exact .inr ⟨hw.1, by omega⟩)
    have hF : FrameW (BW X bO) M ((m1.setMem (pw bO + (BitVec.ofNat 64 (16 * X.N) + 18446744073709551600#64))
        0#64).setMem (pw bO + (BitVec.ofNat 64 (16 * X.N) + 18446744073709551600#64) + 8#64) 0#64) :=
      (hF1.setMem (.inr ⟨by rw [ea0]; omega, by rw [ea0]; omega⟩)).setMem
        (.inr ⟨by rw [ea8]; omega, by rw [ea8]; omega⟩)
    refine k60 _ _ ⟨cm_keep he F hE hC hF (by simp only [MachineState.code_setMem]; exact hret1_17) rfl rfl
      h20.symm rfl rfl, fun j hj w hw => ?_⟩
    by_cases hlo : 8 * j + 8 ≤ 16 * X.N - 16
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hw, ea8]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hw, ea0]; omega))]
      refine zero_of_bytes (n := 16 * X.N - 16) (fun k hk => ?_) (by rw [hpw]; exact hal8) hlo
        (by rw [hw, hpw])
      rw [hret1_16 k (by rw [eS]; exact hk)]; rfl
    · rcases (by omega : 8 * j = 16 * X.N - 16 ∨ 8 * j = 16 * X.N - 8) with h | h
      · have e : w = pw bO + (BitVec.ofNat 64 (16 * X.N) + 18446744073709551600#64) :=
          BitVec.eq_of_toNat_eq (by rw [hw, ea0]; omega)
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hw, ea8]; omega)), e,
          MachineState.getMem_setMem_eq]
      · have e : w = pw bO + (BitVec.ofNat 64 (16 * X.N) + 18446744073709551600#64) + 8#64 :=
          BitVec.eq_of_toNat_eq (by rw [hw, ea8]; omega)
        rw [e, MachineState.getMem_setMem_eq]

/-- **What labels 60 to 109 write**: the frame below the scaler's slot, the result's header, the first element. -/
def EW (X : Ctx) (bO : Hole) (a : Word) : Prop :=
  (X.sp.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x1a0) ∨
    ((X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + 24) ∨ (bO.addr ≤ a.toNat ∧ a.toNat < bO.addr + 16)

/-- **`EW` misses the allocator**: its static, its holes, and the static data. -/
theorem ew_heap {X : Ctx} {bO : Hole} {M : MachineState} {h : LHeap} (hwin : WindowsH X.env X.top X.m)
    (hroom : X.env.stackLimit.toNat + 0x220 ≤ X.top.toNat)
    (hPre : EqKernelPre X.env X.pt X.live [] X.τ X.regs X.m) (hx2 : X.regs .x2 = X.top)
    (hA : AllocAt X.env.alloc M h (bO :: X.live)) (hb16 : 16 ≤ bO.size) {a : Word} (ha : EW X bO a) :
    ¬ (X.env.alloc.heap ≤ a.toNat ∧ a.toNat < X.env.alloc.heap + X.env.alloc.statSize) ∧
      (∀ g ∈ h.list.holes, ¬ g.Mem a.toNat) ∧
      (a.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ a.toNat) := by
  obtain ⟨a1, a2, a3, a4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hwin
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hs := sp_toNat (X := X) (by omega)
  have ha' : X.env.stackLimit.toNat ≤ a.toNat ∨
      ∃ b ∈ bO :: X.live, b.addr ≤ a.toNat ∧ a.toNat < b.addr + b.size := by
    rcases ha with ha | ha | ha
    · exact .inl (by omega)
    · obtain ⟨-, -, hsl⟩ := hPre.2.1
      rw [hx2] at hsl
      simp only [GenF.Layouts.Vec.byteSize] at hsl
      rcases hsl with hsl | ⟨b, hb, -, h1, h2⟩
      · exact .inl (by omega)
      · exact .inr ⟨b, List.mem_cons_of_mem _ hb, by omega, by simp only [Hole.stop] at h2; omega⟩
    · exact .inr ⟨bO, List.mem_cons_self .., ha.1, by omega⟩
  rcases ha' with h1 | ⟨b, hb, h1, h2⟩
  · exact ⟨by omega, fun g hg hm => by have := (hole_free hA.1 hg hm).2.1; omega, by omega⟩
  · have hbl := allocAt_block hA hb
    exact ⟨by omega, fun g hg hm => (hole_free hA.1 hg hm).2.2 b hb (by simp only [Hole.Mem, Hole.stop]; omega),
      by omega⟩

/-- **`EW` is inside the entry's write set**: its stack, the slot, a block new at the call. -/
theorem ew_wr {X : Ctx} {bO : Hole} {M : MachineState} {h : LHeap} (htop : 0x220 ≤ X.top.toNat)
    (hroom : X.env.stackLimit.toNat + 0x220 ≤ X.top.toNat) (hx2 : X.regs .x2 = X.top)
    (hA : AllocAt X.env.alloc M h (bO :: X.live)) (hnl : bO ∉ X.live) (hb16 : 16 ≤ bO.size) {a : Word}
    (ha : EW X bO a) : X.Wr a := by
  have hs := sp_toNat (X := X) htop
  have hbl := allocAt_block hA (List.mem_cons_self ..)
  rcases ha with ha | ha | ha
  · exact HeapW.stack (by omega) (by rw [hx2]; omega)
  · exact .inr (.inl ⟨ha.1, by simp only [GenF.Layouts.Vec.byteSize]; omega⟩)
  · refine .inr (.inr (.inr ⟨by omega, by omega, fun ⟨b, hb, _, hbm⟩ => hnl ?_⟩))
    have := hA.1.2.2.1.eq_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ hb))
      (List.mem_append_right _ (List.mem_cons_self ..)) hbm (by simp only [Hole.Mem, Hole.stop]; omega)
    exact this ▸ hb

/-- **The first buffer `init n`**: `ONE` stored at the first element, the rest zero since `memset`. -/
theorem el_init {X : Ctx} {bO : Hole} {M M' : MachineState} (hn : X.n < 64)
    (hZ : ∀ j < 2 * X.N, ∀ w : Word, w.toNat = bO.addr + 8 * j → M.getMem w = 0#64)
    (hF : FrameW (EW X bO) M M') (h0 : M'.getMem (pw bO) = 1#64) (h1 : M'.getMem (pw bO + 8#64) = 0#64)
    (hpw : (pw bO).toNat = bO.addr) (hsp : bO.addr + 16 * X.N ≤ X.sp.toNat)
    (hsB : (X.regs .x10).toNat + 24 ≤ bO.addr ∨ bO.addr + 16 * X.N ≤ (X.regs .x10).toNat) :
    EListAtH M' (pw bO) ((outAt X.pt 0).map Model.limbs) := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  have hl : ((outAt X.pt 0).map Model.limbs).length = X.N := by
    rw [List.length_map, outAt_length, Nat.mod_eq_of_lt (show X.pt.length < 64 from hn)]; rfl
  have hsl := X.sp.isLt
  refine ⟨by rw [hl, hpw]; simp only [GenF.Layouts.E.byteSize]; omega, fun k hk => ?_⟩
  rw [hl] at hk
  have e0 : outAt X.pt 0 = init X.pt.length := by simp [outAt]
  simp only [List.getElem_map, e0, init, EAtH, GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [List.getElem_set_self, Model.limbs_one, Model.eOne, Nat.mul_zero, BitVec.add_zero]
    exact ⟨h0, h1⟩
  · rw [List.getElem_set_ne (by omega), List.getElem_replicate, Model.limbs_zero]
    have hk' : ∀ c, c < 16 → (pw bO + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 c).toNat = bO.addr + 16 * k + c :=
      fun c hc => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hpw, h64]; omega
    have hne : ∀ c, c < 16 → ¬ EW X bO (pw bO + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 c) := fun c hc hw => by
      rw [EW, hk' c hc] at hw; omega
    refine ⟨(hF _ (hne 0 (by norm_num))).trans (hZ (2 * k) (by omega) _ ?_),
      (hF _ (hne 8 (by norm_num))).trans (hZ (2 * k + 1) (by omega) _ ?_)⟩
    · rw [hk' 0 (by norm_num)]; omega
    · rw [hk' 8 (by norm_num)]; omega

/-- `EW` as a frame of stores: peel them, then each store's word. -/
macro "ew_frame" htop:term:max hpw:term:max ep8:term:max es8:term:max es16:term:max : tactic => `(tactic| (
  repeat' (first | exact FrameW.refl _ _ | refine FrameW.setMem ?_ ?_)
  all_goals unfold EW; first
    | (left; first | (rw [fr_toNat $htop (by norm_num)]; omega) | omega)
    | (right; left; first | omega | (rw [$es8:term]; omega) | (rw [$es16:term]; omega))
    | (right; right; first | (rw [$hpw:term]; omega) | (rw [$ep8:term]; omega))))


/-- **The slot is apart from the buffer**: in the caller's stack, or in a block in use other than `bO`. -/
theorem slot_apart {X : Ctx} {bO : Hole} {M : MachineState} {h : LHeap}
    (hPre : EqKernelPre X.env X.pt X.live [] X.τ X.regs X.m) (hx2 : X.regs .x2 = X.top)
    (hA : AllocAt X.env.alloc M h (bO :: X.live)) (hnl : bO ∉ X.live) (hs0 : 0 < bO.size) :
    X.top.toNat ≤ (X.regs .x10).toNat ∨
      ((X.regs .x10).toNat + 24 ≤ bO.addr ∨ bO.addr + bO.size ≤ (X.regs .x10).toNat) ∧
        (X.regs .x10).toNat + 24 ≤ X.env.alloc.top := by
  obtain ⟨-, -, hs⟩ := hPre.2.1
  rw [hx2] at hs
  simp only [GenF.Layouts.Vec.byteSize] at hs
  rcases hs with hs | ⟨b, hb, -, h1, h2⟩
  · exact .inl hs.1
  · right
    have hbl := allocAt_block hA (List.mem_cons_of_mem _ hb)
    have heq : ∀ x, b.Mem x → bO.Mem x → False := fun x hx hy => hnl (by
      have := hA.1.2.2.1.eq_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ hb))
        (List.mem_append_right _ (List.mem_cons_self ..)) hx hy
      exact this ▸ hb)
    simp only [Hole.Mem, Hole.stop] at heq h2
    refine ⟨?_, by omega⟩
    by_cases hlt : (X.regs .x10).toNat < bO.addr
    · by_contra hc
      exact heq bO.addr (by omega) (by omega)
    · by_contra hc
      exact heq (X.regs .x10).toNat (by omega) (by omega)

/-- A store's or a load's side goals in labels 60 to 109: its window, no code at it, the mask's datum; never the main
goal. -/
macro "entry_side" hwin:term:max hcode:term:max hpw:term:max ep8:term:max hL:term:max hdat:term:max : tactic =>
  `(tactic| (fail_if_success show rvIsa.Total _ _ _ _ _) <;> first
    | ob_side $hwin $hcode $hpw
    | ob_side $hwin $hcode $ep8
    | (rw [($hL).d_c8_d07a1b83]; exact ($hwin).data $hdat)
    | (rw [($hL).d_c8_d07a1b83]; exact (($hwin).data_ok _ $hdat).2))

set_option hygiene false in
/-- Labels 60 to 109's facts from `he`, `F`, `hE` and `h60`: the frame, the window, the buffer's and the slot's
places. -/
macro "seg3_pre" : tactic => `(tactic| (
  have hp := F.hp
  have hL := F.hL
  have htop : 0x220 ≤ X.top.toNat := top_ge F
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomD
  rw [← he] at hroom
  have hn := hE.n_lt
  have hdat := F.hdat
  rw [← he] at hdat
  obtain ⟨hC, hZ⟩ := h60
  have hC0 := hC
  obtain ⟨hFr, hIn, hn59, h19, h20, h21, h24, w20, w28, w38, hsz, hnl, hstop, hal8, hbot, htopb, g, hA, hhi⟩ := hC0
  have h2 := hFr.1
  have hcode := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨a1, a2, a3, a4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hwin
  have hpw : (pw bO).toNat = bO.addr := by unfold pw; rw [BitVec.toNat_ofNat]; omega
  have hN1 : 1 ≤ X.N := Nat.one_le_two_pow
  have hsz16 : 16 * X.N ≤ bO.size := by
    rw [hsz]; simp only [Ctx.D, eqKernelD, Ctx.N, GenF.Layouts.E.byteSize]; exact le_alignSize _
  have hb16 : bO.addr + bO.size ≤ X.env.alloc.top := by rw [hsz]; exact htopb
  obtain ⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, hFW, -⟩ := hFr
  simp only [Ctx.at_] at f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 w20 w28 w38
  have hsl := slot_apart hE.pre hE.x2 hA hnl (by omega)
  have hs := sp_toNat (X := X) htop
  have hbO : (pw bO).toNat + 16 * X.N ≤ X.sp.toNat := by omega
  have hsS : X.sp.toNat + 0x220 ≤ (X.regs .x10).toNat ∨ (X.regs .x10).toNat + 24 ≤ X.sp.toNat := by omega
  have hsB : (X.regs .x10).toNat + 24 ≤ (pw bO).toNat ∨ (pw bO).toNat + 16 * X.N ≤ (X.regs .x10).toNat := by
    omega
  have hsB' : (X.regs .x10).toNat + 24 ≤ (pw bO).toNat ∨ (pw bO).toNat + 16 ≤ (X.regs .x10).toNat := by
    omega
  have hsw := inWindow_iff.1 hE.pre.2.1.2.1
  simp only [GenF.Layouts.Vec.byteSize] at hsw
  have es8 : (X.regs .x10 + 8#64).toNat = (X.regs .x10).toNat + 8 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have es16 : (X.regs .x10 + 16#64).toNat = (X.regs .x10).toNat + 16 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have ep8 : (pw bO + 8#64).toNat = bO.addr + 8 := by
    rw [BitVec.toNat_add, hpw]; simp only [BitVec.toNat_ofNat]; omega))

/-- The registers at label 109 for `n ≠ 0`. -/
def s3R (X : Ctx) (bO : Hole) (r : Reg → Word) : Reg → Word :=
  Tactic.rf (r .x0) (r .x1) X.sp (r .x3) (r .x4) (r .x5) (r .x6) (r .x7) (r .x8) 0xff00#64 0x55555555#64
    0x11111000#64 (r .x12) (r .x13) (r .x14) (r .x15) (r .x16) (r .x17) 0x1111111111111111#64
    (X.regs .x11 + BitVec.ofNat 64 X.n <<< 4) (pw bO + 8#64) (X.regs .x10) (r .x22) 0xff0000#64 (X.regs .x11)
    0#64 0x4444444444444444#64 0x2222222222222222#64 (r .x28) (r .x29) (r .x30) (r .x31)

/-- The memory at label 109: the header at the slot, `out[0] = ONE`, the prologue's and the masks' words. -/
def s3M (X : Ctx) (L : GenF.Verifier.Multilinear.EqKernel.Link) (bO : Hole) (M : MachineState) : MachineState :=
  (((((((((((((((M.setMem (X.regs .x10) (M.getMem (X.sp + 56#64))).setMem (X.regs .x10 + 8#64) (pw bO)).setMem
    (X.regs .x10 + 16#64) (M.getMem (X.sp + 56#64))).setMem (pw bO) 1#64).setMem (pw bO + 8#64) 0#64).setMem
    (X.sp + 48#64) (X.regs .x11 + BitVec.ofNat 64 X.n <<< 4)).setMem (X.sp + 408#64)
    (((((((M.setMem (X.regs .x10) (M.getMem (X.sp + 56#64))).setMem (X.regs .x10 + 8#64) (pw bO)).setMem
    (X.regs .x10 + 16#64) (M.getMem (X.sp + 56#64))).setMem (pw bO) 1#64).setMem (pw bO + 8#64) 0#64).setMem
    (X.sp + 48#64) (X.regs .x11 + BitVec.ofNat 64 X.n <<< 4)).getMem
    (L.d_c8_d07a1b83.hi + L.d_c8_d07a1b83.lo))).setMem (X.sp + 24#64) (pw bO + 8#64)).setMem (X.sp + 368#64)
    0xff000000#64).setMem (X.sp + 16#64) 0x0f0f0f0f#64).setMem (X.sp + 8#64) 0x33333333#64).setMem X.sp
    0x55555555#64).setMem (X.sp + 400#64) 0x1111111111111111#64).setMem (X.sp + 392#64) 0xff00#64).setMem
    (X.sp + 384#64) 0x4444444444444444#64).setMem (X.sp + 376#64) 0x2222222222222222#64

-- the frame check over the run's sixteen stores
set_option maxHeartbeats 1050000 in
set_option rv_sym.heap true in
/-- **Labels 60 to 109, `n ≠ 0`**: the run's stores are inside `EW` (the frame below `0x1a0`, the slot, `out[0]`). -/
theorem s3_ew (X : Ctx) {ret : Word} (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret)
    (bO : Hole) (r : Reg → Word) (M : MachineState) (h60 : A60 X bO r M) : FrameW (EW X bO) M (s3M X L bO M) := by
  unfold s3M
  seg3_pre
  ew_frame htop hpw ep8 es8 es16

/-- **Labels 60 to 109, `n ≠ 0`**: the environment's static words kept by the run's stores. -/
theorem s3_static (X : Ctx) {ret : Word} (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret)
    (bO : Hole) (r : Reg → Word) (M : MachineState) (h60 : A60 X bO r M) : X.env.Static (s3M X L bO M) := by
  have hEW := s3_ew X he F hE bO r M h60
  seg3_pre
  exact EnvH.static_frameW (W := EW X bO) hSt hEW fun a ha =>
    (ew_heap hwin (by omega) hE.pre hE.x2 hA (by omega) ha).2.2

-- the frame, the point, the prologue's words and the buffer's header over the run's stores
set_option maxHeartbeats 880000 in
set_option rv_sym.heap true in
/-- **Labels 60 to 109, `n ≠ 0`**: `HdAt`'s frame, point, prologue's words and buffer. -/
theorem seg3_a (X : Ctx) {ret : Word} (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret)
    (bO : Hole) (r : Reg → Word) (M : MachineState) (h60 : A60 X bO r M) :
    Fr X (s3R X bO r) (s3M X L bO M) ∧ In X (s3M X L bO M) ∧ Fix X bO (s3M X L bO M) ∧
      Ob X bO (s3M X L bO M) := by
  have hEW := s3_ew X he F hE bO r M h60
  have hS3 := s3_static X he F hE bO r M h60
  unfold s3M at hEW hS3
  unfold s3R s3M
  seg3_pre
  refine ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨hsz, hnl, hstop, hal8, hbot, ?_, ?_, ?_, ?_⟩⟩
  all_goals (try simp only [Ctx.at_, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len,
    BitVec.add_zero]); (try rv_mem); (try rfl)
  all_goals try simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13]
  · exact hFW.trans hEW fun a ha =>
      ew_wr htop (by omega) hE.x2 hA hnl (by omega) ha
  · exact hS3
  · simp only [MachineState.code_setMem]; exact hcode
  · exact in_of_frame hE.pre (hFW.trans hEW fun a ha =>
      ew_wr htop (by omega) hE.x2 hA hnl (by omega) ha)
  · exact w20
  · exact w28
  · rw [Shared.shl4_eq]
  · exact w38
  · rw [hL.d_c8_d07a1b83]
    refine X.env.static_data _ ?_ _ hdat
    exact EnvH.static_frameW (W := EW X bO) hSt (by ew_frame htop hpw ep8 es8 es16) fun a ha =>
      (ew_heap hwin (by omega) hE.pre hE.x2 hA (by omega) ha).2.2
  · simp only [GenF.Layouts.E.byteSize]; omega
  · exact w38
  · exact w38

-- the buffer's first element and the heap over the run's stores
set_option maxHeartbeats 290000 in
set_option rv_sym.heap true in
/-- **Labels 60 to 109, `n ≠ 0`**: `HdAt`'s cursor, buffer `out[0] = ONE` and heap. -/
theorem seg3_b (X : Ctx) {ret : Word} (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret)
    (bO : Hole) (r : Reg → Word) (M : MachineState) (h60 : A60 X bO r M) :
    s3R X bO r .x24 = X.regs .x11 + BitVec.ofNat 64 (16 * 0) ∧
      EListAtH (s3M X L bO M) (pw bO) ((outAt X.pt 0).map Model.limbs) ∧
      Hp X (s3M X L bO M) (bO :: X.live) X.D := by
  have hEW := s3_ew X he F hE bO r M h60
  unfold s3M at hEW
  unfold s3R s3M
  seg3_pre
  refine ⟨?_, ?_, ?_⟩
  all_goals try rv_mem
  · simp
  · refine el_init hn hZ ?_ ?_ ?_ hpw (by omega) (by rw [hpw] at hsB; exact hsB)
    · exact hEW
    all_goals
      have hbO' : (pw bO).toNat + 16 ≤ X.sp.toNat := by omega
      rcases hsB' with h | h <;> rcases hsS with h' | h' <;> (rv_mem; rfl)
  · refine ⟨g, ?_, hhi⟩
    refine allocAt_keep' (W := EW X bO) hA ?_ fun a ha => ?_
    · exact hEW
    · have := ew_heap hwin (by omega) hE.pre hE.x2 hA (by omega) ha
      exact ⟨this.1, this.2.1⟩

/-- **Labels 60 to 109, `n ≠ 0`**: the first pass's head (`HdAt`, `k = 0`) at the run's registers and stores. -/
theorem seg3_hd (X : Ctx) {ret : Word} (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret)
    (bO : Hole) (r : Reg → Word) (M : MachineState) (h60 : A60 X bO r M) (hc : ¬BitVec.ofNat 64 X.n = 0#64) :
    HdAt X bO 0 (s3R X bO r) (s3M X L bO M) := by
  obtain ⟨hFr, hIn, hFix, hOb⟩ := seg3_a X he F hE bO r M h60
  obtain ⟨h24, hel, hHp⟩ := seg3_b X he F hE bO r M h60
  have hk0 : 0 < X.n := by
    by_contra h0
    exact hc (by rw [show X.n = 0 by omega])
  exact ⟨hFr, hIn, hFix, hOb, ⟨rfl, rfl, rfl, rfl⟩, hk0, h24, rfl, hel, hHp⟩

-- The header, `out[0]` and both exits' side goals in one symbolic run, the `n = 0` exit's frame and heap.
set_option maxHeartbeats 1340000 in
set_option rv_sym.heap true in
/-- **Labels 60 to 109**: the header at the slot, `out[0] = ONE`; for an empty point to the epilogue (`RetAt`), else
the masks and the prologue's words, to the first pass's head (`HdAt`, `k = 0`). -/
theorem seg3 (X : Ctx) (Q : State rvIsa → Prop) (ret : Word) (rest : List Frame) (he : X.env = env)
    (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret) (bO : Hole) (r : Reg → Word) (M : MachineState)
    (h60 : A60 X bO r M) (kH : ∀ bO r M, HdAt X bO 0 r M → AtO p i Q ret X.top rest 232 r M)
    (kR : ∀ r M, RetAt X r M → AtO p i Q ret X.top rest 1964 r M) : AtO p i Q ret X.top rest 120 r M := by
  seg3_pre
  unfold AtO at kH kR ⊢
  have hR := And.intro h2 (And.intro h19 (And.intro h20 (And.intro h21 h24)))
  rv_introT hR
  rv_symTH hp stop [232, 1964] with [hL]
  -- the stores' and the load's side goals
  all_goals try entry_side hwin hcode hpw ep8 hL hdat
  -- `n = 0`: the epilogue
  · have hn0 : X.n = 0 := by
      have := congrArg BitVec.toNat hc; rw [BitVec.toNat_ofNat] at this; simp at this; omega
    have hN : X.N = 1 := by simp only [Ctx.N, hn0]; rfl
    have e0 : Model.eqKernelRust X.pt = outAt X.pt 0 := by
      rw [← outAt_full]; show outAt X.pt X.n = _; rw [hn0]
    refine kR _ _ ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, bO, hnl, hstop,
      ⟨g, ?_, hhi⟩, ?_⟩
    all_goals (try simp only [Ctx.at_]); (try rv_mem)
    all_goals try simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13]
    · exact hFW.trans (by ew_frame htop hpw ep8 es8 es16) fun a ha =>
        ew_wr htop (by omega) hE.x2 hA hnl (by omega) ha
    · exact EnvH.static_frameW (W := EW X bO) hSt (by ew_frame htop hpw ep8 es8 es16) fun a ha =>
        (ew_heap hwin (by omega) hE.pre hE.x2 hA (by omega) ha).2.2
    · simp only [MachineState.code_setMem]; exact hcode
    · exact in_of_frame hE.pre (hFW.trans (by ew_frame htop hpw ep8 es8 es16) fun a ha =>
        ew_wr htop (by omega) hE.x2 hA hnl (by omega) ha)
    · exact allocAt_keep' hA (by ew_frame htop hpw ep8 es8 es16) fun a ha =>
        ⟨(ew_heap hwin (by omega) hE.pre hE.x2 hA (by omega) ha).1, (ew_heap hwin (by omega) hE.pre hE.x2 hA
          (by omega) ha).2.1⟩
    · rw [e0]
      refine evec_of (N := X.N) ?_ ?_ ?_ (by rw [List.length_map, outAt_length,
        Nat.mod_eq_of_lt (show X.pt.length < 64 from hn)]; rfl) (by omega) (by omega) hsz
        (el_init hn hZ (by ew_frame htop hpw ep8 es8 es16) (by rv_mem; rfl) (by rv_mem; rfl) hpw (by omega)
          (by rw [hpw] at hsB; exact hsB))
      all_goals simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero]
      all_goals rcases hsB' with h | h <;> (rv_mem; first | exact w38 | rfl)
  -- `n ≠ 0`: the first pass's head
  · exact kH bO _ _ (seg3_hd X he F hE bO r M ⟨hC, hZ⟩ hc)

/-! ## The entry -/

theorem entry : EntryGoal env p i L nN nM need := by
  intro X Q ret rest he F hE hst kH kR
  exact seg1 X Q ret rest he F hE hst fun bO r M h50 =>
    seg2 X Q ret rest he F hE bO r M h50 fun r' M' h60 => seg3 X Q ret rest he F hE bO r' M' h60 kH kR

end Rv64mc.ProofF.Multilinear.EqKernel

/--
info: 'Rv64mc.ProofF.Multilinear.EqKernel.entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Multilinear.EqKernel.entry
