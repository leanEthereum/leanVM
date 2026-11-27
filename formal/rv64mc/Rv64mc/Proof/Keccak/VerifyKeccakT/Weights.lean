/-
  Rv64mc.Proof.Keccak.VerifyKeccakT.Weights

  The weights of `verify_keccak`'s first claim (labels 114 to 162): `alloc(0x6400)` (null to `handle_error`), the
  header `(0x640, block, 0)` at `sp + 0x560`, `reserve(0x640)` (`rs_sealed`, no growth), then the loop at label
  140 over `j < 0x640`: the lanes' element `j >> 6` (bounds-checked), two `base_mul`s, the product stored at the
  block's `16 j`.

  ## Main definitions

  * `RsPre`, `RsPost`, `WMem`, `LInv`, `W162`

  ## Main results

  * `rs_sealed`, `wmem_st`, `wmem_none`, `pa_ok`, `wl_loop`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakT.Inv
import Rv64mc.Proof.Runtime.ReserveT
import Rv64mc.Proof.Runtime.AllocT
import Rv64mc.Proof.Runtime.HaltT
import Rv64mc.Proof.Field.BaseMulT
import Rv64mc.Gen.Tmpl.Verifier.Keccak.VerifyKeccak

namespace Rv64mc.Proof.Keccak.VerifyKeccakT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A literal side condition on word offsets. -/
local macro "lit" : tactic => `(tactic| (simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega))

set_option hygiene false in
/-- `BaseM` across a chain of stores into the frame below the slots. -/
local macro "bmf" : tactic => `(tactic| repeat (refine bs_slot hC.tO hlim (by decide) (by decide) ?_))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- `reserve`'s arguments, sealed: the stack pointer, the header `sp + 0x560` holding `(0x640, block, 0)` with the
    block `BufT`, the additional `0x640`; `BaseM`. -/
@[irreducible] def RsPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709549072#64 ∧ r .x10 = top + 18446744073709550448#64 ∧ r .x11 = 1600#64 ∧
    M'.getMem (top + 18446744073709550448#64) = 1600#64 ∧ M'.getMem (top + 18446744073709550464#64) = 0#64 ∧
    BufT env M' 1600#64 (M'.getMem (top + 18446744073709550456#64)) 16 ∧ BaseM env ret top regs m M'

/-- After `reserve`, sealed: `BaseM`, the frame but the header's capacity and pointer kept, the header's capacity
    and pointer kept. -/
@[irreducible] def RsPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (_r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top (top.toNat - 1168) (top.toNat - 1152) M' m' ∧
    m'.getMem (top + 18446744073709550448#64) = M'.getMem (top + 18446744073709550448#64) ∧
    m'.getMem (top + 18446744073709550456#64) = M'.getMem (top + 18446744073709550456#64)

/-- **`reserve`'s contract at its call**, from `RsPre` to `RsPost`. -/
theorem rs_sealed {p : Lprog (Op Reg) Reg} {j needR : Nat} (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p j needR)
    (hO : OwnedT env m top (regs .x11)) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needR (RsPre env ret top regs m) (RsPost env ret top regs m) GrowOut (Stop := AbortStop) := by
  have hsl : (top + 18446744073709550448#64).toNat = top.toNat - 1168 := by tn
  have ec : rvCapAt (top + 18446744073709550448#64) = top + 18446744073709550448#64 := by
    simp only [rvCapAt, Layouts.RawVecInner.cap]; exact BitVec.add_zero _
  have ep : rvPtrAt (top + 18446744073709550448#64) = top + 18446744073709550456#64 := by
    simp only [rvPtrAt, Layouts.RawVecInner.ptr, BitVec.add_assoc]; rfl
  have el : top + 18446744073709550448#64 + 16#64 = top + 18446744073709550464#64 := by
    rw [BitVec.add_assoc]; rfl
  have ep8 : top + 18446744073709550448#64 + 8#64 = top + 18446744073709550456#64 := by
    rw [BitVec.add_assoc]; rfl
  refine Isa.TContract.mono hrs (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold RsPre at hcp
    obtain ⟨e2, e10, e11, h0, h16, hb, hB⟩ := hcp
    obtain ⟨hw, ho, -, -⟩ := frs hO hB hlim htop (a := top + 18446744073709550448#64) (n := 24) (by omega)
      (by omega)
    unfold ReservePre GrowPre
    rw [e2, e10, ec, ep, Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, el, h0, h16]
    have h24 : Layouts.Vec.byteSize = 24 := rfl
    have h16' : Layouts.RawVecInner.byteSize = 16 := rfl
    have own16 : env.Owned M' (top + 18446744073709549072#64) (top + 18446744073709550448#64) 16 :=
      ⟨ho.1.imp (fun h => by omega) id, by have := ho.2; omega⟩
    have hvt := vecT_of hw (by rw [hsl]; omega) h0 (by rw [ep8]) (by rw [el, h16])
      (⟨hb, by decide, by decide⟩ : VecOk env M' _ _ _)
    rw [h24, h16']
    refine ⟨⟨ho, ⟨own16, by decide, by decide, by decide, ?_, by decide⟩, by decide⟩, hvt⟩
    rcases hb with hb | hb
    · exact .inl hb
    · exact .inr hb.2.1
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold RsPre at hcp
    obtain ⟨e2, e10, e11, h0, h16, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold RsPost
    obtain ⟨⟨-, hkp, -⟩, -⟩ := hP
    rw [e10, e11, Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, el, h0, h16] at hkp
    obtain ⟨k1, k2⟩ := hkp (by decide)
    simp only [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecPtr_eq, ep8] at k1 k2
    have ho : ∀ a, GrowOut r M' a → top.toNat - 1168 ≤ a.toNat ∧ a.toNat < top.toNat - 1152 := fun a h => by
      unfold GrowOut at h
      rw [e10, ec, ep] at h
      rcases h with h | h <;> rw [h]
      · rw [hsl]; omega
      · have : (top + 18446744073709550456#64).toNat = top.toNat - 1160 := by tn
        rw [this]; omega
    refine ⟨base_post hB hlim hf hc hst (fun a h => .inl ⟨by have := ho a h; omega, by have := ho a h; omega⟩)
      (sponge_keep hB hlim (fun a h1 h2 => ?_) fun a h => ⟨by have := ho a h; omega, by have := ho a h; omega⟩),
      fkeep_of (lo := top.toNat - 1168) (hi := top.toNat - 1152) hO hB hlim hf (fun a h => .inl (ho a h)), ?_, k2⟩
    · rcases h1 with h1 | h1
      · exact hf.getMem_below_next hB.1.1.2.1 h1 h2
      · exact hf.getMem_above (by tn) h1 h2
    · rw [k1, h0]

/-- A word at or above the heap's end read through a store below it. -/
theorem rd_hi {X : MachineState} {a x v : Word} (hx : env.heapEnd.toNat ≤ x.toNat)
    (ha : a.toNat + 8 ≤ env.heapEnd.toNat) : (X.setMem a v).getMem x = X.getMem x :=
  rd_set (by omega)

/-- A frame word `top + c` lies at or above the heap's end, its vector header below `2 ^ 64`. -/
theorem fr_hi {c : Word} (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hc : 18446744073709549072 ≤ c.toNat) :
    env.heapEnd.toNat ≤ (top + c).toNat := by
  have := env.layout
  have := c.isLt
  have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
  rw [e]
  omega

/-- A frame vector `VecT` across a store below the heap's end keeping `NEXT`. -/
theorem vecT_st {X : MachineState} {a v c : Word} (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (hc : 18446744073709549072 ≤ c.toNat) (hc2 : c.toNat ≤ 18446744073709551488)
    (h : VecT env X (top + c) 16) (ha : a.toNat + 8 ≤ env.heapEnd.toNat)
    (hn : env.next (X.setMem a v) = env.next X) : VecT env (X.setMem a v) (top + c) 16 := by
  have := env.layout
  have := c.isLt
  have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
  refine VerifyLayerT.vec_keep3 h (by rw [hn]) (rd_hi (by omega) ha) (rd_hi ?_ ha) (rd_hi ?_ ha)
  · rw [toNat_add_ofNat (by omega)]; omega
  · rw [toNat_add_ofNat (by omega)]; omega

/-- A frame word read through a store at another frame word. -/
theorem rd_fr {X : MachineState} {c d v : Word} (hc : 18446744073709549072 ≤ c.toNat)
    (hd : 18446744073709549072 ≤ d.toNat) (hne : c.toNat ≠ d.toNat) :
    (X.setMem (top + d) v).getMem (top + c) = X.getMem (top + c) := by
  refine rd_set ?_
  have := c.isLt
  have := d.isLt
  rw [BitVec.toNat_add, BitVec.toNat_add]
  omega

/-- A frame word as `keep`'s lower bound asks. -/
theorem fr_le {c : Word} (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hc : 18446744073709549072 ≤ c.toNat) :
    top + 18446744073709549072#64 ≤ top + c := by
  rw [BitVec.le_def]
  have := c.isLt
  rw [BitVec.toNat_add, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  omega

/-- What the weights' part keeps of memory: `BaseM`, `F2`, `output` at `sp + 0x48`, the segment's challenges
    (`sp + 0x50`, their pointer and length also at `sp + 0x30`, `sp + 0x28`), the point (`sp + 0x68`) and the lanes'
    kernel (`sp + 0x80`) `VecT`. -/
def WMem (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  BaseM env ret top regs m M ∧ F2 top regs M ∧ M.getMem (top + 18446744073709549144#64) = regs .x16 ∧
    VecT env M (top + 18446744073709549152#64) 16 ∧
    M.getMem (top + 18446744073709549120#64) = M.getMem (top + 18446744073709549160#64) ∧
    M.getMem (top + 18446744073709549112#64) = M.getMem (top + 18446744073709549168#64) ∧
    VecT env M (top + 18446744073709549176#64) 16 ∧ VecT env M (top + 18446744073709549200#64) 16

/-- **`WMem` across a store into the block the function allocated.** -/
theorem wmem_st {a v : Word} (hO : OwnedT env m top (regs .x11)) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (hP : WMem env ret top regs m M) (ha1 : (env.next m).toNat ≤ a.toNat) (ha2 : a.toNat + 8 ≤ (env.next M).toNat) :
    WMem env ret top regs m (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  obtain ⟨hB, ⟨f1, f2, f3, f4⟩, h48, v50, h30, h28, v68, v80⟩ := hP
  have hnM := hB.1.1.2.1
  obtain ⟨b, n1⟩ := base_fresh hO hB hlim (a := a) (v := v) ha1 ha2
  have ha : a.toNat + 8 ≤ env.heapEnd.toNat := by omega
  have r : ∀ c : Word, 18446744073709549072 ≤ c.toNat → (M.setMem a v).getMem (top + c) = M.getMem (top + c) :=
    fun c hc => rd_hi (fr_hi hlim hc) ha
  refine ⟨⟨b, ⟨by rw [r _ (by decide)]; exact f1, by rw [r _ (by decide)]; exact f2, by rw [r _ (by decide)]; exact f3,
    by rw [r _ (by decide)]; exact f4⟩, by rw [r _ (by decide)]; exact h48,
    vecT_st hlim (by decide) (by decide) v50 ha n1, by rw [r _ (by decide), r _ (by decide)]; exact h30,
    by rw [r _ (by decide), r _ (by decide)]; exact h28, vecT_st hlim (by decide) (by decide) v68 ha n1,
    vecT_st hlim (by decide) (by decide) v80 ha n1⟩, n1⟩

/-- **`WMem` across a call writing nothing of the caller's.** -/
theorem wmem_none {X : MachineState} (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (hP : WMem env ret top regs m M)
    (hf : env.Frame (top + 18446744073709549072#64) (fun _ => False) M X) (hc : X.code = M.code)
    (hs : env.Static X) (hk : ∀ a : Word, top + 18446744073709549072#64 ≤ a → X.getMem a = M.getMem a) :
    WMem env ret top regs m X ∧
      ∀ c : Word, 18446744073709549072 ≤ c.toNat → X.getMem (top + c) = M.getMem (top + c) := by
  obtain ⟨hB, ⟨f1, f2, f3, f4⟩, h48, v50, h30, h28, v68, v80⟩ := hP
  obtain ⟨b, kk⟩ := base_none hB hlim hf hc hs hk
  have r : ∀ c : Word, 18446744073709549072 ≤ c.toNat → X.getMem (top + c) = M.getMem (top + c) := fun c hc =>
    kk _ (.inr (by have := c.isLt; rw [BitVec.toNat_add]; omega))
  have vk : ∀ c : Word, 18446744073709549072 ≤ c.toNat → c.toNat ≤ 18446744073709551488 →
      VecT env M (top + c) 16 → VecT env X (top + c) 16 := fun c h1 h2 hv => by
    refine VerifyLayerT.vec_keep3 hv hf.1 (r _ h1) ?_ ?_
    · rw [BitVec.add_assoc]; exact r _ (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
    · rw [BitVec.add_assoc]; exact r _ (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
  refine ⟨⟨b, ⟨by rw [r _ (by decide)]; exact f1, by rw [r _ (by decide)]; exact f2, by rw [r _ (by decide)]; exact f3,
    by rw [r _ (by decide)]; exact f4⟩, by rw [r _ (by decide)]; exact h48, vk _ (by decide) (by decide) v50,
    by rw [r _ (by decide), r _ (by decide)]; exact h30, by rw [r _ (by decide), r _ (by decide)]; exact h28,
    vk _ (by decide) (by decide) v68, vk _ (by decide) (by decide) v80⟩, r⟩

/-- **`WMem` kept** by a memory with `BaseM`, `NEXT` not lower and the frame below `sp + 0x560` read as before. -/
theorem wmem_keep {X : MachineState} (hP : WMem env ret top regs m M) (hB : BaseM env ret top regs m X)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ c : Word, 18446744073709549072 ≤ c.toNat → c.toNat + 8 ≤ 18446744073709550448 →
      X.getMem (top + c) = M.getMem (top + c)) : WMem env ret top regs m X := by
  obtain ⟨-, ⟨f1, f2, f3, f4⟩, h48, v50, h30, h28, v68, v80⟩ := hP
  have vk : ∀ c : Word, 18446744073709549072 ≤ c.toNat → c.toNat + 24 ≤ 18446744073709550448 →
      VecT env M (top + c) 16 → VecT env X (top + c) 16 := fun c h1 h2 hv => by
    have := c.isLt
    refine VerifyLayerT.vec_keep3 hv hn (hk _ h1 (by omega)) ?_ ?_
    · rw [BitVec.add_assoc]
      exact hk _ (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
        (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
    · rw [BitVec.add_assoc]
      exact hk _ (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
        (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
  refine ⟨hB, ⟨by rw [hk _ (by decide) (by decide)]; exact f1, by rw [hk _ (by decide) (by decide)]; exact f2,
    by rw [hk _ (by decide) (by decide)]; exact f3, by rw [hk _ (by decide) (by decide)]; exact f4⟩,
    by rw [hk _ (by decide) (by decide)]; exact h48, vk 18446744073709549152#64 (by decide) (by decide) v50,
    by rw [hk _ (by decide) (by decide), hk _ (by decide) (by decide)]; exact h30,
    by rw [hk _ (by decide) (by decide), hk _ (by decide) (by decide)]; exact h28,
    vk 18446744073709549176#64 (by decide) (by decide) v68, vk 18446744073709549200#64 (by decide) (by decide) v80⟩

/-- The weights' loop head (label 140), `j` products stored: the registers (`0x640` in `s0`, the cursor `s1` at
    `q + 16 j + 8`, `j` in `a1` and `s5`, the lanes' pointer and length in `s6`, `s7`, `1` in `s8`), `WMem`, the
    block's pointer at `sp + 0x18`, the capacity `0x640` at `sp + 0x560`, the block `q` of `0x6400` bytes allocated by
    the function. -/
def LInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (j : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709549072#64 ∧ R .x8 = 1600#64 ∧ R .x9 = q + BitVec.ofNat 64 (16 * j + 8) ∧
    R .x11 = BitVec.ofNat 64 j ∧ R .x21 = BitVec.ofNat 64 j ∧ R .x22 = M.getMem (top + 18446744073709549208#64) ∧
    R .x23 = M.getMem (top + 18446744073709549216#64) ∧ R .x24 = 1#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧
    4 ≤ (regs .x15).toNat ∧ j < 1600 ∧ WMem env ret top regs m M ∧
    M.getMem (top + 18446744073709549096#64) = q ∧ M.getMem (top + 18446744073709550448#64) = 1600#64 ∧
    (env.next m).toNat ≤ q.toNat ∧ q.toNat + 25600 ≤ (env.next M).toNat ∧ q.toNat % 8 = 0

set_option rv_sym.heap true in
/-- **`alloc`, the header and `reserve`** (labels 114 to 140): to `handle_error` or the loop's head with `j = 0`. -/
theorem pa_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH needR : Nat} (hnA : 2544 + needA ≤ need) (hnH : 2544 + needH ≤ need)
    (hnR : 2544 + needR ≤ need) (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hL140 : ∀ q R M, LInv env ret top regs m q 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 280, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I114 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 228, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h19, h20, h4, hF, h48, v50, h8, h9, v68, v80, hB⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hrs' := rs_sealed (ret := ret) hrs hC.tO hlim hW.top_le h16
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 := ⟨h2, h19, h20⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs00 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro h48 (And.intro v50 (And.intro h8 (And.intro h9
    (And.intro v68 v80)))))))
  clear hB hF h48 v50 v68 v80 h2 h19 h20
  rv_introT hR
  rv_symT hp stop [280] with [hL, hlim] using [hac, hhe, hrs']
  · unfold RsPre
    obtain ⟨b1, -⟩ := base_none hX.down.1 hlim hret1_14 hret1_19 hret1_15 keep1_1
    have hn1 := hret1_14.1
    refine ⟨rfl, rfl, rfl, by rdf, by rdf, ?_, by bmf; exact b1⟩
    rdf
    refine .inr ⟨by omega, ?_, hret1_17⟩
    unfold Env.Live
    simp (disch := decide) only [next_slot hlim]
    simp only [BitVec.toNat_ofNat] at hret1_18 ⊢
    omega
  · obtain ⟨hB, hF, h48, v50, -, -, v68, v80⟩ := hX.down
    unfold RsPost at hret3_16
    obtain ⟨b3, f3, e0, e8⟩ := hret3_16
    have hn1 := hret1_14.1
    have hn3 := hret3_14.1
    simp (disch := decide) only [next_slot hlim] at hn3
    simp only [BitVec.toNat_ofNat] at hret1_18
    have hsl : ∀ c : Word, 18446744073709549072 ≤ c.toNat →
        (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := fun c hc => by
      have := c.isLt; rw [BitVec.toNat_add]; omega
    have e70 : MachineState.getMem m3 (top + 18446744073709550464#64) = 0#64 := by
      rw [f3.hi (by rw [hsl _ (by decide)]; simp only [BitVec.toNat_ofNat]; omega)
        (by rw [hsl _ (by decide)]; simp only [BitVec.toNat_ofNat]; omega)
        (by rw [hsl _ (by decide)]; simp only [BitVec.toNat_ofNat]; omega)]
      rdf
    have e68 : MachineState.getMem m3 (top + 18446744073709550456#64) = r1 .x10 := by rw [e8]; rdf
    have km3 : ∀ c : Word, 18446744073709549072 ≤ c.toNat → c.toNat + 8 ≤ 18446744073709550448 →
        c.toNat ≠ 18446744073709549096 →
        MachineState.getMem (MachineState.setMem m3 (top + 18446744073709549096#64) (r1 .x10)) (top + c) =
        (((((MachineState.setMem m1 (top + 18446744073709549112#64) (R Reg.x9)).setMem
          (top + 18446744073709549120#64) (R Reg.x8)).setMem (top + 18446744073709550448#64) 1600#64).setMem
          (top + 18446744073709550456#64) (r1 Reg.x10)).setMem (top + 18446744073709550464#64) 0#64).getMem
          (top + c) := by
      intro c h1 h2 h5
      rw [rd_fr (d := 18446744073709549096#64) h1 (by decide) h5]
      exact f3.lo (by rw [hsl _ h1]; omega) (by rw [hsl _ h1]; omega) (by omega)
    have kM : ∀ c : Word, 18446744073709549072 ≤ c.toNat → c.toNat + 8 ≤ 18446744073709550448 →
        c.toNat ≠ 18446744073709549112 → c.toNat ≠ 18446744073709549120 → c.toNat ≠ 18446744073709549096 →
        MachineState.getMem (MachineState.setMem m3 (top + 18446744073709549096#64) (r1 .x10)) (top + c) =
          M.getMem (top + c) := by
      intro c h1 h2 h3 h4 h5
      rw [km3 c h1 h2 h5, rd_fr (d := 18446744073709550464#64) h1 (by decide) (by lit),
        rd_fr (d := 18446744073709550456#64) h1 (by decide) (by lit),
        rd_fr (d := 18446744073709550448#64) h1 (by decide) (by lit),
        rd_fr (d := 18446744073709549120#64) h1 (by decide) h4,
        rd_fr (d := 18446744073709549112#64) h1 (by decide) h3, keep1_1 _ (fr_le hlim h1)]
    have hnf : (env.next M).toNat ≤
        (env.next (MachineState.setMem m3 (top + 18446744073709549096#64) (r1 .x10))).toNat := by
      simp (disch := decide) only [next_slot hlim]; omega
    have vk : ∀ c : Word, 18446744073709549072 ≤ c.toNat → c.toNat + 24 ≤ 18446744073709550448 →
        c.toNat + 24 ≤ 18446744073709549096 ∨ 18446744073709549128 ≤ c.toNat → VecT env M (top + c) 16 →
        VecT env (MachineState.setMem m3 (top + 18446744073709549096#64) (r1 .x10)) (top + c) 16 := by
      intro c h1 h2 h3 hv
      have := c.isLt
      refine VerifyLayerT.vec_keep3 hv hnf (kM c h1 (by omega) (by omega) (by omega) (by omega)) ?_ ?_
      · rw [BitVec.add_assoc]
        exact kM _ (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
          (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
          (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
          (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
          (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
      · rw [BitVec.add_assoc]
        exact kM _ (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
          (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
          (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
          (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
          (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
    obtain ⟨f1, f2, f3', f4⟩ := hF
    rw [e70, e68]
    refine hL140 (r1 .x10) _ _ ⟨rfl, rfl,
      (show 0#64 <<< 4 + r1 .x10 + 8#64 = r1 .x10 + BitVec.ofNat 64 (16 * 0 + 8) by simp), rfl, rfl, by rdf; rfl,
      by rdf; rfl, rfl, rfl, rfl, h4, by decide,
      ⟨(by bmf; exact b3), ⟨by rw [kM _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact f1,
      by rw [kM _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact f2,
      by rw [kM _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact f3',
      by rw [kM _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact f4⟩,
      by rw [kM _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h48,
      vk 18446744073709549152#64 (by decide) (by decide) (.inr (by decide)) v50, ?_, ?_,
      vk 18446744073709549176#64 (by decide) (by decide) (.inr (by decide)) v68,
      vk 18446744073709549200#64 (by decide) (by decide) (.inr (by decide)) v80⟩, by rdf, ?_, by omega, ?_, hret1_17⟩
    · rw [km3 _ (by decide) (by decide) (by decide), kM _ (by decide) (by decide) (by decide) (by decide)
        (by decide)]
      rdf; exact h8
    · rw [km3 _ (by decide) (by decide) (by decide), kM _ (by decide) (by decide) (by decide) (by decide)
        (by decide)]
      rdf; exact h9
    · rdf; rw [e0]; rdf
    · simp (disch := decide) only [next_slot hlim]; omega

/-- At label 162, after the weights' loop: the stack pointer, `log_steps`, `depth`, `WMem`, the lanes' pointer and
    length in `s6`, `s7`, the weights (capacity at `sp + 0x560`, pointer at `sp + 0x18`, length `s5`) `VecOk`. -/
def W162 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧ 4 ≤ (regs .x15).toNat ∧
    WMem env ret top regs m M ∧ R .x22 = M.getMem (top + 18446744073709549208#64) ∧
    R .x23 = M.getMem (top + 18446744073709549216#64) ∧
    VecOk env M (M.getMem (top + 18446744073709550448#64)) (M.getMem (top + 18446744073709549096#64)) (R .x21)

set_option rv_sym.heap true in
/-- **The weights' loop** (label 140), `j` of `0x640` products stored: the lanes' element `j >> 6` (bounds-checked),
    two `base_mul`s, the product stored at `q + 16 j`, back to the head with `j + 1` or to label 162. The measure is
    `0x640 - j`. -/
theorem wl_loop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needP : Nat} (hnB : 2544 + needB ≤ need) (hnP : 2544 + needP ≤ need)
    (hbm : Field.BaseMulT.specT env p L.baseMul.idx needB)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (q : Word)
    (hex : ∀ R M, W162 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 324, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ j, j + d = 1600 ∧ LInv env ret top regs m q j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 280, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  refine Total.loop (I := rvIsa) _ fun d R M ⟨j, hjd, hI⟩ ih => ?_
  obtain ⟨h2, h8, h9, h11, h21, h22, h23, h24, h19, h20, h4, hj, hP, h18, h560, hq1, hq2, hq8⟩ := hI
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x8 = 1600#64 ∧ R .x9 = q + BitVec.ofNat 64 (16 * j + 8) ∧
    R .x11 = BitVec.ofNat 64 j ∧ R .x21 = BitVec.ofNat 64 j ∧ R .x24 = 1#64 ∧ R .x19 = regs .x15 ∧
    R .x20 = regs .x13 := ⟨h2, h8, h9, h11, h21, h24, h19, h20⟩
  have hnM := hP.1.1.1.2.1
  have hc0 := hP.1.1.2.1
  have hn0 := hP.1.1.1.1
  have hs00 := hP.1.1.2.2.1
  have hhe := hW.heapEnd_le
  have hge := hW.next_ge
  obtain ⟨hb, hlc, -⟩ := vecOk_of hP.2.2.2.2.2.2.2
  have hlanes : (M.getMem (top + 18446744073709549216#64)).toNat = 0 ∨
      (0x10000000 ≤ (M.getMem (top + 18446744073709549208#64)).toNat ∧
        (M.getMem (top + 18446744073709549208#64)).toNat + 16 * (M.getMem (top + 18446744073709549216#64)).toNat ≤
          env.heapEnd.toNat ∧ (M.getMem (top + 18446744073709549208#64)).toNat % 8 = 0) := by
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hb hlc
    rcases hb with hb | ⟨b1, b2, b3⟩
    · left; omega
    · right; unfold Env.Live at b2; exact ⟨b1, by omega, b3⟩
  rw [← h22, ← h23] at hlanes
  have hsh : (BitVec.ofNat 64 j >>> 6).toNat = j / 64 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  have hsh4 : ((BitVec.ofNat 64 j >>> 6) <<< 4).toNat = 16 * (j / 64) := by
    rw [BitVec.toNat_shiftLeft, hsh, Nat.shiftLeft_eq]; omega
  have eq1 : (q + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64).toNat = q.toNat + 16 * j := by
    rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc]
    simp only [BitVec.reduceAdd, BitVec.add_zero]
    rw [toNat_add_ofNat (by omega)]
  have eq2 : (q + BitVec.ofNat 64 (16 * j + 8)).toNat = q.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have hX := PLift.up (And.intro hP (And.intro h18 h560))
  clear hP h2 h8 h9 h11 h21 h24 h19 h20 h18 h560 hb hlc
  rv_introT hR
  rv_symT hp stop [280, 324] with [hL, hlim] using [hbm, hpb]
  all_goals try (first
    | (refine hW.heapObj ?_ ?_ <;> omega)
    | (have hlt := BitVec.lt_def.1 hc
       rw [hsh] at hlt
       rcases hlanes with h0 | ⟨b1, b2, b3⟩
       · omega
       have ea : (R .x22 + BitVec.ofNat 64 j >>> 6 <<< 4).toNat = (R .x22).toNat + 16 * (j / 64) := by
         rw [BitVec.toNat_add, hsh4]; omega
       have ea8 : (R .x22 + BitVec.ofNat 64 j >>> 6 <<< 4 + 8#64).toNat =
           (R .x22).toNat + 16 * (j / 64) + 8 := by
         rw [toNat_add_ofNat (by omega), ea]
       first
         | (refine hW.heapObj ?_ ?_ <;> omega)
         | omega))
  all_goals
    obtain ⟨w2, k2⟩ := wmem_none hlim hX.down.1 hret2_14 hret2_17 hret2_15 keep2_1
    obtain ⟨w3, k3⟩ := wmem_none hlim w2 hret3_14 hret3_17 hret3_15 keep3_1
    have n3 : (env.next M).toNat ≤ (env.next m3).toNat := le_trans hret2_14.1 hret3_14.1
    obtain ⟨s1, n1⟩ := wmem_st (v := Model.baseMul (MachineState.getMem M (R Reg.x22 + BitVec.ofNat 64 j >>> 6 <<< 4))
      (1#64 <<< (BitVec.ofNat 64 j &&& 63#64).toNat)) hC.tO hlim w3 (by rw [eq1]; omega) (by rw [eq1]; omega)
    obtain ⟨s2, n2⟩ := wmem_st (v := Model.baseMul (MachineState.getMem M
      (R Reg.x22 + BitVec.ofNat 64 j >>> 6 <<< 4 + 8#64)) (1#64 <<< (BitVec.ofNat 64 j &&& 63#64).toNat))
      hC.tO hlim s1 (by rw [eq2]; omega) (by rw [eq2, n1]; omega)
    have rdF : ∀ (c v1 v2 : Word), 18446744073709549072 ≤ c.toNat →
        ((m3.setMem (q + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64) v1).setMem
          (q + BitVec.ofNat 64 (16 * j + 8)) v2).getMem (top + c) = M.getMem (top + c) := by
      intro c v1 v2 hc'
      rw [rd_hi (a := q + BitVec.ofNat 64 (16 * j + 8)) (fr_hi hlim hc') (by rw [eq2]; omega),
        rd_hi (a := q + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64) (fr_hi hlim hc') (by rw [eq1]; omega),
        k3 c hc',
        k2 c hc']
    have ej : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by rw [BitVec.ofNat_add]
  · have hj1 : j + 1 < 1600 := by
      by_contra h
      exact hc (by rw [ej, show j + 1 = 1600 by omega])
    refine ih (d - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨rfl, rfl, ?_, ej, ej, by rw [rdF _ _ _ (by decide)]; exact h22,
      by rw [rdF _ _ _ (by decide)]; exact h23, rfl, rfl, rfl, h4, hj1, s2, ?_, ?_, hq1, by rw [n2, n1]; omega,
      hq8⟩⟩
    · show q + BitVec.ofNat 64 (16 * j + 8) + 16#64 = q + BitVec.ofNat 64 (16 * (j + 1) + 8)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * j + 8 + 16 = 16 * (j + 1) + 8 by omega]
    · rw [rdF _ _ _ (by decide)]; exact hX.down.2.1
    · rw [rdF _ _ _ (by decide)]; exact hX.down.2.2
  · have hj1 : j + 1 = 1600 := by
      have := congrArg BitVec.toNat (ej.symm.trans hc)
      simp only [BitVec.toNat_ofNat] at this; omega
    refine hex _ _ ⟨rfl, rfl, rfl, h4, s2, by rw [rdF _ _ _ (by decide)]; exact h22,
      by rw [rdF _ _ _ (by decide)]; exact h23, ?_⟩
    rw [rdF _ _ _ (by decide), rdF _ _ _ (by decide), hX.down.2.1, hX.down.2.2]
    show VecOk env _ 1600#64 q (BitVec.ofNat 64 j + 1#64)
    rw [ej, hj1]
    refine ⟨.inr ⟨by omega, ?_, hq8⟩, by decide, by decide⟩
    unfold Env.Live
    rw [n2, n1]
    simp only [BitVec.toNat_ofNat]
    omega

end Rv64mc.Proof.Keccak.VerifyKeccakT
