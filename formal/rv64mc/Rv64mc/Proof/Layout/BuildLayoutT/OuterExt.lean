/-
  Rv64mc.Proof.Layout.BuildLayoutT.OuterExt

  `extend_trusted`'s calls in `build_layout`'s outer loop (on `push` and `pull`, per table): its precondition
  from `SF` and the iterator at `sp + 0xd8` (`et_pre`; the sources a table's vector, `src_ok`), and `SF` again
  after the call from `ExtendTrustedKeepT`'s post (`et_post`). `SFB` (`SF` without the vectors) across any callee
  writing frame words from `push`'s header up or heap words allocated since `tables`' return (`sfb_call`), and a
  `Step` from such a callee writing one vector's header and buffer (`step_of`). These need `NEXT` at the entry at
  most `NEXT` at `tables`' return, which `SF` does not record.

  ## Main definitions

  * `SFB`

  ## Main results

  * `src_one`, `src_ok`, `et_pre`, `sfb_call`, `et_out`, `step_of`, `et_new`, `et_post`
-/

import Rv64mc.Proof.Layout.BuildLayoutT.OuterHeap

namespace Rv64mc.Proof.Layout.BuildLayoutT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.FromElemVecFormT (VecFormT)
open Rv64mc.Proof.Layout.ExtendTrustedT (InFoot bufHi VecFormT.foot_lt VecFormT.move')
open Rv64mc.Proof.Layout.PairT (KeptOrFresh)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)

variable {env : Env}

/-- One source vector `v` in the tables' buffer `[B, B + 480)`. -/
theorem src_one {MT M : MachineState} {B a v : Word} (hw : InWin env B 480) (hal : B.toNat % 8 = 0)
    (hB : B.toNat + 480 ≤ (env.next MT).toNat) (hlt : B.toNat + 480 < 2 ^ 64)
    (hn : (env.next MT).toNat ≤ (env.next M).toNat) (hK : Kb (env.next MT).toNat MT M)
    (h1 : v.toNat + 24 ≤ B.toNat + 480) (h2 : B.toNat ≤ v.toNat) (hv8 : v.toNat % 8 = 0) (hV : VecT env MT v 24)
    (hE : PairFormT.ElemsHeldT env MT a v) :
    VecT env M v 24 ∧ ((vecLen M v).toNat = 0 ∨ (0x10000000 ≤ (vecPtr M v).toNat ∧
      (vecPtr M v).toNat + 24 * (vecLen M v).toNat ≤ (env.next MT).toNat)) ∧
    ∀ i, i < (vecLen M v).toNat → VecFormT env M (vecPtr M v + BitVec.ofNat 64 (24 * i)) ∧
      ∀ x, InFoot M (vecPtr M v + BitVec.ofNat 64 (24 * i)) x → x.toNat < (env.next MT).toNat := by
  have e8 : (v + 8#64).toNat = v.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (v + 16#64).toNat = v.toNat + 16 := toNat_add_ofNat (by omega)
  have ep : vecPtr M v = vecPtr MT v := by rw [vecPtr_eq, vecPtr_eq]; exact hK _ (by omega)
  have el : vecLen M v = vecLen MT v := by rw [vecLen_eq, vecLen_eq]; exact hK _ (by omega)
  have hV' : VecT env M v 24 := TablesBaseT.vkeep hV (hw.sub (by omega) (by omega)) hv8 hn
    fun b h1 h2 => hK b (by omega)
  obtain ⟨hb, -, -⟩ := FormReprT.vecT_buf hV
  refine ⟨hV', ?_, ?_⟩
  · rw [ep, el]
    rcases hb with h0 | ⟨g1, g2, -⟩
    · exact .inl h0
    · unfold Env.Live at g2; exact .inr ⟨g1, by omega⟩
  · rw [ep, el]
    intro i hi
    obtain ⟨hf, -, -⟩ := hE i hi
    have hlo : ∀ x, InFoot MT (vecPtr MT v + BitVec.ofNat 64 (24 * i)) x → x.toNat < (env.next MT).toNat :=
      fun x hx => VecFormT.foot_lt hf hx
    have hl2 : (vecPtr MT v).toNat + 24 * (vecLen MT v).toNat ≤ (env.next MT).toNat := by
      rcases hb with h0 | ⟨-, g2, -⟩
      · omega
      · unfold Env.Live at g2; omega
    have e : (vecPtr MT v + BitVec.ofNat 64 (24 * i)).toNat = (vecPtr MT v).toNat + 24 * i :=
      toNat_add_ofNat (by have := (env.next MT).isLt; omega)
    obtain ⟨hf', hsub⟩ := ExtendTrustedT.VecFormT.keep' hf hn (fun b h1 h2 => hK b (by omega))
      fun x hx => hK x (hlo x hx)
    exact ⟨hf', fun x hx => hlo x (hsub x hx)⟩

/-- **A table's `push` or `pull` vector** (`v`) after `tables`' return, in a memory agreeing below `NEXT` there:
    `VecT`, its buffer below `NEXT` there, each element a `Vec<Form>` whose footprint lies below it. -/
theorem src_ok {MT M : MachineState} {B v : Word} {k : Nat} (hT : TabsT env MT B) (hk : k < 6)
    (hw : InWin env B 480) (hal : B.toNat % 8 = 0) (hB : B.toNat + 480 ≤ (env.next MT).toNat)
    (hn : (env.next MT).toNat ≤ (env.next M).toNat) (hK : Kb (env.next MT).toNat MT M)
    (hv : v = B + BitVec.ofNat 64 (80 * k + 24) ∨ v = B + BitVec.ofNat 64 (80 * k + 24) + 24#64) :
    VecT env M v 24 ∧ ((vecLen M v).toNat = 0 ∨ (0x10000000 ≤ (vecPtr M v).toNat ∧
      (vecPtr M v).toNat + 24 * (vecLen M v).toNat ≤ (env.next MT).toNat)) ∧
    ∀ i, i < (vecLen M v).toNat → VecFormT env M (vecPtr M v + BitVec.ofNat 64 (24 * i)) ∧
      ∀ x, InFoot M (vecPtr M v + BitVec.ofNat 64 (24 * i)) x → x.toNat < (env.next MT).toNat := by
  obtain ⟨-, hF, -⟩ := hT k hk
  have hlt : B.toNat + 480 < 2 ^ 64 := by have := env.heapEnd.isLt; unfold InWin at hw; omega
  have ea : (B + BitVec.ofNat 64 (80 * k + 24)).toNat = B.toNat + 80 * k + 24 := toNat_add_ofNat (by omega)
  have ea' : (B + BitVec.ofNat 64 (80 * k + 24) + 24#64).toNat = B.toNat + 80 * k + 48 := by
    rw [toNat_add_ofNat (by omega), ea]
  obtain ⟨hV1, hV2, -, hE1, hE2⟩ := hF
  rcases hv with rfl | rfl
  · exact src_one hw hal hB hlt hn hK (by omega) (by omega) (by omega) hV1 hE1
  · exact src_one hw hal hB hlt hn hK (by omega) (by omega) (by omega) hV2 hE2

/-- **`extend_trusted`'s precondition at `build_layout`'s calls** on `t` (`push` or `pull`) from the iterator at
    `sp + 0xd8`: the slice of the table's vector `v`, the captures `sp + 0x1a0`, `sp + 0x148` and the table `T`. -/
theorem et_pre {M MT : MachineState} {top ret : Word} {regs r : Reg → Word} {m : MachineState} {B hc hp hl t v T : Word}
    {k : Nat} (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (h16 : top.toNat % 16 = 0) (hSF : SF env top ret regs m MT B hc hp hl M) (hk : k < 6)
    (ht : t = hP top ∨ t = hQ top)
    (hv : v = B + BitVec.ofNat 64 (80 * k + 24) ∨ v = B + BitVec.ofNat 64 (80 * k + 24) + 24#64)
    (hT : T = B + BitVec.ofNat 64 (80 * k))
    (r10 : r .x10 = t) (r11 : r .x11 = top + 18446744073709551288#64)
    (i0 : M.getMem (top + 18446744073709551288#64) = vecPtr M v)
    (i8 : M.getMem (top + 18446744073709551296#64) = vecPtr M v + BitVec.ofNat 64 (24 * (vecLen M v).toNat))
    (i16 : M.getMem (top + 18446744073709551304#64) = top + 18446744073709551488#64)
    (i24 : M.getMem (top + 18446744073709551312#64) = top + 18446744073709551400#64)
    (i32 : M.getMem (top + 18446744073709551320#64) = T) (r2 : r .x2 = top + 18446744073709551072#64) :
    ExtendTrustedT.PreT env r M := by
  obtain ⟨hM, -, -, -, ⟨hTs, hTw, hTa, hTn, hTm, hTk⟩, vP, vQ, vC, dPQ, dPC, dQC⟩ := hSF
  have hlay := env.layout
  have hnx := hM.1.2.1
  obtain ⟨sV, sb, sE⟩ := src_ok hTs hk hTw hTa hTn hTm hTk hv
  have hlt : B.toNat + 480 < 2 ^ 64 := by have := env.heapEnd.isLt; unfold InWin at hTw; omega
  -- the target
  have hvt : VI env (env.next MT).toNat M (hP top) (hQ top) (hC top) t (vecLen M t).toNat ∧
      ∀ x, Off3 M (hP top) (hQ top) (hC top) x → ¬ InB M t x := by
    rcases ht with rfl | rfl
    · exact ⟨vP, fun x h => h.1⟩
    · exact ⟨vQ, fun x h => h.2.1⟩
  obtain ⟨⟨tV, -, tb, tB⟩, tO⟩ := hvt
  have et : t.toNat = top.toNat - 456 ∨ t.toNat = top.toNat - 432 := by
    rcases ht with rfl | rfl
    · exact .inl (top_sub rfl (by omega))
    · exact .inr (top_sub rfl (by omega))
  have eit : (top + 18446744073709551288#64).toNat = top.toNat - 328 := top_sub rfl (by omega)
  have e8 : top + 18446744073709551288#64 + 8#64 = top + 18446744073709551296#64 := by rw [BitVec.add_assoc]; rfl
  have e16 : top + 18446744073709551288#64 + 16#64 = top + 18446744073709551304#64 := by rw [BitVec.add_assoc]; rfl
  have e24 : top + 18446744073709551288#64 + 24#64 = top + 18446744073709551312#64 := by rw [BitVec.add_assoc]; rfl
  have e32 : top + 18446744073709551288#64 + 32#64 = top + 18446744073709551320#64 := by rw [BitVec.add_assoc]; rfl
  -- the slice
  have hsl : (vecPtr M v).toNat + 24 * (vecLen M v).toNat < 2 ^ 64 := by
    rcases sb with h0 | ⟨-, h2⟩
    · rw [h0]; have := (vecPtr M v).isLt; omega
    · have := (env.next MT).isLt; omega
  have ee : (vecPtr M v + BitVec.ofNat 64 (24 * (vecLen M v).toNat)).toNat =
      (vecPtr M v).toNat + 24 * (vecLen M v).toNat := toNat_add_ofNat hsl
  have hcnt : ExtendTrustedT.cnt r M = (vecLen M v).toNat := by
    unfold ExtendTrustedT.cnt; rw [r11, e8, i0, i8, ee]; omega
  -- the target's buffer at or above `NEXT` there, or empty and dangling
  have hbt : (vecCap M t).toNat = 0 ∧ (vecPtr M t).toNat ≤ 8 ∨ (env.next MT).toNat ≤ (vecPtr M t).toNat := tb
  unfold ExtendTrustedT.PreT
  rw [hcnt, r10, r11, e8, e16, e24, e32, i0, i8, i16, i24, i32, ee, r2]
  have hsp : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  unfold PlacementNextT.StackObj PairT.Apart
  rw [hsp, eit]
  refine ⟨tV, ⟨by omega, by omega⟩, fun j hj => ⟨(tB j hj).1, fun b hb => ?_⟩, ⟨by omega, by omega⟩, by omega,
    by omega, by omega, by rw [Nat.add_sub_cancel_left]; omega, ?_, fun i hi => ⟨(sE i hi).1, fun b hb => ?_⟩, ?_⟩
  · have := tO b ((tB j hj).2 b hb); unfold InB at this; omega
  · rcases sb with h0 | ⟨g1, g2⟩
    · exact .inl h0
    · unfold OffStack
      refine .inr ⟨.inl (by omega), .inl (by omega), ?_, .inl (by omega)⟩
      unfold bufHi; omega
  · have := (sE i hi).2 b hb; unfold bufHi; omega
  · have eT : (B + BitVec.ofNat 64 (80 * k) + 72#64).toNat = B.toNat + 80 * k + 72 := by
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    have q1 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := top_sub rfl (by omega)
    have q2 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := top_sub rfl (by omega)
    rw [hT, show (0x48#64 : Word) = 72#64 from rfl, q1, q2, eT]
    exact ⟨.inr ⟨by omega, by omega⟩, by omega, .inr ⟨by omega, by omega⟩, by omega,
      hTw.sub (by omega) (by omega), by omega⟩

/-- **`SF` without the vectors**: `Mem`, `FV`, `FW`, `HF`, `TF`. -/
def SFB (env : Env) (top ret : Word) (regs : Reg → Word) (m MT : MachineState) (B hc hp hl : Word)
    (M : MachineState) : Prop :=
  Mem env ret top regs m M ∧ FV top regs M ∧ FW top M hc hl B ∧ HF env regs hc hp hl M ∧ TF env MT B M

/-- **`SFB` across a callee** from `sp`, writing frame words from `sp + 0x58` to the saved words, or heap words
    allocated since `tables`' return, which itself was after the entry; every other word from `sp` up kept. -/
theorem sfb_call {M X MT : MachineState} {top ret : Word} {regs : Reg → Word} {m : MachineState} {B hc hp hl : Word}
    {out : Word → Prop} (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hS : SFB env top ret regs m MT B hc hp hl M) (hnm : (env.next m).toNat ≤ (env.next MT).toNat)
    (hF : env.Frame (top + 18446744073709551072#64) out M X) (hcd : X.code = M.code) (hst : env.Static X)
    (hout : ∀ a, out a → (top.toNat - 456 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) ∨
      ((env.next MT).toNat ≤ a.toNat ∧ a.toNat < (env.next M).toNat)) :
    SFB env top ret regs m MT B hc hp hl X ∧
      ∀ a : Word, top.toNat - 544 ≤ a.toNat → ¬ out a → X.getMem a = M.getMem a := by
  obtain ⟨hM, ⟨f1, f2, f3⟩, ⟨w0, w10, w18, w38, w40, w48, w50⟩, ⟨hb, h1, h2, h3⟩, ⟨hT, hw, ha, hB, hn, hK⟩⟩ := hS
  have hlay := env.layout
  have hnx := hM.1.2.1
  have hsp : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  have rd : ∀ a : Word, top.toNat - 544 ≤ a.toNat → ¬ out a → X.getMem a = M.getMem a := fun a h1 h2 =>
    hF.getMem_above (by omega) (by omega) h2
  have rdc : ∀ c : Word, 18446744073709551072 ≤ c.toNat → c.toNat < 18446744073709551160 →
      X.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    have := c.isLt
    have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
    exact rd _ (by omega) fun ho => by rcases hout _ ho with h | h <;> omega
  have hM' : Mem env ret top regs m X := by
    refine hM.call (K := 104) Runtime.SavedT.slots_le (by omega) (by omega) hF hcd hst (fun a ho => ?_)
      fun a h1 h2 => rd a (by omega) fun ho => by rcases hout a ho with h | h <;> omega
    rcases hout a ho with h | h
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inl ⟨by have := hM.next_le; omega, by have := hF.1; omega⟩)
  refine ⟨⟨hM', ⟨by rw [rdc _ (by decide) (by decide)]; exact f1, by rw [rdc _ (by decide) (by decide)]; exact f2,
    by rw [rdc _ (by decide) (by decide)]; exact f3⟩, ⟨by rw [rdc _ (by decide) (by decide)]; exact w0,
    by rw [rdc _ (by decide) (by decide)]; exact w10, by rw [rdc _ (by decide) (by decide)]; exact w18,
    by rw [rdc _ (by decide) (by decide)]; exact w38, by rw [rdc _ (by decide) (by decide)]; exact w40,
    by rw [rdc _ (by decide) (by decide)]; exact w48, by rw [rdc _ (by decide) (by decide)]; exact w50⟩,
    ⟨hb.mono hF.1, h1, h2, h3⟩, ⟨hT, hw, ha, hB, by have := hF.1; omega, hK.trans (Kb.frame hF hn hnx fun a ho => by
      rcases hout a ho with h | h <;> omega) (Nat.le_refl _)⟩⟩, rd⟩

/-- `extend_trusted`'s `OutT` on `t`: its header, or its buffer, below `NEXT`. -/
theorem et_out {M : MachineState} {r : Reg → Word} {t : Word} (r10 : r .x10 = t)
    (hbt : (vecCap M t).toNat = 0 ∨ bufHi M t ≤ (env.next M).toNat) {a : Word} (ho : ExtendTrustedT.OutT r M a) :
    (t.toNat ≤ a.toNat ∧ a.toNat < t.toNat + 24) ∨ (a.toNat < (env.next M).toNat ∧ InB M t a) := by
  unfold ExtendTrustedT.OutT InRange at ho; rw [r10] at ho; simp only [Layouts.Vec.byteSize] at ho
  rcases ho with h | h
  · exact .inl h
  · refine .inr ⟨?_, h⟩; unfold bufHi at hbt h; omega

/-- **What a call writing the header `t` and, below `NEXT`, `t`'s buffer keeps**: a `Step` writing `t`, the other
    two `o1`, `o2` frame headers apart from `t`. -/
theorem step_of {M X MT : MachineState} {top : Word} {t o1 o2 : Word} {out : Word → Prop} {sp : Nat}
    (hsp : (top + 18446744073709551072#64).toNat = sp) (hlim : env.stackLimit.toNat ≤ sp)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hTm : (env.next MT).toNat ≤ (env.next M).toNat)
    (et : sp ≤ t.toNat)
    (e1 : sp ≤ o1.toNat ∧ o1.toNat + 24 < 2 ^ 64 ∧ (t.toNat + 24 ≤ o1.toNat ∨ o1.toNat + 24 ≤ t.toNat))
    (e2 : sp ≤ o2.toNat ∧ o2.toNat + 24 < 2 ^ 64 ∧ (t.toNat + 24 ≤ o2.toNat ∨ o2.toNat + 24 ≤ t.toNat))
    (hF : env.Frame (top + 18446744073709551072#64) out M X)
    (hO : ∀ a, out a → (t.toNat ≤ a.toNat ∧ a.toNat < t.toNat + 24) ∨ (a.toNat < (env.next M).toNat ∧ InB M t a))
    (hkf : KeptOrFresh env M X t) :
    Step env (env.next MT).toNat M X t o1 o2 := by
  have hlay := env.layout
  have hd : ∀ o : Word, sp ≤ o.toNat → o.toNat + 24 < 2 ^ 64 →
      (t.toNat + 24 ≤ o.toNat ∨ o.toNat + 24 ≤ t.toNat) → ∀ c, c < 24 →
      X.getMem (o + BitVec.ofNat 64 c) = M.getMem (o + BitVec.ofNat 64 c) := fun o h1 h2 h3 c hc => by
    have e : (o + BitVec.ofNat 64 c).toNat = o.toNat + c := toNat_add_ofNat (by omega)
    exact hF.getMem_above (by omega) (by rw [hsp, e]; omega) fun ho => by
      rcases hO _ ho with h | h <;> omega
  have hh : ∀ o : Word, sp ≤ o.toNat → o.toNat + 24 < 2 ^ 64 →
      (t.toNat + 24 ≤ o.toNat ∨ o.toNat + 24 ≤ t.toNat) →
      X.getMem o = M.getMem o ∧ X.getMem (o + 8#64) = M.getMem (o + 8#64) ∧
        X.getMem (o + 16#64) = M.getMem (o + 16#64) := fun o h1 h2 h3 =>
    ⟨by simpa using hd o h1 h2 h3 0 (by decide), hd o h1 h2 h3 8 (by decide), hd o h1 h2 h3 16 (by decide)⟩
  refine ⟨hF.1, hF.2.1, hTm, fun x hx hb => hF.2.2 x fun hw => ?_, hkf, hh o1 e1.1 e1.2.1 e1.2.2,
    hh o2 e2.1 e2.2.1 e2.2.2⟩
  rcases hw with ⟨h1, -⟩ | ⟨h1, -⟩ | h1 | h1
  · omega
  · omega
  · subst h1; omega
  · rcases hO x h1 with h | h
    · omega
    · exact hb h.2

/-- The new blocks of `extend_trusted`'s post, as `Step.v3` takes them. -/
theorem et_new {M X : MachineState} {r r' : Reg → Word} {t : Word} (r10 : r .x10 = t)
    (hPo : ExtendTrustedT.PostT env r M r' X) :
    ∀ j, (vecLen M t).toNat ≤ j → j < (vecLen X t).toNat → VecFormT env X (vecPtr X t + BitVec.ofNat 64 (48 * j)) ∧
      ∀ b, InFoot X (vecPtr X t + BitVec.ofNat 64 (48 * j)) b → (env.next M).toNat ≤ b.toNat ∧ ¬ InB X t b := by
  obtain ⟨-, -, -, hB, hN⟩ := hPo
  rw [r10] at hB hN
  intro j h1 h2
  refine ⟨(hB j h2).1, fun b hb => ⟨(hN j h1 h2 b hb).1, fun hi => ?_⟩⟩
  have := (hB j h2).2 b hb
  unfold InB at hi; omega

/-- **`SF` after `extend_trusted` on `push` or `pull`**, from `SF` at the call and `ExtendTrustedKeepT`'s post. -/
theorem et_post {M X MT : MachineState} {top ret : Word} {regs r r' : Reg → Word} {m : MachineState}
    {B hc hp hl t : Word} (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hS : SF env top ret regs m MT B hc hp hl M) (hnm : (env.next m).toNat ≤ (env.next MT).toNat)
    (ht : t = hP top ∨ t = hQ top) (r2 : r .x2 = top + 18446744073709551072#64) (r10 : r .x10 = t)
    (hF : env.Frame (r .x2) (ExtendTrustedT.OutT r M) M X) (hcd : X.code = M.code) (hst : env.Static X)
    (hPo : ExtendTrustedKeepT.PostKT env r M r' X) : SF env top ret regs m MT B hc hp hl X := by
  obtain ⟨hM, hFV, hFW, hHF, hTF, vP, vQ, vC, dPQ, dPC, dQC⟩ := hS
  have hlay := env.layout
  have hnx := hM.1.2.1
  have hTm := hTF.2.2.2.2.1
  have hsp : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  have qP : (hP top).toNat = top.toNat - 456 := top_sub rfl (by omega)
  have qQ : (hQ top).toNat = top.toNat - 432 := top_sub rfl (by omega)
  have qC : (hC top).toNat = top.toNat - 408 := top_sub rfl (by omega)
  obtain ⟨hV', -, hkf, -, -⟩ := hPo.1
  have hK : KW3 M t (vecPtr X t) X (vecLen M t).toNat := by have := hPo.2; rw [r10] at this; exact this
  have hnew := et_new r10 hPo.1
  rw [r10] at hV' hkf
  rw [r2] at hF
  have hvt : VI env (env.next MT).toNat M (hP top) (hQ top) (hC top) t (vecLen M t).toNat := by
    rcases ht with h | h
    · rw [h]; exact vP
    · rw [h]; exact vQ
  have hbt : (vecCap M t).toNat = 0 ∨ bufHi M t ≤ (env.next M).toNat := by
    rcases hvt.buf with h | ⟨-, h, -⟩ <;> [exact .inl h; exact .inr h]
  have hO := fun a (ho : ExtendTrustedT.OutT r M a) => et_out r10 hbt ho
  have hlo : ∀ a, InB M t a → (env.next MT).toNat ≤ a.toNat := fun a ha => by
    rcases hvt.2.2.1 with ⟨h0, -⟩ | h
    · unfold InB bufHi at ha; omega
    · unfold InB at ha; omega
  have et : top.toNat - 456 ≤ t.toNat ∧ t.toNat + 24 ≤ top.toNat - 408 := by
    rcases ht with rfl | rfl <;> omega
  obtain ⟨hB', -⟩ := sfb_call hlim htop ⟨hM, hFV, hFW, hHF, hTF⟩ hnm hF hcd hst fun a ho => by
    rcases hO a ho with h | h
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr ⟨hlo a h.2, h.1⟩
  have hl' : (vecLen X t).toNat ≤ (vecCap X t).toNat := hV'.2.2
  rcases ht with rfl | rfl
  · have hs := step_of (o1 := hQ top) (o2 := hC top) hsp (by omega) hnx hTm (by omega)
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ hF hO hkf
    obtain ⟨wP, wQ, wC, d1, d2, d3⟩ := hs.v3 (fun _ _ => Iff.rfl) vP vQ vC dPQ dPC dQC hV' hl' hK hnew
    have lQ : vecLen X (hQ top) = vecLen M (hQ top) := by rw [vecLen_eq, vecLen_eq, hs.o1.2.2]
    have lC : vecLen X (hC top) = vecLen M (hC top) := by rw [vecLen_eq, vecLen_eq, hs.o2.2.2]
    obtain ⟨a1, a2, a3, a4, a5⟩ := hB'
    exact ⟨a1, a2, a3, a4, a5, wP, by rw [lQ]; exact wQ, by rw [lC]; exact wC, d1, d2, d3⟩
  · have hs := step_of (o1 := hP top) (o2 := hC top) hsp (by omega) hnx hTm (by omega)
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ hF hO hkf
    obtain ⟨wQ, wP, wC, d1, d2, d3⟩ := hs.v3 (fun _ _ => ⟨fun ⟨a, b, c⟩ => ⟨b, a, c⟩, fun ⟨b, a, c⟩ => ⟨a, b, c⟩⟩)
      vQ vP vC dPQ.symm dQC dPC hV' hl' hK hnew
    have lP : vecLen X (hP top) = vecLen M (hP top) := by rw [vecLen_eq, vecLen_eq, hs.o1.2.2]
    have lC : vecLen X (hC top) = vecLen M (hC top) := by rw [vecLen_eq, vecLen_eq, hs.o2.2.2]
    obtain ⟨a1, a2, a3, a4, a5⟩ := hB'
    exact ⟨a1, a2, a3, a4, a5, by rw [lP]; exact wP, wQ, by rw [lC]; exact wC, d1.symm, d3, d2⟩

end Rv64mc.Proof.Layout.BuildLayoutT
