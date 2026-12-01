/-
  Rv64mc.Proof.Layout.FlushesJumpPartsT

  What `flushes_jump` (function 191) keeps across its first eleven calls: ten (`prod`, `prod`, `add`, `col`, `add`,
  twice) build `npc` at `top - 120` and `nfp` at `top - 72` while the `Flushes::default()` at `top - 168` stays empty,
  then `state_derived` pushes them. Each `Form` built is tracked with `MemoryIfT.Fresh40`: its whole terms' block, to
  its capacity, between two values of `NEXT`, so that an `add`'s `self` ends before its `other` starts (`apre`), and a
  call writing only above a `Form`'s block keeps it (`slot_keep`). `state_derived`'s result grows by `npc`'s and
  `nfp`'s terms' blocks (`StateDerivedFootT.TermBlk`), which lie above `NEXT` at the builder's entry, so
  `FlushesBuildT.FInv.step'` moves the `Flushes`' bound (`sdstep`); its precondition's `TermsApart` holds of the empty
  `Flushes` (`sd_pre`).

  ## Main definitions

  * `SDPre`, `SDPost`

  ## Main results

  * `Fresh40.mono`, `slot_keep`, `cstep`, `astep`, `apre`, `sd_pre`, `sdstep`
-/

import Rv64mc.Proof.Layout.FlushesJumpTailT
import Rv64mc.Proof.Layout.MemoryIfT
import Rv64mc.Proof.Layout.StateDerivedFootT

namespace Rv64mc.Proof.Layout.FlushesJumpPartsT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.FlushesMoveT (FFoot)
open Rv64mc.Proof.Layout.FlushesBuildT (FInv)
open Rv64mc.Proof.Layout.MemoryIfT (Fresh40 APre APost)
open Rv64mc.Proof.Layout.StateDerivedT (top_sub fkeep)
open Rv64mc.Proof.Layout.StateDerivedFootT (TermBlk)
open Rv64mc.Proof.Layout.FlushesSetT (cs fnat self_nat pstep)

variable {env : Env}

/-- `state_derived`'s precondition, sealed. -/
@[irreducible] def SDPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := StateDerivedT.PreT env regs m

/-- `state_derived`'s second postcondition, sealed. -/
@[irreducible] def SDPost (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  StateDerivedFootT.PostF env regs m r' m'

/-- `Fresh40` for a wider range. -/
theorem Fresh40.mono {M : MachineState} {a : Word} {lo hi lo' hi' : Nat} (h : Fresh40 M a lo hi) (h1 : lo' ≤ lo)
    (h2 : hi ≤ hi') : Fresh40 M a lo' hi' := by
  unfold Fresh40 at h ⊢; omega

/-- **A `Form` in the frame kept by a call** that writes neither its header nor anything below the end `hi` of its
    terms' block. -/
theorem slot_keep {M M' : MachineState} {t b : Word} {out : Word → Prop} {lo hi : Nat}
    (hf : env.Frame t out M M') (hb : FormT env M b) (hr : Fresh40 M b lo hi)
    (hts : env.stackLimit.toNat ≤ t.toNat) (ht : t.toNat ≤ b.toNat)
    (ho : ∀ x : Word, out x → (x.toNat < b.toNat ∨ b.toNat + 24 ≤ x.toNat) ∧ hi ≤ x.toNat) :
    FormT env M' b ∧ Fresh40 M' b lo hi := by
  have hlay := env.layout
  have hx := hf.2.1
  have hn := hf.1
  have hlt := FormReprT.vecT_lt hb.1
  have hlc := hb.1.2.2
  have hft := hb.foot
  have hh : ∀ x : Word, b.toNat ≤ x.toNat → x.toNat < b.toNat + 24 → M'.getMem x = M.getMem x := fun x l1 l2 =>
    fkeep hf (.inr (by omega)) (.inr (by omega)) (fun e => by rw [e] at l1; omega) fun h => by
      have := ho x h; omega
  have ep : vecPtr M' b = vecPtr M b := by
    rw [vecPtr_eq, vecPtr_eq]; exact hh _ (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)]; omega)
  have ec : vecCap M' b = vecCap M b := by rw [vecCap_eq, vecCap_eq]; exact hh _ (by omega) (by omega)
  refine ⟨FormReprT.FormT.keep hb hn hh fun x l1 l2 => ?_, by unfold Fresh40 at hr ⊢; rw [ep, ec]; exact hr⟩
  have hc : (vecCap M b).toNat ≠ 0 := fun h => by omega
  have hr' : lo ≤ (vecPtr M b).toNat ∧ (vecPtr M b).toNat + 40 * (vecCap M b).toNat ≤ hi := by
    unfold Fresh40 at hr; omega
  have hxn : x.toNat < (env.next M).toNat := by rcases hft with h | ⟨-, h, -⟩ <;> omega
  exact fkeep hf (.inl (by omega)) (.inl hxn) (fun e => by rw [e] at hxn; omega) fun h => by
    have := ho x h; omega

/-- **A `col` or `prod` into a frame slot `d`** while the `Flushes` is empty: the saved words and `FInv` kept, `d` a
    `Form` whose block was allocated by the call. -/
theorem cstep {m M M2 : MachineState} {top ret d : Word} {regs R' : Reg → Word}
    {f : LeanVM.Protocol.Verifier.Form} (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat)
    (hM : MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M)
    (hF : FInv env m (top + 18446744073709551448#64) (env.next m).toNat M)
    (hd : top.toNat - 120 ≤ d.toNat ∧ d.toNat + 24 ≤ top.toNat - 24) (hal : d.toNat % 8 = 0)
    (hf : env.Frame (top + 18446744073709551440#64) (Term.Out R' M) M M2) (r10 : R' .x10 = d)
    (e : FormIn (env.next M) (env.next M2) M2 d f) (a : TermAlT.FormAl M2 d) (hst : env.Static M2)
    (hc : M2.code = M.code) :
    MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M2 ∧
      FInv env m (top + 18446744073709551448#64) (env.next m).toNat M2 ∧ FormT env M2 d ∧
      Fresh40 M2 d (env.next M).toNat (env.next M2).toNat := by
  obtain ⟨M2', F2, G, -, -⟩ := pstep hW h16 hlim hM hF (.inl hd) hal hf r10 e a hst hc
  exact ⟨M2', F2, G, MemoryIfT.blk_of e⟩

/-- **A frame `Form` at `b` kept by a `col` or `prod` into another frame slot `d`.** -/
theorem ckeep {M M2 : MachineState} {top b d : Word} {R' : Reg → Word} {lo hi : Nat}
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000)
    (hf : env.Frame (top + 18446744073709551440#64) (Term.Out R' M) M M2) (r10 : R' .x10 = d)
    (hb : FormT env M b) (hr : Fresh40 M b lo hi) (hhi : hi ≤ (env.next M).toNat)
    (hbs : top.toNat - 176 ≤ b.toNat) (hds : top.toNat - 176 ≤ d.toNat)
    (hbd : b.toNat + 24 ≤ d.toNat ∨ d.toNat + 24 ≤ b.toNat) : FormT env M2 b ∧ Fresh40 M2 b lo hi := by
  have hlay := env.layout
  have hx := hf.2.1
  have hn := hf.1
  obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
  refine slot_keep hf hb hr (by omega) (by omega) fun x hx' => ?_
  unfold Term.Out InRange at hx'; rw [r10] at hx'; simp only [Layouts.Form.byteSize] at hx'
  have := hf.2.1
  constructor <;> omega

/-- **`add`'s precondition** at a call from `top - 176`: the result's slot `s`, `self` at `f` a `Form` whose block
    ends by `K`, `other` the `Form` at `o` whose block starts from `K`. -/
theorem apre {M : MachineState} {top s f o : Word} {R : Reg → Word} {lo K hi : Nat}
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000)
    (hs : top.toNat - 120 ≤ s.toNat ∧ s.toNat + 24 ≤ top.toNat - 24) (hsa : s.toNat % 8 = 0)
    (hf1 : top.toNat - 120 ≤ f.toNat ∧ f.toNat + 24 ≤ top.toNat - 24)
    (hsf : s.toNat + 24 ≤ f.toNat ∨ f.toNat + 24 ≤ s.toNat)
    (G : FormT env M f) (P : FormT env M o) (Rf : Fresh40 M f lo K) (Ro : Fresh40 M o K hi)
    (r2 : R .x2 = top + 18446744073709551440#64) (r10 : R .x10 = s) (r11 : R .x11 = f)
    (r12 : R .x12 = M.getMem (o + 8#64)) (r13 : R .x13 = M.getMem (o + 16#64)) : APre env R M := by
  obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
  have hlc := P.1.2.2
  unfold APre
  refine MemoryIfT.add_pre (sp := top + 18446744073709551440#64) (N := K) ⟨by omega, by omega⟩ hsa
    ⟨by omega, by omega⟩ ?_ G P ?_ ?_ r2 r10 r11 r12 r13
  · unfold PairT.Apart; omega
  · unfold Fresh40 at Rf; omega
  · unfold Fresh40 at Ro; omega

/-- **An `add` into the frame slot `s`** of `self` at the frame slot `f` while the `Flushes` is empty: the saved words
    and `FInv` kept, `s` a `Form` whose block is `self`'s, from `lo`, or allocated by the call; and every frame `Form`
    whose header the call does not write and whose block ends by `lo` kept. -/
theorem astep {m M M' : MachineState} {top ret s f : Word} {regs R r : Reg → Word} {lo : Nat}
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 176 ≤ top.toNat)
    (hM : MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M)
    (hF : FInv env m (top + 18446744073709551448#64) (env.next m).toNat M)
    (hs : top.toNat - 120 ≤ s.toNat ∧ s.toNat + 24 ≤ top.toNat - 24)
    (hf1 : top.toNat - 120 ≤ f.toNat ∧ f.toNat + 24 ≤ top.toNat - 24)
    (Rf : Fresh40 M f lo (env.next M).toNat) (hlo : (env.next m).toNat ≤ lo) (hloM : lo ≤ (env.next M).toNat)
    (hf : env.Frame (top + 18446744073709551440#64) (FormAddT.OutT R M) M M') (h : APost env R M r M')
    (r2 : R .x2 = top + 18446744073709551440#64) (r10 : R .x10 = s) (r11 : R .x11 = f)
    (hst : env.Static M') (hc : M'.code = M.code) :
    MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M' ∧
      FInv env m (top + 18446744073709551448#64) (env.next m).toNat M' ∧ FormT env M' s ∧
      Fresh40 M' s lo (env.next M').toNat ∧
      ∀ b lo' hi', FormT env M b → Fresh40 M b lo' hi' → hi' ≤ lo → top.toNat - 176 ≤ b.toNat →
        (b.toNat + 24 ≤ s.toNat ∨ s.toNat + 24 ≤ b.toNat) →
        (b.toNat + 24 ≤ f.toNat ∨ f.toNat + 24 ≤ b.toNat) → FormT env M' b ∧ Fresh40 M' b lo' hi' := by
  have hlay := env.layout
  have htl := hW.top_le
  have hx := hM.1.2.1
  have hn1 := hf.1
  have hx1 := hf.2.1
  have hFN := hF.2.2
  obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
  have ho : ∀ x : Word, FormAddT.OutT R M x → (top.toNat - 120 ≤ x.toNat ∧ x.toNat < top.toNat - 24) ∨
      (lo ≤ x.toNat ∧ x.toNat < (env.next M).toNat) := fun x hx' => by
    unfold FormAddT.OutT InRange at hx'
    rw [r10, r11] at hx'
    unfold Fresh40 at Rf
    rcases hx' with hx' | hx' | hx'
    · exact .inl (by omega)
    · exact .inl (by omega)
    · rcases Rf with h0 | ⟨h1, h2⟩
      · rw [h0] at hx'; omega
      · exact .inr (by omega)
  obtain ⟨G, B⟩ := MemoryIfT.add_res (lo := lo) h (by rw [r2]; exact hf) (by rw [r11]; exact Rf) (by omega) r10
  have kp : ∀ x : Word, ¬ (top.toNat - 120 ≤ x.toNat ∧ x.toNat < top.toNat - 24) →
      ¬ (lo ≤ x.toNat ∧ x.toNat < (env.next M).toNat) → (top.toNat - 176 ≤ x.toNat ∨ x.toNat < lo) →
      M'.getMem x = M.getMem x := fun x l1 l2 l3 =>
    fkeep hf (by rcases l3 with h | h <;> omega) (by rcases l3 with h | h <;> omega)
      (fun e => by rw [e] at l3; omega) fun h => by rcases ho x h with h' | h' <;> omega
  refine ⟨hM.call (K := 24) (Runtime.SavedT.slots_le) (by omega) (by omega) hf hc hst (fun x hx' => ?_)
    (fun x l1 l2 => kp x (by omega) (by omega) (.inl (by omega))),
    hF.keep (.inr ⟨by omega, by omega⟩) (by omega) hn1 (fun x l1 l2 => kp x (by omega) (by omega) (.inl (by omega)))
      (fun x l1 l2 => by omega), G, B, fun b lo' hi' hb hr hhi hbs hbd hbf => ?_⟩
  · rcases ho x hx' with h' | h'
    · exact Tactic.mw_stack ⟨by omega, by omega⟩
    · exact Tactic.mw_fresh ⟨by omega, by omega⟩
  · refine slot_keep hf hb hr (by omega) (by omega) fun x hx' => ?_
    unfold FormAddT.OutT InRange at hx'
    rw [r10, r11] at hx'
    rcases hx' with hx' | hx' | hx'
    · constructor <;> omega
    · constructor <;> omega
    · have hc : (vecCap M f).toNat ≠ 0 := fun h0 => by rw [h0] at hx'; omega
      unfold Fresh40 at Rf
      rcases Rf with h0 | ⟨h1, h2⟩
      · exact absurd h0 hc
      · constructor <;> omega

/-- **`state_derived`'s precondition** at `flushes_jump`'s call: the empty `Flushes`, `npc` at `top - 120`, `nfp` at
    `top - 72`. -/
theorem sd_pre {m M : MachineState} {top : Word} {R : Reg → Word} (hW : Windows env top m)
    (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 176 ≤ top.toNat)
    (hF : FInv env m (top + 18446744073709551448#64) (env.next m).toNat M)
    (G1 : FormT env M (top + 18446744073709551496#64)) (G2 : FormT env M (top + 18446744073709551544#64))
    (r2 : R .x2 = top + 18446744073709551440#64) (r10 : R .x10 = top + 18446744073709551448#64)
    (r11 : R .x11 = top + 18446744073709551496#64) (r12 : R .x12 = top + 18446744073709551544#64) :
    SDPre env R M := by
  have htl := hW.top_le
  obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
  obtain ⟨t120, -, -, -, -, -, t72, -⟩ := fnat (top := top) (by omega)
  have ta : ∀ g : Word, StateDerivedT.TermsApart M (top + 18446744073709551448#64) g := fun g x _ _ => by
    have e1 : ¬ (PairFormT.lo M (top + 18446744073709551448#64) ≤ x.toNat ∧
        x.toNat < PairFormT.hi M (top + 18446744073709551448#64)) := fun h => by
      have := hF.2.1 x (.inl h); omega
    have e2 : ¬ (PairFormT.lo M (top + 18446744073709551448#64 + 24#64) ≤ x.toNat ∧
        x.toNat < PairFormT.hi M (top + 18446744073709551448#64 + 24#64)) := fun h => by
      have := hF.2.1 x (.inr (.inl h)); omega
    unfold StateDerivedT.Off
    omega
  unfold SDPre StateDerivedT.PreT
  rw [r2, r10, r11, r12]
  exact ⟨hF.flushesT ⟨by omega, by omega⟩, by omega, hF.1, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, G1,
    G2, ta _, ta _⟩

/-- **Across `state_derived`**: its result grows only by fresh memory and by `npc`'s and `nfp`'s blocks, which lie
    above `NEXT` at the builder's entry, so the saved words are kept and `FInv`'s bound moves up to `NEXT` after it. -/
theorem sdstep {m M M1 : MachineState} {top ret : Word} {regs R' : Reg → Word}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 176 ≤ top.toNat)
    (hM : MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M)
    (hF : FInv env m (top + 18446744073709551448#64) (env.next m).toNat M)
    (G1 : FormT env M (top + 18446744073709551496#64))
    (B1 : Fresh40 M (top + 18446744073709551496#64) (env.next m).toNat (env.next M).toNat)
    (G2 : FormT env M (top + 18446744073709551544#64))
    (B2 : Fresh40 M (top + 18446744073709551544#64) (env.next m).toNat (env.next M).toNat)
    (hf : env.Frame (top + 18446744073709551440#64) (PairT.OutT R' M) M M1)
    (r10 : R' .x10 = top + 18446744073709551448#64) (hc : M1.code = M.code) (hst : env.Static M1)
    (hP : FlushesFormT env M1 (top + 18446744073709551448#64))
    (hg : ∀ x : Word, FFoot M1 (top + 18446744073709551448#64) x → FFoot M (top + 18446744073709551448#64) x ∨
      (env.next M).toNat ≤ x.toNat ∨ TermBlk M (top + 18446744073709551496#64) x ∨
      TermBlk M (top + 18446744073709551544#64) x) :
    MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M1 ∧
      FInv env m (top + 18446744073709551448#64) (env.next M1).toNat M1 := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
  have hN := hF.2.2.2
  have hn1 := hf.1
  have hx1 := hf.2.1
  have ho : ∀ a, PairT.OutT R' M a → top.toNat - 168 ≤ a.toNat ∧ a.toNat < top.toNat - 120 := fun a ha => by
    unfold PairT.OutT at ha
    rw [r10] at ha
    rcases ha with ha | ha
    · unfold InRange at ha; omega
    · have := hF.slot ha; omega
  have tb : ∀ (g : Word) x, FormT env M g → Fresh40 M g (env.next m).toNat (env.next M).toNat → TermBlk M g x →
      (env.next m).toNat ≤ x.toNat := fun g x hg hr ht => by
    have := hg.1.2.2
    unfold TermBlk at ht
    unfold Fresh40 at hr
    omega
  refine ⟨hM.call (K := 24) (Runtime.SavedT.slots_le) (by omega) (by omega) hf hc hst (fun a ha => ?_)
    (fun a l1 l2 => ?_), hF.step' hP (fun x hx => ?_) hn1⟩
  · have := ho a ha; exact Tactic.mw_stack ⟨by omega, by omega⟩
  · exact fkeep hf (.inr (by omega)) (.inr (by omega)) (fun e => by rw [e] at l1; omega) fun h => by
      have := ho a h; omega
  · rcases hg x hx with h | h | h | h
    · exact .inl h
    · exact .inr (by omega)
    · exact .inr (tb _ x G1 B1 h)
    · exact .inr (tb _ x G2 B2 h)

end Rv64mc.Proof.Layout.FlushesJumpPartsT
