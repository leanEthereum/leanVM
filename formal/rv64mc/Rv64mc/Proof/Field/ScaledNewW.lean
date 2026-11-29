/-
  Rv64mc.Proof.Field.ScaledNewW

  `Scaled::new(r)` (function 96) computes `Model.scaledNew` (`FnT`): from `ScaledNewT`'s precondition it ends with
  `ScaledNewT.PostT` and the partial contract's postcondition `Spec.Field.Scaled.NewPost` (the slot a vector of
  `Model.scaledNew (a1, a2)`, its buffer fresh), writing at most the slot, or the run ends with `a0 = 2`; and so its
  windowed partial contract (`specW`, by `holds_abort_code`).

  `ScaledNewT`'s cuts are kept, each invariant its first conjunct (`Inner`, `Middle`, `chunkW`, `finW`, `total_raw`):
  `from_elem` gives the buffer zeroed (`FromElemEW`), which is the run with nothing filled (`tab_init`); each window's
  sixteen straight entries, then its two inner loops, fill it entry by entry as `Model.scaledNew` does (`Vals.Tab`);
  the chunks' loop takes the monomial times `y` from the frame (`Vals.Mono`, `ytimes`); the filled run is
  `Model.scaledNew` (`tab_final`).

  ## Main definitions

  * `PostW`, `FnT`, `specW`

  ## Main results

  * `chunkW`, `finW`, `total_raw`, `total`, `ofT`
-/

import Rv64mc.Proof.Field.ScaledNewW.Middle
import Rv64mc.Proof.Runtime.FromElemEW
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Field.ScaledNewW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Model Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT)
open Rv64mc.Proof.Whir.VecWordT (vecT_stores)
open Rv64mc.Proof.Field.ScaledNewT (PreT PostT Frm Hdr Base CInv FinInv chunk_stores hdr call_mem slot_off)
open Rv64mc.Gen.Verifier.Field.Scaled.New (Link tmpl d_c8_a4f5b9af_words)

/-- The postcondition: `ScaledNewT.PostT` and the partial contract's. -/
def PostW (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ Spec.Field.Scaled.NewPost env regs m r' m'

/-- **`Scaled::new`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostW env) Spec.Field.Scaled.NewOut (Stop := AbortStop)

/-- **`Scaled::new`'s windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsW env p i need (PreT env) (PostW env) Spec.Field.Scaled.NewOut

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  h.holds_abort_code

/-- `NewPost`, sealed so that the executor keeps it as one goal. -/
@[irreducible] def PostS (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  Spec.Field.Scaled.NewPost env regs m r' m'

theorem postS {env : Env} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word} {m' : MachineState} :
    PostS env regs m r' m' ↔ Spec.Field.Scaled.NewPost env regs m r' m' := by
  unfold PostS; rfl

/-- `PostW` with its values sealed. -/
def PostQ (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ PostS env regs m r' m'

/-- **The run kept by the header's stores** into the slot (`a`, a caller's, apart from the buffer). -/
theorem elist_hdr3 {env : Env} {m M : MachineState} {top a c q l : Word} {es : List Limbs}
    (ho : env.Owned m top a 24) (hlim : env.stackLimit.toNat ≤ top.toNat) (hfr : (env.next m).toNat ≤ q.toNat)
    (hq : q.toNat + 16 * es.length ≤ env.heapEnd.toNat) (hA : EListAt M q es) :
    EListAt (((M.setMem a c).setMem (a + 8#64) q).setMem (a + 16#64) l) q es := by
  have hlay := env.layout
  have h2 := ho.2
  have e8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (by omega)
  refine hA.keep fun b hb => ?_
  unfold InRange at hb
  simp only [Layouts.E.byteSize] at hb
  have hap : ∀ x : Word, x.toNat = a.toNat ∨ x.toNat = a.toNat + 8 ∨ x.toNat = a.toNat + 16 → x ≠ b := by
    intro x hx
    refine Tactic.ne_of_toNat ?_
    rcases ho.1 with h3 | h3 <;> omega
  rw [MachineState.getMem_setMem_ne (hap _ (by omega)).symm, MachineState.getMem_setMem_ne (hap _ (by omega)).symm,
    MachineState.getMem_setMem_ne (hap _ (by omega)).symm]

/-- **The partial postcondition from the filled run**: the header's three stores into the slot make it a vector of
    `Model.scaledNew r`, its buffer fresh. -/
theorem post_new {env : Env} {m M : MachineState} {top a c q : Word} {r : Limbs} (hw : InWin env a 24)
    (ho : env.Owned m top a 24) (hlim : env.stackLimit.toNat ≤ top.toNat) (hT : Tab r q 1408 M)
    (hcp : 1408 ≤ c.toNat) (hc63 : c.toNat * 16 < 2 ^ 63) (hq0 : (env.next m).toNat ≤ q.toNat)
    (hq1 : q.toNat + 16 * c.toNat ≤ (env.next M).toNat)
    (hnM : (env.next M).toNat ≤ env.heapEnd.toNat) :
    ∃ ptr cap, VecAt EListAt (((M.setMem a c).setMem (a + 8#64) q).setMem (a + 16#64) 1408#64) a ptr cap
        (scaledNew r) ∧
      env.Fresh m (((M.setMem a c).setMem (a + 8#64) q).setMem (a + 16#64) 1408#64) ptr
        (Layouts.E.byteSize * cap) := by
  have hlay := env.layout
  have hlt := hw.lt
  have e8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (by omega)
  have n1 : a ≠ a + 16#64 := Tactic.ne_of_toNat (by rw [e16]; omega)
  have n2 : a ≠ a + 8#64 := Tactic.ne_of_toNat (by rw [e8]; omega)
  have hna : ∀ x : Word, x.toNat = a.toNat ∨ x.toNat = a.toNat + 8 ∨ x.toNat = a.toNat + 16 → x ≠ env.nextAddr :=
    fun x hx => hw.ne_next (by omega) (by omega)
  have hn : env.next (((M.setMem a c).setMem (a + 8#64) q).setMem (a + 16#64) 1408#64) = env.next M := by
    rw [Tactic.next_setMem (hna _ (by omega)), Tactic.next_setMem (hna _ (by omega)),
      Tactic.next_setMem (hna _ (by omega))]
  have hl := (scaledNew_getD r).1
  refine ⟨q, c.toNat, ⟨Runtime.FromElemOptW.vecPtr_hdr (by omega), ?_, ?_, by rw [hl]; exact hcp, by omega, ?_⟩, ?_⟩
  · simp only [vecCap, Layouts.Vec.cap]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, MachineState.getMem_setMem_ne n1,
      MachineState.getMem_setMem_ne n2, MachineState.getMem_setMem_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · simp only [vecLen, Layouts.Vec.len]
    rw [show BitVec.ofNat 64 16 = 16#64 from rfl, MachineState.getMem_setMem_eq, hl]
  · exact elist_hdr3 ho hlim hq0 (by rw [hl]; omega) (tab_final hT (by omega))
  · exact ⟨hq0, by rw [hn]; simp only [Layouts.E.byteSize]; omega⟩

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **The chunks' loop with values**, from its head: the chunk's frame words stored (its monomial among them), then
    the blocks' loop; one chunk fewer left after each. -/
theorem chunkW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 176 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) {cp q : Word} {r : Limbs}
    (hm : ∀ c, (∀ R M, 2 ≤ c → CInvW env ret top regs m cp q r (c - 1) R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) →
      ∀ k R M, BaseW env ret top regs m cp q r c k R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 88, ret, top⟩ :: rest, R, M⟩) :
    ∀ c R M, CInvW env ret top regs m cp q r c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (CInvW env ret top regs m cp q r) fun c R M hIW ih => ?_
  obtain ⟨hI, hT, h9, h12⟩ := hIW
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hlay := env.layout
  obtain ⟨-, -, -, -, h11, h17, hc1, hc2, w, hF⟩ := id hI
  obtain ⟨⟨-, -, -, -, -, hcp1, hcp2, hp1, hp2, hpn, hpm⟩, hM, -⟩ := id hF
  have hcd : M.code = m.code := hF.2.1.2.1
  have hhe := hW.heapEnd_le
  have hnM := hM.1.2.1
  have hX : True → _ := fun _ => hT
  clear hT
  rv_introT hI
  rv_symT hp stop [88] with [hlim]
  refine hm c (fun R' M' _ h => ih (c - 1) R' M' (Nat.sub_lt hc1 Nat.one_pos) h) 11 _ _
    ⟨⟨rfl, rfl, rfl, rfl, h11, ?_, ?_, hc1, hc2, by omega, Nat.le_refl _, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [Tactic.rf]; rfl
  · simp only [Tactic.rf]; omega
  · have := chunk_stores (x := R .x17) (v1 := R .x12) (v2 := R .x9) hlim hF
    simp only [Tactic.rf]
    rw [h17] at this
    exact this
  · rw [show bs c 11 = (2 - c) * 704 by unfold bs; omega]
    refine tab_setMem (tab_setMem (tab_setMem (hX trivial) ?_) ?_) ?_ <;> tn
  · refine ⟨by rw [MachineState.getMem_setMem_eq, h9], ?_⟩
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)), MachineState.getMem_setMem_eq,
      h12]
  · simp only [Tactic.rf]; rw [h9]
  · simp only [Tactic.rf]; rw [h12]

set_option rv_sym.heap true in
/-- **The exit with values**: the header copied into the slot, which then holds `Model.scaledNew r`, the epilogue,
    the return. -/
theorem finW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 176 ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostQ env) Spec.Field.Scaled.NewOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0)
    (hoS : env.Owned m top (regs .x10) 24) {cp q : Word} :
    ∀ R M, FinInvW env ret top regs m cp q (regs .x11, regs .x12) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 400, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hinv, hT⟩
  obtain ⟨-, w, ⟨h168, -, h128, h120, h112, hcp1, hcp2, hp1, hp2, hpn, hpm⟩, ⟨hF, hcd, hst, s1, s2, s3, s4, s5, s6, s7,
    s8, s9, s10, s11, s12, s13, -⟩, -⟩ := id hinv
  have hlS := hwS.lt
  have hlay := env.layout
  have hnM := hF.1
  have hhe := hW.heapEnd_le
  have hX : True → _ := fun _ => post_new (r := (regs .x11, regs .x12)) hwS hoS (by omega) hT hcp1 hcp2 hpm hpn hF.2.1
  clear hT
  obtain ⟨ho1, -⟩ := hoS
  rv_introT hinv
  rv_symT hp with [(by omega : env.stackLimit.toNat + 176 ≤ top.toNat), h168]
  all_goals simp only [h168]
  all_goals try rv_closeT
  · have o : ∀ k : Nat, k < 24 → Spec.Field.Scaled.NewOut regs m (regs .x10 + BitVec.ofNat 64 k) := fun k hk =>
      ⟨by rw [toNat_add_ofNat (by omega)]; omega,
        by rw [toNat_add_ofNat (by omega)]; simp only [Layouts.Vec.byteSize]; omega⟩
    exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF (by simpa using o 0 (by omega))
      (hwS.ne_next (Nat.le_refl _) (by omega))) (o 8 (by omega)) (hwS.ne_next_add (o := 8) (by omega)))
      (o 16 (by omega)) (hwS.ne_next_add (o := 16) (by omega))
  all_goals
    have hB : BufT env M (M.getMem (top + 18446744073709551488#64)) (M.getMem (top + 18446744073709551496#64)) 16 :=
      .inr ⟨by rw [h120]; omega, by unfold Env.Live; rw [h128, h120]; omega, by rw [h120]; exact hp2⟩
    have hc : (M.getMem (top + 18446744073709551488#64)).toNat * 16 < 2 ^ 63 := by rw [h128]; exact hcp2
    have hl : (M.getMem (top + 18446744073709551504#64)).toNat ≤ (M.getMem (top + 18446744073709551488#64)).toNat := by
      rw [h112, h128]; simp only [BitVec.toNat_ofNat]; omega
  · exact (vecT_stores hwS haS hB hc hl).1.2.1.2.2.1
  · exact (vecT_stores hwS haS hB hc hl).1.2.1.2.2.2
  · rw [postS]
    unfold Spec.Field.Scaled.NewPost
    rw [h128, h120, h112]
    exact hX trivial

set_option rv_sym.heap true in
/-- The steps, over `PreT`, to `PostQ`: the tables allocated zeroed (`from_elem`), the chunks, the exit. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hd : DataRef.InData env [(L.d_c8_a4f5b9af, d_c8_a4f5b9af_words)])
    {need needF : Nat} (hnF : 176 + needF ≤ need) (hfe : Runtime.FromElemEW.FnT env p L.fromElemGlobal.idx needF) :
    HoldsT env p i need (PreT env) (PostQ env) Spec.Field.Scaled.NewOut (Stop := AbortStop) := by
  have hfe' : HoldsT env p L.fromElemGlobal.idx needF (Runtime.FromElemT.FromElemPreT env)
      (Runtime.FromElemEW.PostQ env) SretVecOut (Stop := AbortStop) :=
    Isa.TContract.mono hfe (fun _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ ⟨⟨h1, h2, h3, hc, hs⟩, h5⟩ => ⟨⟨h1, h2, h3, hc, Runtime.FromElemEW.postS.mpr hs⟩, h5⟩)
      fun _ _ _ _ _ _ _ h => h
  clear hfe
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 176 ≤ top.toNat)]
  have hW := hpre_11
  have hfin := fun cp q => finW env p i L hp (by omega : 176 ≤ need) hk hpre_3 hpre_10 hpre_11 hpre_6 hpre_7
    (hpre_2 ▸ ⟨hpre_8, hpre_9⟩) (cp := cp) (q := q)
  have hch := fun cp q => chunkW env p i L hp hpre_3 (by omega) hpre_10 hpre_11 (cp := cp) (q := q)
    (r := (regs .x11, regs .x12)) fun c hc => middleW env p i L hp hpre_3 (by omega) hpre_10 hpre_11 fun k hk =>
      inner1W env p i L hp hpre_3 (by omega) hpre_10 hpre_11
        (inner2W env p i L hp hpre_3 (by omega) hpre_10 hpre_11 (hfin cp q) hc hk)
  clear hfin
  rv_symT hp stop [78, 400] with [hL, (by omega : env.stackLimit.toNat + 176 ≤ top.toNat)] using [hfe']
  all_goals
    have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
    have hlay := env.layout
    obtain ⟨bc, bp, -, -, bL⟩ := hdr top m1
    have h112 : m1.getMem (top + 18446744073709551504#64) = 1408#64 := by rw [← bL]; exact hret1_22
  -- never fewer than `704` entries
  · rw [h112] at hc
    exact absurd hc (by decide : ¬ (1408#64 < 704#64))
  all_goals
    have hD0 := hW.data_ok _ (hd _ (List.mem_singleton_self _) 0 Nat.zero_lt_one)
    simp only [Nat.mul_zero, BitVec.add_zero] at hD0
  · exact hD0.1
  · exact hD0.2
  · have hDv : m1.getMem (L.d_c8_a4f5b9af.hi + L.d_c8_a4f5b9af.lo) = 0x2e8ba2e8ba2e8ba3#64 := by
      simpa [d_c8_a4f5b9af_words] using (hd.words (List.mem_singleton_self _)).get0 hret1_15 Nat.zero_lt_one
    have hend : (BinOp.mulhu.eval 1408#64 0x2e8ba2e8ba2e8ba3#64 >>> 7 * 11264#64 : Word) = 22528#64 := by decide
    have hM0 := (call_mem (m := m) (regs := regs) (ret := ret) hlim
        (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT)
        hret1_14 (fun a ha => by
          simp only [SretVecOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha
          exact ha) keep1_1 hret1_25 hret1_15)
    obtain ⟨hM1, hn0, rd1⟩ := hM0
    obtain ⟨-, -, bC, bP, -⟩ := hdr top m1
    have hhe := hW.heapEnd_le
    have hn1 := hret1_14.1
    have hn1' := hret1_14.2.1
    have h19 := hret1_19
    rw [bc, bp] at h19
    have h20 := hret1_20
    rw [bc] at h20
    have h21 := hret1_21
    rw [bL, bC, h112] at h21
    simp only [BitVec.toNat_ofNat] at h21
    obtain ⟨hq0, hqL, hq8⟩ := h19.resolve_left (by omega)
    unfold Env.Live at hqL
    obtain ⟨hf1, -⟩ := hret1_23.resolve_left (by decide)
    rw [bP] at hf1
    have hE := Runtime.FromElemEW.postS.mp hret1_24
    unfold Runtime.FromElemEW.Post at hE
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hE
    rw [bP, show (1408#64 : Word).toNat = 1408 from rfl] at hE
    have e160 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hns : ∀ v, env.next (m1.setMem (top + 18446744073709551456#64) v) = env.next m1 := fun _ =>
      Tactic.next_setMem (Tactic.next_ne_of_stack (by omega))
    have h168 : m1.getMem (top + 18446744073709551448#64) = regs .x10 := by
      rw [rd1 _ (slot_off (by omega)).1 (slot_off (by omega)).2]
      exact MachineState.getMem_setMem_eq
    refine hch (m1.getMem (top + 18446744073709551488#64)) (m1.getMem (top + 18446744073709551496#64)) 2 _ _
      ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_, by omega, Nat.le_refl _, _, ⟨?_, ?_, ?_, ?_, ?_, by omega, h20, hq0, hq8, ?_,
        by omega⟩, (hM1.slot ScaledNewT.slots (F := 176) hlim (by omega) (by omega)).1, rfl⟩, ?_, ?_, ?_⟩
    · simp only [Tactic.rf]; omega
    · simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)]
    · rv_closeT
    · rw [MachineState.getMem_setMem_eq, h112, hDv, hend, toNat_add_ofNat (by omega)]
    · rv_closeT
    · rv_closeT
    · rv_closeT
    · rw [hns]; omega
    · exact tab_setMem (tab_init hE) (by omega)
    · simp only [Tactic.rf]; rfl
    · simp only [Tactic.rf]; rfl

/-- **`Scaled::new` computes `Model.scaledNew`**, or ends the run with `a0 = 2`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd : DataRef.InData env [(L.d_c8_a4f5b9af, d_c8_a4f5b9af_words)])
    {need needF : Nat} (hnF : 176 + needF ≤ need) (hfe : Runtime.FromElemEW.FnT env p L.fromElemGlobal.idx needF) :
    FnT env p i need :=
  Isa.TContract.mono (total_raw env p i L hp hL hd hnF hfe) (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨h1, h2, h3, hc, hs⟩, h5⟩ => ⟨⟨h1, h2, h3, hc, postS.mp hs⟩, h5⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Field.ScaledNewW

/-- info: 'Rv64mc.Proof.Field.ScaledNewW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Field.ScaledNewW.total
