/-
  Rv64mc.Proof.Layout.BuildLayoutB.OuterA

  `build_layout`'s outer loop with no abort from its head (label 212) through the two `extend_trusted` calls of table
  `k` (labels 241, 256): `BuildLayoutT.pa_ok`, `pb_ok` over `extend_trusted`'s no-abort contract
  (`ExtendTrustedB.PreB` to `ExtendTrustedBParts.PostKB` with its heap use), sealed at these calls (`et_sealedB`:
  `EtPreB` to `EtPostB`). `EtPreB` is `EtPre` with the tables' values (`TMod`) and the heap's state (`XS`) at the
  call, the target `push` or `pull` with its source and its budget; from it `etB_pre` derives `Captured` (the
  captures on the stack and in the tables' buffer) and `Fits` (`extend_trusted`'s charge at most `rsvK k` plus the
  table's `pushC` or `pullC`, `et_le` with `tab_src`). `EtPostB` is `SF` and `XS` after the call (`etB_post`):
  `NEXT` grown by at most that charge, the target's capacity at most `capB (k + 1)` (`capStep_capB`), its length the
  Model's prefix past table `k`, the other two headers kept (`hdr_keptB`).

  ## Main definitions

  * `EtPreB`, `EtPostB`

  ## Main results

  * `hdr_keptB`, `cnt_v`, `et_core`, `etB_pre`, `etB_post`, `et_sealedB`, `etpreB_mk`, `etpostB_P`, `etpostB_Q`,
    `pa_okB`, `pb_okB`
-/

import Rv64mc.Proof.Layout.BuildLayoutInvB

namespace Rv64mc.Proof.Layout.BuildLayoutB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)
open Rv64mc.Proof.Layout.BuildLayoutT Rv64mc.Proof.Layout.BuildLayoutInvB Rv64mc.Proof.Layout.BuildLayoutBudB
open Rv64mc.Proof.Layout.ExtendTrustedBParts (etBudget PostKB srcsB)
open Rv64mc.Proof.Layout.ExtendTrustedT (bufHi)

variable {env : Env}

/-- `extend_trusted`'s arguments at `build_layout`'s calls with no abort, sealed: `EtPre`, the tables' values, the
    heap's state `XS` at `N1 + A`, and the target `t` (`push` or `pull`) with its source, its capacity at most
    `capB k`, its length the Model's prefix before table `k` and its charge within `outerB 6`. -/
@[irreducible] def EtPreB (env : Env) (top ret : Word) (regs : Reg → Word) (m MT : MachineState)
    (B hc hp hl : Word) (k : Nat) (t v : Word) (N1 A cP cQ cC lP lQ lC : Nat) (r : Reg → Word)
    (M : MachineState) : Prop :=
  EtPre env top ret regs m MT B hc hp hl k t v r M ∧ TMod env MT B ∧ N1 + outerB 6 ≤ env.heapEnd.toNat ∧
    XS env top (N1 + A) cP cQ cC lP lQ lC M ∧
    ((t = hP top ∧ v = B + BitVec.ofNat 64 (80 * k + 24) ∧ A + (rsvK k + pushC.getD k 0) ≤ outerB 6 ∧
        cP = capB k ∧ lP = pre pushL k) ∨
      (t = hQ top ∧ v = B + BitVec.ofNat 64 (80 * k + 24) + 24#64 ∧ A + (rsvK k + pullC.getD k 0) ≤ outerB 6 ∧
        cQ = capB k ∧ lQ = pre pullL k))

/-- After `extend_trusted` with no abort, sealed: `SF`, and `XS` with the target's capacity and length past table
    `k`, `NEXT` past its charge. -/
@[irreducible] def EtPostB (env : Env) (top ret : Word) (regs : Reg → Word) (m MT : MachineState)
    (B hc hp hl : Word) (k : Nat) (t : Word) (N1 A cP cQ cC lP lQ lC : Nat) (_r : Reg → Word) (_M : MachineState)
    (_r' : Reg → Word) (m' : MachineState) : Prop :=
  SF env top ret regs m MT B hc hp hl m' ∧
    (t = hP top → XS env top (N1 + (A + (rsvK k + pushC.getD k 0))) (capB (k + 1)) cQ cC (pre pushL (k + 1)) lQ lC
      m') ∧
    (t = hQ top → XS env top (N1 + (A + (rsvK k + pullC.getD k 0))) cP (capB (k + 1)) cC lP (pre pullL (k + 1)) lC
      m')

/-- **A word pair `extend_trusted` on `t` keeps**: a header's capacity and length words on the stack apart from
    `t`'s header (its buffer is below `NEXT` or empty). -/
theorem hdr_keptB {M X : MachineState} {r : Reg → Word} {t o : Word}
    (hsl : env.stackLimit.toNat ≤ (r .x2).toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (r10 : r .x10 = t)
    (hbt : (vecCap M t).toNat = 0 ∨ bufHi M t ≤ (env.next M).toNat)
    (hF : env.Frame (r .x2) (ExtendTrustedT.OutT r M) M X) (h1 : (r .x2).toNat ≤ o.toNat)
    (h2 : o.toNat + 24 < 2 ^ 64) (hd : t.toNat + 24 ≤ o.toNat ∨ o.toNat + 24 ≤ t.toNat) :
    X.getMem o = M.getMem o ∧ X.getMem (o + 16#64) = M.getMem (o + 16#64) := by
  have hlay := env.layout
  have e : (o + 16#64).toNat = o.toNat + 16 := toNat_add_ofNat (by omega)
  have g : ∀ a : Word, o.toNat ≤ a.toNat → a.toNat < o.toNat + 24 → X.getMem a = M.getMem a := fun a ha1 ha2 =>
    hF.getMem_above hsl (by omega) fun ho => by
      rcases et_out r10 hbt ho with h | ⟨h, -⟩ <;> omega
  exact ⟨g o (Nat.le_refl _) (by omega), g _ (by omega) (by omega)⟩

/-- `extend_trusted`'s count at `build_layout`'s calls: the source's length. -/
theorem cnt_v {M MT : MachineState} {top ret : Word} {regs r : Reg → Word} {m : MachineState}
    {B hc hp hl v : Word} {k : Nat} (hS : SF env top ret regs m MT B hc hp hl M) (hk : k < 6)
    (hv : v = B + BitVec.ofNat 64 (80 * k + 24) ∨ v = B + BitVec.ofNat 64 (80 * k + 24) + 24#64)
    (r11 : r .x11 = top + 18446744073709551288#64)
    (i0 : M.getMem (top + 18446744073709551288#64) = vecPtr M v)
    (i8 : M.getMem (top + 18446744073709551296#64) = vecPtr M v + BitVec.ofNat 64 (24 * (vecLen M v).toNat)) :
    ExtendTrustedT.cnt r M = (vecLen M v).toNat := by
  obtain ⟨-, -, -, -, ⟨hTs, hTw, hTa, hTn, hTm, hTk⟩, -⟩ := hS
  obtain ⟨-, sb, -⟩ := src_ok hTs hk hTw hTa hTn hTm hTk hv
  have hsl : (vecPtr M v).toNat + 24 * (vecLen M v).toNat < 2 ^ 64 := by
    rcases sb with h0 | ⟨-, h2⟩
    · rw [h0]; have := (vecPtr M v).isLt; omega
    · have := (env.next MT).isLt; omega
  have ee : (vecPtr M v + BitVec.ofNat 64 (24 * (vecLen M v).toNat)).toNat =
      (vecPtr M v).toNat + 24 * (vecLen M v).toNat := toNat_add_ofNat hsl
  have e8 : top + 18446744073709551288#64 + 8#64 = top + 18446744073709551296#64 := by rw [BitVec.add_assoc]; rfl
  unfold ExtendTrustedT.cnt; rw [r11, e8, i0, i8, ee]; omega

/-- **`extend_trusted`'s charge at table `k`** on a target of capacity at most `capB k` and length at most `pre Ls k`,
    its source the table's (`S` its clones, `Ls[k]` its length). -/
theorem et_core {M : MachineState} {top : Word} {r : Reg → Word} {t v : Word} {k S : Nat} {Ls : List Nat}
    (r10 : r .x10 = t) (r11 : r .x11 = top + 18446744073709551288#64)
    (i0 : M.getMem (top + 18446744073709551288#64) = vecPtr M v)
    (hcnt : ExtendTrustedT.cnt r M = (vecLen M v).toNat) (hs : srcsB M (vecPtr M v) (vecLen M v).toNat = S)
    (hl : (vecLen M v).toNat = Ls.getD k 0) (hlt : (vecLen M t).toNat ≤ pre Ls k)
    (hct : (vecCap M t).toNat ≤ capB k) (h56 : pre Ls (k + 1) ≤ 56) :
    (vecCap M (r .x10)).toNat ≤ capB k ∧
      (vecLen M (r .x10)).toNat + ExtendTrustedT.cnt r M ≤ pre Ls (k + 1) ∧ etBudget r M ≤ rsvK k + S := by
  have hp := pre_succ Ls k
  have hl' : (vecLen M (r .x10)).toNat + ExtendTrustedT.cnt r M ≤ pre Ls (k + 1) := by
    rw [r10, hcnt, hl]; omega
  refine ⟨by rw [r10]; exact hct, hl', et_le (by rw [r10]; exact hct) (by omega) ?_⟩
  rw [r11, i0, hcnt, hs]

theorem hP_ne_hQ {top : Word} (h : 456 ≤ top.toNat) : hP top ≠ hQ top := fun e => by
  have e1 : (hP top).toNat = top.toNat - 456 := top_sub rfl h
  have e2 : (hQ top).toNat = top.toNat - 432 := top_sub rfl (by omega)
  have := congrArg BitVec.toNat e
  omega

/-- **`extend_trusted`'s no-abort precondition from `EtPreB`**: `PreT` (`et_pre`), `Captured`, `Fits`. -/
theorem etB_pre {M MT : MachineState} {top ret : Word} {regs r : Reg → Word} {m : MachineState}
    {B hc hp hl t v : Word} {k N1 A cP cQ cC lP lQ lC : Nat} (hlim : env.stackLimit.toNat + 544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (h16 : top.toNat % 16 = 0)
    (h : EtPreB env top ret regs m MT B hc hp hl k t v N1 A cP cQ cC lP lQ lC r M) :
    ExtendTrustedB.PreB env r M := by
  unfold EtPreB at h
  obtain ⟨hE, hTM, hroom, hX, hbr⟩ := h
  unfold EtPre at hE
  obtain ⟨r2, r10, r11, hS, -, hk, ht, hv, i0, i8, i16, i24, i32⟩ := hE
  have hpre := et_pre hlim htop h16 hS hk ht hv rfl r10 r11 i0 i8 i16 i24 i32 r2
  have hcnt := cnt_v hS hk hv r11 i0 i8
  have hlay := env.layout
  obtain ⟨-, hTw, -, hTn, hTm, -⟩ := hS.2.2.2.2.1
  have hBl := hTw.lt
  have hTF := hS.2.2.2.2.1
  refine ⟨hpre, ?_, ?_⟩
  · have e16 : top + 18446744073709551288#64 + 16#64 = top + 18446744073709551304#64 := by
      rw [BitVec.add_assoc]; rfl
    have e24 : top + 18446744073709551288#64 + 24#64 = top + 18446744073709551312#64 := by
      rw [BitVec.add_assoc]; rfl
    have e32 : top + 18446744073709551288#64 + 32#64 = top + 18446744073709551320#64 := by
      rw [BitVec.add_assoc]; rfl
    have q1 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := top_sub rfl (by omega)
    have q2 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := top_sub rfl (by omega)
    have eT : (B + BitVec.ofNat 64 (80 * k) + 0x48#64).toNat = B.toNat + 80 * k + 72 := by
      rw [show (0x48#64 : Word) = 72#64 from rfl, toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega),
        toNat_add_ofNat (by omega)]
    unfold ExtendTrustedB.Captured
    rw [r11, e16, e24, e32, i16, i24, i32]
    exact ⟨Placed.of_stack (by rw [q1]; omega), Placed.of_stack (by rw [q2]; omega), .inl (by rw [eT]; omega)⟩
  · have hk56 := pre_le k hk
    unfold Fits
    rcases hbr with ⟨rfl, rfl, hb, rfl, rfl⟩ | ⟨rfl, rfl, hb, rfl, rfl⟩
    · obtain ⟨⟨hs, hl⟩, -⟩ := tab_src hk hTF hTM
      obtain ⟨-, -, he⟩ := et_core r10 r11 i0 hcnt hs hl hX.2.2.2.2.1 hX.2.1 (Nat.le_trans hk56.1 (by decide))
      exact (Nat.add_le_add_left he _).trans (fitsX hX.1 hb hroom)
    · obtain ⟨-, hs, hl⟩ := tab_src hk hTF hTM
      obtain ⟨-, -, he⟩ := et_core r10 r11 i0 hcnt hs hl hX.2.2.2.2.2.1 hX.2.2.1 (Nat.le_trans hk56.2.1 (by decide))
      exact (Nat.add_le_add_left he _).trans (fitsX hX.1 hb hroom)

/-- **`EtPostB` after `extend_trusted`**: `SF` (`et_post`) and `XS` past the call. -/
theorem etB_post {M X MT : MachineState} {top ret : Word} {regs r r' : Reg → Word} {m : MachineState}
    {B hc hp hl t v : Word} {k N1 A cP cQ cC lP lQ lC : Nat} (hlim : env.stackLimit.toNat + 544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (h : EtPreB env top ret regs m MT B hc hp hl k t v N1 A cP cQ cC lP lQ lC r M)
    (hF : env.Frame (r .x2) (ExtendTrustedT.OutT r M) M X) (hcd : X.code = M.code) (hst : env.Static X)
    (hPo : PostKB env r M r' X) (hN : (env.next X).toNat ≤ (env.next M).toNat + etBudget r M) :
    EtPostB env top ret regs m MT B hc hp hl k t N1 A cP cQ cC lP lQ lC r M r' X := by
  unfold EtPreB at h
  obtain ⟨hE, hTM, -, hX, hbr⟩ := h
  unfold EtPre at hE
  obtain ⟨r2, r10, r11, hS, hnm, hk, ht, hv, i0, i8, -⟩ := hE
  have hcnt := cnt_v hS hk hv r11 i0 i8
  have hSF := et_post hlim htop hS hnm ht r2 r10 hF hcd hst hPo.1
  have hlay := env.layout
  have hnx := hS.1.1.2.1
  have hTF := hS.2.2.2.2.1
  have hk56 := pre_le k hk
  have hs2 : (r .x2).toNat = top.toNat - 544 := by rw [r2]; exact top_sub rfl (by omega)
  have hsl : env.stackLimit.toNat ≤ (r .x2).toNat := by rw [hs2]; omega
  have qP : (hP top).toNat = top.toNat - 456 := top_sub rfl (by omega)
  have qQ : (hQ top).toNat = top.toNat - 432 := top_sub rfl (by omega)
  have qC : (hC top).toNat = top.toNat - 408 := top_sub rfl (by omega)
  have hlen := hPo.1.1.2.1
  have hcap := hPo.2
  obtain ⟨-, -, -, -, -, vP, vQ, -⟩ := hS
  have hbt : ∀ {o : Word}, VI env (env.next MT).toNat M (hP top) (hQ top) (hC top) o (vecLen M o).toNat →
      (vecCap M o).toNat = 0 ∨ bufHi M o ≤ (env.next M).toNat := fun hv => by
    rcases hv.buf with h | ⟨-, h, -⟩ <;> [exact .inl h; exact .inr h]
  unfold EtPostB
  refine ⟨hSF, fun e => ?_, fun e => ?_⟩
  · rcases hbr with ⟨-, rfl, hb, rfl, rfl⟩ | ⟨e', -⟩
    · subst e
      obtain ⟨⟨hs, hl⟩, -⟩ := tab_src hk hTF hTM
      obtain ⟨hc0, hl0, he⟩ := et_core r10 r11 i0 hcnt hs hl hX.2.2.2.2.1 hX.2.1 (Nat.le_trans hk56.1 (by decide))
      have kQ := hdr_keptB (o := hQ top) hsl hnx r10 (hbt vP) hF (by omega) (by omega) (by omega)
      have kC := hdr_keptB (o := hC top) hsl hnx r10 (hbt vP) hF (by omega) (by omega) (by omega)
      obtain ⟨x1, -, x3, x4, -, x6, x7⟩ := hX
      refine ⟨nextX hN he x1, ?_, by rw [vecCap_eq, kQ.1, ← vecCap_eq]; exact x3,
        by rw [vecCap_eq, kC.1, ← vecCap_eq]; exact x4, ?_, by rw [vecLen_eq, kQ.2, ← vecLen_eq]; exact x6,
        by rw [vecLen_eq, kC.2, ← vecLen_eq]; exact x7⟩
      · rw [← r10]; exact CloneFormsBudB.capStep_capB hcap hc0 (by omega)
      · rw [← r10, hlen]; exact hl0
    · exact absurd (e'.symm.trans e) (hP_ne_hQ (by omega)).symm
  · rcases hbr with ⟨e', -⟩ | ⟨-, rfl, hb, rfl, rfl⟩
    · exact absurd (e'.symm.trans e) (hP_ne_hQ (by omega))
    · subst e
      obtain ⟨-, hs, hl⟩ := tab_src hk hTF hTM
      obtain ⟨hc0, hl0, he⟩ := et_core r10 r11 i0 hcnt hs hl hX.2.2.2.2.2.1 hX.2.2.1 (Nat.le_trans hk56.2.1 (by decide))
      have kP := hdr_keptB (o := hP top) hsl hnx r10 (hbt vQ) hF (by omega) (by omega) (by omega)
      have kC := hdr_keptB (o := hC top) hsl hnx r10 (hbt vQ) hF (by omega) (by omega) (by omega)
      obtain ⟨x1, x2, -, x4, x5, -, x7⟩ := hX
      refine ⟨nextX hN he x1, by rw [vecCap_eq, kP.1, ← vecCap_eq]; exact x2, ?_,
        by rw [vecCap_eq, kC.1, ← vecCap_eq]; exact x4, by rw [vecLen_eq, kP.2, ← vecLen_eq]; exact x5, ?_,
        by rw [vecLen_eq, kC.2, ← vecLen_eq]; exact x7⟩
      · rw [← r10]; exact CloneFormsBudB.capStep_capB hcap hc0 (by omega)
      · rw [← r10, hlen]; exact hl0

/-- **`extend_trusted`'s no-abort contract at `build_layout`'s calls**, from `EtPreB` to `EtPostB`. -/
theorem et_sealedB {p : Lprog (Op Reg) Reg} {j needE : Nat} {ret top : Word} {regs : Reg → Word}
    {m MT : MachineState} {B hc hp hl : Word} {k : Nat} {t v : Word} {N1 A cP cQ cC lP lQ lC : Nat}
    (hext : HoldsT env p j needE (ExtendTrustedB.PreB env)
      (fun regs m r' m' => PostKB env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + etBudget regs m)
      ExtendTrustedT.OutT)
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (h16 : top.toNat % 16 = 0) :
    HoldsT env p j needE (EtPreB env top ret regs m MT B hc hp hl k t v N1 A cP cQ cC lP lQ lC)
      (EtPostB env top ret regs m MT B hc hp hl k t N1 A cP cQ cC lP lQ lC) ExtendTrustedT.OutT := by
  refine Isa.TContract.mono hext (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', etB_pre hlim htop h16 hcp, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP', hN⟩, hc'⟩ => ?_) (fun _ _ _ _ _ _ _ h => h)
  refine ⟨⟨ha, hf, hst, ?_⟩, hc'⟩
  rw [← hpre.1.1.2] at hf
  exact etB_post hlim htop hpre.1.2.2.2.2.1 hf hc' hst hP' hN

/-- `EtPreB` from its parts. -/
theorem etpreB_mk {M MT : MachineState} {top ret : Word} {regs r : Reg → Word} {m : MachineState}
    {B hc hp hl t v : Word} {k N1 A cP cQ cC lP lQ lC : Nat} (h1 : EtPre env top ret regs m MT B hc hp hl k t v r M)
    (h2 : TMod env MT B) (h3 : N1 + outerB 6 ≤ env.heapEnd.toNat) (h4 : XS env top (N1 + A) cP cQ cC lP lQ lC M)
    (h5 : (t = hP top ∧ v = B + BitVec.ofNat 64 (80 * k + 24) ∧ A + (rsvK k + pushC.getD k 0) ≤ outerB 6 ∧
        cP = capB k ∧ lP = pre pushL k) ∨
      (t = hQ top ∧ v = B + BitVec.ofNat 64 (80 * k + 24) + 24#64 ∧ A + (rsvK k + pullC.getD k 0) ≤ outerB 6 ∧
        cQ = capB k ∧ lQ = pre pullL k)) :
    EtPreB env top ret regs m MT B hc hp hl k t v N1 A cP cQ cC lP lQ lC r M := by
  unfold EtPreB; exact ⟨h1, h2, h3, h4, h5⟩

/-- `EtPostB` on `push`. -/
theorem etpostB_P {top ret : Word} {regs r r' : Reg → Word} {m MT M X : MachineState} {B hc hp hl : Word}
    {k N1 A cP cQ cC lP lQ lC : Nat}
    (h : EtPostB env top ret regs m MT B hc hp hl k (hP top) N1 A cP cQ cC lP lQ lC r M r' X) :
    SF env top ret regs m MT B hc hp hl X ∧
      XS env top (N1 + (A + (rsvK k + pushC.getD k 0))) (capB (k + 1)) cQ cC (pre pushL (k + 1)) lQ lC X := by
  unfold EtPostB at h; exact ⟨h.1, h.2.1 rfl⟩

/-- `EtPostB` on `pull`. -/
theorem etpostB_Q {top ret : Word} {regs r r' : Reg → Word} {m MT M X : MachineState} {B hc hp hl : Word}
    {k N1 A cP cQ cC lP lQ lC : Nat}
    (h : EtPostB env top ret regs m MT B hc hp hl k (hQ top) N1 A cP cQ cC lP lQ lC r M r' X) :
    SF env top ret regs m MT B hc hp hl X ∧
      XS env top (N1 + (A + (rsvK k + pullC.getD k 0))) cP (capB (k + 1)) cC lP (pre pullL (k + 1)) lC X := by
  unfold EtPostB at h; exact ⟨h.1, h.2.2 rfl⟩

set_option hygiene false in
/-- `SF` across a chain of stores into the frame above `sp + 0xa0`. -/
local macro "sfs" : tactic => `(tactic| repeat (refine SF.slot hlim (by decide) (by decide) ?_))

set_option hygiene false in
/-- `XS` across a chain of stores into the frame above `sp + 0xa0`. -/
local macro "xss" : tactic => `(tactic| repeat (refine XS.slot hlim (by decide) (by decide) ?_))

set_option rv_sym.heap true in
/-- **From the outer loop's head** (pc 424) to `push`'s `extend_trusted`'s return (pc 484) with no abort. -/
theorem pa_okB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needE : Nat} (hnE : 544 + needE ≤ need)
    (hext : HoldsT env p L.extendTrustedMapIterVecFH61757d77.idx needE (ExtendTrustedB.PreB env)
      (fun regs m r' m' => ExtendTrustedBParts.PostKB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + ExtendTrustedBParts.etBudget regs m) ExtendTrustedT.OutT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) {N1 k : Nat} (hroom : N1 + outerB 6 ≤ env.heapEnd.toNat)
    (h484 : ∀ R M, S484B env top ret regs m N1 k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 484, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, OInB env top ret regs m N1 k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 424, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨MT, B, hc, hq, hl, r2, r27, r21, r19, r20, hk, hSF, hnm, hTM, hXS⟩
  replace hroom : True → N1 + outerB 6 ≤ env.heapEnd.toNat := fun _ => hroom
  replace hTM : True → TMod env MT B := fun _ => hTM
  replace hXS : True → XS env top (N1 + outerB k) (capB k) (capB k) (capB k) (pre pushL k) (pre pullL k)
    (pre countN k) M := fun _ => hXS
  have hSF' := hSF
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hM := hSF.1
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  obtain ⟨-, -, ⟨w0, w10, w18, w38, w40, w48, w50⟩, ⟨hHb, hHl, hHc, hH63⟩, ⟨hT, hTw, hTa, hTn, hTm, hTk⟩, -⟩ := hSF
  have hk6 : k < 6 := by omega
  have hb : True → outerB k + (rsvK k + pushC.getD k 0) ≤ outerB 6 := fun _ =>
    (pA_le k).trans (outerB_mono (Nat.succ_le_of_lt hk6))
  have hBlt : B.toNat + 480 < 2 ^ 64 := hTw.lt
  have wH : inWindow (R .x19 + R .x27 <<< 3) 8 = true ∧ (R .x19 + R .x27 <<< 3).toNat % 8 = 0 := by
    rw [r19, r27]
    rcases hHb with h0 | ⟨g1, g2, g3⟩
    · omega
    · unfold Env.Live at g2
      exact Runtime.MemsetT.InWin.dword (n := 8 * hc.toNat) (.inl ⟨g1, by omega⟩) hWM g3
        (k8 hk6 (by have := env.heapEnd.isLt; omega))
        (by omega) (by omega)
  have wR : inWindow (R .x20 + R .x27 <<< 3) 8 = true ∧ (R .x20 + R .x27 <<< 3).toNat % 8 = 0 := by
    rw [r20, r27]
    rcases hpre.2.2.2.2 with h0 | ⟨g1, g2⟩
    · omega
    · exact g1.dword hWM g2 (k8 hk6 (by have := g1.lt; omega)) (by omega) (by omega)
  have eT : M.getMem (top + 18446744073709551128#64) + (R .x27 <<< 6 + R .x27 <<< 4) =
      B + BitVec.ofNat 64 (80 * k) := by
    rw [w38, r27, k80 k]
  have wT : ∀ o, o % 8 = 0 → o + 8 ≤ 80 → inWindow (M.getMem (top + 18446744073709551128#64) +
      (R .x27 <<< 6 + R .x27 <<< 4) + BitVec.ofNat 64 o) 8 = true ∧ (M.getMem (top + 18446744073709551128#64) +
      (R .x27 <<< 6 + R .x27 <<< 4) + BitVec.ofNat 64 o).toNat % 8 = 0 := fun o h1 h2 => by
    rw [eT]
    exact hTw.dword_add hWM hTa (toNat_add_ofNat (by omega)) (by omega) (by omega)
  have wT40 := wT 40 (by decide) (by decide)
  have wT32 := wT 32 (by decide) (by decide)
  clear wT
  replace hSF := fun _ : True => hSF'
  clear hSF'
  rv_introT r2
  rv_symT hp stop [484] with [hL, hnE] using [et_sealedB (ret := ret) (regs := regs) (m := m) (MT := MT) (B := B)
    (hc := hc) (hp := hq) (hl := hl) (k := k) (t := hP top) (v := B + BitVec.ofNat 64 (80 * k + 24)) (N1 := N1)
    (A := outerB k) (cP := capB k) (cQ := capB k) (cC := capB k) (lP := pre pushL k) (lQ := pre pullL k)
    (lC := pre countN k) hext hlim htl h16]
  · exact wH.1
  · exact wR.1
  · exact wT40.1
  · exact wT32.1
  · exact etpreB_mk (etpre_of (o := 32) (o8 := 40) hlim htl (by sfs; exact hSF trivial) hnm hk6 eT
      (.inl ⟨rfl, rfl, rfl⟩) rfl (by rw [up1, Tactic.rf_get_x2]) (by rw [up1, Tactic.rf_get_x10])
      (by rw [up1, Tactic.rf_get_x11])) (hTM trivial) (hroom trivial) (by xss; exact hXS trivial)
      (.inl ⟨rfl, rfl, hb trivial, rfl, rfl⟩)
  · obtain ⟨hS1, hX1⟩ := etpostB_P hret1_16
    exact h484 _ _ ⟨⟨MT, B, hc, hq, hl, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x27, r27],
      by rw [Tactic.rf_get_x21, r21], by rw [Tactic.rf_get_x9, r19], by rw [Tactic.rf_get_x20, r20],
      by rw [Tactic.rf_get_x22, eT], hk, hS1, hnm, hTM trivial, hX1⟩, by rw [Tactic.rf_get_x8],
      by rw [Tactic.rf_get_x18]⟩

set_option rv_sym.heap true in
/-- **From `push`'s `extend_trusted`'s return** (pc 484) to `pull`'s (pc 514) with no abort. -/
theorem pb_okB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needE : Nat} (hnE : 544 + needE ≤ need)
    (hext : HoldsT env p L.extendTrustedMapIterVecFH61757d77.idx needE (ExtendTrustedB.PreB env)
      (fun regs m r' m' => ExtendTrustedBParts.PostKB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + ExtendTrustedBParts.etBudget regs m) ExtendTrustedT.OutT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {N1 k : Nat} (hroom : N1 + outerB 6 ≤ env.heapEnd.toNat)
    (h514 : ∀ R M, TBB env top ret regs m N1 k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 514, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S484B env top ret regs m N1 k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 484, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨⟨MT, B, hc, hq, hl, r2, r27, r21, r9, r20, r22, hk, hSF, hnm, hTM, hXS⟩, r8, r18⟩
  replace hroom : True → N1 + outerB 6 ≤ env.heapEnd.toNat := fun _ => hroom
  replace hTM : True → TMod env MT B := fun _ => hTM
  replace hXS : True → XS env top (N1 + pA k) (capB (k + 1)) (capB k) (capB k) (pre pushL (k + 1)) (pre pullL k)
    (pre countN k) M := fun _ => hXS
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hM := hSF.1
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hk6 : k < 6 := by have := hSF.2.2.2.1.2.1; omega
  have hb : True → pA k + (rsvK k + pullC.getD k 0) ≤ outerB 6 := fun _ =>
    (pB_le k).trans (outerB_mono (Nat.succ_le_of_lt hk6))
  have hTw := hSF.2.2.2.2.1.2.1
  have hTa := hSF.2.2.2.2.1.2.2.1
  have hBlt : B.toNat + 480 < 2 ^ 64 := hTw.lt
  have wT : ∀ o, o % 8 = 0 → o + 8 ≤ 80 → inWindow (R .x22 + BitVec.ofNat 64 o) 8 = true ∧
      (R .x22 + BitVec.ofNat 64 o).toNat % 8 = 0 := fun o h1 h2 => by
    rw [r22]
    exact hTw.dword_add hWM hTa (toNat_add_ofNat (by omega)) (by omega) (by omega)
  have wT64 := wT 64 (by decide) (by decide)
  have wT56 := wT 56 (by decide) (by decide)
  clear wT
  replace hSF := fun _ : True => hSF
  rv_introT r2
  rv_symT hp stop [514] with [hL, hnE] using [et_sealedB (ret := ret) (regs := regs) (m := m) (MT := MT) (B := B)
    (hc := hc) (hp := hq) (hl := hl) (k := k) (t := hQ top) (v := B + BitVec.ofNat 64 (80 * k + 24) + 24#64)
    (N1 := N1) (A := pA k) (cP := capB (k + 1)) (cQ := capB k) (cC := capB k) (lP := pre pushL (k + 1))
    (lQ := pre pullL k) (lC := pre countN k) hext hlim htl h16]
  · exact wT64.1
  · exact wT56.1
  · rw [r8, r18]
    exact etpreB_mk (etpre_of (o := 56) (o8 := 64) hlim htl (hSF trivial) hnm hk6 r22 (.inr ⟨rfl, rfl, rfl⟩) rfl
      (by rw [up1, Tactic.rf_get_x2]) (by rw [up1, Tactic.rf_get_x10]) (by rw [up1, Tactic.rf_get_x11]))
      (hTM trivial) (hroom trivial) (by xss; exact hXS trivial) (.inr ⟨rfl, rfl, hb trivial, rfl, rfl⟩)
  · obtain ⟨hS1, hX1⟩ := etpostB_Q hret1_16
    exact h514 _ _ ⟨MT, B, hc, hq, hl, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x27, r27],
      by rw [Tactic.rf_get_x21, r21], by rw [Tactic.rf_get_x9, r9], by rw [Tactic.rf_get_x20, r20],
      by rw [Tactic.rf_get_x22, r22], hk, hS1, hnm, hTM trivial, hX1⟩

end Rv64mc.Proof.Layout.BuildLayoutB

/-- info: 'Rv64mc.Proof.Layout.BuildLayoutB.pb_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BuildLayoutB.pb_okB

/-- info: 'Rv64mc.Proof.Layout.BuildLayoutB.pa_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BuildLayoutB.pa_okB
