/-
  Rv64mc.Proof.Layout.BuildLayoutT.OuterA

  `build_layout`'s outer loop from its head (label 212) through the two `extend_trusted` calls of table `k` (labels
  241, 256): `push` and `pull` extended from the table's `Flushes`, through `ExtendTrustedKeepT`'s contract sealed
  at these calls (`et_sealed`: `EtPre` to `EtPost`, `SF` again). The head's state is `OIn`: `OI` with `NEXT` at the
  entry at most `NEXT` at `tables`' return, which the writes into the vectors' buffers need for `build_layout`'s
  frame and which `OI` does not record.

  ## Main definitions

  * `OIn`, `TB`, `S484`, `EtPre`, `EtPost`

  ## Main results

  * `SF.slot`, `et_sealed`, `etpre_of`, `pa_ok`, `pb_ok`
-/

import Rv64mc.Proof.Layout.BuildLayoutT.OuterExt

namespace Rv64mc.Proof.Layout.BuildLayoutT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- **The outer loop's head with `NEXT` at the entry at most at `tables`' return.** -/
def OIn (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ MT B hc hp hl, R .x2 = top + 18446744073709551072#64 ∧ R .x27 = BitVec.ofNat 64 k ∧ R .x21 = hl ∧
    R .x19 = hp ∧ R .x20 = regs .x13 ∧ k < hl.toNat ∧ SF env top ret regs m MT B hc hp hl M ∧
    (env.next m).toNat ≤ (env.next MT).toNat

/-- **In table `k`'s body** (from label 213): the heights' pointer in `x9`, the table in `x22`. -/
def TB (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ MT B hc hp hl, R .x2 = top + 18446744073709551072#64 ∧ R .x27 = BitVec.ofNat 64 k ∧ R .x21 = hl ∧
    R .x9 = hp ∧ R .x20 = regs .x13 ∧ R .x22 = B + BitVec.ofNat 64 (80 * k) ∧ k < hl.toNat ∧
    SF env top ret regs m MT B hc hp hl M ∧ (env.next m).toNat ≤ (env.next MT).toNat

/-- **After `push`'s `extend_trusted`** (label 242): `TB`, the captures' addresses in `x8`, `x18`. -/
def S484 (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  TB env top ret regs m k R M ∧ R .x8 = top + 18446744073709551488#64 ∧ R .x18 = top + 18446744073709551400#64

/-- **`SF` across a store into the frame** above `sp + 0xa0`, below the saved words. -/
theorem SF.slot {ret top : Word} {regs : Reg → Word} {m MT M : MachineState} {B hc hp hl : Word}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) {c v : Word}
    (hc1 : 18446744073709551232 ≤ c.toNat) (hc2 : c.toNat ≤ 18446744073709551504)
    (h : SF env top ret regs m MT B hc hp hl M) : SF env top ret regs m MT B hc hp hl (M.setMem (top + c) v) := by
  obtain ⟨hM, ⟨f1, f2, f3⟩, ⟨w0, w10, w18, w38, w40, w48, w50⟩, ⟨hb, h1, h2, h3⟩, ⟨hT, hw, ha, hB, hn, hK⟩, hV⟩ := h
  have := c.isLt
  have hlay := env.layout
  have hnx := hM.1.2.1
  have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
  have hN : env.next (M.setMem (top + c) v) = env.next M := next_slot hlim (by omega)
  have rd : ∀ d : Word, 18446744073709551072 ≤ d.toNat → d.toNat < 18446744073709551232 →
      (M.setMem (top + c) v).getMem (top + d) = M.getMem (top + d) := fun d h1 h2 => by
    have := d.isLt
    exact get_ne (by rw [e, BitVec.toNat_add]; omega)
  have hK' : Kb (env.next M).toNat M (M.setMem (top + c) v) := fun x hx => get_ne (by omega)
  refine ⟨ms hlim (by omega) hc2 hM, ⟨by rw [rd _ (by decide) (by decide)]; exact f1,
    by rw [rd _ (by decide) (by decide)]; exact f2, by rw [rd _ (by decide) (by decide)]; exact f3⟩,
    ⟨by rw [rd _ (by decide) (by decide)]; exact w0, by rw [rd _ (by decide) (by decide)]; exact w10,
    by rw [rd _ (by decide) (by decide)]; exact w18, by rw [rd _ (by decide) (by decide)]; exact w38,
    by rw [rd _ (by decide) (by decide)]; exact w40, by rw [rd _ (by decide) (by decide)]; exact w48,
    by rw [rd _ (by decide) (by decide)]; exact w50⟩, ⟨hb.mono (by rw [hN]), h1, h2, h3⟩,
    ⟨hT, hw, ha, hB, by rw [hN]; exact hn, hK.trans hK' hn⟩, ?_⟩
  have g : ∀ d : Word, 18446744073709551072 ≤ d.toNat → d.toNat < 18446744073709551216 →
      (M.setMem (top + c) v).getMem (top + d + 8#64) = M.getMem (top + d + 8#64) ∧
      (M.setMem (top + c) v).getMem (top + d + 16#64) = M.getMem (top + d + 16#64) := fun d h1 h2 => by
    have := d.isLt
    have ed : (top + d).toNat = top.toNat - (2 ^ 64 - d.toNat) := by rw [BitVec.toNat_add]; omega
    exact ⟨get_ne (by rw [e, toNat_add_ofNat (by omega), ed]; omega),
      get_ne (by rw [e, toNat_add_ofNat (by omega), ed]; omega)⟩
  have lP : vecLen (M.setMem (top + c) v) (hP top) = vecLen M (hP top) := by
    rw [vecLen_eq, vecLen_eq]; exact (g _ (by decide) (by decide)).2
  have lQ : vecLen (M.setMem (top + c) v) (hQ top) = vecLen M (hQ top) := by
    rw [vecLen_eq, vecLen_eq]; exact (g _ (by decide) (by decide)).2
  have lC : vecLen (M.setMem (top + c) v) (hC top) = vecLen M (hC top) := by
    rw [vecLen_eq, vecLen_eq]; exact (g _ (by decide) (by decide)).2
  rw [lP, lQ, lC]
  exact hV.keep (by rw [hN]) hK' (rd _ (by decide) (by decide)) (g _ (by decide) (by decide)).1
    (g _ (by decide) (by decide)).2 (rd _ (by decide) (by decide)) (g _ (by decide) (by decide)).1
    (g _ (by decide) (by decide)).2 (rd _ (by decide) (by decide)) (g _ (by decide) (by decide)).1
    (g _ (by decide) (by decide)).2

/-- `extend_trusted`'s arguments at `build_layout`'s calls on `t` with the source `v` of table `k`, sealed. -/
@[irreducible] def EtPre (env : Env) (top ret : Word) (regs : Reg → Word) (m MT : MachineState) (B hc hp hl : Word)
    (k : Nat) (t v : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551072#64 ∧ r .x10 = t ∧ r .x11 = top + 18446744073709551288#64 ∧
    SF env top ret regs m MT B hc hp hl M ∧ (env.next m).toNat ≤ (env.next MT).toNat ∧ k < 6 ∧
    (t = hP top ∨ t = hQ top) ∧
    (v = B + BitVec.ofNat 64 (80 * k + 24) ∨ v = B + BitVec.ofNat 64 (80 * k + 24) + 24#64) ∧
    M.getMem (top + 18446744073709551288#64) = vecPtr M v ∧
    M.getMem (top + 18446744073709551296#64) = vecPtr M v + BitVec.ofNat 64 (24 * (vecLen M v).toNat) ∧
    M.getMem (top + 18446744073709551304#64) = top + 18446744073709551488#64 ∧
    M.getMem (top + 18446744073709551312#64) = top + 18446744073709551400#64 ∧
    M.getMem (top + 18446744073709551320#64) = B + BitVec.ofNat 64 (80 * k)

/-- After `extend_trusted`, sealed: `SF`. -/
@[irreducible] def EtPost (env : Env) (top ret : Word) (regs : Reg → Word) (m MT : MachineState)
    (B hc hp hl : Word) (_r : Reg → Word) (_M : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  SF env top ret regs m MT B hc hp hl m'

/-- **`extend_trusted`'s contract at `build_layout`'s calls**, from `EtPre` to `EtPost`. -/
theorem et_sealed {p : Lprog (Op Reg) Reg} {j needE : Nat} {ret top : Word} {regs : Reg → Word} {m MT : MachineState}
    {B hc hp hl : Word} {k : Nat} {t v : Word} (hext : ExtKeepSpec env p j needE)
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (h16 : top.toNat % 16 = 0) :
    HoldsT env p j needE (EtPre env top ret regs m MT B hc hp hl k t v) (EtPost env top ret regs m MT B hc hp hl)
      ExtendTrustedT.OutT AbortStop := by
  refine Isa.TContract.mono hext (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP'⟩, hc'⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold EtPre at hcp
    obtain ⟨r2, r10, r11, hS, -, hk, ht, hv, i0, i8, i16, i24, i32⟩ := hcp
    exact et_pre hlim htop h16 hS hk ht hv rfl r10 r11 i0 i8 i16 i24 i32 r2
  · have hcp := hpre.1.2.2.2.2.1
    unfold EtPre at hcp
    obtain ⟨r2, r10, -, hS, hnm, -, ht, -⟩ := hcp
    refine ⟨⟨ha, hf, hst, ?_⟩, hc'⟩
    unfold EtPost
    rw [← hpre.1.1.2] at hf
    exact et_post hlim htop hS hnm ht r2 r10 hf hc' hst hP'

/-- Table `k`'s offset as the code computes it. -/
theorem k80 (k : Nat) :
    BitVec.ofNat 64 k <<< 6 + BitVec.ofNat 64 k <<< 4 = BitVec.ofNat 64 (80 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- Word `k` of a slice as the code addresses it, as a number. -/
theorem k8 {q : Word} {k : Nat} (hk : k < 6) (h : q.toNat + 8 * k < 2 ^ 64) :
    (q + BitVec.ofNat 64 k <<< 3).toNat = q.toNat + 8 * k := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  rw [this]
  omega

/-- `24 l` as the code computes it. -/
theorem shl24 (l : Word) : l <<< 4 + l <<< 3 = BitVec.ofNat 64 (24 * l.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

set_option hygiene false in
/-- `SF` across a chain of stores into the frame above `sp + 0xa0`. -/
local macro "sfs" : tactic => `(tactic| repeat (refine SF.slot hlim (by decide) (by decide) ?_))

/-- **`EtPre` at `build_layout`'s calls**: the iterator's five words stored at `sp + 0xd8` over a memory `M2` with
    `SF`, the slice read from the table `a` at offset `o` (`push`: `32`, `pull`: `56`). -/
theorem etpre_of {M2 MT : MachineState} {top ret : Word} {regs r : Reg → Word} {m : MachineState}
    {B hc hp hl t v a : Word} {k o o8 : Nat} (hlim : env.stackLimit.toNat + 544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hS : SF env top ret regs m MT B hc hp hl M2)
    (hnm : (env.next m).toNat ≤ (env.next MT).toNat) (hk : k < 6) (ha : a = B + BitVec.ofNat 64 (80 * k))
    (hv : (o = 32 ∧ t = hP top ∧ v = B + BitVec.ofNat 64 (80 * k + 24)) ∨
      (o = 56 ∧ t = hQ top ∧ v = B + BitVec.ofNat 64 (80 * k + 24) + 24#64)) (ho8 : o8 = o + 8)
    (r2 : r .x2 = top + 18446744073709551072#64) (r10 : r .x10 = t) (r11 : r .x11 = top + 18446744073709551288#64) :
    EtPre env top ret regs m MT B hc hp hl k t v r
      (((((M2.setMem (top + 18446744073709551288#64) (M2.getMem (a + BitVec.ofNat 64 o))).setMem
        (top + 18446744073709551296#64) (M2.getMem (a + BitVec.ofNat 64 o) +
          (M2.getMem (a + BitVec.ofNat 64 o8) <<< 4 + M2.getMem (a + BitVec.ofNat 64 o8) <<< 3))).setMem
        (top + 18446744073709551304#64) (top + 18446744073709551488#64)).setMem
        (top + 18446744073709551312#64) (top + 18446744073709551400#64)).setMem
        (top + 18446744073709551320#64) a) := by
  have hlay := env.layout
  have hnx := hS.1.1.2.1
  obtain ⟨hTw, -, hTn, hTm, -⟩ := hS.2.2.2.2.1.2
  have hBl := hTw.lt
  have q1 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := top_sub rfl (by omega)
  have q2 : (top + 18446744073709551296#64).toNat = top.toNat - 320 := top_sub rfl (by omega)
  have q3 : (top + 18446744073709551304#64).toNat = top.toNat - 312 := top_sub rfl (by omega)
  have q4 : (top + 18446744073709551312#64).toNat = top.toNat - 304 := top_sub rfl (by omega)
  have q5 : (top + 18446744073709551320#64).toNat = top.toNat - 296 := top_sub rfl (by omega)
  have rd : ∀ x : Word, x.toNat < env.heapEnd.toNat →
      (((((M2.setMem (top + 18446744073709551288#64) (M2.getMem (a + BitVec.ofNat 64 o))).setMem
        (top + 18446744073709551296#64) (M2.getMem (a + BitVec.ofNat 64 o) +
          (M2.getMem (a + BitVec.ofNat 64 o8) <<< 4 + M2.getMem (a + BitVec.ofNat 64 o8) <<< 3))).setMem
        (top + 18446744073709551304#64) (top + 18446744073709551488#64)).setMem
        (top + 18446744073709551312#64) (top + 18446744073709551400#64)).setMem
        (top + 18446744073709551320#64) a).getMem x = M2.getMem x := fun x hx => by
    rw [get_ne (by rw [q5]; omega), get_ne (by rw [q4]; omega), get_ne (by rw [q3]; omega),
      get_ne (by rw [q2]; omega), get_ne (by rw [q1]; omega)]
  have ev : v + 8#64 = a + BitVec.ofNat 64 o ∧ v + 16#64 = a + BitVec.ofNat 64 o8 := by
    rw [ha]
    rcases hv with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ <;> subst ho8 <;> simp only [BitVec.add_assoc, BitVec.ofNat_add] <;>
      constructor <;> congr 1
  have e0 : (B + BitVec.ofNat 64 (80 * k + 24)).toNat = B.toNat + 80 * k + 24 := toNat_add_ofNat (by omega)
  have e1 : (B + BitVec.ofNat 64 (80 * k + 24) + 24#64).toNat = B.toNat + 80 * k + 48 := by
    rw [toNat_add_ofNat (by omega), e0]
  have hvt : v.toNat ≤ B.toNat + 80 * k + 48 := by rcases hv with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> omega
  have hvn : (v + 8#64).toNat < env.heapEnd.toNat ∧ (v + 16#64).toNat < env.heapEnd.toNat := by
    rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]; omega
  unfold EtPre
  rw [vecPtr_eq, vecLen_eq, rd _ hvn.1, rd _ hvn.2, ev.1, ev.2, ← shl24]
  refine ⟨r2, r10, r11, by sfs; exact hS, hnm, hk, ?_, ?_, by rdf, by rdf, by rdf, by rdf, by rdf; exact ha⟩
  · rcases hv with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> [exact .inl h; exact .inr h]
  · rcases hv with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> [exact .inl h; exact .inr h]

set_option rv_sym.heap true in
/-- **From the outer loop's head** (pc 424) to `push`'s `extend_trusted`'s return (pc 484). -/
theorem pa_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needE : Nat} (hnE : 544 + needE ≤ need)
    (hext : ExtKeepSpec env p L.extendTrustedMapIterVecFH61757d77.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) {k : Nat}
    (h484 : ∀ R M, S484 env top ret regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 484, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, OIn env top ret regs m k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 424, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨MT, B, hc, hq, hl, r2, r27, r21, r19, r20, hk, hSF, hnm⟩
  have hSF' := hSF
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hM := hSF.1
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  obtain ⟨-, -, ⟨w0, w10, w18, w38, w40, w48, w50⟩, ⟨hHb, hHl, hHc, hH63⟩, ⟨hT, hTw, hTa, hTn, hTm, hTk⟩, -⟩ := hSF
  have hk6 : k < 6 := by omega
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
  rv_symT hp stop [484] with [hL, hnE] using [et_sealed (ret := ret) (regs := regs) (m := m) (MT := MT) (B := B)
    (hc := hc) (hp := hq) (hl := hl) (k := k) (t := hP top) (v := B + BitVec.ofNat 64 (80 * k + 24)) hext hlim htl
    h16]
  · exact wH.1
  · exact wR.1
  · exact wT40.1
  · exact wT32.1
  · exact etpre_of (o := 32) (o8 := 40) hlim htl (by sfs; exact hSF trivial) hnm hk6 eT (.inl ⟨rfl, rfl, rfl⟩) rfl
      (by rw [up1, Tactic.rf_get_x2]) (by rw [up1, Tactic.rf_get_x10]) (by rw [up1, Tactic.rf_get_x11])
  · unfold EtPost at hret1_16
    exact h484 _ _ ⟨⟨MT, B, hc, hq, hl, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x27, r27],
      by rw [Tactic.rf_get_x21, r21], by rw [Tactic.rf_get_x9, r19], by rw [Tactic.rf_get_x20, r20],
      by rw [Tactic.rf_get_x22, eT], hk, hret1_16, hnm⟩, by rw [Tactic.rf_get_x8], by rw [Tactic.rf_get_x18]⟩

set_option rv_sym.heap true in
/-- **From `push`'s `extend_trusted`'s return** (pc 484) to `pull`'s (pc 514). -/
theorem pb_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needE : Nat} (hnE : 544 + needE ≤ need)
    (hext : ExtKeepSpec env p L.extendTrustedMapIterVecFH61757d77.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0) {k : Nat}
    (h514 : ∀ R M, TB env top ret regs m k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 514, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S484 env top ret regs m k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 484, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨⟨MT, B, hc, hq, hl, r2, r27, r21, r9, r20, r22, hk, hSF, hnm⟩, r8, r18⟩
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hM := hSF.1
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hk6 : k < 6 := by have := hSF.2.2.2.1.2.1; omega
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
  rv_symT hp stop [514] with [hL, hnE] using [et_sealed (ret := ret) (regs := regs) (m := m) (MT := MT) (B := B)
    (hc := hc) (hp := hq) (hl := hl) (k := k) (t := hQ top) (v := B + BitVec.ofNat 64 (80 * k + 24) + 24#64) hext
    hlim htl h16]
  · exact wT64.1
  · exact wT56.1
  · rw [r8, r18]
    exact etpre_of (o := 56) (o8 := 64) hlim htl (hSF trivial) hnm hk6 r22 (.inr ⟨rfl, rfl, rfl⟩) rfl
      (by rw [up1, Tactic.rf_get_x2]) (by rw [up1, Tactic.rf_get_x10]) (by rw [up1, Tactic.rf_get_x11])
  · unfold EtPost at hret1_16
    exact h514 _ _ ⟨MT, B, hc, hq, hl, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x27, r27],
      by rw [Tactic.rf_get_x21, r21], by rw [Tactic.rf_get_x9, r9], by rw [Tactic.rf_get_x20, r20],
      by rw [Tactic.rf_get_x22, r22], hk, hret1_16, hnm⟩

end Rv64mc.Proof.Layout.BuildLayoutT
