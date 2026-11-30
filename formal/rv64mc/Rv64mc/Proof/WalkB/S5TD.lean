/-
  Rv64mc.Proof.WalkB.S5TD

  Part D of `walk`'s part `S5X` with no abort, its first half (template labels 440 to 493), `WalkT.d1` and
  `WalkT.d2a` re-run with `XT5`: the first `multilinear_eval::<K>`'s `Err` to `X192`; else the clone's header copied,
  the claims grown when full (`gwKB`, the capacity the length, at most `157`), the first public claim pushed
  (`xt_F7`: column `MEMORY_0`, the public point's length, `pubFit`), to `J473B`; then the point cloned again and the
  second `multilinear_eval::<K>`, its `Err` to `X192`, else `J494B`.

  ## Main definitions

  * `J473B`, `J494B`

  ## Main results

  * `F7_get`, `xt_F7`, `d1B`, `d2aB`
-/

import Rv64mc.Proof.WalkB.S5TC

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.LayoutOkB (LayoutOk)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.WalkT (Inv Goes Ctx tr sp St5 T5 H5 W5 RowsS J440 J473 J494 X192 F7 G1 G2 CkP CkQ MeP MeQ GwP GwQ
  sh48 cwin)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **After the first public claim's push with no abort** (label 473): `J473`, the public point's length (`s11`),
    at most `157` claims before the public ones (`sp + 0x70`), `XT5` within `cA5 + cGr5` more. -/
def J473B (Ms : MachineState) (c0 q0 rq rn : Word) (La : Model.LayoutRust) : Inv := fun env ret top regs m R M =>
  J473 Ms c0 q0 rq rn env ret top regs m R M ∧ PubLen5 La (R .x27).toNat ∧
    (M.getMem (top + 18446744073709550464#64)).toNat ≤ 157 ∧
    XT5 env top La (M.getMem (top + 18446744073709551328#64)) (M.getMem (top + 18446744073709551336#64))
      (nB5 env Ms + cA5 + cGr5) M

/-- **After the second `multilinear_eval::<K>`'s `Ok` with no abort** (label 494): `J494`, the public point's length
    and the clone's length word it, at most `157` claims before the public ones, `XT5` within one more clone and
    `multilinear_eval::<K>`. -/
def J494B (Ms : MachineState) (c0 q0 rq rn : Word) (La : Model.LayoutRust) : Inv := fun env ret top regs m R M =>
  J494 Ms c0 q0 rq rn env ret top regs m R M ∧ PubLen5 La (R .x27).toNat ∧
    M.getMem (top + 18446744073709551480#64) = R .x27 ∧ (M.getMem (top + 18446744073709550464#64)).toNat ≤ 157 ∧
    XT5 env top La (M.getMem (top + 18446744073709551328#64)) (M.getMem (top + 18446744073709551336#64))
      (nB5 env Ms + cA5 + cGr5 + cC5 + cMl5) M

/-- **A word apart from a claim's seven stores** (`F7` at `a`) reads as before them. -/
theorem F7_get {B : MachineState} {top a v16 v24 v32 v40 w b : Word} (ha : a.toNat + 48 < 2 ^ 64)
    (hb : b.toNat < a.toNat ∨ a.toNat + 48 ≤ b.toNat) (hl : b ≠ top + 18446744073709551336#64) :
    (F7 B top a v16 v24 v32 v40 w).getMem b = B.getMem b := by
  have f : ∀ o : Nat, o + 8 ≤ 48 → (a + BitVec.ofNat 64 o).toNat = a.toNat + o :=
    fun o ho => toNat_add_ofNat (by omega)
  have ne : ∀ c : Word, b.toNat ≠ c.toNat → b ≠ c := fun c h => Tactic.ne_of_toNat h
  unfold F7 G2 G1
  rw [MachineState.getMem_setMem_ne hl, MachineState.getMem_setMem_ne (ne _ (by rw [f 40 (by omega)]; omega)),
    MachineState.getMem_setMem_ne (ne _ (by rw [f 32 (by omega)]; omega)),
    MachineState.getMem_setMem_ne (ne _ (by rw [f 24 (by omega)]; omega)),
    MachineState.getMem_setMem_ne (ne _ (by omega)),
    MachineState.getMem_setMem_ne (ne _ (by rw [f 8 (by omega)]; omega)),
    MachineState.getMem_setMem_ne (ne _ (by rw [f 16 (by omega)]; omega))]

/-- **`XT5` after a public claim's push**: the claim at the claims' length `l`, its column `col < 2` and its point
    the public point, fits. -/
theorem xt_F7 {ret top : Word} {regs : Reg → Word} {m Ms B : MachineState} {c0 q0 c q l a v16 v24 v32 v40 w : Word}
    {La : Model.LayoutRust} {n n0 col : Nat} (h : XT5 env top La q l n B)
    (hS : St5 env ret top regs m Ms c0 q0 B c q l) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hlc : l.toNat < c.toNat) (ha : a = q + BitVec.ofNat 64 (48 * l.toNat)) (hOk : LayoutOk La)
    (hp : PubLen5 La n0) (hc2 : col < 2) (h24 : v24.toNat = col) (h16 : v16.toNat = n0) :
    XT5 env top La q (l + 1#64) n (F7 B top a v16 v24 v32 v40 w) := by
  have hlay := env.layout
  have htl := top.isLt
  have hnB : (env.next B).toNat ≤ env.heapEnd.toNat := hS.base.1.1.2.1
  obtain ⟨w0, q1, q2, q3⟩ := hS.win (j := l.toNat) (o := 0) hlc (by omega)
  have ea : a.toNat = q.toNat + 48 * l.toNat := by rw [ha]; simpa using w0
  have hlt : q.toNat + 48 * l.toNat + 48 ≤ (env.next B).toNat := by
    have : 48 * l.toNat + 48 ≤ 48 * c.toNat := by omega
    omega
  have e336 : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by tn
  have g : ∀ b : Word, (b.toNat < a.toNat ∨ a.toNat + 48 ≤ b.toNat) → b.toNat ≠ top.toNat - 280 →
      (F7 B top a v16 v24 v32 v40 w).getMem b = B.getMem b :=
    fun b hb hl => F7_get (by omega) hb fun e => hl (by rw [e, e336])
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  refine XT5.push ?_ (by have := hS.cl.2.2.1; omega) ?_
  · refine h.keep (by unfold Env.next; rw [g _ (.inr (by omega)) (by omega)]; exact h.nx) ?_
      fun j hj => ⟨?_, ?_⟩
    · have := h.gr; unfold Ground at this ⊢; rw [g _ (.inr (by omega)) (by omega)]; exact this
    · obtain ⟨e, -⟩ := claimW hS (o := 16) hj (by omega)
      exact g _ (.inl (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, e]; omega))
        (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, e]; omega)
    · obtain ⟨e, -⟩ := claimW hS (o := 24) hj (by omega)
      exact g _ (.inl (by rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, e]; omega))
        (by rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, e]; omega)
  · rw [← ha]
    have f : ∀ o : Nat, o + 8 ≤ 48 → (a + BitVec.ofNat 64 o).toNat = a.toNat + o :=
      fun o ho => toNat_add_ofNat (by omega)
    have ne : ∀ b c : Word, b.toNat ≠ c.toNat → b ≠ c := fun b c h => Tactic.ne_of_toNat h
    refine pubFit hOk hp hc2 ?_ ?_
    · unfold F7
      rw [MachineState.getMem_setMem_ne (ne _ _ (by rw [f 24 (by omega), e336]; omega)),
        MachineState.getMem_setMem_ne (ne _ _ (by rw [f 24 (by omega), f 40 (by omega)]; omega)),
        MachineState.getMem_setMem_ne (ne _ _ (by rw [f 24 (by omega), f 32 (by omega)]; omega)),
        MachineState.getMem_setMem_eq]
      exact h24
    · unfold F7 G2 G1
      rw [MachineState.getMem_setMem_ne (ne _ _ (by rw [f 16 (by omega), e336]; omega)),
        MachineState.getMem_setMem_ne (ne _ _ (by rw [f 16 (by omega), f 40 (by omega)]; omega)),
        MachineState.getMem_setMem_ne (ne _ _ (by rw [f 16 (by omega), f 32 (by omega)]; omega)),
        MachineState.getMem_setMem_ne (ne _ _ (by rw [f 16 (by omega), f 24 (by omega)]; omega)),
        MachineState.getMem_setMem_ne (ne _ _ (by rw [f 16 (by omega)]; omega)),
        MachineState.getMem_setMem_ne (ne _ _ (by rw [f 16 (by omega), f 8 (by omega)]; omega)),
        MachineState.getMem_setMem_eq]
      exact h16

set_option hygiene false in
/-- Two addresses apart, as numbers. -/
local macro "nea" : tactic => `(tactic| (apply Tactic.ne_of_toNat; first
  | (rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  | omega))

set_option hygiene false in
/-- A read through stores, each apart from the address read. -/
local macro "rdm" : tactic => `(tactic| simp (disch := nea) only [MachineState.getMem_setMem_ne])

set_option hygiene false in
/-- The window and alignment side goals of a claim's stores, in either branch of the grow test. -/
local macro "wside" : tactic => `(tactic| first
  | (have hT := hX.down.1
     have hlc : l.toNat < c.toNat := Nat.lt_of_le_of_ne hT.st.cl.2.1 fun e =>
       hc (by rw [hT.w70, hT.wc]; exact BitVec.eq_of_toNat_eq e)
     rw [show R .x18 + (M.getMem (top + 18446744073709550464#64) <<< 5 +
       M.getMem (top + 18446744073709550464#64) <<< 4) = q + BitVec.ofNat 64 (48 * l.toNat) by
       rw [h18, hT.w70, sh48]]
     first
       | exact ((cwin hT.st hend hlc).1 _ (by decide) (by decide)).1
       | exact ((cwin hT.st hend hlc).1 _ (by decide) (by decide)).2
       | exact (cwin hT.st hend hlc).2.1
       | exact (cwin hT.st hend hlc).2.2)
  | (unfold GwQB GwQ at hret1_16
     obtain ⟨⟨⟨c', q', hT1, hlc1⟩, -, -⟩, -⟩ := hret1_16
     rw [show m1.getMem (top + 18446744073709551328#64) + (m1.getMem (top + 18446744073709550464#64) <<< 5 +
       m1.getMem (top + 18446744073709550464#64) <<< 4) = q' + BitVec.ofNat 64 (48 * l.toNat) by
       rw [hT1.wq, hT1.w70, sh48]]
     first
       | exact ((cwin hT1.st hend hlc1).1 _ (by decide) (by decide)).1
       | exact ((cwin hT1.st hend hlc1).1 _ (by decide) (by decide)).2
       | exact (cwin hT1.st hend hlc1).2.1
       | exact (cwin hT1.st hend hlc1).2.2))

set_option rv_sym.heap true in
/-- **Part D, labels 440 to 472, with no abort**: from `J440B`, the `Err` exit, or the first public claim pushed, to
    `J473B`. -/
theorem d1B (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG : Nat} (hnG : 1264 + needG ≤ need)
    (hgo : HoldsT env p L.rawVecColumnClaim_GrowOne.idx needG
      (Runtime.GrowOneB.GrowOnePreB env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize)
      (fun regs m r' m' => Runtime.GrowOneB.GrowOnePostB env Layouts.ColumnClaim.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat +
          Runtime.GrowOneB.growOneBudget Layouts.ColumnClaim.byteSize regs m) GrowOut)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) {Ms : MachineState} {c0 q0 rq rn : Word}
    {La : Model.LayoutRust} {bc : Model.BytecodeRust} (hH : H5 env top regs m Ms c0 q0)
    (hSB : SB5 env top regs m Ms c0 q0 rq rn La bc) (g192 : Goes env p i Q ret top rest regs m 384 X192)
    (gJ : Goes env p i Q ret top rest regs m 946 (J473B Ms c0 q0 rq rn La)) :
    Goes env p i Q ret top rest regs m 880 (J440B Ms c0 q0 rq rn La) := by
  intro R M ⟨⟨hR, h8, hb, hV, c, q, l, hT, h18⟩, hPL, h480, hlb, hXT⟩
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htl := top.isLt
  have hlay := env.layout
  have htop := hW.top_le
  have hend := hW.heapEnd_le
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hW' : Windows env (top + 18446744073709550352#64) M :=
    (hW.after hT.st.base.1.2.1 hT.st.base.1.1.1).callee (by tn)
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold Rv64mc.Proof.Runtime.MemsetT.InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hst0 := hT.st.base.1.2.2.1
  have hnx0 := hT.st.base.1.1.2.1
  rw [hT.wq, hT.wl] at hXT
  have hgo' := gwKB (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l) (l0 := l) (L := La)
    (n := nB5 env Ms + cA5) hgo hC hH hlim htop hal
  have hT1 := WalkT.T5.frame (a := top + 18446744073709551368#64) (v := M.getMem (top + 18446744073709551464#64))
    hT hC hH hlim (by tn) (by tn) ⟨by tn, by tn, by tn⟩
  have hT2 := WalkT.T5.frame (a := top + 18446744073709551376#64) (v := M.getMem (top + 18446744073709551472#64))
    hT1 hC hH hlim (by tn) (by tn) ⟨by tn, by tn, by tn⟩
  have hT3 := WalkT.T5.frame (a := top + 18446744073709551384#64) (v := M.getMem (top + 18446744073709551480#64))
    hT2 hC hH hlim (by tn) (by tn) ⟨by tn, by tn, by tn⟩
  have hX3 := ((hXT.frame hT.st hlim (by tn) (by tn)).frame hT1.st hlim (by tn) (by tn)).frame hT2.st hlim
    (by tn) (by tn) (a := top + 18446744073709551384#64) (v := M.getMem (top + 18446744073709551480#64))
  have n3 : env.next
      (((M.setMem (top + 18446744073709551368#64) (M.getMem (top + 18446744073709551464#64))).setMem
      (top + 18446744073709551376#64) (M.getMem (top + 18446744073709551472#64))).setMem
      (top + 18446744073709551384#64) (M.getMem (top + 18446744073709551480#64))) = env.next M := by
    unfold Env.next; rdm
  have hfit : ∀ (N x c' : Nat), N ≤ nB5 env Ms + x → x + c' ≤ cT5 → N + c' ≤ env.heapEnd.toNat :=
    fun N x c' h1 h2 => fitT (by unfold nB5 at h1; exact h1) h2 hSB.nx hCB.fit
  have hX := PLift.up (And.intro hT (And.intro hb (And.intro hV (And.intro hT3 n3))))
  have hY := PLift.up (And.intro hPL (And.intro h480 (And.intro hlb (And.intro hX3 (And.intro hfit hSB.ok)))))
  clear hT hb hV hT1 hT2 hT3 n3 hXT hX3 hPL h480 hlb hfit hSB
  rv_introT hR'
  rv_symT hp stop [946, 384] with [hL, hlim] using [hgo']
  · obtain ⟨hT, -, -⟩ := hX.down
    rw [h8]
    exact g192 _ _ (WalkT.x192_err hT.st hH hC hlim rfl)
  all_goals try wside
  all_goals obtain ⟨hPL, h480, hlb, hX3, hfit, hOk⟩ := hY.down
  · obtain ⟨hT, hb, hV, hT3, n3⟩ := hX.down
    have hlc : l.toNat < c.toNat := Nat.lt_of_le_of_ne hT.st.cl.2.1 fun e =>
      hc (by rw [hT.w70, hT.wc]; exact BitVec.eq_of_toNat_eq e)
    obtain ⟨hTF, nF⟩ := WalkT.push1 (v24 := 0#64) (v32 := R .x23) (v40 := R .x19)
      (w := M.getMem (top + 18446744073709550464#64) + 1#64)
      (a := R .x18 + (M.getMem (top + 18446744073709550464#64) <<< 5 +
        M.getMem (top + 18446744073709550464#64) <<< 4)) hT3 hC hH hlim hlc (by rw [h18, hT.w70, sh48]) hV
      (by rw [n3]) (by rdm; rw [MachineState.getMem_setMem_eq]) (by rdm; rw [MachineState.getMem_setMem_eq]) rfl
      (by rw [hT.w70])
    refine gJ _ _ ⟨⟨rfl, h8, hb.mono (by rw [nF, n3]), c, q, l, hTF, by simp only [Tactic.rf]; rw [hT.w70], h18⟩,
      hPL, by rw [hTF.w70]; rw [hT.wl] at hlb; exact hlb, ?_⟩
    rw [hTF.wq, hTF.wl]
    refine (xt_F7 hX3 hT3.st hlim hlc (by rw [h18, hT.w70, sh48]) hOk.ok hPL (col := 0) (by decide) rfl ?_).mono
      (Nat.le_add_right _ _)
    rw [h480]
  · obtain ⟨hT, hb, -, hT3, n3⟩ := hX.down
    have e := congrArg BitVec.toNat hc
    rw [hT.w70, hT.wc] at e
    rw [hT.wl] at hlb
    unfold GwPB GwP
    exact ⟨⟨rfl, rfl, hT3, hb.mono (by rw [n3])⟩, hX3, by omega,
      hfit _ cA5 _ hX3.nx (by unfold cT5; omega)⟩
  · obtain ⟨hT, -, hV, -, n3⟩ := hX.down
    unfold GwQB GwQ at hret1_16
    obtain ⟨⟨⟨c', q', hT1, hlc1⟩, hb1, hk1⟩, hXg⟩ := hret1_16
    have hn1 := hret1_14.1
    rw [n3] at hn1
    obtain ⟨hTF, nF⟩ := WalkT.push1 (v16 := m1.getMem (top + 18446744073709551384#64)) (v24 := 0#64)
      (v32 := R .x23) (v40 := R .x19) (w := m1.getMem (top + 18446744073709550464#64) + 1#64)
      (a := m1.getMem (top + 18446744073709551328#64) + (m1.getMem (top + 18446744073709550464#64) <<< 5 +
        m1.getMem (top + 18446744073709550464#64) <<< 4)) hT1 hC hH hlim hlc1 (by rw [hT1.wq, hT1.w70, sh48]) hV
      hn1 (by rw [hk1 _ (by tn) (by tn) (by tn)]; rdm; rw [MachineState.getMem_setMem_eq])
      (by rw [hk1 _ (by tn) (by tn) (by tn)]; rdm; rw [MachineState.getMem_setMem_eq])
      (by rw [hk1 _ (by tn) (by tn) (by tn), MachineState.getMem_setMem_eq]) (by rw [hT1.w70])
    rw [hT1.wq] at hXg
    refine gJ _ _ ⟨⟨rfl, h8, hb1.mono (by rw [nF]), c', q', l, hTF, by simp only [Tactic.rf]; rw [hT1.w70],
      by simp only [Tactic.rf]; exact hT1.wq⟩, hPL, by rw [hTF.w70]; rw [hT.wl] at hlb; exact hlb, ?_⟩
    rw [hTF.wq, hTF.wl]
    refine (xt_F7 hXg hT1.st hlim hlc1 (by rw [hT1.wq, hT1.w70, sh48]) hOk.ok hPL (col := 0) (by decide) rfl
      ?_).mono (Nat.le_refl _)
    rw [hk1 _ (by tn) (by tn) (by tn), MachineState.getMem_setMem_eq, h480]

set_option rv_sym.heap true in
/-- **Part D, labels 473 to 493, with no abort**: from `J473B`, the point cloned again, the second
    `multilinear_eval::<K>`, its `Err` into the result and `X192`, else `J494B`. -/
theorem d2aB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needK needE : Nat} (hnK : 1264 + needK ≤ need) (hnE : 1264 + needE ≤ need)
    (hcl : HoldsT env p L.clone.idx needK (Runtime.CloneB.ClonePreB env 16)
      (fun regs m r' m' => Runtime.CloneT.ClonePostT env 16 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.CloneB.cloneBudget 16 regs m) SretVecOut)
    (hme : HoldsT env p L.multilinearEvalK.idx needE (Multilinear.MultilinearEvalKB.PreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + Multilinear.MultilinearEvalKB.mlkBudget)
      (Rv64mc.Spec.Whir.SretOut 24))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) {Ms : MachineState} {c0 q0 rq rn : Word}
    {La : Model.LayoutRust} {bc : Model.BytecodeRust} (hH : H5 env top regs m Ms c0 q0)
    (hSB : SB5 env top regs m Ms c0 q0 rq rn La bc) (g192 : Goes env p i Q ret top rest regs m 384 X192)
    (gB : Goes env p i Q ret top rest regs m 988 (J494B Ms c0 q0 rq rn La)) :
    Goes env p i Q ret top rest regs m 946 (J473B Ms c0 q0 rq rn La) := by
  intro R M ⟨⟨hR, h8, hb, c, q, l, hT, h20, h18⟩, hPL, hlb, hXT⟩
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htl := top.isLt
  have hlay := env.layout
  have htop := hW.top_le
  have hend := hW.heapEnd_le
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hW' : Windows env (top + 18446744073709550352#64) M :=
    (hW.after hT.st.base.1.2.1 hT.st.base.1.1.1).callee (by tn)
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold Rv64mc.Proof.Runtime.MemsetT.InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hst0 := hT.st.base.1.2.2.1
  have hnx0 := hT.st.base.1.1.2.1
  rw [hT.wq, hT.wl] at hXT
  rw [hT.w70] at hlb
  have hck' := ckKB (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l + 1#64) (l0 := l) (L := La)
    (n := nB5 env Ms + cA5 + cGr5) hcl hC hH hlim htop hal
  have hme' := meKB (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l + 1#64) (l0 := l) (L := La)
    (n := nB5 env Ms + cA5 + cGr5 + cC5) hme hC hH hlim htop hal
  have hfit : ∀ (N x c' : Nat), N ≤ nB5 env Ms + x → x + c' ≤ cT5 → N + c' ≤ env.heapEnd.toNat :=
    fun N x c' h1 h2 => fitT (by unfold nB5 at h1; exact h1) h2 hSB.nx hCB.fit
  have hX := PLift.up (And.intro hT hb)
  have hY := PLift.up (And.intro hPL (And.intro hlb (And.intro hXT hfit)))
  clear hT hb hPL hlb hXT hfit hSB
  rv_introT hR'
  rv_symT hp stop [988, 384] with [hL, hlim] using [hck', hme']
  all_goals obtain ⟨hPL, hlb, hXT, hfit⟩ := hY.down
  · obtain ⟨hT, hb⟩ := hX.down
    unfold CkPB CkP
    exact ⟨⟨rfl, rfl, hb, hT⟩, hXT, hPL.2.1, hfit _ (cA5 + cGr5) _ (by have := hXT.nx; omega)
      (by unfold cT5; omega)⟩
  · unfold CkQB CkQ at hret1_16
    unfold MePB MeP
    exact ⟨⟨rfl, rfl, hret1_16.1.1, hret1_16.1.2.1, hret1_16.1.2.2⟩, hret1_16.2.1,
      hfit _ (cA5 + cGr5 + cC5) _ (by have := hret1_16.2.1.nx; omega) (by unfold cT5; omega)⟩
  all_goals unfold MeQB MeQ at hret2_16
  · unfold CkQB at hret1_16
    refine gB _ _ ⟨⟨rfl, h8, hret2_16.1.2.2, hret2_16.1.2.1, c, q, l, hret2_16.1.1, h20, h18⟩, hPL,
      hret2_16.2.2.trans hret1_16.2.2, by rw [hret2_16.1.1.w70]; exact hlb, ?_⟩
    rw [hret2_16.1.1.wq, hret2_16.1.1.wl]
    exact hret2_16.2.1
  · rw [h8]
    exact g192 _ _ (WalkT.x192_err hret2_16.1.1.st hH hC hlim rfl)

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.xt_F7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.xt_F7

/-- info: 'Rv64mc.Proof.WalkB.d1B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.d1B

/-- info: 'Rv64mc.Proof.WalkB.d2aB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.d2aB
