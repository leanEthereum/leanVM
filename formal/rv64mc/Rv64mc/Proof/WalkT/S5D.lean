/-
  Rv64mc.Proof.WalkT.S5D

  Part D of `walk`'s part `S5`, its first half (template labels 440 to 472): the first `multilinear_eval::<K>`'s `Err`
  into the result and `X192`; else the clone's header copied to `sp + 0x3f8`, the claims' header grown when full
  (`gwK`), the first public claim pushed at the claims' length (`push1`), to `J473`. `push1`, `F7` and `cwin` serve
  the second claim too.

  ## Main definitions

  * `G1`, `G2`, `F7`

  ## Main results

  * `T5.frame`, `push1`, `cwin`, `d1`
-/

import Rv64mc.Proof.WalkT.S5K
import Rv64mc.Proof.WalkT.S5Exit

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- `St5.heap` at an address equal to the claims' element `j`'s word `o`. -/
private theorem St5.heapA {Ms : MachineState} {c0 q0 c q l v a : Word} {j : Nat} (o : Nat)
    (h : St5 env ret top regs m Ms c0 q0 M c q l) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hj : j < c.toNat) (hl : l.toNat ≤ j) (ho : o + 8 ≤ 48)
    (ha : a = q + BitVec.ofNat 64 (48 * j + o)) : St5 env ret top regs m Ms c0 q0 (M.setMem a v) c q l := by
  subst ha; exact h.heap hC hlim hj hl ho

set_option hygiene false in
/-- Two addresses apart, as numbers. -/
local macro "nea" : tactic => `(tactic| (apply Tactic.ne_of_toNat; first
  | (rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  | omega))

set_option hygiene false in
/-- A read through stores, each apart from the address read. -/
local macro "rdm" : tactic => `(tactic| simp (disch := nea) only [MachineState.getMem_setMem_ne])

/-- **`T5` across a store into the frame** above the `Layout`, below the saved slots, apart from the claims'
    header. -/
theorem T5.frame {Ms : MachineState} {c0 q0 rq rn c q l l0 a v : Word}
    (h : T5 env ret top regs m Ms c0 q0 rq rn M c q l l0) (hC : Ctx env top regs m)
    (hH : H5 env top regs m Ms c0 q0) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hlo : top.toNat - 560 ≤ a.toNat) (hhi : a.toNat + 112 ≤ top.toNat)
    (hx : a.toNat ≠ top.toNat - 296 ∧ a.toNat ≠ top.toNat - 288 ∧ a.toNat ≠ top.toNat - 280) :
    T5 env ret top regs m Ms c0 q0 rq rn (M.setMem a v) c q l l0 := by
  have htl := top.isLt
  have k : ∀ c : Word, (top + c).toNat ≠ a.toNat → (M.setMem a v).getMem (top + c) = M.getMem (top + c) :=
    fun c hc => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat hc)
  refine ⟨h.st.frame hC hH hlim ((Nat.sub_le_sub_left (by decide) _).trans hlo) hhi
    (.inr ((Nat.sub_le_sub_left (by decide) _).trans hlo)) (by unfold W5; omega),
    by rw [k _ (by tn)]; exact h.w28, by rw [k _ (by tn)]; exact h.w30, by rw [k _ (by tn)]; exact h.w70,
    by rw [k _ (by tn)]; exact h.wc, by rw [k _ (by tn)]; exact h.wq, by rw [k _ (by tn)]; exact h.wl⟩

/-- The memory after a claim's first store, its header's length at `a + 16`. -/
abbrev G1 (B : MachineState) (a v16 : Word) : MachineState := B.setMem (a + 16#64) v16

/-- `G1` with the header's second word stored, read back from the frame copy. -/
abbrev G2 (B : MachineState) (top a v16 : Word) : MachineState :=
  (G1 B a v16).setMem (a + 8#64) ((G1 B a v16).getMem (top + 18446744073709551376#64))

/-- The memory after a claim's six stores at `a` (the header's words read back from the frame copy at `sp + 0x3f8`)
    and the length's store at `sp + 0x3d8`. -/
abbrev F7 (B : MachineState) (top a v16 v24 v32 v40 w : Word) : MachineState :=
  (((((G2 B top a v16).setMem a ((G2 B top a v16).getMem (top + 18446744073709551368#64))).setMem (a + 24#64)
    v24).setMem (a + 32#64) v32).setMem (a + 40#64) v40).setMem (top + 18446744073709551336#64) w

/-- **A claim pushed** at the claims' length `l`: its six words stored (the header copied from the clone at
    `sp + 0x458` through `sp + 0x3f8`), the length `l + 1` stored at `sp + 0x3d8`. -/
theorem push1 {Ms B S : MachineState} {c0 q0 rq rn c q l l0 a v16 v24 v32 v40 w : Word}
    (h : T5 env ret top regs m Ms c0 q0 rq rn B c q l l0) (hC : Ctx env top regs m)
    (hH : H5 env top regs m Ms c0 q0) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hlc : l.toNat < c.toNat) (ha : a = q + BitVec.ofNat 64 (48 * l.toNat))
    (hv : VecT env S (top + 18446744073709551464#64) 16) (hn : (env.next S).toNat ≤ (env.next B).toNat)
    (e0 : B.getMem (top + 18446744073709551368#64) = S.getMem (top + 18446744073709551464#64))
    (e8 : B.getMem (top + 18446744073709551376#64) = S.getMem (top + 18446744073709551472#64))
    (e16 : v16 = S.getMem (top + 18446744073709551480#64)) (hw : w = l + 1#64) :
    T5 env ret top regs m Ms c0 q0 rq rn (F7 B top a v16 v24 v32 v40 w) c q (l + 1#64) l0 ∧
      env.next (F7 B top a v16 v24 v32 v40 w) = env.next B := by
  have htl := top.isLt
  have hlay := env.layout
  have hS := h.st
  have hnB : (env.next B).toNat ≤ env.heapEnd.toNat := hS.base.1.1.2.1
  obtain ⟨w0, q1, q2, q3⟩ := hS.win (j := l.toNat) (o := 0) hlc (by omega)
  have ea : a.toNat = q.toNat + 48 * l.toNat := by rw [ha]; simpa using w0
  have hnx : (env.next B).toNat ≤ env.nextAddr.toNat := by omega
  have hnF : env.next (F7 B top a v16 v24 v32 v40 w) = env.next B := by
    unfold F7 G2 G1 Env.next; rdm
  have e3 : ∀ o : Nat, a + BitVec.ofNat 64 o = q + BitVec.ofNat 64 (48 * l.toNat + o) := fun o => by
    rw [ha, BitVec.add_assoc, ← BitVec.ofNat_add]
  have h7 : St5 env ret top regs m Ms c0 q0 (F7 B top a v16 v24 v32 v40 w) c q l := by
    refine St5.frame ?_ hC hH hlim (by tn) (by tn) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by unfold W5; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    refine St5.heapA 40 ?_ hC hlim hlc (Nat.le_refl _) (by omega) (e3 40)
    refine St5.heapA 32 ?_ hC hlim hlc (Nat.le_refl _) (by omega) (e3 32)
    refine St5.heapA 24 ?_ hC hlim hlc (Nat.le_refl _) (by omega) (e3 24)
    refine St5.heapA 0 ?_ hC hlim hlc (Nat.le_refl _) (by omega) (by rw [ha, Nat.add_zero])
    refine St5.heapA 8 ?_ hC hlim hlc (Nat.le_refl _) (by omega) (e3 8)
    exact St5.heapA 16 hS hC hlim hlc (Nat.le_refl _) (by omega) (e3 16)
  have hv' : VecT env (F7 B top a v16 v24 v32 v40 w) (q + BitVec.ofNat 64 (48 * l.toNat)) 16 := by
    rw [← ha]
    refine Layout.CloneFormsT.vecT_copy hv (.inl ⟨by rw [ea]; omega, by rw [ea]; omega⟩) (by rw [ea]; omega)
      (by rw [hnF]; exact hn) ?_ ?_ ?_ <;> unfold F7 G2 G1
    · rdm; rw [MachineState.getMem_setMem_eq]; exact e0
    · rdm; rw [MachineState.getMem_setMem_eq, e8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    · rdm; rw [MachineState.getMem_setMem_eq, e16]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨⟨⟨h7.base, h7.rel, push h7.cl hlc hv', h7.buf, h7.ent⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, hnF⟩ <;> unfold F7 G2 G1
  · rdm; exact h.w28
  · rdm; exact h.w30
  · rdm; exact h.w70
  · rdm; exact h.wc
  · rdm; exact h.wq
  · rw [MachineState.getMem_setMem_eq, hw]

/-- The claims' element `l`'s words: in a window, 8-byte aligned. -/
theorem cwin {Ms B : MachineState} {c0 q0 c q l : Word} (h : St5 env ret top regs m Ms c0 q0 B c q l)
    (hend : env.heapEnd.toNat ≤ 0x78000000) (hlc : l.toNat < c.toNat) :
    (∀ o : Nat, o + 8 ≤ 48 → o % 8 = 0 →
      inWindow (q + BitVec.ofNat 64 (48 * l.toNat) + BitVec.ofNat 64 o) 8 = true ∧
        (q + BitVec.ofNat 64 (48 * l.toNat) + BitVec.ofNat 64 o).toNat % 8 = 0) ∧
      inWindow (q + BitVec.ofNat 64 (48 * l.toNat)) 8 = true ∧ (q + BitVec.ofNat 64 (48 * l.toNat)).toNat % 8 = 0 := by
  have hnB : (env.next B).toNat ≤ env.heapEnd.toNat := h.base.1.1.2.1
  obtain ⟨w0, q1, q2, q3⟩ := h.win (j := l.toNat) (o := 0) hlc (by omega)
  have e0 : (q + BitVec.ofNat 64 (48 * l.toNat)).toNat = q.toNat + 48 * l.toNat := by simpa using w0
  refine ⟨fun o ho ho8 => ?_, inWindow_iff.2 (.inl ⟨by omega, by omega⟩), by omega⟩
  have e : (q + BitVec.ofNat 64 (48 * l.toNat) + BitVec.ofNat 64 o).toNat = q.toNat + 48 * l.toNat + o := by
    rw [toNat_add_ofNat (by omega), e0]
  exact ⟨inWindow_iff.2 (.inl ⟨by omega, by omega⟩), by omega⟩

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
  | (unfold GwQ at hret1_16
     obtain ⟨⟨c', q', hT1, hlc1⟩, -, -⟩ := hret1_16
     rw [show m1.getMem (top + 18446744073709551328#64) + (m1.getMem (top + 18446744073709550464#64) <<< 5 +
       m1.getMem (top + 18446744073709550464#64) <<< 4) = q' + BitVec.ofNat 64 (48 * l.toNat) by
       rw [hT1.wq, hT1.w70, sh48]]
     first
       | exact ((cwin hT1.st hend hlc1).1 _ (by decide) (by decide)).1
       | exact ((cwin hT1.st hend hlc1).1 _ (by decide) (by decide)).2
       | exact (cwin hT1.st hend hlc1).2.1
       | exact (cwin hT1.st hend hlc1).2.2))

set_option rv_sym.heap true in
/-- **Part D, labels 440 to 472**: from `J440`, the `Err` exit, or the first public claim pushed, to `J473`. -/
theorem d1 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG : Nat} (hnG : 1264 + needG ≤ need)
    (hgo : Runtime.GrowOneT.GrowOneSpecT env 8 48 p L.rawVecColumnClaim_GrowOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {Ms : MachineState} {c0 q0 rq rn : Word} (hH : H5 env top regs m Ms c0 q0)
    (g192 : Goes env p i Q ret top rest regs m 384 X192)
    (gJ : Goes env p i Q ret top rest regs m 946 (J473 Ms c0 q0 rq rn)) :
    Goes env p i Q ret top rest regs m 880 (J440 Ms c0 q0 rq rn) := by
  intro R M ⟨hR, h8, hb, hV, c, q, l, hT, h18⟩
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
  have hgo' := gwK (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l) (l0 := l) hgo hC hH hlim htop hal
  have hT3 : T5 env ret top regs m Ms c0 q0 rq rn
      (((M.setMem (top + 18446744073709551368#64) (M.getMem (top + 18446744073709551464#64))).setMem
      (top + 18446744073709551376#64) (M.getMem (top + 18446744073709551472#64))).setMem
      (top + 18446744073709551384#64) (M.getMem (top + 18446744073709551480#64))) c q l l :=
    T5.frame (T5.frame (T5.frame hT hC hH hlim (by tn) (by tn) ⟨by tn, by tn, by tn⟩) hC hH hlim (by tn) (by tn)
      ⟨by tn, by tn, by tn⟩) hC hH hlim (by tn) (by tn) ⟨by tn, by tn, by tn⟩
  have n3 : env.next
      (((M.setMem (top + 18446744073709551368#64) (M.getMem (top + 18446744073709551464#64))).setMem
      (top + 18446744073709551376#64) (M.getMem (top + 18446744073709551472#64))).setMem
      (top + 18446744073709551384#64) (M.getMem (top + 18446744073709551480#64))) = env.next M := by
    unfold Env.next; rdm
  have hX := PLift.up (And.intro hT (And.intro hb (And.intro hV (And.intro hT3 n3))))
  clear hT hb hV hT3 n3
  rv_introT hR'
  rv_symT hp stop [946, 384] with [hL, hlim] using [hgo']
  · obtain ⟨hT, -, -⟩ := hX.down
    rw [h8]
    exact g192 _ _ (x192_err hT.st hH hC hlim rfl)
  all_goals try wside
  · obtain ⟨hT, hb, hV, hT3, n3⟩ := hX.down
    have hlc : l.toNat < c.toNat := Nat.lt_of_le_of_ne hT.st.cl.2.1 fun e =>
      hc (by rw [hT.w70, hT.wc]; exact BitVec.eq_of_toNat_eq e)
    obtain ⟨hTF, nF⟩ := push1 (v24 := 0#64) (v32 := R .x23) (v40 := R .x19)
      (w := M.getMem (top + 18446744073709550464#64) + 1#64)
      (a := R .x18 + (M.getMem (top + 18446744073709550464#64) <<< 5 +
        M.getMem (top + 18446744073709550464#64) <<< 4)) hT3 hC hH hlim hlc (by rw [h18, hT.w70, sh48]) hV
      (by rw [n3]) (by rdm; rw [MachineState.getMem_setMem_eq]) (by rdm; rw [MachineState.getMem_setMem_eq]) rfl
      (by rw [hT.w70])
    exact gJ _ _ ⟨rfl, h8, hb.mono (by rw [nF, n3]), c, q, l, hTF, by simp only [Tactic.rf]; rw [hT.w70], h18⟩
  · obtain ⟨-, hb, -, hT3, n3⟩ := hX.down
    unfold GwP
    exact ⟨rfl, rfl, hT3, hb.mono (by rw [n3])⟩
  · obtain ⟨hT, -, hV, hT3, n3⟩ := hX.down
    unfold GwQ at hret1_16
    obtain ⟨⟨c', q', hT1, hlc1⟩, hb1, hk1⟩ := hret1_16
    have hn1 := hret1_14.1
    rw [n3] at hn1
    obtain ⟨hTF, nF⟩ := push1 (v16 := m1.getMem (top + 18446744073709551384#64)) (v24 := 0#64) (v32 := R .x23)
      (v40 := R .x19) (w := m1.getMem (top + 18446744073709550464#64) + 1#64)
      (a := m1.getMem (top + 18446744073709551328#64) + (m1.getMem (top + 18446744073709550464#64) <<< 5 +
        m1.getMem (top + 18446744073709550464#64) <<< 4)) hT1 hC hH hlim hlc1 (by rw [hT1.wq, hT1.w70, sh48]) hV
      hn1 (by rw [hk1 _ (by tn) (by tn) (by tn)]; rdm; rw [MachineState.getMem_setMem_eq])
      (by rw [hk1 _ (by tn) (by tn) (by tn)]; rdm; rw [MachineState.getMem_setMem_eq])
      (by rw [hk1 _ (by tn) (by tn) (by tn), MachineState.getMem_setMem_eq]) (by rw [hT1.w70])
    exact gJ _ _ ⟨rfl, h8, hb1.mono (by rw [nF]), c', q', l, hTF, by simp only [Tactic.rf]; rw [hT1.w70],
      by simp only [Tactic.rf]; exact hT1.wq⟩

end Rv64mc.Proof.WalkT
