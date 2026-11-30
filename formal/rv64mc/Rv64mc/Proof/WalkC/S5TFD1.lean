/-
  Rv64mc.Proof.WalkC.S5TFD1

  Part C of the tail of `walk`'s combined part `S5C`, its second half (template labels 416 to 439), `WalkB.c2B`
  re-run with the functional fact: `from_elem` of the public point's length (`n` zeros, fresh), the challenge stored
  as its first element (`elist_set0`: the buffer holds `pubPt`, `SrcF`, the second clone's source), `clone` (the
  clone at `sp + 0x458` holds it, fresh, above the claims' buffer), `multilinear_eval::<K>` of the halves' low words
  at the challenge (`Ok`, the line `pubV`), to `J440C`.

  ## Main definitions

  * `PtF`, `SrcF`, `J440C`

  ## Main results

  * `elist_set0`, `pubPt_limbs`, `c2C`
-/

import Rv64mc.Proof.WalkC.S5TFC

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Goes Ctx tr sp St5 T5 H5 W5 RowsS J416 J440 X192)
open Rv64mc.Proof.WalkW (InvW Gh GhOk RunEq Sep5 kKec)
open Rv64mc.Proof.WalkB (CtxB SB5 XT5 nB5 cL5 cC5 cA5 cT5 cFe5 cMl5 J416B J440B FePB FeQB CkPB CkQB MePB MeQB fitT)
open Rv64mc.Spec.Walk.Execution (PreAl)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **Two stores at an `E` list's first element** give the list with it replaced. -/
theorem elist_set0 {M : MachineState} {a v1 v2 : Word} {es : List (Word × Word)} (h : EListAt M a es)
    (h0 : 0 < es.length) :
    EListAt ((M.setMem a v1).setMem (a + 8#64) v2) a (es.set 0 (v1, v2)) := by
  have hw := h.1
  simp only [Layouts.E.byteSize] at hw
  have e8 : (a + 8#64).toNat = a.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨by rw [List.length_set]; exact h.1, fun k hk => ?_⟩
  rw [List.length_set] at hk
  have hk' := h.2 k hk
  simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, BitVec.add_zero] at hk' ⊢
  have ek : (a + BitVec.ofNat 64 (16 * k)).toNat = a.toNat + 16 * k := toNat_add_ofNat (by omega)
  have ek8 : (a + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8).toNat = a.toNat + 16 * k + 8 := by
    rw [toNat_add_ofNat (by rw [ek]; omega), ek]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [List.getElem_set_self, Nat.mul_zero, BitVec.add_zero]
    refine ⟨?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8]; omega)), MachineState.getMem_setMem_eq]
    · rw [show a + 8#64 = a + BitVec.ofNat 64 8 from rfl, MachineState.getMem_setMem_eq]
  · rw [List.getElem_set_ne (by omega)]
    refine ⟨?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ek, e8]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ek]; omega))]
      exact hk'.1
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ek8, e8]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ek8]; omega))]
      exact hk'.2

/-- The public point's limbs: `n` zero limbs, the challenge's first. -/
theorem pubPt_limbs (ch : E) (n : Nat) :
    (pubPt ch n).map Model.limbs = (List.replicate n (0#64, 0#64)).set 0 (Model.limbs ch) := by
  unfold pubPt
  rw [List.map_set, List.map_replicate, Model.limbs_zero]
  rfl

/-- **The public point's clone** at `sp + 0x458` at `M`: its elements the public point's, allocated, above the claims'
    buffer (header at `sp + 0x3c8`). -/
def PtF (env : Env) (top : Word) (M : MachineState) (ch : E) (nn : Nat) : Prop :=
  EListAt M (vecPtr M (top + 18446744073709551464#64)) ((pubPt ch nn).map Model.limbs) ∧
    env.Live M (vecPtr M (top + 18446744073709551464#64)) (16 * nn) ∧
    ((M.getMem (top + 18446744073709551320#64)).toNat = 0 ∨
      (M.getMem (top + 18446744073709551328#64)).toNat + 48 * (M.getMem (top + 18446744073709551320#64)).toNat ≤
        (vecPtr M (top + 18446744073709551464#64)).toNat)

/-- **The public point's source buffer** at `p` at `M`: its elements the public point's, allocated, apart from the
    claims' buffer (header at `sp + 0x3c8`). -/
def SrcF (env : Env) (top : Word) (M : MachineState) (p : Word) (ch : E) (nn : Nat) : Prop :=
  EListAt M p ((pubPt ch nn).map Model.limbs) ∧ env.Live M p (16 * nn) ∧
    ((M.getMem (top + 18446744073709551320#64)).toNat = 0 ∨
      (M.getMem (top + 18446744073709551328#64)).toNat + 48 * (M.getMem (top + 18446744073709551320#64)).toNat ≤
        p.toNat ∨ p.toNat + 16 * nn ≤ (M.getMem (top + 18446744073709551328#64)).toNat)

/-- **After the first `multilinear_eval::<K>`** (label 440): `J440B` with `FT`, no public claim pushed, the
    challenge's limbs in `s8`, `s9`, the halves' high words in `s4`, `s5`, the length in `s11`, the result `Ok` (`a0`)
    with the low line's limbs in `s7`, `s3`, the clone `PtF` of capacity `s11`. -/
def J440C (Ms : MachineState) (c0 q0 rq rn : Word) (La : Model.LayoutRust) : InvW :=
  fun bc pi pf env ret top regs m R M => J440B Ms c0 q0 rq rn La env ret top regs m R M ∧
    FT env bc pi pf ret top regs m Ms c0 q0 rq rn 0 (fun ch nn =>
      R .x24 = (Model.limbs ch).1 ∧ R .x25 = (Model.limbs ch).2 ∧
      R .x20 = (Model.digestHalvesRust pi).1.2 ∧ R .x21 = (Model.digestHalvesRust pi).2.2 ∧ (R .x27).toNat = nn ∧
      R .x10 = 0#64 ∧
      R .x23 = (Model.limbs (pubV (Model.digestHalvesRust pi).1.1 (Model.digestHalvesRust pi).2.1 ch)).1 ∧
      R .x19 = (Model.limbs (pubV (Model.digestHalvesRust pi).1.1 (Model.digestHalvesRust pi).2.1 ch)).2 ∧
      vecCap M (top + 18446744073709551464#64) = R .x27 ∧ PtF env top M ch nn ∧ SrcF env top M (R .x22) ch nn) M

/-- **`Keep5N` through a store at or above the first memory's `NEXT`**, below `top`, not into `NEXT`. -/
theorem Keep5N.set_fresh {top a v : Word} {M X : MachineState} {lo hi : Nat} (h : Keep5N env top M X lo hi)
    (ha : (env.next M).toNat ≤ a.toNat) (ht : a.toNat < top.toNat) (hn : a ≠ env.nextAddr) :
    Keep5N env top M (X.setMem a v) lo hi := by
  have ne : ∀ b : Word, b.toNat ≠ a.toNat → (X.setMem a v).getMem b = X.getMem b :=
    fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat hb)
  refine ⟨?_, fun b hb ho => (ne b (by omega)).trans (h.2.1 b hb ho), fun b hb => (ne b (by omega)).trans (h.2.2 b hb)⟩
  unfold Env.next; rw [MachineState.getMem_setMem_ne (Ne.symm hn)]; exact h.1

/-- An out of `n` bytes at the register `a0`, at `top - k`. -/
theorem outR {top b : Word} {r : Reg → Word} {n k : Nat} (h : InRange (r .x10) n b)
    (e : (r .x10).toNat = top.toNat - k) :
    top.toNat - k ≤ b.toNat ∧ b.toNat < top.toNat - k + n := by
  unfold InRange at h; omega

/-- **Part C, labels 416 to 439, functionally and with no abort**: from `J416C` through `from_elem` (never empty),
    the challenge stored, `clone` and `multilinear_eval::<K>` to `J440C`. -/
theorem c2C (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needF needC needE : Nat} (hnF : 1264 + needF ≤ need) (hnC : 1264 + needC ≤ need)
    (hnE : 1264 + needE ≤ need)
    (hfe : HoldsT env p L.fromElemGlobal.idx needF (Runtime.FromElemB.FromElemPreB env)
      (fun regs m r' m' => Runtime.CloneT.ClonePostT env 16 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.FromElemB.feBudget regs m) SretVecOut)
    (hfeF : Runtime.FromElemEW.FnT env p L.fromElemGlobal.idx needF)
    (hcl : HoldsT env p L.clone.idx needC (Runtime.CloneB.ClonePreB env 16)
      (fun regs m r' m' => Runtime.CloneT.ClonePostT env 16 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.CloneB.cloneBudget 16 regs m) SretVecOut)
    (hclF : Runtime.CloneEF.CloneSpecF env p L.clone.idx needC)
    (hme : HoldsT env p L.multilinearEvalK.idx needE (Multilinear.MultilinearEvalKB.PreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + Multilinear.MultilinearEvalKB.mlkBudget)
      (Rv64mc.Spec.Whir.SretOut 24))
    (hmeF : Multilinear.MultilinearEvalKW.FnT env p L.multilinearEvalK.idx needE)
    (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) {Ms : MachineState} {c0 q0 rq rn : Word}
    {La : Model.LayoutRust} {bcL : Model.BytecodeRust} (hH : H5 env top regs m Ms c0 q0)
    (hSB : SB5 env top regs m Ms c0 q0 rq rn La bcL)
    (gJ : Goes env p i Q ret top rest regs m 880 (J440C Ms c0 q0 rq rn La bc pi pf)) :
    Goes env p i Q ret top rest regs m 832 (J416C Ms c0 q0 rq rn La bc pi pf) := by
  intro R M ⟨⟨⟨hR, h8, c, q, l, hT, h18⟩, hPL, hlb, hXT⟩, hF⟩
  obtain ⟨g, bus, evs, tk, M1, ch, nn, hrun, hgh, hsep, hT1, hB1, hn1, hKF, hcc, hx24, hx25, hx26, hx20, hx19,
    hx21, hx12⟩ := hF
  rw [hT.wc, hT.wq, hT.wl] at hcc
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htl := top.isLt
  have hlay := env.layout
  have htop := hW.top_le
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hW' : Windows env (top + 18446744073709550352#64) M :=
    (hW.after hT.st.base.1.2.1 hT.st.base.1.1.1).callee (by tn)
  have hend := hW.heapEnd_le
  have hst0 := hT.st.base.1.2.2.1
  have hnx0 := hT.st.base.1.1.2.1
  rw [hT.wq, hT.wl] at hXT
  rw [hT.wl] at hlb
  have hfe' := feKC (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l) (l0 := l) (L := La)
    (n := nB5 env Ms) hfe hfeF hC hH hlim htop hal
  have hck' := ckKC (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l) (l0 := l) (L := La)
    (n := nB5 env Ms + cFe5) hcl hclF hC hH hlim htop hal ((pubPt ch nn).map Model.limbs)
  have hme' := meKC (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l) (l0 := l) (L := La)
    (n := nB5 env Ms + cFe5 + cC5) hme hmeF hC hH hlim htop hal
  have hfit : ∀ (N x c' : Nat), N ≤ nB5 env Ms + x → x + c' ≤ cT5 → N + c' ≤ env.heapEnd.toNat :=
    fun N x c' h1 h2 => fitT (by unfold nB5 at h1; exact h1) h2 hSB.nx hCB.fit
  have hX := PLift.up (And.intro hT hXT)
  have hY := PLift.up (And.intro hPL (And.intro hlb hfit))
  have hZ := PLift.up (And.intro hcc (And.intro hKF (And.intro hn1 (And.intro hx24 (And.intro hx25
    (And.intro hx26 (And.intro hx19 hx12)))))))
  clear hT hXT hPL hlb hfit hSB hcc hKF hn1 hx24 hx25 hx26 hx19 hx12
  rv_introT hR'
  rv_symT hp stop [880, 1472] with [hL, hlim] using [hfe', hck', hme']
  · obtain ⟨hT, hXT⟩ := hX.down
    obtain ⟨hPL, -, hfit⟩ := hY.down
    unfold FePB WalkT.FeP
    refine ⟨⟨rfl, rfl, hT⟩, hXT, hPL.2.1, hfit _ 0 _ (by have := hXT.nx; omega) ?_⟩
    unfold cT5 cA5; omega
  · exfalso
    unfold FeQC FeQB at hret1_16
    have h1 := hY.down.1.1
    have e : m1.getMem (top + 18446744073709551360#64) = R .x12 := hret1_16.1.2.2
    rw [e] at hc
    rw [hc] at h1
    simp at h1
  all_goals (unfold FeQC at hret1_16; obtain ⟨hret1_16, hEL1, hFr1⟩ := hret1_16; unfold FeQB at hret1_16)
  · exact (WalkT.fe2 (v1 := 0#64) (v2 := 0#64) hret1_16.1 hC hlim hend hc).1
  · exact (WalkT.fe2 (v1 := 0#64) (v2 := 0#64) hret1_16.1 hC hlim hend hc).2.1
  · exact (WalkT.fe2 (v1 := 0#64) (v2 := 0#64) hret1_16.1 hC hlim hend hc).2.2.1
  · exact (WalkT.fe2 (v1 := 0#64) (v2 := 0#64) hret1_16.1 hC hlim hend hc).2.2.2.1
  · exact (WalkT.fe2 hret1_16.1 hC hlim hend hc).2.2.2.2.1.st.base.1.2.2.1
  · exact (WalkT.fe2 hret1_16.1 hC hlim hend hc).2.2.2.2.1.st.base.1.1.2.1
  · obtain ⟨-, -, -, -, hT2, hn2, hb2⟩ := WalkT.fe2 (v1 := R .x24) (v2 := R .x25) hret1_16.1 hC hlim hend hc
    obtain ⟨hPL, -, hfit⟩ := hY.down
    have hX2 := WalkB.xt_fe2 (v1 := R .x24) (v2 := R .x25) hret1_16.1 hret1_16.2.1 hlim hc
    have e3f0 : m1.getMem (top + 18446744073709551360#64) = R .x12 := hret1_16.2.2
    unfold CkPC
    refine ⟨by
      unfold CkPB WalkT.CkP
      refine ⟨⟨rfl, rfl, hb2, hT2⟩, hX2, ?_, hfit _ cFe5 _ hX2.nx ?_⟩
      · rw [e3f0]; exact hPL.2.1
      · unfold cT5 cA5; omega, ?_⟩
    obtain ⟨-, -, -, hx24, hx25, -, -, hx12⟩ := hZ.down
    have hnm1 : (env.next m1).toNat ≤ env.heapEnd.toNat := by
      have h := hret1_16.1; unfold WalkT.FeQ at h; exact h.1.st.base.1.1.2.1
    have hl0 : 0 < nn := by have := hPL.1; rw [hx12] at this; omega
    change EListAt m1 (m1.getMem (top + 18446744073709551352#64)) (List.replicate (R .x12).toNat (0#64, 0#64))
      at hEL1
    change (R .x12).toNat = 0 ∨ env.Fresh M m1 (m1.getMem (top + 18446744073709551352#64)) ((R .x12).toNat * 16)
      at hFr1
    rw [hx12] at hEL1 hFr1
    have hE2 := elist_set0 (v1 := R .x24) (v2 := R .x25) hEL1 (by rw [List.length_replicate]; exact hl0)
    have hlen : ((pubPt ch nn).map Model.limbs).length = nn := by
      unfold pubPt; rw [List.length_map, List.length_set, List.length_replicate]
    unfold Runtime.CloneEF.Src
    refine ⟨?_, ?_, .inr (.inl ?_)⟩
    · change EListAt _ (m1.getMem (top + 18446744073709551352#64)) _
      rw [pubPt_limbs, show Model.limbs ch = (R .x24, R .x25) by rw [hx24, hx25]]
      exact hE2
    · change (m1.getMem (top + 18446744073709551360#64)).toNat = _
      rw [e3f0, hx12, hlen]
    · change (m1.getMem (top + 18446744073709551352#64)).toNat + 16 * _ ≤ (top + 18446744073709551464#64).toNat
      rw [hlen]
      rcases hFr1 with h0 | ⟨-, h1⟩
      · omega
      · have : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
        omega
  · rw [(WalkT.fe2 hret1_16.1 hC hlim hend hc).2.2.2.2.2.1]; exact hret1_14.1
  · unfold CkQC at hret2_16
    obtain ⟨hret2_16, -⟩ := hret2_16
    unfold CkQB WalkT.CkQ at hret2_16; exact hret2_16.1.1.st.base.1.1.2.1
  · unfold CkQC at hret2_16
    obtain ⟨hret2_16, -⟩ := hret2_16
    unfold CkQB WalkT.CkQ at hret2_16
    have hfit := hY.down.2.2
    unfold MePB WalkT.MeP
    exact ⟨⟨rfl, rfl, hret2_16.1.1, hret2_16.1.2.1, hret2_16.1.2.2⟩, hret2_16.2.1,
      hfit _ (cFe5 + cC5) _ (by have := hret2_16.2.1.nx; omega) (by unfold cT5 cA5; omega)⟩
  · have a1 := hret1_14.1
    have a2 := hret2_14.1
    rw [(WalkT.fe2 (v1 := R .x24) (v2 := R .x25) hret1_16.1 hC hlim hend hc).2.2.2.2.2.1] at a2
    omega
  · unfold MeQC at hret3_16
    obtain ⟨hret3_16, hRes3⟩ := hret3_16
    unfold MeQB WalkT.MeQ at hret3_16
    unfold CkQC at hret2_16
    obtain ⟨hret2_16, hEL2, hcap2, hFr2⟩ := hret2_16
    unfold CkQB at hret2_16
    obtain ⟨hPL, hlb, -⟩ := hY.down
    have e3f0 : m1.getMem (top + 18446744073709551360#64) = R .x12 := hret1_16.2.2
    have e468 := hret2_16.2.2
    refine gJ _ _ ⟨⟨⟨rfl, h8, hret3_16.1.2.2, hret3_16.1.2.1, c, q, l, hret3_16.1.1, h18⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
    · show WalkB.PubLen5 La (MachineState.getMem m1 (top + 18446744073709551360#64)).toNat
      rw [e3f0]; exact hPL
    · exact hret3_16.2.2.trans e468
    · rw [hret3_16.1.1.wl]; exact hlb
    · rw [hret3_16.1.1.wq, hret3_16.1.1.wl]
      exact hret3_16.2.1.mono (by unfold cA5; omega)
    obtain ⟨hcc, hKF, hn1, hx24, hx25, hx26, hx19, hx12⟩ := hZ.down
    have hfe2 := WalkT.fe2 (v1 := R .x24) (v2 := R .x25) hret1_16.1 hC hlim hend hc
    have hFe := hret1_16.1
    unfold WalkT.FeQ at hFe
    have hnm1 : (env.next m1).toNat ≤ env.heapEnd.toNat := hFe.1.st.base.1.1.2.1
    have hl0 : 0 < nn := by have := hPL.1; rw [hx12] at this; omega
    change (R .x12).toNat = 0 ∨ env.Fresh M m1 (m1.getMem (top + 18446744073709551352#64)) ((R .x12).toNat * 16)
      at hFr1
    rw [hx12] at hFr1
    obtain ⟨hF1a, hF1b⟩ := hFr1.resolve_left (by omega)
    have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
    have e272 : (top + 18446744073709551344#64).toNat = top.toNat - 272 := by tn
    have e152 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
    have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
    have o1 : ∀ (r : Reg → Word) (X : MachineState) a, r .x10 = top + 18446744073709551344#64 → SretVecOut r X a →
        top.toNat - 272 ≤ a.toNat ∧ a.toNat < top.toNat - 248 := fun r X a e ha => by
      unfold SretVecOut InRange at ha; rw [e, e272] at ha; simp only [Layouts.Vec.byteSize] at ha; omega
    have o2 : ∀ (r : Reg → Word) (X : MachineState) a, r .x10 = top + 18446744073709551464#64 → SretVecOut r X a →
        top.toNat - 152 ≤ a.toNat ∧ a.toNat < top.toNat - 128 := fun r X a e ha => by
      unfold SretVecOut InRange at ha; rw [e, e152] at ha; simp only [Layouts.Vec.byteSize] at ha; omega
    have o3 : ∀ (r : Reg → Word) (X : MachineState) a, r .x10 = top + 18446744073709551056#64 →
        Rv64mc.Spec.Whir.SretOut 24 r X a → top.toNat - 560 ≤ a.toNat ∧ a.toNat < top.toNat - 536 :=
      fun r X a e ha => by
        unfold Rv64mc.Spec.Whir.SretOut InRange at ha; rw [e, es] at ha; omega
    have hB16 := hF1b
    have hBl : (m1.getMem (top + 18446744073709551352#64)).toNat + 16 ≤ env.heapEnd.toNat := by omega
    have hB8 : (m1.getMem (top + 18446744073709551352#64) + 8#64).toNat =
        (m1.getMem (top + 18446744073709551352#64)).toNat + 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hnst := hfe2.2.2.2.2.2.1
    have hTst := hfe2.2.2.2.2.1
    have hnB : m1.getMem (top + 18446744073709551352#64) ≠ env.nextAddr := Tactic.ne_of_toNat (by omega)
    have hnB8 : m1.getMem (top + 18446744073709551352#64) + 8#64 ≠ env.nextAddr :=
      Tactic.ne_of_toNat (by rw [hB8]; omega)
    have hK1 : Keep5N env top M m1 (q.toNat + 48 * l.toNat) (q.toNat + 48 * c.toNat) := by
      refine keep5N_frame hret1_14 hnx0 (by rw [esp]; omega) (by rw [esp]; omega) fun a ha => ?_
      have := o1 _ _ a rfl ha
      omega
    have hK2 : Keep5N env top M ((m1.setMem (m1.getMem (top + 18446744073709551352#64)) (R .x24)).setMem
        (m1.getMem (top + 18446744073709551352#64) + 8#64) (R .x25))
        (q.toNat + 48 * l.toNat) (q.toNat + 48 * c.toNat) :=
      (hK1.set_fresh (by omega) (by omega) hnB).set_fresh (by rw [hB8]; omega) (by rw [hB8]; omega) hnB8
    have hn2 := hret2_14.1
    have hn2e := hret2_14.2.1
    rw [hnst] at hn2
    have hK3 : Keep5N env top ((m1.setMem (m1.getMem (top + 18446744073709551352#64)) (R .x24)).setMem
        (m1.getMem (top + 18446744073709551352#64) + 8#64) (R .x25)) m2
        (q.toNat + 48 * l.toNat) (q.toNat + 48 * c.toNat) := by
      refine keep5N_frame hret2_14 (by rw [hnst]; exact hnm1) (by rw [esp]; omega) (by rw [esp]; omega) fun a ha => ?_
      have := o2 _ _ a rfl ha
      omega
    have hK4 : Keep5N env top m2 m3 (q.toNat + 48 * l.toNat) (q.toNat + 48 * c.toNat) := by
      refine keep5N_frame hret3_14 hn2e (by rw [esp]; omega) (by rw [esp]; omega) fun a ha => ?_
      have := o3 _ _ a rfl ha
      omega
    have hw : ∀ b : Word, (WalkW.W5F top b ∨ TW top b) → top.toNat - 1200 ≤ b.toNat ∧
        (b.toNat < top.toNat - 752 ∨ top.toNat - 368 ≤ b.toNat ∧ b.toNat < top.toNat - 336) := fun b hb => by
      unfold WalkW.W5F TW at hb; omega
    have hKF3 : KF top Ms M1 m3 := by
      refine ((((hKF.frame fun b hb => callK hret1_14 hlim (by have := hw b hb; omega) fun ho => by
        have := o1 _ _ b rfl ho; have := hw b hb; omega).set ⟨by omega, by omega, by unfold TW; omega⟩).set
        ⟨by rw [hB8]; omega, by rw [hB8]; omega, by unfold TW; rw [hB8]; omega⟩).frame fun b hb =>
          callK hret2_14 hlim (by have := hw b hb; omega) fun ho => by
            have := o2 _ _ b rfl ho; have := hw b hb; omega).frame fun b hb =>
          callK hret3_14 hlim (by have := hw b hb; omega) fun ho => by
            have := o3 _ _ b rfl ho; have := hw b hb; omega
    change ResultEAt m3 (top + 18446744073709551056#64) (Model.multilinearEvalRust [Model.eNew (R .x26),
      Model.eNew (R .x19)] [Model.ofLimbsW (R .x24, R .x25)]) at hRes3
    rw [hx26, hx19, hx24, hx25, show ((Model.limbs ch).1, (Model.limbs ch).2) = Model.limbs ch from rfl,
      Model.ofLimbsW_limbs, pubV_eq] at hRes3
    obtain ⟨t0, ev⟩ := hRes3
    simp only [Layouts.ResultE.tagOffset, Layouts.ResultE.Ok.tag, Layouts.ResultE.Ok.f0, EAt, Layouts.E.c0,
      Layouts.E.c1, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] at t0 ev
    change (m1.getMem (top + 18446744073709551360#64)).toNat = 0 ∨ env.Fresh _ m2
      (vecPtr m2 (top + 18446744073709551464#64)) ((m1.getMem (top + 18446744073709551360#64)).toNat * 16) at hFr2
    rw [e3f0, hx12] at hFr2
    obtain ⟨hF2a, hF2b⟩ := hFr2.resolve_left (by omega)
    have hlen : ((pubPt ch nn).map Model.limbs).length = nn := by
      unfold pubPt; rw [List.length_map, List.length_set, List.length_replicate]
    have k3 : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → (b.toNat < top.toNat - 560 ∨ top.toNat - 536 ≤ b.toNat) →
        m3.getMem b = m2.getMem b := fun b h1 h2' =>
      callK hret3_14 hlim h1 fun ho => by have := o3 _ _ b rfl ho; omega
    have ep : vecPtr m3 (top + 18446744073709551464#64) = vecPtr m2 (top + 18446744073709551464#64) := by
      unfold vecPtr
      exact k3 _ (by simp only [Layouts.Vec.ptr]; rw [toNat_add_ofNat (by omega), e152]; omega)
        (.inr (by simp only [Layouts.Vec.ptr]; rw [toNat_add_ofNat (by omega), e152]; omega))
    have hcl := hTst.st.cl.1
    refine ⟨g, bus, evs, tk, M1, ch, nn, hrun, hgh, hsep, hT1, hB1,
      hn1.trans (hret1_14.1.trans (hn2.trans hret3_14.1)), hKF3, ?_,
      hx24, hx25, hx20, hx21, ?_, t0, ev.1, ev.2, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hret3_16.1.1.wc, hret3_16.1.1.wq, hret3_16.1.1.wl]
      exact ((hcc.keep hK2).keep hK3).keep hK4
    · show (m1.getMem (top + 18446744073709551360#64)).toNat = nn
      rw [e3f0, hx12]
    · change vecCap m2 (top + 18446744073709551464#64) = m1.getMem (top + 18446744073709551360#64) at hcap2
      show vecCap m3 (top + 18446744073709551464#64) = m1.getMem (top + 18446744073709551360#64)
      unfold vecCap at hcap2 ⊢
      simp only [Layouts.Vec.cap, BitVec.add_zero] at hcap2 ⊢
      rw [k3 _ (by rw [e152]; omega) (.inr (by rw [e152]; omega))]
      exact hcap2
    · rw [ep]
      refine hEL2.keep fun b hb => hret3_14.getMem_below_next hret2_14.2.1 ?_ fun ho => ?_
      · unfold InRange at hb; rw [hlen] at hb; simp only [Layouts.E.byteSize] at hb ⊢; omega
      · have := o3 _ _ b rfl ho; unfold InRange at hb; simp only [Layouts.E.byteSize, hlen] at hb
        have := hF2b; omega
    · rw [ep]; unfold Env.Live; have := hret3_14.1; omega
    · rw [ep, hret3_16.1.1.wc, hret3_16.1.1.wq]
      rcases hcl with h0 | ⟨-, h2', -⟩
      · exact .inl h0
      · right; unfold Env.Live at h2'; omega
    · change SrcF env top m3 (m1.getMem (top + 18446744073709551352#64)) ch nn
      have hn3 := hret3_14.1
      have hcl0 := hX.down.1.st.cl.1
      refine ⟨?_, by unfold Env.Live; omega, ?_⟩
      · change EListAt m1 (m1.getMem (top + 18446744073709551352#64))
          (List.replicate (R .x12).toNat (0#64, 0#64)) at hEL1
        rw [hx12] at hEL1
        have hE2 := elist_set0 (v1 := R .x24) (v2 := R .x25) hEL1 (by rw [List.length_replicate]; exact hl0)
        rw [pubPt_limbs, show Model.limbs ch = (R .x24, R .x25) by rw [hx24, hx25]]
        refine hE2.keep fun b hb => ?_
        unfold InRange at hb
        simp only [Layouts.E.byteSize, List.length_set, List.length_replicate] at hb
        rw [hret3_14.getMem_below_next hret2_14.2.1 (by omega) fun ho => by have := o3 _ _ b rfl ho; omega,
          hret2_14.getMem_below_next (by rw [hnst]; exact hnm1) (by rw [hnst]; omega) fun ho => by
            have := o2 _ _ b rfl ho; omega]
      · rw [hret3_16.1.1.wc, hret3_16.1.1.wq]
        rcases hcl0 with h0 | ⟨-, h2', -⟩
        · exact .inl h0
        · right; left; unfold Env.Live at h2'; omega

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.c2C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.c2C
