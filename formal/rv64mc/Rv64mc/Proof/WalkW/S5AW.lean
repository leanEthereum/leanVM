/-
  Rv64mc.Proof.WalkW.S5AW

  The head of `walk`'s functional part `S5W` (template labels 285 to 320), `WalkT.s5a` re-run with `F285s` carried:
  `table_sumcheck`'s tag read; where the mirror fails the slot holds `Err`, the code stores `Err` into the result and
  goes to `X192W` (`RetW` by `RunEq.bind_none`); where it returns the rows `evs` and the transcript `t'`, the code
  goes to the column claims' loop head with no row done, the rest of the run `kPub` from `t'` (`RunEq.bind_some`),
  the claims' header at `sp + 0x3c8` holding the bus claims, and `Sep5` of the first state (`OInvW`, `S5WDefs`). The
  frame stores keep what the functional facts read (`KS`): the heap, the frame at and above `top`, the frame words
  `FrF` reads and the transcript.

  ## Main definitions

  * `KS`, `PW`

  ## Main results

  * `KS.st`, `KS.rl`, `f285s_err`, `f285s_ok`, `fo_intro`, `s5aW`
-/

import Rv64mc.Proof.WalkW.S5WDefs
import Rv64mc.Proof.WalkW.S2Call
import Rv64mc.Proof.WalkT.S5A

namespace Rv64mc.Proof.WalkW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT
open Rv64mc.Spec.Bus (ColumnClaimAt ResultEvaluationsAt EvaluationsAt)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

namespace S5P

variable {env : Env} {M X : MachineState}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A live word kept by `HeapKept`. -/
private theorem word_keep {b : Word} (hH : HeapKept env M X) (hl : env.Live M b 8) : X.getMem b = M.getMem b :=
  hH.2 b (by unfold Env.Live at hl; omega)

/-- **A live column claim kept** by `HeapKept`. -/
theorem ccAt_keep (hH : HeapKept env M X) {a : Word} {c : ColumnClaim} (h : ColumnClaimAt env M a c)
    (hl : env.Live M a Layouts.ColumnClaim.byteSize) : ColumnClaimAt env X a c := by
  obtain ⟨h1, h2, ⟨cap, hv⟩, h4, h5⟩ := h
  simp only [Layouts.ColumnClaim.byteSize] at hl
  have l0 : env.Live M (a + BitVec.ofNat 64 Layouts.ColumnClaim.point) 24 := live_sub hl (by decide)
  have l24 : env.Live M (a + BitVec.ofNat 64 Layouts.ColumnClaim.column) 8 := live_sub hl (by decide)
  have l32 : env.Live M (a + BitVec.ofNat 64 Layouts.ColumnClaim.value) 16 := live_sub hl (by decide)
  have hv' := hv.keep (by unfold Env.Live at l0; have := (env.next M).isLt; simp only [Layouts.Vec.byteSize]; omega)
    (hH.keeps l0) fun he => keepEList hH he (by rw [List.length_map]; exact h4)
  have ep := hv'.ptr_eq
  refine ⟨by rw [word_keep hH l24]; exact h1, h2, ⟨cap, by rw [ep]; exact hv'⟩, by rw [ep]; exact hH.live h4,
    h5.keep (by unfold Env.Live at l32; have := (env.next M).isLt; simp only [Layouts.E.byteSize]; omega)
      (hH.keeps l32)⟩

/-- **Live column claims kept** by `HeapKept`. -/
theorem cCs_keep (hH : HeapKept env M X) {q n : Word} {cs : List ColumnClaim} (h : CCs env M q n cs) :
    CCs env X q n cs :=
  ⟨⟨h.1.1, fun k hk => ccAt_keep hH (h.1.2 k hk) (ArrayAt.live_elem h.2 hk)⟩, hH.live h.2⟩

/-- The frame words `S5W`'s functional facts read: `sp + 0x40` to `sp + 0x70`, `sp + 0x78` to `sp + 0x88`, the
    transcript and the `Layout` (`sp + 0x98` to `sp + 0x2c0`), the root. -/
def PW (top b : Word) : Prop :=
  (top.toNat - 1200 ≤ b.toNat ∧ b.toNat < top.toNat - 1152) ∨
    (top.toNat - 1144 ≤ b.toNat ∧ b.toNat < top.toNat - 1128) ∨
    (top.toNat - 1112 ≤ b.toNat ∧ b.toNat < top.toNat - 560) ∨
    (top.toNat - 368 ≤ b.toNat ∧ b.toNat < top.toNat - 336)

end S5P

open S5P

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`X` keeps what `S5W`'s functional facts read of `M`**: `Agree` (below `NEXT`, at and above `top`) and the
    frame words `PW`. -/
structure KS (env : Env) (top : Word) (M X : MachineState) : Prop where
  ag : Agree env top M X
  fw : ∀ b : Word, PW top b → X.getMem b = M.getMem b

theorem KS.refl {env : Env} {top : Word} {M : MachineState} : KS env top M M :=
  ⟨Agree.rfl', fun _ _ => rfl⟩

/-- **`KS` across a store into the frame** outside the words `PW`. -/
theorem KS.st {env : Env} {top a v : Word} {M X : MachineState} (h : KS env top M X)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hlo : top.toNat - 1264 ≤ a.toNat) (hhi : a.toNat < top.toNat) (hw : ¬ PW top a) :
    KS env top M (X.setMem a v) := by
  have hl := env.layout
  refine ⟨h.ag.setMem (by omega) hhi (Tactic.ne_of_toNat (by omega)), fun b hb => ?_⟩
  rw [MachineState.getMem_setMem_ne (by rintro rfl; exact hw hb)]
  exact h.fw b hb

/-- `KS` gives `Rl` for any range, the words `W5F` kept. -/
theorem KS.rl {env : Env} {top : Word} {M X : MachineState} (h : KS env top M X) {lo hi : Nat} :
    Rl env top M X lo hi ∧ ∀ b, W5F top b → X.getMem b = M.getMem b := by
  refine ⟨⟨h.ag.next, fun b hb _ => h.ag.below b hb, h.ag.above, fun b hb => h.fw b ?_⟩, fun b hb => h.fw b ?_⟩
  · unfold W5 at hb
    rcases hb with hb | hb | hb
    · exact .inl ⟨by omega, hb.2⟩
    · exact .inr (.inl hb)
    · exact .inr (.inr (.inl ⟨by omega, hb.2⟩))
  · unfold W5F at hb
    rcases hb with hb | hb
    · exact .inl ⟨hb.1, by omega⟩
    · exact .inr (.inr (.inr hb))

/-- **`F285s` where the slot holds `Err`**: the whole run fails. -/
theorem f285s_err {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {top : Word} {M : MachineState}
    {c0 q0 : Word} (h : F285s env bc pi pf top M c0 q0) (hc : M.getMem (slot top) = 18446744073709551615#64) :
    ((kAnn bc pi).run (t0 bc pi pf)).isSome = false := by
  obtain ⟨g, bus, xp, tg, tk, h1, -, -, -, -, h6⟩ := h
  simp only at h6
  revert h6
  rcases hr : (Model.tableSumcheckRust g.layout.tables g.layout.tableLogHeights bus.forms
    (xp.take (g.layout.tables.map Model.TableRust.nConstraints).sum)
    (xp.drop (g.layout.tables.map Model.TableRust.nConstraints).sum) bus.point tg).run tk with _ | ⟨evs, t'⟩
  · exact fun _ => RunEq.bind_none (f := fun evs => kPub pi g.layout g.rows g.rate g.root g.oodPoint g.oodValue bus
      evs) h1 hr
  · intro h6
    have h0 := h6.1.1
    rw [show BitVec.ofNat 64 Layouts.ResultTableEvaluations.tagOffset = 0#64 from rfl, BitVec.add_zero] at h0
    exact absurd hc h0

/-- **`F285s` where the slot holds `Ok`**: the rows `evs`, the rest `kPub` from `t'`. -/
theorem f285s_ok {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {top : Word} {M : MachineState}
    {c0 q0 : Word} (h : F285s env bc pi pf top M c0 q0) (hc : M.getMem (slot top) ≠ 18446744073709551615#64) :
    ∃ (g : Gh) (bus : Model.BusResultRust) (evs : List (List E × List E)) (t' : Model.TState),
      RunEq bc pi pf (kPub pi g.layout g.rows g.rate g.root g.oodPoint g.oodValue bus evs) t' ∧
        TranscriptAt env M (tr top) t' ∧ GhOk bc g ∧ BusOk g.layout bc bus ∧
        CCs env M (M.getMem (top + 18446744073709550496#64)) (M.getMem (top + 18446744073709550464#64)) bus.claims ∧
        Sep5 env bc top M c0 q0 (vecPtr M (slot top)) (vecLen M (slot top)) g bus evs ∧ evs.length < 2 ^ 63 := by
  obtain ⟨g, bus, xp, tg, tk, h1, h2, -, h4, h5, h6⟩ := h
  simp only at h6
  revert h6
  rcases hr : (Model.tableSumcheckRust g.layout.tables g.layout.tableLogHeights bus.forms
    (xp.take (g.layout.tables.map Model.TableRust.nConstraints).sum)
    (xp.drop (g.layout.tables.map Model.TableRust.nConstraints).sum) bus.point tg).run tk with _ | ⟨evs, t'⟩
  · intro h6
    have h0 : M.getMem (slot top + BitVec.ofNat 64 Layouts.ResultTableEvaluations.tagOffset) =
      BitVec.ofNat 64 Layouts.ResultTableEvaluations.Err.tag := h6
    rw [show BitVec.ofNat 64 Layouts.ResultTableEvaluations.tagOffset = 0#64 from rfl, BitVec.add_zero] at h0
    exact absurd h0 hc
  · intro h6
    have hres : ResultEvaluationsAt env M (slot top) (some evs) := h6.1
    obtain ⟨_, _, hv, -⟩ := hres.2
    exact ⟨g, bus, evs, t', RunEq.bind_some (f := fun evs => kPub pi g.layout g.rows g.rate g.root
      g.oodPoint g.oodValue bus evs) h1 hr, h6.2.1, h2, h4, h5, h6.2.2, Nat.lt_of_le_of_lt hv.len_le hv.cap_lt⟩

/-- **`FC` with no row done**, at a state `KS` to the first, holding the claims' header. -/
theorem fo_intro {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {top : Word} {Ms F : MachineState}
    {c0 q0 rq rn q l q13 : Word} {g : Gh} {bus : Model.BusResultRust} {evs : List (List E × List E)}
    {t' : Model.TState}
    (hR : RunEq bc pi pf (kPub pi g.layout g.rows g.rate g.root g.oodPoint g.oodValue bus evs) t')
    (hT : TranscriptAt env Ms (tr top) t') (hgo : GhOk bc g) (hbo : BusOk g.layout bc bus)
    (hcc : CCs env Ms q l bus.claims) (hsep : Sep5 env bc top Ms c0 q0 rq rn g bus evs) (hel : evs.length < 2 ^ 63)
    (hpO : env.Owned Ms top q13 Layouts.Proof.byteSize) (h328 : Ms.getMem (tr top + 328#64) = q13)
    (hlim : 1264 ≤ top.toNat) (hks : KS env top Ms F)
    (w1 : F.getMem (top + 18446744073709551328#64) = q) (w2 : F.getMem (top + 18446744073709551336#64) = l) :
    FC env bc pi pf top Ms c0 q0 rq rn (fun evs => Model.tableClaimsRust (evs.take 0)) F := by
  refine ⟨g, bus, evs, t', ⟨hR, S2P.trAt_keep hT hks.ag (fun b h1 h2 => hks.fw b ?_) hlim h328 hpO⟩, hgo, hbo,
    hsep, hel, (hks.rl (lo := 0) (hi := 0)).2, ?_, fun j hj hb => ?_⟩
  · unfold PW; omega
  · rw [w1, w2]
    simp only [List.take_zero]
    simpa [Model.tableClaimsRust] using cCs_keep ⟨hks.ag.next, hks.ag.below⟩ hcc
  · simp [Model.tableClaimsRust] at hj
    omega

set_option hygiene false in
/-- One frame store of `St5.frame`, its side goals closed. -/
local macro "s5f" : tactic => `(tactic| refine St5.frame ?_ hC hH hlim (by tn) (by tn)
  (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  (by unfold W5; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- One frame store of `KS.st`, its side goals closed. -/
local macro "ksf" : tactic => `(tactic| refine KS.st ?_ hnx hlim (by tn) (by tn)
  (by unfold PW; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The head of `S5W`**: from `I285Ws` at label 285 to the error exit (`X192W`) or the loop head with no row done
    (`OInvW`). -/
theorem s5aW (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1264 ≤ need) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (g192 : Goes env p i Q ret top rest regs m 384 (X192W bc pi pf))
    (gL : ∀ (c0 q0 rq rn : Word) (Ms : MachineState), H5 env top regs m Ms c0 q0 → RowsS env Ms c0 q0 rq rn →
      Goes env p i Q ret top rest regs m 652 (OInvW Ms c0 q0 rq rn 0 bc pi pf)) :
    Goes env p i Q ret top rest regs m 570 (I285Ws bc pi pf) := by
  intro R M ⟨⟨⟨⟨hR, h8, hB, hO⟩, h22, hLS, hW3, hCl, hRows⟩, hH⟩, hF⟩
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have hlay := env.layout
  have htop := hW.top_le
  have htl := top.isLt
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hS := hC.hS
  have hx8 : env.stackLimit.toNat ≤ (R .x8).toNat ∧ (R .x8).toNat + 80 ≤ 0xc0000000 := by
    rw [h8]; rcases hC.wS with ⟨-, h⟩ | h <;> simp only [Layouts.ResultSummary.byteSize] at h <;>
      exact ⟨by omega, by omega⟩
  have hx8a : (R .x8).toNat % 8 = 0 := by rw [h8]; exact hC.aS
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have h328 : M.getMem (tr top + 328#64) = regs .x13 := hB.2.2.2
  clear hS
  have hS5 : St5 env ret top regs m M (R .x23) (M.getMem (top + 18446744073709550496#64)) M (R .x23)
      (M.getMem (top + 18446744073709550496#64)) (M.getMem (top + 18446744073709550464#64)) :=
    ⟨hB, Rl.refl, hCl, .inr (.inl ⟨rfl, rfl⟩), hH.1⟩
  have hX := PLift.up (And.intro hS5 (And.intro hRows hH))
  have hY := PLift.up (And.intro hF (And.intro hpO h328))
  clear hB hO hLS hW3 hCl hRows hS5 hF hpO h328
  rv_introT hR'
  rv_symT hp stop [652, 384] with [hlim]
  · obtain ⟨hS5, -, hH⟩ := hX.down
    refine g192 _ _ ⟨?_, ?_⟩
    · rw [h8]
      exact x192_err hS5 hH hC hlim rfl
    · rw [h8]
      exact S2P.retW_err3 (f285s_err hY.down.1 hc)
  · obtain ⟨hS5, hRw, hH⟩ := hX.down
    obtain ⟨hF, hpO, h328⟩ := hY.down
    obtain ⟨g, bus, evs, t', hRun, hT, hgo, hbo, hcc, hsep, hel⟩ := f285s_ok hF hc
    obtain ⟨M0, hb0, hr⟩ := hRw hc
    have hRS := rowsS_of hb0 hr
    have e1 : vecPtr M (top + 18446744073709551056#64) = M.getMem (top + 18446744073709551064#64) := by
      simp only [vecPtr, Layouts.Vec.ptr, BitVec.add_assoc]; rfl
    have e2 : vecLen M (top + 18446744073709551056#64) = M.getMem (top + 18446744073709551072#64) := by
      simp only [vecLen, Layouts.Vec.len, BitVec.add_assoc]; rfl
    rw [e1, e2] at hRS hsep
    refine gL _ _ _ _ M hH hRS _ _ ⟨⟨rfl, h8, h22, rfl, by rw [Nat.mul_zero]; exact (BitVec.add_zero _).symm,
      by decide, Nat.zero_le _, ?_, ?_, ?_, R .x23,
      M.getMem (top + 18446744073709550496#64), M.getMem (top + 18446744073709550464#64), ?_,
      rfl, rfl, ?_, ?_, ?_, ?_⟩, fo_intro hRun hT hgo hbo hcc hsep hel hpO h328 (by omega) ?ks ?_ ?_⟩
    case ks =>
      repeat ksf
      exact KS.refl
    all_goals simp (config := { decide := true }) only [MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne, ne_eq, BitVec.add_right_inj, not_false_eq_true, sh48]
    repeat s5f
    exact hS5

end Rv64mc.Proof.WalkW

/-- info: 'Rv64mc.Proof.WalkW.s5aW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkW.s5aW
