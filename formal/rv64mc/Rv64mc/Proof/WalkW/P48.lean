/-
  Rv64mc.Proof.WalkW.P48

  `walk`'s functional part `P48` (template labels 129 to 137 and 232 to 235), from `I129Wa` to `I138W` and the error
  exit `X236W`: `WalkT.p48s` re-run with `verify_bus_balance`'s (48) corrected functional total contract
  (`Bus.BusBalW.FnTB`, a hypothesis while it is being proved) in place of its third total one. Its precondition
  `PreB` at the one call (`sealed48W`): `BusBalT.PreT` as `WalkT.pre48` gives it, `VerifyBusBalance.PreR` from the
  `Layout` at `sp + 0x200` (`BuiltLayoutAt.bus`), the transcript at `tr` and the frame's separations, and `BcBound`:
  the bytecode's length below `2^64` (`CtxF`) and every bus block's monomial indices below `2^64`, below their
  table's width since the layout is `build_layout`'s (`idxBound_of_built`). Its postcondition's match on the Model's
  `verify_bus_balance`: `some bus` to `I138W` (the rest is `kTab`, `RunEq.bind_some`), `none` to the `Err` exit
  (`RetW.of_err`). The ghosts (`FrR`) are kept: the call writes only its slot, its transcript and above `NEXT`.

  `I129Wa` (`I129W` with `s3 = -1`, `WalkT.I129a`) is the entry, as in `WalkT.p48s`: the code tests the result's tag
  against `s3`.

  ## Main definitions

  * `BF`, `Post48W`, `P48Wa`

  ## Main results

  * `buildLayoutRust_tables`, `tablesRust_width_lt`, `idxBound_of_built`, `sealed48W`, `p48W`
-/

import Rv64mc.Proof.WalkW.S2
import Rv64mc.Proof.WalkT.P48s
import Rv64mc.Proof.Bus.BusBalW.Defs
import Rv64mc.Proof.Layout.FormIdxGlue

namespace Rv64mc.Proof.WalkW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## The layout's indices -/

/-- `build_layout`'s tables are `tablesRust`. -/
theorem buildLayoutRust_tables {len : Nat} {lm : BitVec 64} {rows : List (BitVec 64)} {l : Model.LayoutRust}
    (h : Model.buildLayoutRust len lm rows = some l) : l.tables = Model.tablesRust := by
  unfold Model.buildLayoutRust at h
  cases hs : Model.log2StrictRust (BitVec.ofNat 64 len) with
  | none => rw [hs] at h; cases h
  | some logLength =>
    rw [hs] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with hc
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨ps, -, rfl⟩ := h
    rfl

/-- Every table's width is below `2^64`. -/
theorem tablesRust_width_lt (o : Nat) : (Model.tablesRust.getD o default).width < 2 ^ 64 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : Model.tablesRust[o]? with
  | none => exact (by decide : (default : Model.TableRust).width < 2 ^ 64)
  | some t =>
    exact (by decide +kernel : ∀ t ∈ Model.tablesRust, t.width < 2 ^ 64) t (List.mem_of_getElem? h)

/-- **`build_layout`'s blocks' monomial indices are below `2^64`**: below their table's width. -/
theorem idxBound_of_built {len : Nat} {lm : BitVec 64} {rows : List (BitVec 64)} {l : Model.LayoutRust}
    (h : Model.buildLayoutRust len lm rows = some l) :
    Bus.BusBalW.IdxBound l.push ∧ Bus.BusBalW.IdxBound l.pull ∧ Bus.BusBalW.IdxBound l.count := by
  have hi := Layout.FormIdxGlue.buildLayoutRust_idxOk h
  have ht := buildLayoutRust_tables h
  have hw : ∀ b ∈ l.push ++ l.pull ++ l.count, ∀ f ∈ b.coordinates, ∀ tm ∈ f.terms, ∀ k ∈ tm.1, k < 2 ^ 64 :=
    fun b hb f hf tm htm k hk => by
      have := hi b hb f hf tm htm k hk
      rw [ht] at this
      exact lt_trans this (tablesRust_width_lt _)
  exact ⟨fun b hb => hw b (by simp [hb]), fun b hb => hw b (by simp [hb]), fun b hb => hw b (by simp [hb])⟩

/-! ## The call -/

/-- `verify_bus_balance`'s functional postcondition at the call: its result at the slot and the transcript at `tr`
    where the Model returns, the `Err` tag where it fails. -/
def BF (env : Env) (top : Word) (l : Model.LayoutRust) (bc : Model.BytecodeRust) (t : Model.TState)
    (M' : MachineState) : Prop :=
  match (Model.verifyBusBalanceRust l bc).run t with
  | some (bus, t') => Spec.Bus.ResultBusResultAt env M' (top + 18446744073709551056#64) (some bus) ∧
      TranscriptAt env M' (tr top) t'
  | none => M'.getMem (top + 18446744073709551056#64) = 18446744073709551615#64

/-- What `I138W` and `X236W` need of the return: `BaseM`, the openings, the `Layout`, the memory agreeing and keeping
    the `Layout`'s and the root's words, unless `Err` the result `BusResW`, and `BF`. -/
@[irreducible] def Post48W (env : Env) (ret top : Word) (regs : Reg → Word) (m M1 : MachineState)
    (l : Model.LayoutRust) (bc : Model.BytecodeRust) (t : Model.TState) (_r : Reg → Word) (_M : MachineState)
    (_r' : Reg → Word) (M' : MachineState) : Prop :=
  BaseM env ret top regs m M' ∧ OpeningsT env M' (regs .x13) ∧ LayS env top regs M' ∧ Agree env top M1 M' ∧
    S2P.FK top M1 M' 752 560 ∧ S2P.FK top M1 M' 368 336 ∧
    (M'.getMem (top + 18446744073709551056#64) ≠ 18446744073709551615#64 →
      BusResW env M' (top + 18446744073709551056#64)) ∧ BF env top l bc t M'

/-- **`verify_bus_balance`'s functional total contract at the one call**, from `I129`'s memory `M1`, the `Layout`
    `l` at `sp + 0x200` and the transcript `t`. -/
theorem sealed48W {p : Lprog (Op Reg) Reg} {j need48 : Nat} {ret top : Word} {regs R : Reg → Word}
    {m M1 : MachineState} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState}
    (h48 : Bus.BusBalW.FnTB env p j need48)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hC : Ctx env top regs m) (hI : I129 env ret top regs m R M1) (hBL : BuiltLayoutAt env M1 (lay top) l bc)
    (hTA : TranscriptAt env M1 (tr top) t) (hF : CtxF bc)
    (hX : Bus.BusBalW.IdxBound l.push ∧ Bus.BusBalW.IdxBound l.pull ∧ Bus.BusBalW.IdxBound l.count) :
    HoldsT env p j need48 (CallPre48 top M1) (Post48W env ret top regs m M1 l bc t) Bus.BusBalT.Out
      (Stop := AbortStop) := by
  have hlay := env.layout
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  have esl : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have ela : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  refine Isa.TContract.mono (h48 l bc t) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hp hq => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold CallPre48 at hcp
    obtain ⟨e2, e10, e11, e12, eM⟩ := hcp
    subst eM
    have hPT := (pre48 hlim htop hal hC hI e2 e10 e11 e12).1
    obtain ⟨⟨-, -, hB, -⟩, -, -, -, ⟨⟨lm, hLW⟩, -, -⟩, hbc, -⟩ := hI
    have hnM : (env.next M').toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
    have hnm : (env.next m).toNat ≤ (env.next M').toNat := hB.1.1.1
    have h144 : M'.getMem (top + 18446744073709550864#64 + 144#64) = regs .x11 := hLW.2.2.2.2.2.2.1
    have hbo := hbc.2.2.1
    have hP1 := hC.pO.1
    simp only [Layouts.Proof.byteSize] at hP1
    simp only [Layouts.Bytecode.byteSize] at hbo
    refine ⟨hPT, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, hF, hX⟩
    · rw [e2, e11]; unfold Env.Owned; simp only [Layouts.Layout.byteSize]; rw [esp, ela]
      exact ⟨.inr (by omega), by omega⟩
    · rw [e11]; exact hBL.bus
    · rw [e12]; exact hTA
    · rw [e2, e12]; unfold InFrame; simp only [Layouts.Transcript.byteSize]; rw [esp, etr]; omega
    · rw [e2, e10]; unfold InFrame; simp only [Layouts.ResultBusResult.byteSize]; rw [esp, esl]; omega
    · rw [e10, esl]; omega
    · rw [e10, e12]; unfold Apart; simp only [Layouts.ResultBusResult.byteSize, Layouts.Transcript.byteSize]
      rw [esl, etr]; omega
    · rw [e2, e12]; unfold ProofSafe proofAddr Env.Live
      simp only [Layouts.Transcript.proof, Layouts.Proof.byteSize]
      rw [show BitVec.ofNat 64 328 = 328#64 from rfl, hB.2.2.2, esp]
      rcases hP1 with h | h
      · exact .inl (by omega)
      · exact .inr (by omega)
    · rw [e10, e12]; unfold Apart proofAddr
      simp only [Layouts.Transcript.proof, Layouts.Proof.byteSize, Layouts.ResultBusResult.byteSize]
      rw [show BitVec.ofNat 64 328 = 328#64 from rfl, hB.2.2.2, esl]
      rcases hP1 with h | h <;> omega
    · rw [e10, e11]; unfold Apart; simp only [Layouts.ResultBusResult.byteSize, Layouts.Layout.byteSize]
      rw [esl, ela]; omega
    · rw [e11, e12]; unfold Apart; simp only [Layouts.Layout.byteSize, Layouts.Transcript.byteSize]
      rw [ela, etr]; omega
    · rw [e10, e11]; unfold Apart Spec.Bus.VerifyBusBalance.bytecodeOf
      simp only [Layouts.Layout.bytecode, Layouts.Bytecode.byteSize, Layouts.ResultBusResult.byteSize]
      rw [h144, esl]
      rcases hbo.1 with h | h <;> omega
    · rw [e11, e12]; unfold Apart Spec.Bus.VerifyBusBalance.bytecodeOf
      simp only [Layouts.Layout.bytecode, Layouts.Bytecode.byteSize, Layouts.Transcript.byteSize]
      rw [h144, etr]
      rcases hbo.1 with h | h <;> omega
  · obtain ⟨⟨⟨-, he2⟩, -, -, -, hcp, -⟩, -⟩ := hp
    unfold CallPre48 at hcp
    obtain ⟨e2, e10, -, e12, eM⟩ := hcp
    subst M'
    obtain ⟨⟨hab, hf, hst, hP⟩, hc⟩ := hq
    have et : top' = sp top := he2.symm.trans e2
    subst et
    refine ⟨⟨hab, hf, hst, ?_⟩, hc⟩
    obtain ⟨⟨hT, hO, h328, hRes⟩, hPost⟩ := hP
    rw [e12] at hT h328
    rw [e2, e12] at hO
    rw [e10] at hRes
    obtain ⟨⟨-, -, hB, hpM⟩, -, -, -, hLS, -, -⟩ := hI
    have htl := top.isLt
    have ho : ∀ a, Bus.BusBalT.Out r M1 a → top.toNat ≤ a.toNat + 1112 ∧ a.toNat + 440 < top.toNat ∧
        (a.toNat + 752 < top.toNat ∨ top.toNat ≤ a.toNat + 560) := fun a ha => by
      unfold Bus.BusBalT.Out InRange at ha
      rw [e10, e12] at ha
      simp only [Layouts.Sponge.byteSize, Layouts.Transcript.stream_offset] at ha
      rcases ha with h | h | h
      · omega
      · omega
      · rw [h, toNat_add_ofNat (a := tr top) (k := 336) (by omega)]; omega
    have hout : ∀ a, Bus.BusBalT.Out r M1 a → top.toNat ≤ a.toNat + 1264 ∧ a.toNat + 104 < top.toNat :=
      fun a ha => by have := ho a ha; omega
    obtain ⟨hB', hA⟩ := BaseM.call hB hf hout hc hst hlim hT hO h328
    obtain ⟨-, -, hr⟩ := mem_call hB.1 hf hout hc hst hlim
    have hl : ∀ b : Word, top.toNat ≤ b.toNat + 752 → b.toNat + 560 < top.toNat → M''.getMem b = M1.getMem b :=
      fun b h1 h2 => hr b (by omega) fun h => by have := ho b h; omega
    have hpO : env.Owned M1 top (regs .x13) Layouts.Proof.byteSize :=
      ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
    unfold Post48W
    refine ⟨hB', OpeningsT.keep hpM hpO hA, hLS.keep hA (by omega) hl, hA, hl,
      fun b h1 h2 => hr b (by omega) fun h => by have := ho b h; omega, hRes, ?_⟩
    unfold Spec.Bus.VerifyBusBalance.Post at hPost
    unfold BF
    rw [e10, e12] at hPost
    cases hr : (Model.verifyBusBalanceRust l bc).run t with
    | none =>
      rw [hr] at hPost
      simp only [Spec.Bus.ResultBusResultAt, Layouts.ResultBusResult.tagOffset, BitVec.add_zero] at hPost
      exact hPost
    | some q =>
      rw [hr] at hPost
      exact hPost

/-! ## The part -/

/-- **`P48W` from `I129Wa`**: `P48W` with the entry's `s3 = -1`. -/
def P48Wa (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartW env p i need 258 I129Wa [(276, I138W), (472, X236W)]

/-- **`P48W`**: `verify_bus_balance`, then `Ok` to `I138W` or the error stored into the result to `X236W`. -/
theorem p48W (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need need48 : Nat} (hn : 1264 + need48 ≤ need)
    (h48 : Bus.BusBalW.FnTB env p L.verifyBusBalance.idx need48) : P48Wa env p i need := by
  intro bc pi pf Q ret top rest regs m hstop hstk hal hW h2 hC _ hCF houts R M hI
  have g138 : Goes env p i Q ret top rest regs m 276 (I138W bc pi pf) := houts (276, I138W) (by simp)
  have g236 : Goes env p i Q ret top rest regs m 472 (X236W bc pi pf) := houts (472, X236W) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hlay := env.layout
  obtain ⟨hIa, g, tk, ⟨hRun, hTA⟩, hGh, hBL, hD, h18', hES, h27, h25⟩ := hI
  unfold kBus at hRun
  have hs := sealed48W h48 hlim htop hal hC hIa.1 hBL hTA hCF (idxBound_of_built hGh.1.choose_spec)
  obtain ⟨⟨⟨hR, h8, hB, -⟩, h22, h18a, h18b, hLS0, hbc0, hV⟩, h19⟩ := hIa
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x19 = 18446744073709551615#64 :=
    ⟨hR, h8, h19⟩
  have hwS := hC.wS
  have hhS := hC.hS
  unfold InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hwS' : env.stackLimit.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 80 ≤ 0xc0000000 := by omega
  have e0 : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
  replace h18a := fun (_ : True) => h18a
  replace h18b := fun (_ : True) => h18b
  have hV' := fun (_ : True) => hV
  have hF := PLift.up (And.intro hRun (And.intro hGh (And.intro hBL (And.intro hD (And.intro h18'
    (And.intro hES (And.intro h27 (And.intro h25 (And.intro hLS0 hbc0)))))))))
  clear hR h8 h19 hwS hV houts hB hRun hGh hBL hD h18' hES h27 h25 hTA hLS0 hbc0
  rv_introT hRR
  rv_symT hp stop [276, 472] with [hL, hlim] using [hs]
  · unfold CallPre48; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    unfold Post48W at hret1_16
    obtain ⟨hB1, hP1, hLS1, hA1, hK1, hK2, hok, hBF⟩ := hret1_16
    have hnx1 : (env.next m1).toNat ≤ env.heapEnd.toNat := hB1.1.1.2.1
    obtain ⟨hRun, hGh, hBL, hD, h18', hES, h27, h25, hLS0, hbc0⟩ := hF.down
  · have hnone : (Model.verifyBusBalanceRust g.layout bc).run tk = none := by
      cases hr : (Model.verifyBusBalanceRust g.layout bc).run tk with
      | none => rfl
      | some q =>
        obtain ⟨bus, t'⟩ := q
        unfold BF at hBF
        rw [hr] at hBF
        have h1 := hBF.1.1
        simp only [Layouts.ResultBusResult.tagOffset, Layouts.ResultBusResult.Err.tag, BitVec.add_zero] at h1
        exact absurd hc h1
    obtain ⟨lm, hl⟩ := hLS1.1
    exact g236 _ _ ⟨⟨⟨rfl, outs3 hB1.1 hC hlim⟩, lm, hl.out3 hhS hwS'.2 (by omega) hnx1 (by omega)⟩,
      S2P.retW_err3 (RunEq.bind_none hRun hnone)⟩
  · cases hr : (Model.verifyBusBalanceRust g.layout bc).run tk with
    | none =>
      unfold BF at hBF
      rw [hr] at hBF
      exact absurd hBF hc
    | some q =>
      obtain ⟨bus, t'⟩ := q
      unfold BF at hBF
      rw [hr] at hBF
      obtain ⟨hRB, hT1⟩ := hBF
      obtain ⟨lm0, hLW0⟩ := hLS0.1
      have hH : HeapKept env M m1 := ⟨hA1.next, hA1.below⟩
      obtain ⟨⟨hlen, hel⟩, hlv⟩ := hES
      have hlv' : env.Live M (R .x21) (Layouts.E.byteSize * (g.oodPoint.map Model.limbs).length) := by
        rw [List.length_map]; exact hlv
      refine g138 _ _ ⟨⟨⟨rfl, rfl, hB1, hP1⟩, h22, h18a trivial, h18b trivial, hLS1, (hV' trivial).mono hA1.next,
        rfl, rfl, rfl, hc, hok hc⟩, g, bus, t', ⟨RunEq.bind_some hRun hr, hT1⟩, hGh,
        ⟨S2P.lay_keep hBL hA1 hK1 (by omega) hbc0 hLW0.2.2.2.2.2.2.1, S2P.root_keep hD hK2 (by omega) hal, h18',
          ⟨⟨hlen, keepEList hH hel hlv'⟩, hH.live hlv⟩, h27, h25⟩, ⟨tk, t', hr⟩, hRB⟩

/-- `P48Wa` is `P48W`: its joins are `Defs`' own. -/
theorem P48Wa_eq (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : P48Wa env p i need = P48W env p i need := rfl

end Rv64mc.Proof.WalkW

/-- info: 'Rv64mc.Proof.WalkW.p48W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkW.p48W
