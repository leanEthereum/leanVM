/-
  Guest.Functions.VerifySub.Completeness.Calls

  `verify_sub`'s sixteen frames on the value-slot IR, and their match with its callees on an honest child
  from the values its valuation gives their arguments.
-/

module

public import Guest.Functions.VerifySub.Completeness.Oracle
public import Guest.Functions.VerifySub.KidsA
import Guest.Functions.VerifySub.Body
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD

/-!
# The frames

`vs_framesV` (by the kernel): the frames `verify_sub`'s body sets up are `vsFramesL`'s, each dispatch's callee
read off its selector (`vsResolveV`). `vsFrame σ j`: frame `j` on `σ`; its returns are the values
`vsRetVarsV` lists (`vsFrame_rets`).

`VsFrameVals S bs sqE a outs σ`: the values the frames of the twelve callees `verify_sub` does not leave to
a slot pass, on an honest child (`S : ChildSegs`) with own buffers at `bs`, exponent tables at `sqE`,
frame runs at `a` and the callees' results `outs`. `vs_callsMatchV`: with them, the callees' results
satisfying their `Out`s and the slots' frames matching, the frames match the callees (`CallsMatch`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory
open Common.Transcript Iop
open Common Common.Parameters

@[expose] public section

/-- A frame's shape: a call's callee, or a dispatch's selector and callees. -/
def vsFrameSk : Stmt → Option (Option V × (FnId ⊕ (V × List FnId)) × List V × List V)
  | .call f a r => some (none, .inl f, a, r)
  | .callIf c f a => some (some c, .inl f, a, [])
  | .dispatch x fs a r => some (none, .inr (x, fs), a, r)
  | _ => none

/-- A frame's shape, its dispatch resolved on `σ`. -/
noncomputable def vsResolveV (σ : Val) :
    Option V × (FnId ⊕ (V × List FnId)) × List V × List V → Option V × FnId × List V × List V
  | (c, .inl f, a, r) => (c, f, a, r)
  | (c, .inr (x, fs), a, r) => (c, fs.getD (logG (σ x)) 0, a, r)

theorem callSF_frameSk (σ : Val) (s : Stmt) : Stmt.callSF σ s = (vsFrameSk s).map (vsResolveV σ) := by
  cases s <;> rfl

/-- Numbered values. -/
def vsNsV (l : List ℕ) : List V := l.map V.n

/-- **The sixteen frames' shapes**, the template's (`vsT`). -/
def vsFramesL : List (Option V × (FnId ⊕ (V × List FnId)) × List V × List V) :=
  [(none, .inl fn_idx% «g_power_of_word», vsNsV [61], vsNsV [64]),
    (none, .inl fn_idx% «g_power_of_word», vsNsV [27], vsNsV [72]),
    (none, .inl fn_idx% «log2_ceil_in_the_exponent__L0_L34», vsNsV [264, 4], vsNsV [265]),
    (none, .inl fn_idx% «certify_placement», vsNsV [83, 4], vsNsV [286, 287]),
    (none, .inl fn_idx% «log2_ceil_in_the_exponent__L16_L34», vsNsV [286, 4], vsNsV [288]),
    (none, .inr (.n 290, vsSqpNames), vsNsV [370, 302, 369], vsNsV [371]),
    (none, .inl fn_idx% «opening_message__L1_L1», vsNsV [371, 374, 372], vsNsV [375, 376, 377, 378]),
    (none, .inr (.n 380, vsBgNames), vsNsV [376, 386], vsNsV [387]),
    (none, .inl fn_idx% «verify_bus_gkr», vsNsV [602, 378, 265, 266, 604, 25], vsNsV [605, 606, 607]),
    (none, .inl fn_idx% «verify_tables», vsNsV [605, 606, 0, 1, 266, 265, 71, 26, 4, 388, 589, 6, 608, 609, 607,
      646, 644, 25], vsNsV [647, 648, 649, 650, 651, 652]),
    (some (.n 658), .inl fn_idx% «verify_sub_loop0», vsNsV [659, 653, 656, 608], []),
    (none, .inl fn_idx% «keccak_claims», vsNsV [647, 662, 660], vsNsV [663, 664, 665]),
    (none, .inl fn_idx% «verify_keccak», vsNsV [663, 648, 653, 656, 660, 664, 665, 654, 655, 667, 25],
      vsNsV [668, 669]),
    (none, .inl fn_idx% «ring_switch_target», vsNsV [655, 956], vsNsV [1470]),
    (none, .inr (.n 290, vsOpenNames), vsNsV [66, 2043, 2042, 280, 283, 286, 2045, 2047, 4],
      vsNsV [2048, 2049, 2050, 2051, 2052]),
    (none, .inl fn_idx% «check_opening_terminal», vsNsV [4, 266, 608, 651, 265, 649, 72, 653, 83, 1471, 287, 654,
      957, 2049, 2050, 2051, 2052, 2048, 369, 288], [])]

theorem vs_framesSk : vsCPre.filterMap vsFrameSk = vsFramesL := by decide +kernel

theorem vs_filterMap_mapV {α β γ : Type} (g : α → Option β) (f : β → γ) :
    ∀ l : List α, l.filterMap (fun x ↦ (g x).map f) = (l.filterMap g).map f
  | [] => rfl
  | a :: l => by
    cases h : g a <;> simp [h, vs_filterMap_mapV g f l]

/-- **The frames** of `verify_sub`'s body on `σ`. -/
theorem vs_framesV (σ : Val) : (vsCPre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ) =
    (vsFramesL.map (vsResolveV σ)).map (Main.mkCall σ) := by
  rw [show Stmt.callSF σ = fun s ↦ (vsFrameSk s).map (vsResolveV σ) from funext (callSF_frameSk σ),
    vs_filterMap_mapV, vs_framesSk]

/-- Frame `j` on `σ`. -/
noncomputable def vsFrame (σ : Val) (j : ℕ) : Call :=
  Main.mkCall σ (vsResolveV σ (vsFramesL.getD j (none, .inl 0, [], [])))

theorem vs_framesV_getD (σ : Val) {j : ℕ} (hj : j < 16) :
    (((vsFramesL.map (vsResolveV σ)).map (Main.mkCall σ)).getD j noCall) = vsFrame σ j := by
  have hl : vsFramesL.length = 16 := rfl
  rw [List.getD_eq_getElem _ _ (by simp [hl, hj]), vsFrame, List.getD_eq_getElem _ _ (by simp [hl, hj])]
  simp

theorem vsFramesL_rets : ∀ j < 16, (vsFramesL.getD j (none, .inl 0, [], [])).2.2.2 = vsNsV (vsRetVarsV.getD j []) := by
  decide +kernel

theorem mkCall_resolve_rets (σ : Val) (x : Option V × (FnId ⊕ (V × List FnId)) × List V × List V) :
    (Main.mkCall σ (vsResolveV σ x)).rets = x.2.2.2 := by
  obtain ⟨c, f | ⟨y, fs⟩, a, r⟩ := x <;> cases c <;> rfl

/-- A frame's returns are `vsRetVarsV`'s. -/
theorem vsFrame_rets (σ : Val) {j : ℕ} (hj : j < 16) : (vsFrame σ j).rets = vsNsV (vsRetVarsV.getD j []) := by
  rw [vsFrame, mkCall_resolve_rets, vsFramesL_rets j hj]

/-- **A frame matches a callee and its result**: the same function, entered alike, and, entered, the
arguments' and returns' values. -/
def FrameOk (σ : Val) (c : Call) (k : Kid) (o : List E × Main.Layout) : Prop :=
  c.f = k.f ∧ c.taken = k.taken ∧ (k.taken = true → c.args.map σ = k.args ∧ c.rets.map σ = o.1)

/-- **The frames match the callees**, frame by frame. -/
theorem vs_callsMatch_of {σ : Val} {ks : List KidD} {outs : List (List E × Main.Layout)}
    (hk : ks.length = 16) (ho : outs.length = 16)
    (h : ∀ j < 16, FrameOk σ (vsFrame σ j) (kidAt ks [] outs j) (outs.getD j ([], []))) :
    CallsMatch σ ((vsCPre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ)) (kidsAt ks [] outs) outs := by
  rw [vs_framesV]
  refine callsMatch_kidsAt _ _ _ _ (by simp [hk]; rfl) (by rw [hk, ho]) fun j hj ↦ ?_
  have hj16 : j < 16 := by simpa [show vsFramesL.length = 16 from rfl] using hj
  rw [vs_framesV_getD σ hj16]
  exact h j hj16

/-! ## The returns -/

theorem vsRetVarsV_w : ∀ j < 16, ∀ k < (vsRetVarsV.getD j []).length,
    (vsRetVarsV.getD j []).getD k 0 ∈ vsWVars := by decide +kernel

/-- **A frame's returns are the oracle's**: the callee's result, of the frame's length. -/
theorem vs_retsV {rd : Reader} {args : List E} (hl : args.length = 6) (kw : ℕ → E) (bs : List ℕ)
    (ra : ℕ × ℕ × ℕ) (outs : List (List E × Main.Layout)) {j : ℕ} (hj : j < 16)
    (hlen : (outs.getD j ([], [])).1.length = (vsRetVarsV.getD j []).length) :
    (vsNsV (vsRetVarsV.getD j [])).map (vsσ rd (vsWo kw bs ra outs) args) = (outs.getD j ([], [])).1 := by
  apply List.ext_getElem (by rw [vsNsV, List.length_map, List.length_map, hlen])
  intro k h1 h2
  have hk : k < (vsRetVarsV.getD j []).length := by
    rw [vsNsV, List.length_map, List.length_map] at h1; exact h1
  simp only [vsNsV, List.getElem_map]
  rw [← List.getD_eq_getElem _ 0 hk, vs_oracle_ret kw bs ra outs hl hj hk,
    List.getD_eq_getElem _ _ (by omega)]

/-! ## The values the frames pass -/

/-- **The oracle's values the frames pass**: the callees' returns their results' words, the allocations the
own buffers' pointers, the three frame runs' pointers. -/
structure VsOracleVals (bs : List ℕ) (a : ℕ × ℕ × ℕ) (outs : List (List E × Main.Layout)) (σ : Val) : Prop where
  ret : ∀ j < 16, (outs.getD j ([], [])).1.length = (vsRetVarsV.getD j []).length →
    (vsNsV (vsRetVarsV.getD j [])).map σ = (outs.getD j ([], [])).1
  alloc : ∀ i < 18, σ (.n (vsAllocVars.getD i 0)) = ptr (vb bs i)
  run1 : σ (.n 370) = ptr a.1
  run2 : σ (.n 602) = ptr a.2.1
  run3 : σ (.n 2043) = ptr a.2.2

/-- **The body's values the frames pass** on an honest child, own buffers at `bs`, exponent tables at
`sqE`, the callees' results `outs` (of `verify_tables`' results, its state's run and cursor). -/
structure VsBodyVals {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (bs : List ℕ) (sqE : ℕ) (outs : List (List E × Main.Layout)) (σ : Val) : Prop where
  rate : σ (.n 61) = eOfNat S.rate
  logMem : σ (.n 27) = eOfNat S.logMem
  push : σ (.n 264) = gen ^ S.pushT
  sqE4 : σ (.n 4) = ptr sqE
  depth : σ (.n 265) = gen ^ S.d
  stack : σ (.n 286) = gen ^ Tables.stackTotal S.kappas
  spfSel : σ (.n 290) = gen ^ (S.μs - 20)
  oodCh : σ (.n 302) = challengeOf S.oodSt
  omCur : σ (.n 374) = ptr (vb bs 1) * gen ^ 11
  busSel : σ (.n 380) = gen ^ (S.d - 20)
  busLt : S.d - 20 < 14
  tab386 : σ (.n 386) = ptr sqE * gen ^ winTabAt
  tab604 : σ (.n 604) = ptr sqE * gen ^ winTabAt
  vtSt : σ (.n 647) = ptr (stAt (outs.getD 9 ([], [])) 0)
  vtCur : σ (.n 648) = ptr (S.cK bs)
  tau : σ (.n 653) = gen ^ S.τ
  loopIf : σ (.n 658) ≠ 0 ↔ S.τ ≠ 0
  one659 : σ (.n 659) = 1
  kcCur : σ (.n 662) = ptr (S.cL bs)
  tab667 : σ (.n 667) = ptr sqE * gen ^ winTabAt

/-- **The values the frames of the non-slot callees pass**, on an honest child: own buffers at `bs`,
exponent tables at `sqE`, frame runs at `a`, the callees' results `outs`. -/
structure VsFrameVals {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (bs : List ℕ) (sqE : ℕ) (a : ℕ × ℕ × ℕ) (outs : List (List E × Main.Layout)) (σ : Val) : Prop
    extends VsOracleVals bs a outs σ, VsBodyVals S bs sqE outs σ

/-- **The oracle's valuation gives the oracle's values**, for six arguments and eighteen buffers. -/
theorem vsOracleVals_of {rd : Reader} {args : List E} (hl : args.length = 6) (kw : ℕ → E) {bs : List ℕ}
    (hbs : bs.length = 18) (ra : ℕ × ℕ × ℕ) (outs : List (List E × Main.Layout)) :
    VsOracleVals bs ra outs (vsσ rd (vsWo kw bs ra outs) args) := by
  obtain ⟨-, -, h1, h2, h3⟩ := vs_oracle_static (rd := rd) kw bs ra outs hl hbs
  refine ⟨fun j hj hlen ↦ vs_retsV hl kw bs ra outs hj hlen, fun i hi ↦ ?_, h1, h2, h3⟩
  obtain ⟨hm, hx, hw⟩ := vsWo_allocIdx i hi
  rw [vs_w hl hw, vsWo, ite_eq_left_of_eq_true _ _ (eq_true hm), hx]
  rfl

/-! ## Frame by frame -/

/-- A frame matches a callee from their fields. -/
theorem frameOk_of {σ : Val} {c : Call} {k : Kid} {o : List E × Main.Layout} {f f' : FnId} {t t' : Bool}
    {cargs crets : List V} {kargs : List E} {Lin : Main.Layout} {Out : List E → Main.Layout → Prop}
    (ec : c = ⟨f, cargs, crets, t⟩) (ek : k = ⟨f', t', kargs, Lin, Out⟩) (hf : f = f') (ht : t = t')
    (ha : t' = true → cargs.map σ = kargs) (hr : t' = true → crets.map σ = o.1) : FrameOk σ c k o := by
  subst ec ek; exact ⟨hf, ht, fun h ↦ ⟨ha h, hr h⟩⟩

theorem vs_take_getDV (l : List (List E × Main.Layout)) {i j : ℕ} (h : i < j) :
    (l.take j).getD i ([], []) = l.getD i ([], []) := by
  simp [List.getD_eq_getElem?_getD, h]

theorem vs_kidAt_take (ks : List KidD) (outs : List (List E × Main.Layout)) (j : ℕ) :
    kidAt ks [] outs j = ks.getD j noKid (outs.take j) := by
  simp [kidAt]

theorem vs_sqpName {m : ℕ} (h1 : 20 ≤ m) (h2 : m ≤ 30) : vsSqpNames.getD (m - 20) 0 = spfName m := by
  interval_cases m <;> rfl

section
variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c) {bs : List ℕ} {sqE : ℕ}
  {a : ℕ × ℕ × ℕ} {Q : VsKidSlots} {outs : List (List E × Main.Layout)} {σ : Val}

/-- An entered callee's result satisfies its `Out`, by position. -/
theorem vs_outAt (ho : OutsOk (kidsAt (S.kids bs sqE a Q) [] outs) outs) (hlen : outs.length = 16) {j : ℕ}
    (hj : j < 16) (ht : (kidAt (S.kids bs sqE a Q) [] outs j).taken = true) :
    (kidAt (S.kids bs sqE a Q) [] outs j).Out (outs.getD j ([], [])).1 (outs.getD j ([], [])).2 :=
  outsOk_at ho j hj (by omega) ht

theorem vs_al (V : VsFrameVals S bs sqE a outs σ) {i n : ℕ} (hi : i < 18) (h : vsAllocVars.getD i 0 = n) :
    σ (.n n) = ptr (vb bs i) := by
  rw [← h]; exact V.alloc i hi

variable (V : VsFrameVals S bs sqE a outs σ) (ho : OutsOk (kidsAt (S.kids bs sqE a Q) [] outs) outs)
  (hlen : outs.length = 16)
include V ho hlen

theorem vs_frame0 : FrameOk σ (vsFrame σ 0) (kidAt (S.kids bs sqE a Q) [] outs 0) (outs.getD 0 ([], [])) := by
  have ek : kidAt (S.kids bs sqE a Q) [] outs 0 =
      ⟨fn_idx% «g_power_of_word», true, [eOfNat S.rate], [], Returns [gen ^ S.rate]⟩ := by
    rw [vs_kidAt_take]; rfl
  have hO : Returns [gen ^ S.rate] (outs.getD 0 ([], [])).1 (outs.getD 0 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 0) (by norm_num) (by rw [ek]); rw [ek] at h; exact h
  refine frameOk_of rfl ek rfl rfl (fun _ ↦ ?_) fun _ ↦ V.ret 0 (by norm_num) (by rw [hO.1, List.length_singleton]; rfl)
  show [σ (.n 61)] = [eOfNat S.rate]; rw [V.rate]

theorem vs_frame1 : FrameOk σ (vsFrame σ 1) (kidAt (S.kids bs sqE a Q) [] outs 1) (outs.getD 1 ([], [])) := by
  have ek : kidAt (S.kids bs sqE a Q) [] outs 1 =
      ⟨fn_idx% «g_power_of_word», true, [eOfNat S.logMem], [], Returns [gen ^ S.logMem]⟩ := by
    rw [vs_kidAt_take]; rfl
  have hO : Returns [gen ^ S.logMem] (outs.getD 1 ([], [])).1 (outs.getD 1 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 1) (by norm_num) (by rw [ek]); rw [ek] at h; exact h
  refine frameOk_of rfl ek rfl rfl (fun _ ↦ ?_) fun _ ↦ V.ret 1 (by norm_num) (by rw [hO.1, List.length_singleton]; rfl)
  show [σ (.n 27)] = [eOfNat S.logMem]; rw [V.logMem]

theorem vs_frame2 : FrameOk σ (vsFrame σ 2) (kidAt (S.kids bs sqE a Q) [] outs 2) (outs.getD 2 ([], [])) := by
  have ek : kidAt (S.kids bs sqE a Q) [] outs 2 =
      ⟨fn_idx% «log2_ceil_in_the_exponent__L0_L34», true, [gen ^ S.pushT, ptr sqE], [(sqE, expTableWords)],
        Returns [gen ^ max 0 (log2Ceil S.pushT)]⟩ := by
    rw [vs_kidAt_take]; rfl
  have hO : Returns [gen ^ max 0 (log2Ceil S.pushT)] (outs.getD 2 ([], [])).1 (outs.getD 2 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 2) (by norm_num) (by rw [ek]); rw [ek] at h; exact h
  refine frameOk_of rfl ek rfl rfl (fun _ ↦ ?_) fun _ ↦ V.ret 2 (by norm_num) (by rw [hO.1, List.length_singleton]; rfl)
  show [σ (.n 264), σ (.n 4)] = [gen ^ S.pushT, ptr sqE]; rw [V.push, V.sqE4]

theorem vs_frame4 : FrameOk σ (vsFrame σ 4) (kidAt (S.kids bs sqE a Q) [] outs 4) (outs.getD 4 ([], [])) := by
  have ek : kidAt (S.kids bs sqE a Q) [] outs 4 =
      ⟨fn_idx% «log2_ceil_in_the_exponent__L16_L34», true, [gen ^ Tables.stackTotal S.kappas, ptr sqE],
        [(sqE, expTableWords)], Returns [gen ^ max 16 (log2Ceil (Tables.stackTotal S.kappas))]⟩ := by
    rw [vs_kidAt_take]; rfl
  have hO : Returns [gen ^ max 16 (log2Ceil (Tables.stackTotal S.kappas))] (outs.getD 4 ([], [])).1
      (outs.getD 4 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 4) (by norm_num) (by rw [ek]); rw [ek] at h; exact h
  refine frameOk_of rfl ek rfl rfl (fun _ ↦ ?_) fun _ ↦ V.ret 4 (by norm_num) (by rw [hO.1, List.length_singleton]; rfl)
  show [σ (.n 286), σ (.n 4)] = [gen ^ Tables.stackTotal S.kappas, ptr sqE]; rw [V.stack, V.sqE4]

theorem vs_frame5 : FrameOk σ (vsFrame σ 5) (kidAt (S.kids bs sqE a Q) [] outs 5) (outs.getD 5 ([], [])) := by
  have ek : kidAt (S.kids bs sqE a Q) [] outs 5 =
      ⟨spfName S.μs, true, [ptr a.1, challengeOf S.oodSt, ptr (vb bs 6)],
        [(a.1, cellsList S.oodSt), (vb bs 6, S.oodZ)], RunOut S.spfFs.state [] []⟩ := by
    rw [vs_kidAt_take]; rfl
  have hO : RunOut S.spfFs.state [] [] (outs.getD 5 ([], [])).1 (outs.getD 5 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 5) (by norm_num) (by rw [ek]); rw [ek] at h; exact h
  obtain ⟨q, hq, -⟩ := hO
  have h20 : 20 ≤ S.μs := S.hmu20
  have h30 : S.μs ≤ 30 := S.hmu30
  refine frameOk_of rfl ek ?_ rfl (fun _ ↦ ?_) fun _ ↦ V.ret 5 (by norm_num) (by rw [hq]; simp [vsRetVarsV])
  · show vsSqpNames.getD (logG (σ (.n 290))) 0 = spfName S.μs
    rw [V.spfSel, logG_gen_pow (by omega)]
    exact vs_sqpName h20 h30
  · show [σ (.n 370), σ (.n 302), σ (.n 369)] = [ptr a.1, challengeOf S.oodSt, ptr (vb bs 6)]
    rw [V.run1, V.oodCh, vs_al S V (i := 6) (n := 369) (by norm_num) rfl]

omit V in
/-- `opening_message`'s results: the grind's challenge and cell, its run, the cursor past the nonce. -/
theorem vs_omOut : RunOut S.busSt [challengeOf S.busSt, powCell S.busSt] [ptr (ChildSegs.cG bs)]
    (outs.getD 6 ([], [])).1 (outs.getD 6 ([], [])).2 := by
  have ek : kidAt (S.kids bs sqE a Q) [] outs 6 = (S.kids bs sqE a Q).getD 6 noKid (outs.take 6) :=
    vs_kidAt_take _ _ _
  have h := vs_outAt S ho hlen (j := 6) (by norm_num) (by rw [ek]; rfl)
  rw [ek] at h; exact h

theorem vs_frame6 : FrameOk σ (vsFrame σ 6) (kidAt (S.kids bs sqE a Q) [] outs 6) (outs.getD 6 ([], [])) := by
  have ek : kidAt (S.kids bs sqE a Q) [] outs 6 =
      ⟨fn_idx% «opening_message__L1_L1», true,
        [ptr (stAt ((outs.take 6).getD 5 ([], [])) 0), ptr (vb bs 1) * gen ^ 11, ptr (vb bs 7)],
        [(stAt ((outs.take 6).getD 5 ([], [])) 0, cellsList S.spfFs.state), (vb bs 1 + 11, [S.oodV, S.busN]),
          (vb bs 7, [S.oodV])],
        RunOut S.busSt [challengeOf S.busSt, powCell S.busSt] [ptr (ChildSegs.cG bs)]⟩ := by
    rw [vs_kidAt_take]; rfl
  have ek5 : kidAt (S.kids bs sqE a Q) [] outs 5 = (S.kids bs sqE a Q).getD 5 noKid (outs.take 5) :=
    vs_kidAt_take _ _ _
  have hO5 : RunOut S.spfFs.state [] [] (outs.getD 5 ([], [])).1 (outs.getD 5 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 5) (by norm_num) (by rw [ek5]; rfl); rw [ek5] at h; exact h
  obtain ⟨q, hq, hL⟩ := hO5
  have hr5 := V.ret 5 (by norm_num) (by rw [hq]; simp [vsRetVarsV])
  rw [hq] at hr5
  have h371 : σ (.n 371) = ptr q := by simpa [vsNsV, vsRetVarsV] using hr5
  have hst : stAt (outs.getD 5 ([], [])) 0 = q := stAt_eq (by rw [hq]; rfl) hL
  obtain ⟨q6, hq6, -⟩ := vs_omOut S ho hlen
  refine frameOk_of rfl ek rfl rfl (fun _ ↦ ?_) fun _ ↦ V.ret 6 (by norm_num) (by rw [hq6]; simp [vsRetVarsV])
  show [σ (.n 371), σ (.n 374), σ (.n 372)] =
    [ptr (stAt ((outs.take 6).getD 5 ([], [])) 0), ptr (vb bs 1) * gen ^ 11, ptr (vb bs 7)]
  rw [vs_take_getDV outs (by norm_num : 5 < 6), hst, h371, V.omCur, vs_al S V (i := 7) (n := 372) (by norm_num) rfl]

/-- The bus challenges' opening message's results: the grind's cell, the cursor past the nonce. -/
theorem vs_omRets : σ (.n 376) = powCell S.busSt ∧ σ (.n 378) = ptr (ChildSegs.cG bs) := by
  obtain ⟨q6, hq6, -⟩ := vs_omOut S ho hlen
  have hr := V.ret 6 (by norm_num) (by rw [hq6]; simp [vsRetVarsV])
  rw [hq6] at hr
  simp only [vsNsV, vsRetVarsV, List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.cons.injEq] at hr
  exact ⟨hr.2.1, hr.2.2.2.1⟩

theorem vs_frame7 : FrameOk σ (vsFrame σ 7) (kidAt (S.kids bs sqE a Q) [] outs 7) (outs.getD 7 ([], [])) := by
  have ek : kidAt (S.kids bs sqE a Q) [] outs 7 =
      ⟨busGrindName (S.d - 20), true, [powCell S.busSt, ptr sqE * gen ^ winTabAt], vsExpLin sqE, Returns [0]⟩ := by
    rw [vs_kidAt_take]; rfl
  have hO : Returns [0] (outs.getD 7 ([], [])).1 (outs.getD 7 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 7) (by norm_num) (by rw [ek]); rw [ek] at h; exact h
  have hd := V.busLt
  refine frameOk_of rfl ek ?_ rfl (fun _ ↦ ?_) fun _ ↦ V.ret 7 (by norm_num) (by rw [hO.1, List.length_singleton]; rfl)
  · show vsBgNames.getD (logG (σ (.n 380))) 0 = busGrindName (S.d - 20)
    rw [V.busSel, logG_gen_pow (by omega)]
    rfl
  · show [σ (.n 376), σ (.n 386)] = [powCell S.busSt, ptr sqE * gen ^ winTabAt]
    rw [(vs_omRets S V ho hlen).1, V.tab386]

theorem vs_frame8 : FrameOk σ (vsFrame σ 8) (kidAt (S.kids bs sqE a Q) [] outs 8) (outs.getD 8 ([], [])) := by
  have ek : kidAt (S.kids bs sqE a Q) [] outs 8 =
      ⟨fn_idx% «verify_bus_gkr», true,
        [ptr a.2.1, ptr (ChildSegs.cG bs), gen ^ S.d, ptr (vb bs 5), ptr sqE * gen ^ winTabAt, ptr (vb bs 1)],
        [(a.2.1, cellsList S.s3.state), (ChildSegs.cG bs, S.xsG), (vb bs 5, S.rG.2.1)],
        Tables.VbgOutP S.s4.state (ptr (ChildSegs.cG bs) * gen ^ S.xsG.length) S.rG.2.2⟩ := by
    rw [vs_kidAt_take]; rfl
  have hO : Tables.VbgOutP S.s4.state (ptr (ChildSegs.cG bs) * gen ^ S.xsG.length) S.rG.2.2
      (outs.getD 8 ([], [])).1 (outs.getD 8 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 8) (by norm_num) (by rw [ek]); rw [ek] at h; exact h
  obtain ⟨q, b, S', -, hq, -⟩ := hO
  refine frameOk_of rfl ek rfl rfl (fun _ ↦ ?_) fun _ ↦ V.ret 8 (by norm_num) (by rw [hq]; simp [vsRetVarsV])
  show [σ (.n 602), σ (.n 378), σ (.n 265), σ (.n 266), σ (.n 604), σ (.n 25)] =
    [ptr a.2.1, ptr (ChildSegs.cG bs), gen ^ S.d, ptr (vb bs 5), ptr sqE * gen ^ winTabAt, ptr (vb bs 1)]
  rw [V.run2, (vs_omRets S V ho hlen).2, V.depth, vs_al S V (i := 5) (n := 266) (by norm_num) rfl, V.tab604,
    vs_al S V (i := 1) (n := 25) (by norm_num) rfl]

theorem vs_frame10 : FrameOk σ (vsFrame σ 10) (kidAt (S.kids bs sqE a Q) [] outs 10) (outs.getD 10 ([], [])) := by
  have ek : kidAt (S.kids bs sqE a Q) [] outs 10 =
      ⟨fn_idx% «verify_sub_loop0», decide (S.τ ≠ 0), [1, gen ^ S.τ, ptr (vb bs 14), ptr (vb bs 9)],
        [(vb bs 9, S.kPt.take S.τ), (vb bs 14, S.kPt.take S.τ)], Returns []⟩ := by
    rw [vs_kidAt_take]; rfl
  refine frameOk_of rfl ek rfl (decide_eq_decide.mpr V.loopIf) (fun _ ↦ ?_) fun ht ↦ ?_
  · show [σ (.n 659), σ (.n 653), σ (.n 656), σ (.n 608)] = [1, gen ^ S.τ, ptr (vb bs 14), ptr (vb bs 9)]
    rw [V.one659, V.tau, vs_al S V (i := 14) (n := 656) (by norm_num) rfl, vs_al S V (i := 9) (n := 608) (by norm_num) rfl]
  · have hO : Returns [] (outs.getD 10 ([], [])).1 (outs.getD 10 ([], [])).2 := by
      have h := vs_outAt S ho hlen (j := 10) (by norm_num) (by rw [ek]; exact ht); rw [ek] at h; exact h
    rw [hO.1]; rfl

/-- `keccak_claims`' results: its state's run, the two dot products. -/
theorem vs_kcRets : σ (.n 663) = ptr (stAt (outs.getD 11 ([], [])) 0) ∧
    σ (.n 664) = dot (kcEs S.vtSt) S.kIns ∧ σ (.n 665) = dot (kcCs S.vtSt) S.kOuts := by
  have ek : kidAt (S.kids bs sqE a Q) [] outs 11 = (S.kids bs sqE a Q).getD 11 noKid (outs.take 11) :=
    vs_kidAt_take _ _ _
  have hO : RunOut S.kcSt [] [dot (kcEs S.vtSt) S.kIns, dot (kcCs S.vtSt) S.kOuts] (outs.getD 11 ([], [])).1
      (outs.getD 11 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 11) (by norm_num) (by rw [ek]; rfl); rw [ek] at h; exact h
  obtain ⟨q, hq, hL⟩ := hO
  have hst : stAt (outs.getD 11 ([], [])) 0 = q := stAt_eq (by rw [hq]; rfl) hL
  have hr := V.ret 11 (by norm_num) (by rw [hq]; simp [vsRetVarsV])
  rw [hq] at hr
  simp only [vsNsV, vsRetVarsV, List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons.injEq] at hr
  exact ⟨hr.1.trans (by rw [hst]), hr.2.1, hr.2.2.1⟩

theorem vs_frame11 : FrameOk σ (vsFrame σ 11) (kidAt (S.kids bs sqE a Q) [] outs 11) (outs.getD 11 ([], [])) := by
  have ek : kidAt (S.kids bs sqE a Q) [] outs 11 =
      ⟨fn_idx% «keccak_claims», true,
        [ptr (stAt (ChildSegs.vtRes (outs.take 11)) 0), ptr (S.cL bs), ptr (vb bs 15)],
        [(stAt (ChildSegs.vtRes (outs.take 11)) 0, cellsList S.vtSt), (S.cL bs, S.kOuts ++ S.kIns),
          (vb bs 15, S.kcWs)],
        RunOut S.kcSt [] [dot (kcEs S.vtSt) S.kIns, dot (kcCs S.vtSt) S.kOuts]⟩ := by
    rw [vs_kidAt_take]; rfl
  have hO : RunOut S.kcSt [] [dot (kcEs S.vtSt) S.kIns, dot (kcCs S.vtSt) S.kOuts] (outs.getD 11 ([], [])).1
      (outs.getD 11 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 11) (by norm_num) (by rw [ek]); rw [ek] at h; exact h
  obtain ⟨q, hq, -⟩ := hO
  refine frameOk_of rfl ek rfl rfl (fun _ ↦ ?_) fun _ ↦ V.ret 11 (by norm_num) (by rw [hq]; simp [vsRetVarsV])
  show [σ (.n 647), σ (.n 662), σ (.n 660)] =
    [ptr (stAt (ChildSegs.vtRes (outs.take 11)) 0), ptr (S.cL bs), ptr (vb bs 15)]
  rw [ChildSegs.vtRes, vs_take_getDV outs (by norm_num : 9 < 11), V.vtSt, V.kcCur,
    vs_al S V (i := 15) (n := 660) (by norm_num) rfl]

theorem vs_frame12 : FrameOk σ (vsFrame σ 12) (kidAt (S.kids bs sqE a Q) [] outs 12) (outs.getD 12 ([], [])) := by
  have ek : kidAt (S.kids bs sqE a Q) [] outs 12 =
      ⟨fn_idx% «verify_keccak», true,
        [ptr (stAt (ChildSegs.kcRes (outs.take 12)) 0), ptr (S.cK bs), gen ^ S.τ, ptr (vb bs 14), ptr (vb bs 15),
          dot (kcEs S.vtSt) S.kIns, dot (kcCs S.vtSt) S.kOuts,
          ptr (vb bs 12), ptr (vb bs 13), ptr (sqE + winTabAt), ptr (vb bs 1)],
        [(stAt (ChildSegs.kcRes (outs.take 12)) 0, cellsList S.kcSt), (S.cK bs, S.xsKk),
          (vb bs 14, S.kPt.take S.τ ++ ((⟨S.kcSt, []⟩ : Fs).squeezeN 1).1),
          (vb bs 15, S.kcWs), (vb bs 12, S.kc.2.1), (vb bs 13, S.kc.2.2),
          (sqE + winTabAt, winTabWords)],
        StOut S.s6.perm [] [ptr (S.cK bs) * gen ^ S.xsKk.length]⟩ := by
    rw [vs_kidAt_take]; rfl
  have hO : StOut S.s6.perm [] [ptr (S.cK bs) * gen ^ S.xsKk.length] (outs.getD 12 ([], [])).1
      (outs.getD 12 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 12) (by norm_num) (by rw [ek]); rw [ek] at h; exact h
  obtain ⟨q, -, -, hq, -⟩ := hO
  obtain ⟨k1, k2, k3⟩ := vs_kcRets S V ho hlen
  refine frameOk_of rfl ek rfl rfl (fun _ ↦ ?_) fun _ ↦ V.ret 12 (by norm_num) (by rw [hq]; simp [vsRetVarsV])
  show [σ (.n 663), σ (.n 648), σ (.n 653), σ (.n 656), σ (.n 660), σ (.n 664), σ (.n 665), σ (.n 654),
      σ (.n 655), σ (.n 667), σ (.n 25)] =
    [ptr (stAt (ChildSegs.kcRes (outs.take 12)) 0), ptr (S.cK bs), gen ^ S.τ, ptr (vb bs 14), ptr (vb bs 15),
      dot (kcEs S.vtSt) S.kIns, dot (kcCs S.vtSt) S.kOuts, ptr (vb bs 12), ptr (vb bs 13), ptr (sqE + winTabAt),
      ptr (vb bs 1)]
  rw [ChildSegs.kcRes, vs_take_getDV outs (by norm_num : 11 < 12), k1, k2, k3, V.vtCur, V.tau,
    vs_al S V (i := 14) (n := 656) (by norm_num) rfl, vs_al S V (i := 15) (n := 660) (by norm_num) rfl,
    vs_al S V (i := 12) (n := 654) (by norm_num) rfl, vs_al S V (i := 13) (n := 655) (by norm_num) rfl, V.tab667, ptr_mul_gen,
    vs_al S V (i := 1) (n := 25) (by norm_num) rfl]

theorem vs_frame13 : FrameOk σ (vsFrame σ 13) (kidAt (S.kids bs sqE a Q) [] outs 13) (outs.getD 13 ([], [])) := by
  have ek : kidAt (S.kids bs sqE a Q) [] outs 13 =
      ⟨fn_idx% «ring_switch_target», true, [ptr (vb bs 13), ptr (vb bs 16)],
        [(vb bs 13, S.kc.2.2), (vb bs 16, S.rchs)], fun rets _ ↦ rets = [S.rs.1]⟩ := by
    rw [vs_kidAt_take]; rfl
  have hO : (outs.getD 13 ([], [])).1 = [S.rs.1] := by
    have h := vs_outAt S ho hlen (j := 13) (by norm_num) (by rw [ek]); rw [ek] at h; exact h
  refine frameOk_of rfl ek rfl rfl (fun _ ↦ ?_) fun _ ↦ V.ret 13 (by norm_num) (by rw [hO, List.length_singleton]; rfl)
  show [σ (.n 655), σ (.n 956)] = [ptr (vb bs 13), ptr (vb bs 16)]
  rw [vs_al S V (i := 13) (n := 655) (by norm_num) rfl, vs_al S V (i := 16) (n := 956) (by norm_num) rfl]

/-- **The frames match the callees** on an honest child, from the values the frames pass and the slots'
frames' match. -/
theorem vs_callsMatchV
    (hslot : ∀ j ∈ [3, 9, 14, 15], FrameOk σ (vsFrame σ j) (kidAt (S.kids bs sqE a Q) [] outs j)
      (outs.getD j ([], []))) :
    CallsMatch σ ((vsCPre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ)) (kidsAt (S.kids bs sqE a Q) [] outs)
      outs := by
  refine vs_callsMatch_of rfl hlen fun j hj ↦ ?_
  interval_cases j
  · exact vs_frame0 S V ho hlen
  · exact vs_frame1 S V ho hlen
  · exact vs_frame2 S V ho hlen
  · exact hslot 3 (by decide)
  · exact vs_frame4 S V ho hlen
  · exact vs_frame5 S V ho hlen
  · exact vs_frame6 S V ho hlen
  · exact vs_frame7 S V ho hlen
  · exact vs_frame8 S V ho hlen
  · exact hslot 9 (by decide)
  · exact vs_frame10 S V ho hlen
  · exact vs_frame11 S V ho hlen
  · exact vs_frame12 S V ho hlen
  · exact vs_frame13 S V ho hlen
  · exact hslot 14 (by decide)
  · exact hslot 15 (by decide)

end

end

end LeanVM.Guest.Functions.VerifySub
