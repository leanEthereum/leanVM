/-
  LeanVM.Guest.B1.VerifySub.C.Calls

  `verify_sub`'s fourteen frames on the value-slot IR, and their match with its callees on an honest child
  from the values its valuation gives their arguments.
-/

module

public import LeanVM.Guest.B1.VerifySub.C.Oracle
public import LeanVM.Guest.B1.VerifySub.KidsA
import LeanVM.Guest.B1.VerifySub.Body
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»

/-!
# The frames

`vs_framesV` (by the kernel): the frames `verify_sub`'s body sets up are `vsFramesL`'s, each dispatch's callee
read off its selector (`vsResolveV`). `vsFrame σ j`: frame `j` on `σ`; its returns are the values
`vsRetVarsV` lists.

`VsFrameVals S bs sqE a outs σ`: the values the frames of the ten callees `verify_sub` does not leave to
a slot pass, on an honest child (`S : ChildSegs`) with own buffers at `bs`, exponent tables at `sqE`,
frame runs at `a` and the callees' results `outs`. `vs_callsMatchV`: with them, the callees' results
satisfying their `Out`s and the slots' frames matching, the frames match the callees (`CallsMatch`).
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_sub"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Core.Memory LeanVM.Guest.Memory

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

/-- **The fourteen frames' shapes**, the template's (`vsT`). -/
def vsFramesL : List (Option V × (FnId ⊕ (V × List FnId)) × List V × List V) :=
  [(none, .inl fn_idx% «g_power_of_word», vsNsV [v% "x@8"], vsNsV [v% "rate_sel~0"]),
    (none, .inl fn_idx% «g_power_of_word», vsNsV [v% "x@1"], vsNsV [v% "g_log_mem"]),
    (none, .inl fn_idx% «log2_ceil_in_the_exponent__L0_L34», vsNsV [v% "push_total", v% "g_squares"],
        vsNsV [v% "g_bus_mu"]),
    (none, .inl fn_idx% «certify_placement», vsNsV [v% "kappa_base", v% "g_squares"],
        vsNsV [v% "g_total", v% "col_offsets"]),
    (none, .inl fn_idx% «log2_ceil_in_the_exponent__L16_L34», vsNsV [v% "g_total", v% "g_squares"], vsNsV [v% "gmv"]),
    (none, .inr (.n v% "size_sel", vsSqpNames), vsNsV [v% "fs0@1~1", v% "ood_r", v% "ood_z"], vsNsV [v% "fs0@1"]),
    (none, .inl fn_idx% «verify_bus_gkr», vsNsV [v% "fs0@2~4", v% "fs0@2~6", v% "g_bus_mu", v% "zeta", v% "stream"],
        vsNsV [v% "fs0@2", v% "cursor@1", v% "gkr_leaves"]),
    (none, .inl fn_idx% «verify_tables», vsNsV [v% "fs0@2", v% "cursor@1", v% "pi_0", v% "pi_1", v% "zeta",
        v% "g_bus_mu", v% "dims_g", v% "table_rows", v% "g_squares", v% "fp_w", v% "beta", v% "claim_pool",
        v% "chi", v% "idx_tab", v% "gkr_leaves", v% "stream"],
        vsNsV [v% "fs0@3", v% "cursor@2", v% "g_zc_n", v% "bc_value", v% "r_word", v% "col_eval_words"]),
    (some (.n v% "s63#1"), .inl fn_idx% «verify_sub_loop0», vsNsV [v% "s63#2", v% "tau_keccak_g", v% "rho", v% "chi"],
        []),
    (none, .inl fn_idx% «keccak_claims», vsNsV [v% "r_word", v% "out_weights", v% "word_weights"],
        vsNsV [v% "out_claim", v% "in_claim"]),
    (none, .inl fn_idx% «verify_keccak», vsNsV [v% "fs0@3", v% "cursor@2", v% "tau_keccak_g", v% "rho",
        v% "word_weights", v% "out_claim", v% "in_claim", v% "z_vals", v% "slices", v% "stream"],
      vsNsV [v% "sp", v% "cursor@3", v% "map_first"]),
    (none, .inl fn_idx% «ring_switch_target», vsNsV [v% "slices", v% "map_challenges"], vsNsV [v% "target@1"]),
    (none, .inr (.n v% "size_sel", vsOpenNames), vsNsV [v% "rate_sel", v% "sumcheck_target~1", v% "batch_target",
        v% "x@9", v% "x@10", v% "g_total", v% "cursor@3", v% "sumcheck_target~3", v% "g_squares"],
      vsNsV [v% "sumcheck_target", v% "point", v% "point1", v% "inner_total", v% "yr_at_tail"]),
    (none, .inl fn_idx% «check_opening_terminal», vsNsV [v% "g_squares", v% "zeta", v% "chi", v% "g_bus_mu",
        v% "g_zc_n", v% "tau_keccak_g", v% "kappa_base", v% "lambda", v% "col_offsets", v% "z_vals",
      v% "c_table", v% "point", v% "point1", v% "inner_total", v% "yr_at_tail", v% "sumcheck_target", v% "ood_z",
          v% "gmv"], [])]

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

theorem vs_framesV_getD (σ : Val) {j : ℕ} (hj : j < 14) :
    (((vsFramesL.map (vsResolveV σ)).map (Main.mkCall σ)).getD j noCall) = vsFrame σ j := by
  have hl : vsFramesL.length = 14 := rfl
  rw [List.getD_eq_getElem _ _ (by simp [hl, hj]), vsFrame, List.getD_eq_getElem _ _ (by simp [hl, hj])]
  simp

/-- **A frame matches a callee and its result**: the same function, entered alike, and, entered, the
arguments' and returns' values. -/
def FrameOk (σ : Val) (c : Call) (k : Kid) (o : List E × Main.Layout) : Prop :=
  c.f = k.f ∧ c.taken = k.taken ∧ (k.taken = true → c.args.map σ = k.args ∧ c.rets.map σ = o.1)

/-- **The frames match the callees**, frame by frame. -/
theorem vs_callsMatch_of {σ : Val} {ks : List KidD} {outs : List (List E × Main.Layout)}
    (hk : ks.length = 14) (ho : outs.length = 14)
    (h : ∀ j < 14, FrameOk σ (vsFrame σ j) (kidAt ks [] outs j) (outs.getD j ([], []))) :
    CallsMatch σ ((vsCPre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ)) (kidsAt ks [] outs) outs := by
  rw [vs_framesV]
  refine callsMatch_kidsAt _ _ _ _ (by simp [hk]; rfl) (by rw [hk, ho]) fun j hj ↦ ?_
  have hj16 : j < 14 := by simpa [show vsFramesL.length = 14 from rfl] using hj
  rw [vs_framesV_getD σ hj16]
  exact h j hj16

/-! ## The returns -/

/-- **A frame's returns are the oracle's**: the callee's result, of the frame's length. -/
theorem vs_retsV {rd : Reader} {args : List E} (hl : args.length = 6) (kw : ℕ → E) (bs : List ℕ)
    (ra : ℕ × ℕ × ℕ) (outs : List (List E × Main.Layout)) {j : ℕ} (hj : j < 14)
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
  ret : ∀ j < 14, (outs.getD j ([], [])).1.length = (vsRetVarsV.getD j []).length →
    (vsNsV (vsRetVarsV.getD j [])).map σ = (outs.getD j ([], [])).1
  alloc : ∀ i < 17, σ (.n (vsAllocVars.getD i 0)) = ptr (vb bs i)
  run1 : σ (.n v% "fs0@1~1") = ptr a.1
  run2 : σ (.n v% "fs0@2~4") = ptr a.2.1
  run3 : σ (.n v% "sumcheck_target~1") = ptr a.2.2

/-- **The body's values the frames pass** on an honest child, own buffers at `bs`, exponent tables at
`sqE`, the callees' results `outs` (of `verify_tables`' results, its state's run and cursor). -/
structure VsBodyVals {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (bs : List ℕ) (sqE : ℕ) (outs : List (List E × Main.Layout)) (σ : Val) : Prop where
  rate : σ (.n v% "x@8") = eOfNat S.rate
  logMem : σ (.n v% "x@1") = eOfNat S.logMem
  push : σ (.n v% "push_total") = gen ^ S.pushT
  sqE4 : σ (.n v% "g_squares") = ptr sqE
  depth : σ (.n v% "g_bus_mu") = gen ^ S.d
  stack : σ (.n v% "g_total") = gen ^ Tables.stackTotal S.kappas
  spfSel : σ (.n v% "size_sel") = gen ^ (S.μs - 20)
  oodCh : σ (.n v% "ood_r") = challengeOf S.oodSt
  gkrCur : σ (.n v% "fs0@2~6") = ptr (ChildSegs.cG bs)
  vtSt : σ (.n v% "fs0@3") = ptr (stAt (outs.getD 7 ([], [])) 0)
  rWord : σ (.n v% "r_word") = S.H.rWord
  vtCur : σ (.n v% "cursor@2") = ptr (S.cK bs)
  tau : σ (.n v% "tau_keccak_g") = gen ^ S.τ
  loopIf : σ (.n v% "s63#1") ≠ 0 ↔ S.τ ≠ 0
  one577 : σ (.n v% "s63#2") = 1
  kcCur : σ (.n v% "out_weights") = ptr (S.cL bs)

/-- **The values the frames of the non-slot callees pass**, on an honest child: own buffers at `bs`,
exponent tables at `sqE`, frame runs at `a`, the callees' results `outs`. -/
structure VsFrameVals {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (bs : List ℕ) (sqE : ℕ) (a : ℕ × ℕ × ℕ) (outs : List (List E × Main.Layout)) (σ : Val) : Prop
    extends VsOracleVals bs a outs σ, VsBodyVals S bs sqE outs σ

/-- **The oracle's valuation gives the oracle's values**, for six arguments and seventeen buffers. -/
theorem vsOracleVals_of {rd : Reader} {args : List E} (hl : args.length = 6) (kw : ℕ → E) {bs : List ℕ}
    (hbs : bs.length = 17) (ra : ℕ × ℕ × ℕ) (outs : List (List E × Main.Layout)) :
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

theorem vs_sqpName {m : ℕ} (h1 : 20 ≤ m) (h2 : m ≤ 32) : vsSqpNames.getD (m - 20) 0 = spfName m := by
  interval_cases m <;> rfl

section
variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c) {bs : List ℕ} {sqE : ℕ}
  {a : ℕ × ℕ × ℕ} {Q : VsKidSlots} {outs : List (List E × Main.Layout)} {σ : Val}

/-- An entered callee's result satisfies its `Out`, by position. -/
theorem vs_outAt (ho : OutsOk (kidsAt (S.kids bs sqE a Q) [] outs) outs) (hlen : outs.length = 14) {j : ℕ}
    (hj : j < 14) (ht : (kidAt (S.kids bs sqE a Q) [] outs j).taken = true) :
    (kidAt (S.kids bs sqE a Q) [] outs j).Out (outs.getD j ([], [])).1 (outs.getD j ([], [])).2 :=
  outsOk_at ho j hj (by omega) ht

theorem vs_al (V : VsFrameVals S bs sqE a outs σ) {i n : ℕ} (hi : i < 17) (h : vsAllocVars.getD i 0 = n) :
    σ (.n n) = ptr (vb bs i) := by
  rw [← h]; exact V.alloc i hi

variable (V : VsFrameVals S bs sqE a outs σ) (ho : OutsOk (kidsAt (S.kids bs sqE a Q) [] outs) outs)
  (hlen : outs.length = 14)
include V ho hlen

theorem vs_frame0 : FrameOk σ (vsFrame σ 0) (kidAt (S.kids bs sqE a Q) [] outs 0) (outs.getD 0 ([], [])) := by
  have ek : kidAt (S.kids bs sqE a Q) [] outs 0 =
      ⟨fn_idx% «g_power_of_word», true, [eOfNat S.rate], [], Returns [gen ^ S.rate]⟩ := by
    rw [vs_kidAt_take]; rfl
  have hO : Returns [gen ^ S.rate] (outs.getD 0 ([], [])).1 (outs.getD 0 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 0) (by norm_num) (by rw [ek]); rw [ek] at h; exact h
  refine frameOk_of rfl ek rfl rfl (fun _ ↦ ?_) fun _ ↦ V.ret 0 (by norm_num) (by rw [hO.1, List.length_singleton]; rfl)
  show [σ (.n v% "x@8")] = [eOfNat S.rate]; rw [V.rate]

theorem vs_frame1 : FrameOk σ (vsFrame σ 1) (kidAt (S.kids bs sqE a Q) [] outs 1) (outs.getD 1 ([], [])) := by
  have ek : kidAt (S.kids bs sqE a Q) [] outs 1 =
      ⟨fn_idx% «g_power_of_word», true, [eOfNat S.logMem], [], Returns [gen ^ S.logMem]⟩ := by
    rw [vs_kidAt_take]; rfl
  have hO : Returns [gen ^ S.logMem] (outs.getD 1 ([], [])).1 (outs.getD 1 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 1) (by norm_num) (by rw [ek]); rw [ek] at h; exact h
  refine frameOk_of rfl ek rfl rfl (fun _ ↦ ?_) fun _ ↦ V.ret 1 (by norm_num) (by rw [hO.1, List.length_singleton]; rfl)
  show [σ (.n v% "x@1")] = [eOfNat S.logMem]; rw [V.logMem]

theorem vs_frame2 : FrameOk σ (vsFrame σ 2) (kidAt (S.kids bs sqE a Q) [] outs 2) (outs.getD 2 ([], [])) := by
  have ek : kidAt (S.kids bs sqE a Q) [] outs 2 =
      ⟨fn_idx% «log2_ceil_in_the_exponent__L0_L34», true, [gen ^ S.pushT, ptr sqE], [(sqE, expTableWords)],
        Returns [gen ^ max 0 (log2Ceil S.pushT)]⟩ := by
    rw [vs_kidAt_take]; rfl
  have hO : Returns [gen ^ max 0 (log2Ceil S.pushT)] (outs.getD 2 ([], [])).1 (outs.getD 2 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 2) (by norm_num) (by rw [ek]); rw [ek] at h; exact h
  refine frameOk_of rfl ek rfl rfl (fun _ ↦ ?_) fun _ ↦ V.ret 2 (by norm_num) (by rw [hO.1, List.length_singleton]; rfl)
  show [σ (.n v% "push_total"), σ (.n v% "g_squares")] = [gen ^ S.pushT, ptr sqE]; rw [V.push, V.sqE4]

theorem vs_frame4 : FrameOk σ (vsFrame σ 4) (kidAt (S.kids bs sqE a Q) [] outs 4) (outs.getD 4 ([], [])) := by
  have ek : kidAt (S.kids bs sqE a Q) [] outs 4 =
      ⟨fn_idx% «log2_ceil_in_the_exponent__L16_L34», true, [gen ^ Tables.stackTotal S.kappas, ptr sqE],
        [(sqE, expTableWords)], Returns [gen ^ max 16 (log2Ceil (Tables.stackTotal S.kappas))]⟩ := by
    rw [vs_kidAt_take]; rfl
  have hO : Returns [gen ^ max 16 (log2Ceil (Tables.stackTotal S.kappas))] (outs.getD 4 ([], [])).1
      (outs.getD 4 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 4) (by norm_num) (by rw [ek]); rw [ek] at h; exact h
  refine frameOk_of rfl ek rfl rfl (fun _ ↦ ?_) fun _ ↦ V.ret 4 (by norm_num) (by rw [hO.1, List.length_singleton]; rfl)
  show [σ (.n v% "g_total"), σ (.n v% "g_squares")] = [gen ^ Tables.stackTotal S.kappas, ptr sqE]; rw [V.stack, V.sqE4]

theorem vs_frame5 : FrameOk σ (vsFrame σ 5) (kidAt (S.kids bs sqE a Q) [] outs 5) (outs.getD 5 ([], [])) := by
  have ek : kidAt (S.kids bs sqE a Q) [] outs 5 =
      ⟨spfName S.μs, true, [ptr a.1, challengeOf S.oodSt, ptr (vb bs 6)],
        [(a.1, cellsList S.oodSt), (vb bs 6, S.oodZ)], RunOut S.spfFs.state [] []⟩ := by
    rw [vs_kidAt_take]; rfl
  have hO : RunOut S.spfFs.state [] [] (outs.getD 5 ([], [])).1 (outs.getD 5 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 5) (by norm_num) (by rw [ek]); rw [ek] at h; exact h
  obtain ⟨q, hq, -⟩ := hO
  have h20 : 20 ≤ S.μs := S.hmu20
  have h30 : S.μs ≤ 32 := S.hmu32
  refine frameOk_of rfl ek ?_ rfl (fun _ ↦ ?_) fun _ ↦ V.ret 5 (by norm_num) (by rw [hq]; simp [vsRetVarsV])
  · show vsSqpNames.getD (logG (σ (.n v% "size_sel"))) 0 = spfName S.μs
    rw [V.spfSel, logG_gen_pow (by omega)]
    exact vs_sqpName h20 h30
  · show [σ (.n v% "fs0@1~1"), σ (.n v% "ood_r"), σ (.n v% "ood_z")] =
        [ptr a.1, challengeOf S.oodSt, ptr (vb bs 6)]
    rw [V.run1, V.oodCh, vs_al S V (i := 6) (n := v% "ood_z") (by norm_num) rfl]

theorem vs_frame6 : FrameOk σ (vsFrame σ 6) (kidAt (S.kids bs sqE a Q) [] outs 6) (outs.getD 6 ([], [])) := by
  have ek : kidAt (S.kids bs sqE a Q) [] outs 6 =
      ⟨fn_idx% «verify_bus_gkr», true,
        [ptr a.2.1, ptr (ChildSegs.cG bs), gen ^ S.d, ptr (vb bs 5), ptr (vb bs 1)],
        [(a.2.1, cellsList S.s3.state), (ChildSegs.cG bs, S.xsG), (vb bs 5, S.rG.2.1)],
        Tables.VbgOutP S.s4.state (ptr (ChildSegs.cG bs) * gen ^ S.xsG.length) S.rG.2.2⟩ := by
    rw [vs_kidAt_take]; rfl
  have hO : Tables.VbgOutP S.s4.state (ptr (ChildSegs.cG bs) * gen ^ S.xsG.length) S.rG.2.2
      (outs.getD 6 ([], [])).1 (outs.getD 6 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 6) (by norm_num) (by rw [ek]); rw [ek] at h; exact h
  obtain ⟨q, b, S', -, hq, -⟩ := hO
  refine frameOk_of rfl ek rfl rfl (fun _ ↦ ?_) fun _ ↦ V.ret 6 (by norm_num) (by rw [hq]; simp [vsRetVarsV])
  show [σ (.n v% "fs0@2~4"), σ (.n v% "fs0@2~6"), σ (.n v% "g_bus_mu"), σ (.n v% "zeta"), σ (.n v% "stream")] =
    [ptr a.2.1, ptr (ChildSegs.cG bs), gen ^ S.d, ptr (vb bs 5), ptr (vb bs 1)]
  rw [V.run2, V.gkrCur, V.depth, vs_al S V (i := 5) (n := v% "zeta") (by norm_num) rfl,
    vs_al S V (i := 1) (n := v% "stream") (by norm_num) rfl]

theorem vs_frame8 : FrameOk σ (vsFrame σ 8) (kidAt (S.kids bs sqE a Q) [] outs 8) (outs.getD 8 ([], [])) := by
  have ek : kidAt (S.kids bs sqE a Q) [] outs 8 =
      ⟨fn_idx% «verify_sub_loop0», decide (S.τ ≠ 0), [1, gen ^ S.τ, ptr (vb bs 13), ptr (vb bs 9)],
        [(vb bs 9, S.kPt.take S.τ), (vb bs 13, S.kPt.take S.τ)], Returns []⟩ := by
    rw [vs_kidAt_take]; rfl
  refine frameOk_of rfl ek rfl (decide_eq_decide.mpr V.loopIf) (fun _ ↦ ?_) fun ht ↦ ?_
  · show [σ (.n v% "s63#2"), σ (.n v% "tau_keccak_g"), σ (.n v% "rho"), σ (.n v% "chi")] =
        [1, gen ^ S.τ, ptr (vb bs 13), ptr (vb bs 9)]
    rw [V.one577, V.tau, vs_al S V (i := 13) (n := v% "rho") (by norm_num) rfl,
        vs_al S V (i := 9) (n := v% "chi") (by norm_num) rfl]
  · have hO : Returns [] (outs.getD 8 ([], [])).1 (outs.getD 8 ([], [])).2 := by
      have h := vs_outAt S ho hlen (j := 8) (by norm_num) (by rw [ek]; exact ht); rw [ek] at h; exact h
    rw [hO.1]; rfl

/-- `keccak_claims`' results: the two dot products. -/
theorem vs_kcRets : σ (.n v% "out_claim") = dot (kcEs S.H.rWord) S.kIns ∧
    σ (.n v% "in_claim") = dot (kcCs S.H.rWord) S.kOuts := by
  have ek : kidAt (S.kids bs sqE a Q) [] outs 9 = (S.kids bs sqE a Q).getD 9 noKid (outs.take 9) :=
    vs_kidAt_take _ _ _
  have hO : Returns [dot (kcEs S.H.rWord) S.kIns, dot (kcCs S.H.rWord) S.kOuts] (outs.getD 9 ([], [])).1
      (outs.getD 9 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 9) (by norm_num) (by rw [ek]; rfl); rw [ek] at h; exact h
  have hr := V.ret 9 (by norm_num) (by rw [hO.1]; rfl)
  rw [hO.1] at hr
  simp only [vsNsV, vsRetVarsV, List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.map_nil,
    List.cons.injEq] at hr
  exact ⟨hr.1, hr.2.1⟩

theorem vs_frame9 : FrameOk σ (vsFrame σ 9) (kidAt (S.kids bs sqE a Q) [] outs 9) (outs.getD 9 ([], [])) := by
  have ek : kidAt (S.kids bs sqE a Q) [] outs 9 =
      ⟨fn_idx% «keccak_claims», true,
        [S.H.rWord, ptr (S.cL bs), ptr (vb bs 14)],
        [(S.cL bs, S.kOuts ++ S.kIns), (vb bs 14, S.kcWs)],
        Returns [dot (kcEs S.H.rWord) S.kIns, dot (kcCs S.H.rWord) S.kOuts]⟩ := by
    rw [vs_kidAt_take]; rfl
  have hO : Returns [dot (kcEs S.H.rWord) S.kIns, dot (kcCs S.H.rWord) S.kOuts] (outs.getD 9 ([], [])).1
      (outs.getD 9 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 9) (by norm_num) (by rw [ek]); rw [ek] at h; exact h
  refine frameOk_of rfl ek rfl rfl (fun _ ↦ ?_) fun _ ↦ V.ret 9 (by norm_num) (by rw [hO.1]; rfl)
  show [σ (.n v% "r_word"), σ (.n v% "out_weights"), σ (.n v% "word_weights")] =
    [S.H.rWord, ptr (S.cL bs), ptr (vb bs 14)]
  rw [V.rWord, V.kcCur, vs_al S V (i := 14) (n := v% "word_weights") (by norm_num) rfl]

theorem vs_frame10 : FrameOk σ (vsFrame σ 10) (kidAt (S.kids bs sqE a Q) [] outs 10) (outs.getD 10 ([], [])) := by
  have ek : kidAt (S.kids bs sqE a Q) [] outs 10 =
      ⟨fn_idx% «verify_keccak», true,
        [ptr (stAt (ChildSegs.vtRes (outs.take 10)) 0), ptr (S.cK bs), gen ^ S.τ, ptr (vb bs 13), ptr (vb bs 14),
          dot (kcEs S.H.rWord) S.kIns, dot (kcCs S.H.rWord) S.kOuts,
          ptr (vb bs 11), ptr (vb bs 12), ptr (vb bs 1)],
        [(stAt (ChildSegs.vtRes (outs.take 10)) 0, cellsList S.vtSt), (S.cK bs, S.xsKk),
          (vb bs 13, S.kPt.take S.τ ++ ((⟨S.vtSt, []⟩ : Fs).squeezeN 1).1),
          (vb bs 14, S.kcWs), (vb bs 11, S.kc.2.1), (vb bs 12, S.kc.2.2)],
        StOut S.s6.perm [] [ptr (S.cK bs) * gen ^ S.xsKk.length, S.s6.squeeze.1]⟩ := by
    rw [vs_kidAt_take]; rfl
  have hO : StOut S.s6.perm [] [ptr (S.cK bs) * gen ^ S.xsKk.length, S.s6.squeeze.1] (outs.getD 10 ([], [])).1
      (outs.getD 10 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 10) (by norm_num) (by rw [ek]); rw [ek] at h; exact h
  obtain ⟨q, -, -, hq, -⟩ := hO
  obtain ⟨k2, k3⟩ := vs_kcRets S V ho hlen
  refine frameOk_of rfl ek rfl rfl (fun _ ↦ ?_) fun _ ↦ V.ret 10 (by norm_num) (by rw [hq]; simp [vsRetVarsV])
  show [σ (.n v% "fs0@3"), σ (.n v% "cursor@2"), σ (.n v% "tau_keccak_g"), σ (.n v% "rho"), σ (.n v% "word_weights"),
      σ (.n v% "out_claim"), σ (.n v% "in_claim"), σ (.n v% "z_vals"),
      σ (.n v% "slices"), σ (.n v% "stream")] =
    [ptr (stAt (ChildSegs.vtRes (outs.take 10)) 0), ptr (S.cK bs), gen ^ S.τ, ptr (vb bs 13), ptr (vb bs 14),
      dot (kcEs S.H.rWord) S.kIns, dot (kcCs S.H.rWord) S.kOuts, ptr (vb bs 11), ptr (vb bs 12), ptr (vb bs 1)]
  rw [ChildSegs.vtRes, vs_take_getDV outs (by norm_num : 7 < 10), k2, k3, V.vtSt, V.vtCur, V.tau,
    vs_al S V (i := 13) (n := v% "rho") (by norm_num) rfl, vs_al S V (i := 14) (n := v% "word_weights") (by norm_num)
        rfl,
    vs_al S V (i := 11) (n := v% "z_vals") (by norm_num) rfl, vs_al S V (i := 12) (n := v% "slices") (by norm_num) rfl,
    vs_al S V (i := 1) (n := v% "stream") (by norm_num) rfl]

theorem vs_frame11 : FrameOk σ (vsFrame σ 11) (kidAt (S.kids bs sqE a Q) [] outs 11) (outs.getD 11 ([], [])) := by
  have ek : kidAt (S.kids bs sqE a Q) [] outs 11 =
      ⟨fn_idx% «ring_switch_target», true, [ptr (vb bs 12), ptr (vb bs 15)],
        [(vb bs 12, S.kc.2.2), (vb bs 15, S.rchs)], fun rets _ ↦ rets = [S.rs.1]⟩ := by
    rw [vs_kidAt_take]; rfl
  have hO : (outs.getD 11 ([], [])).1 = [S.rs.1] := by
    have h := vs_outAt S ho hlen (j := 11) (by norm_num) (by rw [ek]); rw [ek] at h; exact h
  refine frameOk_of rfl ek rfl rfl (fun _ ↦ ?_) fun _ ↦ V.ret 11 (by norm_num) (by rw [hO, List.length_singleton]; rfl)
  show [σ (.n v% "slices"), σ (.n v% "map_challenges")] = [ptr (vb bs 12), ptr (vb bs 15)]
  rw [vs_al S V (i := 12) (n := v% "slices") (by norm_num) rfl,
      vs_al S V (i := 15) (n := v% "map_challenges") (by norm_num) rfl]

/-- **The frames match the callees** on an honest child, from the values the frames pass and the slots'
frames' match. -/
theorem vs_callsMatchV
    (hslot : ∀ j ∈ [3, 7, 12, 13], FrameOk σ (vsFrame σ j) (kidAt (S.kids bs sqE a Q) [] outs j)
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
  · exact hslot 7 (by decide)
  · exact vs_frame8 S V ho hlen
  · exact vs_frame9 S V ho hlen
  · exact vs_frame10 S V ho hlen
  · exact vs_frame11 S V ho hlen
  · exact hslot 12 (by decide)
  · exact hslot 13 (by decide)

end

end

end LeanVM.Guest.B1.VerifySub
