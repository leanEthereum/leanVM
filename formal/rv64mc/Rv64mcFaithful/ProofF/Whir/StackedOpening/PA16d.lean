import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA16c

/-!
# A16: one final check's end, the mismatch exit, and `A16Goal`

`a16_r5` runs from `S1764` (label 1764) through the comparison, `what`'s free and the cursors' advance to C13 at
check `k + 1` or the words' free at 1787 (`W1787`), or on a mismatch to label 1964 (`E1964`). `a16_r6` runs from 1964:
`what` freed, `19` the result, to 2027, where `w2027_ok` frees the words (`frW_ok`) and the queries (`q4078_ok`) to
`D1` or `D2`.

## Main results

* `a16_proof`: the part's goal `A16Goal`.
-/

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open LeanVM.Protocol.Verifier (FoldRound)
open _root_.Rv64mc.ProofF.StackedOpening (vecBlocks used_win used_al used_code stat_ge)

local notation "PFx" => _root_.Rv64mc.ProofF.StackedOpening.Fx

/-! ## The check's end -/

/-- **At label 1964, a mismatch**: `J16` with `what` (pointer in `x18`) still owned; the run returns none without
a panic. -/
def E1964 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (k : Nat) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ lv bWd bWh, J16 X cfg sc ℓ s c al rs sub F k bWh (dW X cfg ℓ al k) t' r M lv bWd ∧
    KVecAtH M (X.at_ 0x2c0) (whatF sub F k) bWh ∧ r .x18 = M.getMem (X.at_ 0x2c8) ∧ X.run = none ∧
    ¬ vsoFail X.t X.d X.cs X.regs

section Adv

variable {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
  {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {k : Nat} {t' : Model.TState}

/-- **A mismatch** at label 1764 or 1765 gives `E1964`. -/
theorem e1964_of {r : Reg → Word} {M : MachineState} {lv bWd bWh : List Hole} {v e : E}
    (hJ : J16 X cfg sc ℓ s c al rs sub F k bWh (dW X cfg ℓ al k) t' r M lv bWd)
    (hkv : KVecAtH M (X.at_ 0x2c0) (whatF sub F k) bWh)
    (hv : Model.foldRowRust (Model.lanesOfRust ℓ (F.words.getD k [])) (BF64.ofBitVec (F.queries.getD k 0)) rs =
      some v)
    (he : Model.novelEvalRust F.folded (sub.at (BF64.ofBitVec (F.queries.getD k 0))) = some e)
    (h18 : r .x18 = M.getMem (X.at_ 0x2c8)) (hne : v ≠ e) : E1964 X cfg sc ℓ s c al rs sub F k t' r M := by
  obtain ⟨hN, -, hk, -, -, -, -, -, -, hR, hPR⟩ := id hJ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hwl, -⟩ := hN
  have hd := drop_zip16 hk hwl
  exact ⟨lv, bWd, bWh, hJ, hkv, h18, rest_mis hR hd hv he hne, prest_mis hPR hd hv he hne⟩

/-- **The cursors advanced after a passing check**: C13 at `k + 1`, or with no check left `W1787`. -/
theorem adv_of {r r' : Reg → Word} {M : MachineState} {lv bWd : List Hole} {v : E}
    (hJ : J16 X cfg sc ℓ s c al rs sub F k [] (dW X cfg ℓ al k) t' r M lv bWd)
    (hv : Model.foldRowRust (Model.lanesOfRust ℓ (F.words.getD k [])) (BF64.ofBitVec (F.queries.getD k 0)) rs =
      some v)
    (he : Model.novelEvalRust F.folded (sub.at (BF64.ofBitVec (F.queries.getD k 0))) = some v)
    (e2 : r' .x2 = r .x2) (e8 : r' .x8 = r .x8) (e9 : r' .x9 = r .x9) (e20 : r' .x20 = r .x20)
    (e24 : r' .x24 = r .x24) (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27)
    (e21 : r' .x21 = r .x21 + 0xfffffffffffffff8#64) (e22 : r' .x22 = r .x22 + 0xfffffffffffffff0#64)
    (e23 : r' .x23 = r .x23 + 16#64) (e25 : r' .x25 = r .x25 + 8#64) :
    (r' .x21 ≠ 0#64 → C13At X cfg sc ℓ s c al rs sub F (k + 1) t' r' M) ∧
      (r' .x21 = 0#64 → W1787 X cfg sc ℓ s c al rs sub F t' r' M) := by
  obtain ⟨hN, hck, hk, h22, h21, h9, h1b8, h23, h25, hR, hPR⟩ := hJ
  have hq := fn_counts hN
  have hN' := hN
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hql, hwl, -⟩ := hN'
  have hd := drop_zip16 hk hwl
  have hR' := rest_step hR hd hv he
  have hPR' := prest_step hPR hd hv he
  have hFN : FN X cfg sc ℓ s c al rs sub F true none (d16 X cfg ℓ al (k + 1)) t' r' M :=
    fn_regs (fn_mono (fn_of_fnl hN) (by have := dW_le X cfg ℓ al k; omega)) e2 e8 e20 e24 e26 e27 (.inr rfl)
  have e21' : r' .x21 = BitVec.ofNat 64 (8 * (F.queries.length - (k + 1))) := by rw [e21, h21]; exact dec8 hk
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have hk1 : k + 1 < F.queries.length := by
      refine Nat.lt_of_not_le fun h => hc ?_
      rw [e21', show F.queries.length - (k + 1) = 0 by omega]
    exact ⟨hFN, hck, hk1, by rw [e22, h22]; exact dec16 hk, e21', by rw [e9, h9], h1b8,
      by rw [e23, h23]; exact curs _ 16 k, by rw [e25, h25, e26]; exact curs _ 8 k, hR', hPR'⟩
  · have hq1 : F.queries.length = k + 1 := by
      rw [e21'] at hc; have := ofNat_ne0 (by omega) hc; omega
    have hdn : (F.queries.zip F.words).drop (k + 1) = [] :=
      List.drop_eq_nil_of_le (by simp only [List.length_zip]; omega)
    refine ⟨?_, hck, h1b8, rest_done hR' hdn, prest_done hPR' hdn⟩
    rw [← hql, hq1]
    exact hFN

end Adv

/-- **`J16` after `what`'s free**, the block `bw` its only extra, the frame's slots kept. -/
theorem j16_free {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {k : Nat} {δ : Nat}
    {t' : Model.TState} {r : Reg → Word} {M m1 : MachineState} {lv bWd : List Hole} {g' : LHeap} {bw : Hole}
    {a w : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hJ : J16 X cfg sc ℓ s c al rs sub F k [bw] δ t' r M lv bWd) (ha : a = BitVec.ofNat 64 X.env.alloc.heap)
    (hk : ∀ x, ¬ StepW X.env (lv.erase bw) X.sp x → m1.getMem x = M.getMem x)
    (hA2 : AllocAt X.env.alloc (m1.setMem a w) g' (lv.erase bw)) (hc : m1.code = M.code) :
    J16 X cfg sc ℓ s c al rs sub F k [] δ t' r (m1.setMem a w) (lv.erase bw) bWd := by
  obtain ⟨hN, hck, hk', h22, h21, h9, h1b8, h23, h25, hR, hPR⟩ := hJ
  have h2 : r .x2 = X.sp := by
    obtain ⟨-, -, ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, hV, -⟩, -⟩ := hN
    exact hV.1.1
  have hsl : ∀ o, o < 0x380 → (m1.setMem a w).getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => by
    subst ha
    have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
    have hl := X.env.layout
    have hss := X.env.stat_le_stack
    have hsl0 := X.env.stackLimit.isLt
    have hs0 : 0 < X.env.alloc.statSize := by rw [hae]; decide
    have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hcs : (X.at_ o).toNat = (X.regs .x2).toNat - 0x380 + o := by
      have e := Ctx.at_toNat hlo hhi2 ho
      unfold Ctx.at_ at e ⊢; omega
    rw [MachineState.getMem_setMem_ne (ne_tn' (by rw [hcs, hAd]; omega))]
    exact hk _ (slot_nW hlo hhi2 ho)
  obtain ⟨hN', -⟩ := fnl_free (wp' := none) (r2 := r) hlo hhi2 hae hP hN ha hk hA2 hc h2 rfl rfl rfl rfl
    (fun _ => elim_nn (hsl _ (by decide)))
  exact ⟨hN', hck, hk', h22, h21, h9, (hsl _ (by decide)).trans h1b8, by rw [h23, hsl _ (by decide)], h25, hR,
    hPR⟩

/-- `what`'s `Vec` at `0x2c0`: its capacity in the slot, its pointer, its buffer the blocks it owns. -/
theorem kv_buf {X : Ctx} {M : MachineState} {ks : List Word} {bs : List Hole}
    (h : KVecAtH M (X.at_ 0x2c0) ks bs) :
    ∃ cap, M.getMem (X.sp + 704#64) = BitVec.ofNat 64 cap ∧ 8 * cap < 2 ^ 64 ∧
      BufH (M.getMem (X.at_ 0x2c8)) (8 * cap) bs := by
  obtain ⟨cap, ptr, buf, ebs, hcap, hptr, -, -, hlt, hft, hbuf, hebl, hel, rfl⟩ := h
  have hfl : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    exact (hel j (by omega) hj).2
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, X.at_add] at hcap hptr
  refine ⟨cap, hcap, by simp only [GenF.Layouts.K.byteSize] at hft; omega, ?_⟩
  rw [hfl, List.append_nil, hptr]
  simpa [GenF.Layouts.K.byteSize] using hbuf

/-- **At label 1731, a check passed**: `J16` with `what` freed, the fold's value and `novel_eval`'s equal. -/
def A1731 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (k : Nat) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ lv bWd v, J16 X cfg sc ℓ s c al rs sub F k [] (dW X cfg ℓ al k) t' r M lv bWd ∧
    Model.foldRowRust (Model.lanesOfRust ℓ (F.words.getD k [])) (BF64.ofBitVec (F.queries.getD k 0)) rs = some v ∧
    Model.novelEvalRust F.folded (sub.at (BF64.ofBitVec (F.queries.getD k 0))) = some v

/-- **`J16` under registers that agree on the ones it reads.** -/
theorem j16_regs {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {k : Nat} {ex : List Hole}
    {δ : Nat} {t' : Model.TState} {r r' : Reg → Word} {M : MachineState} {lv bWd : List Hole}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hJ : J16 X cfg sc ℓ s c al rs sub F k ex δ t' r M lv bWd)
    (h2 : r' .x2 = X.sp) (e8 : r' .x8 = r .x8) (e9 : r' .x9 = r .x9) (e21 : r' .x21 = r .x21)
    (e22 : r' .x22 = r .x22) (e23 : r' .x23 = r .x23) (e24 : r' .x24 = r .x24) (e25 : r' .x25 = r .x25)
    (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) :
    J16 X cfg sc ℓ s c al rs sub F k ex δ t' r' M lv bWd := by
  have hJ0 := hJ
  obtain ⟨⟨-, -, ⟨_, _, _, _, _, _, _, _, _, _, g, -, -, -, -, hAt, -, -, hhi, -⟩, -⟩, -⟩ := hJ0
  have := j16_keep (ex := ex) (own := []) (exn := []) (δ' := δ) hlo hae hP (by rw [List.append_nil]; exact hJ)
    (fun _ _ _ => rfl) (fun _ _ => rfl) rfl h2 e8 e9 e21 e22 e23 e24 e25 e26 e27 hAt (by simp) (by simp) hhi
  rwa [List.append_nil] at this

theorem elim_sn {a b : Word} {r r' : Reg → Word} (h : r' .x20 = b) :
    (some Reg.x20).elim a r' = (none : Option Reg).elim b r := h

/-- **`FN` at label 2027**: `J16` with nothing extra, the words' pointer reloaded into `x20`. -/
theorem fn_2027 {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {k : Nat} {δ : Nat}
    {t' : Model.TState} {r r' : Reg → Word} {M : MachineState} {lv bWd : List Hole}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hJ : J16 X cfg sc ℓ s c al rs sub F k [] δ t' r M lv bWd) (h2 : r' .x2 = X.sp) (e8 : r' .x8 = r .x8)
    (e24 : r' .x24 = r .x24) (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27)
    (e20 : r' .x20 = M.getMem (X.at_ 0x1c0)) :
    FN X cfg sc ℓ s c al rs sub F true (some .x20) δ t' r' M := by
  obtain ⟨hN, -⟩ := hJ
  have hN0 := hN
  obtain ⟨-, -, ⟨_, _, _, _, _, _, _, _, _, _, g, -, -, -, -, hAt, -, -, hhi, -⟩, -⟩ := hN0
  exact fn_of_fnl (fnl_keepG (ex := []) (own := []) (exn := []) hlo hae hP hN (fun _ _ _ => rfl) (fun _ _ => rfl)
    rfl h2 e8 e24 e26 e27 (fun _ => elim_sn e20) hAt (by simp) (by simp) hhi)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

set_option rv_sym.heap true in
/-- **The check's end, `what` of capacity 0** (labels 1764 to 1767): to 1731, or on a mismatch to 1964. -/
theorem a16_r5z {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top) {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat}
    {s : Model.WhirLocals} {c : E} {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads}
    {k : Nat} (kA : ∀ t' r M, A1731 X cfg sc ℓ s c al rs sub F k t' r M → AtV p i Q ret top rest 3462 r M)
    (kE : ∀ t' r M, E1964 X cfg sc ℓ s c al rs sub F k t' r M → AtV p i Q ret top rest 3928 r M)
    {t' : Model.TState} {r : Reg → Word} {M : MachineState} {lv bWd : List Hole} {v e : E}
    (hJ : J16 X cfg sc ℓ s c al rs sub F k [] (dW X cfg ℓ al k) t' r M lv bWd)
    (hkv : KVecAtH M (X.at_ 0x2c0) (whatF sub F k) [])
    (hv : Model.foldRowRust (Model.lanesOfRust ℓ (F.words.getD k [])) (BF64.ofBitVec (F.queries.getD k 0)) rs =
      some v)
    (h20 : r .x20 = (Model.limbs v).1) (h19 : r .x19 = (Model.limbs v).2)
    (he : Model.novelEvalRust F.folded (sub.at (BF64.ofBitVec (F.queries.getD k 0))) = some e)
    (h10 : r .x10 = (Model.limbs e).1) (h11 : r .x11 = (Model.limbs e).2) (h18 : r .x18 = M.getMem (X.at_ 0x2c8))
    (h0 : M.getMem (X.sp + 704#64) = 0#64) :
    AtV p i Q ret top rest 3528 r M := by
  obtain ⟨hXe, Fx, hEn, hS⟩ := hH
  subst hXe
  have hp := Fx.hp
  have hL := Fx.hL
  have hW := Fx.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := Fx.room
  have hx2 : X.regs .x2 = top := hEn.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := Fx.al; rw [hx2]; omega
  have hae := Fx.hae
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hEn.1.2.2.2.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have h2 : r .x2 = X.sp := by
    obtain ⟨⟨-, -, ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, hV, -⟩, -⟩, -⟩ := hJ
    exact hV.1.1
  have stash := Stash.mk (And.intro hJ <| And.intro hkv <| And.intro hv <| And.intro he <| And.intro h18 <|
    And.intro kA <| And.intro kE <| And.intro hEn <| And.intro hS <| And.intro hae hP)
  clear hJ hkv kA kE hEn hS hae hP
  have hR := And.intro h2 (And.intro h20 (And.intro h19 (And.intro h10 h11)))
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [3462, 3928] with [hL]
  all_goals obtain ⟨hJ, hkv, hv, he, h18, kA, kE, -, -, hae, hP⟩ := Stash.out stash
  · exact kE _ _ _ (e1964_of (j16_regs hlo hae hP hJ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x9 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)) hkv hv he
      ((Tactic.rf_get_x18 ..).trans h18) fun h => hc (by rw [h]))
  · exact kE _ _ _ (e1964_of (j16_regs hlo hae hP hJ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x9 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)) hkv hv he
      ((Tactic.rf_get_x18 ..).trans h18) fun h => hc (by rw [h]))
  · have hve : v = e := limbs_eq16 (Prod.ext hc_1 hc_2)
    subst hve
    exact kA _ _ _ ⟨lv, bWd, v, j16_regs hlo hae hP hJ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x9 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..), hv, he⟩
  · exact absurd h0 hc

set_option rv_sym.heap true in
/-- **The check's end, `what` freed** (labels 1764 to 1778): to 1731, or on a mismatch to 1964. -/
theorem a16_r5f {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top) {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat}
    {s : Model.WhirLocals} {c : E} {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads}
    {k : Nat} (kA : ∀ t' r M, A1731 X cfg sc ℓ s c al rs sub F k t' r M → AtV p i Q ret top rest 3462 r M)
    (kE : ∀ t' r M, E1964 X cfg sc ℓ s c al rs sub F k t' r M → AtV p i Q ret top rest 3928 r M)
    {t' : Model.TState} {r : Reg → Word} {M : MachineState} {lv bWd : List Hole} {v e : E} {b : Hole} {cap : Nat}
    (hJ : J16 X cfg sc ℓ s c al rs sub F k [b] (dW X cfg ℓ al k) t' r M lv bWd)
    (hkv : KVecAtH M (X.at_ 0x2c0) (whatF sub F k) [b])
    (hv : Model.foldRowRust (Model.lanesOfRust ℓ (F.words.getD k [])) (BF64.ofBitVec (F.queries.getD k 0)) rs =
      some v)
    (h20 : r .x20 = (Model.limbs v).1) (h19 : r .x19 = (Model.limbs v).2)
    (he : Model.novelEvalRust F.folded (sub.at (BF64.ofBitVec (F.queries.getD k 0))) = some e)
    (h10 : r .x10 = (Model.limbs e).1) (h11 : r .x11 = (Model.limbs e).2) (h18 : r .x18 = M.getMem (X.at_ 0x2c8))
    (hcap : M.getMem (X.sp + 704#64) = BitVec.ofNat 64 cap) (hlt : 8 * cap < 2 ^ 64) (hpos : 0 < 8 * cap)
    (hba : b.addr = (M.getMem (X.at_ 0x2c8)).toNat) (hbs : b.size = alignSize (8 * cap)) :
    AtV p i Q ret top rest 3528 r M := by
  obtain ⟨hXe, Fx, hEn, hS⟩ := hH
  subst hXe
  have hp := Fx.hp
  have hL := Fx.hL
  have hW := Fx.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := Fx.room
  have hx2 : X.regs .x2 = top := hEn.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := Fx.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hae := Fx.hae
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hEn.1.2.2.2.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  obtain ⟨⟨-, -, ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, hV, -, hAt, hpm, -⟩, -⟩, -, -, -, -, h9, -⟩ :=
    id hJ
  have h2 : r .x2 = X.sp := hV.1.1
  have h120 : M.getMem (X.at_ 0x120) = BitVec.ofNat 64 X.env.alloc.heap := hV.2.1.2.2
  have hcode : M.code = X.m.code := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWM : WindowsH X.env top M := hW.after hcode
  have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    have := X.env.stat_le_stack
    have := X.env.stackLimit.isLt
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hb : b ∈ lv := hpm.symm.subset (by simp)
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hAt.1.2.2.1 hb
  have hgD := Fx.hD.site hae (b := b) (lv := lv) hb rfl hd' hAd
  have hs : X.env.stackLimit.toNat ≤ top.toNat := by omega
  have e288 : M.getMem (X.sp + 288#64) = BitVec.ofNat 64 X.env.alloc.heap := h120
  have s288 := slot_nW (lv := lv.erase b) hlo hhi2 (show 288 < 0x380 by decide)
  have hcne : M.getMem (X.sp + 704#64) ≠ 0#64 := fun h => by
    rw [hcap] at h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp at this
    omega
  have h8 : (BitVec.ofNat 64 cap <<< 3).toNat = 8 * cap := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.reducePow]
    omega
  have stash := Stash.mk (And.intro hJ <| And.intro hkv <| And.intro hv <| And.intro he <| And.intro h18 <|
    And.intro kA <| And.intro kE <| And.intro hEn hS)
  clear hJ hkv kA kE hEn hS hV hpm
  have hR := And.intro h2 (And.intro h9 (And.intro h20 (And.intro h19 (And.intro h10 (And.intro h11 h18)))))
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [3462, 3928] with [hL] using [hgD]
  all_goals obtain ⟨hJ, hkv, hv, he, h18, kA, kE, -, -⟩ := Stash.out stash
  · exact kE _ _ _ (e1964_of (j16_regs hlo hae hP hJ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..)
      (by rw [Tactic.rf_get_x9]; exact h9.symm) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..)
      (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..)
      (Tactic.rf_get_x27 ..)) hkv hv he
      (by rw [Tactic.rf_get_x18]) fun h => hc (by rw [h]))
  · exact kE _ _ _ (e1964_of (j16_regs hlo hae hP hJ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..)
      (by rw [Tactic.rf_get_x9]; exact h9.symm) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..)
      (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..)
      (Tactic.rf_get_x27 ..)) hkv hv he
      (by rw [Tactic.rf_get_x18]) fun h => hc (by rw [h]))
  · exact absurd hc hcne
  · exact ⟨hAt⟩
  · show (BitVec.ofNat 64 (X.env.alloc.heap + 8)).toNat = X.env.alloc.heap + 8
    have := X.env.stat_le_stack
    have := X.env.stackLimit.isLt
    have := stat_ge (env := X.env)
    rw [BitVec.toNat_ofNat]; omega
  · show alignSize (M.getMem (X.sp + 704#64) <<< 3).toNat = b.size
    rw [hcap, h8, hbs]
  · rw [show m1.getMem (X.sp + 288#64) = _ from (hret1_14 _ s288).trans e288]
    exact used_win hWM hs
  · rw [show m1.getMem (X.sp + 288#64) = _ from (hret1_14 _ s288).trans e288]
    exact used_al
  · rw [show m1.getMem (X.sp + 288#64) = _ from (hret1_14 _ s288).trans e288]
    exact used_win hWM hs
  · rw [show m1.getMem (X.sp + 288#64) = _ from (hret1_14 _ s288).trans e288]
    exact used_al
  · rw [show m1.getMem (X.sp + 288#64) = _ from (hret1_14 _ s288).trans e288]
    exact used_code hWM hs hret1_19
  · obtain ⟨hA'⟩ := hret1_18
    rw [show m1.getMem (X.sp + 288#64) = _ from (hret1_14 _ s288).trans e288]
    have hve : v = e := limbs_eq16 (Prod.ext hc_1 hc_2)
    subst hve
    exact kA _ _ _ ⟨_, _, v, j16_regs hlo hae hP (j16_free hlo hhi2 hae hP hJ rfl hret1_14 hA' hret1_19)
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..)
      (by rw [Tactic.rf_get_x9]; exact h9.symm) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..)
      (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..)
      (Tactic.rf_get_x27 ..), hv, he⟩

/-- **The cursors' advance** (labels 1731 to 1736): to C13 at `k + 1`, or with no check left to 1787. -/
theorem a16_r7 {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top) {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat}
    {s : Model.WhirLocals} {c : E} {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads}
    {k : Nat} (k13 : ∀ t' r M, C13At X cfg sc ℓ s c al rs sub F (k + 1) t' r M → AtV p i Q ret top rest 3472 r M)
    (kW : ∀ t' r M, W1787 X cfg sc ℓ s c al rs sub F t' r M → AtV p i Q ret top rest 3574 r M)
    {t' : Model.TState} {r : Reg → Word} {M : MachineState} (hA : A1731 X cfg sc ℓ s c al rs sub F k t' r M) :
    AtV p i Q ret top rest 3462 r M := by
  obtain ⟨hXe, Fx, -, -⟩ := hH
  subst hXe
  have hp := Fx.hp
  have hL := Fx.hL
  obtain ⟨lv, bWd, v, hJ, hv, he⟩ := hA
  have h2 : r .x2 = X.sp := by
    obtain ⟨⟨-, -, ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, hV, -⟩, -⟩, -⟩ := hJ
    exact hV.1.1
  have stash := Stash.mk (And.intro hJ <| And.intro hv <| And.intro he <| And.intro k13 kW)
  clear hJ hv he k13 kW
  have hR := h2
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [3472, 3574] with [hL]
  all_goals obtain ⟨hJ, hv, he, k13, kW⟩ := Stash.out stash
  · exact kW _ _ _ ((adv_of hJ hv he (by rw [Tactic.rf_get_x2]; exact h2.symm)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..)
      (Tactic.rf_get_x20 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x25 ..)).2 (by rw [Tactic.rf_get_x21]; exact hc))
  · exact k13 _ _ _ ((adv_of hJ hv he (by rw [Tactic.rf_get_x2]; exact h2.symm)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..)
      (Tactic.rf_get_x20 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x25 ..)).1 (by rw [Tactic.rf_get_x21]; exact hc))

/-- **From label 2027 after a mismatch to `D1` or `D2`**: `FN` as `K17` (`k17_mid`), the words freed (`frW_ok`),
then as `q4078_ok`, the result `19` an `Err`. -/
theorem w2027_ok {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top)
    (k1 : ∀ r M, D1At X r M → AtV p i Q ret top rest 3122 r M)
    (k2 : ∀ r M, D2At X r M → AtV p i Q ret top rest 3138 r M)
    {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E} {al : List E}
    {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {δ : Nat} {t' : Model.TState} {r : Reg → Word}
    {M : MachineState} (hN : FN X cfg sc ℓ s c al rs sub F true (some .x20) δ t' r M) (r9 : r .x9 = 19#64)
    (r18 : r .x18 = M.getMem (X.sp + 0x40#64)) (r23 : r .x23 = BitVec.ofNat 64 X.env.alloc.heap)
    (hRun : X.run = none) (hNF : ¬ vsoFail X.t X.d X.cs X.regs) :
    AtV p i Q ret top rest 4054 r M := by
  have hH' := hH
  obtain ⟨hXe, Fx, hEn, -⟩ := hH
  subst hXe
  have hx2 : X.regs .x2 = top := hEn.1.1.2
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hEn.1.2.2.2.1.1.2
  obtain ⟨⟨g, lv, hK⟩, -, -, -⟩ := k17_of_fn hN
  obtain ⟨bWd, hWd, hM0, hFr, hGl⟩ := k17_mid hK hP.2.2.2.2.2.2.2.2.2.2.2.2.1 r23
  have F0 : PFx X.env p i L n X.sp M := fxD Fx hx2 hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp only [↓reduceIte, List.nil_append] at hM0
  rw [← hWd rfl] at hM0
  have hRes : Res X (r .x9) M := ⟨fun h => absurd (r9.symm.trans h) (by decide), fun _ => hRun, fun _ => hNF⟩
  refine frW_ok F0 (fun r2 M2 hM2 hE2 hK2 => ?_) hM0 rfl rfl rfl rfl rfl
  obtain ⟨f18, f24, f26, f27⟩ := hE2
  exact q4078_ok hH' k1 k2 hFr hRes hGl hM2 (hK2.mono fun _ hb => List.mem_append_right _ hb) (f18.trans r18) f24
    f26 f27

set_option rv_sym.heap true in
/-- **The mismatch exit, `what` of capacity 0** (labels 1964 to 1980): to 2027, then `w2027_ok`. -/
theorem a16_r6z {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top)
    (k1 : ∀ r M, D1At X r M → AtV p i Q ret top rest 3122 r M)
    (k2 : ∀ r M, D2At X r M → AtV p i Q ret top rest 3138 r M)
    {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E} {al : List E}
    {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {k : Nat} {t' : Model.TState} {r : Reg → Word}
    {M : MachineState} {lv bWd : List Hole}
    (hJ : J16 X cfg sc ℓ s c al rs sub F k [] (dW X cfg ℓ al k) t' r M lv bWd)
    (h0 : M.getMem (X.sp + 704#64) = 0#64) (hRun : X.run = none) (hNF : ¬ vsoFail X.t X.d X.cs X.regs) :
    AtV p i Q ret top rest 3928 r M := by
  have hH' := hH
  obtain ⟨hXe, Fx, hEn, hS⟩ := hH
  subst hXe
  have hp := Fx.hp
  have hL := Fx.hL
  have hW := Fx.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := Fx.room
  have hx2 : X.regs .x2 = top := hEn.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := Fx.al; rw [hx2]; omega
  have hae := Fx.hae
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hEn.1.2.2.2.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  obtain ⟨⟨-, -, ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, hV, -⟩, -⟩, -⟩ := id hJ
  have h2 : r .x2 = X.sp := hV.1.1
  have h120 : M.getMem (X.at_ 0x120) = BitVec.ofNat 64 X.env.alloc.heap := hV.2.1.2.2
  have stash := Stash.mk (And.intro hJ <| And.intro hH' <| And.intro k1 <| And.intro k2 <| And.intro hEn hS)
  clear hJ hH' k1 k2 hEn hS hV
  have hR := h2
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [4054] with [hL]
  all_goals obtain ⟨hJ, hH', k1, k2, -, -⟩ := Stash.out stash
  · exact w2027_ok hH' k1 k2 (fn_2027 hlo hae hP hJ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x20 ..))
      (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..) ((Tactic.rf_get_x23 ..).trans h120) hRun hNF
  · exact absurd h0 hc

set_option rv_sym.heap true in
/-- **The mismatch exit, `what` freed** (labels 1964 to 1980): to 2027, then `w2027_ok`. -/
theorem a16_r6f {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top)
    (k1 : ∀ r M, D1At X r M → AtV p i Q ret top rest 3122 r M)
    (k2 : ∀ r M, D2At X r M → AtV p i Q ret top rest 3138 r M)
    {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E} {al : List E}
    {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {k : Nat} {t' : Model.TState} {r : Reg → Word}
    {M : MachineState} {lv bWd : List Hole} {b : Hole} {cap : Nat}
    (hJ : J16 X cfg sc ℓ s c al rs sub F k [b] (dW X cfg ℓ al k) t' r M lv bWd)
    (hcap : M.getMem (X.sp + 704#64) = BitVec.ofNat 64 cap) (hlt : 8 * cap < 2 ^ 64) (hpos : 0 < 8 * cap)
    (hba : b.addr = (M.getMem (X.at_ 0x2c8)).toNat) (hbs : b.size = alignSize (8 * cap))
    (h18 : r .x18 = M.getMem (X.at_ 0x2c8)) (hRun : X.run = none) (hNF : ¬ vsoFail X.t X.d X.cs X.regs) :
    AtV p i Q ret top rest 3928 r M := by
  have hH' := hH
  obtain ⟨hXe, Fx, hEn, hS⟩ := hH
  subst hXe
  have hp := Fx.hp
  have hL := Fx.hL
  have hW := Fx.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := Fx.room
  have hx2 : X.regs .x2 = top := hEn.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := Fx.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hae := Fx.hae
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hEn.1.2.2.2.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  obtain ⟨⟨-, -, ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, hV, -, hAt, hpm, -⟩, -⟩, -, -, -, -, h9, -⟩ :=
    id hJ
  have h2 : r .x2 = X.sp := hV.1.1
  have h120 : M.getMem (X.at_ 0x120) = BitVec.ofNat 64 X.env.alloc.heap := hV.2.1.2.2
  have hcode : M.code = X.m.code := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWM : WindowsH X.env top M := hW.after hcode
  have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    have := X.env.stat_le_stack
    have := X.env.stackLimit.isLt
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hb : b ∈ lv := hpm.symm.subset (by simp)
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hAt.1.2.2.1 hb
  have hgD := Fx.hD.site hae (b := b) (lv := lv) hb rfl hd' hAd
  have hs : X.env.stackLimit.toNat ≤ top.toNat := by omega
  have e288 : M.getMem (X.sp + 288#64) = BitVec.ofNat 64 X.env.alloc.heap := h120
  have s288 := slot_nW (lv := lv.erase b) hlo hhi2 (show 288 < 0x380 by decide)
  have hcne : M.getMem (X.sp + 704#64) ≠ 0#64 := fun h => by
    rw [hcap] at h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp at this
    omega
  have h8 : (BitVec.ofNat 64 cap <<< 3).toNat = 8 * cap := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.reducePow]
    omega
  have stash := Stash.mk (And.intro hJ <| And.intro hH' <| And.intro k1 <| And.intro k2 <| And.intro hEn hS)
  clear hJ hH' k1 k2 hEn hS hV hpm
  have hR := And.intro h2 (And.intro h9 h18)
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [4054] with [hL] using [hgD]
  all_goals obtain ⟨hJ, hH', k1, k2, -, -⟩ := Stash.out stash
  · exact absurd hc hcne
  · exact ⟨hAt⟩
  · show (BitVec.ofNat 64 (X.env.alloc.heap + 8)).toNat = X.env.alloc.heap + 8
    have := X.env.stat_le_stack
    have := X.env.stackLimit.isLt
    have := stat_ge (env := X.env)
    rw [BitVec.toNat_ofNat]; omega
  · show alignSize (M.getMem (X.sp + 704#64) <<< 3).toNat = b.size
    rw [hcap, h8, hbs]
  · rw [show m1.getMem (X.sp + 288#64) = _ from (hret1_14 _ s288).trans e288]
    exact used_win hWM hs
  · rw [show m1.getMem (X.sp + 288#64) = _ from (hret1_14 _ s288).trans e288]
    exact used_al
  · rw [show m1.getMem (X.sp + 288#64) = _ from (hret1_14 _ s288).trans e288]
    exact used_win hWM hs
  · rw [show m1.getMem (X.sp + 288#64) = _ from (hret1_14 _ s288).trans e288]
    exact used_al
  · rw [show m1.getMem (X.sp + 288#64) = _ from (hret1_14 _ s288).trans e288]
    exact used_code hWM hs hret1_19
  · obtain ⟨hA'⟩ := hret1_18
    rw [show m1.getMem (X.sp + 288#64) = _ from (hret1_14 _ s288).trans e288]
    have hJ' := j16_free hlo hhi2 hae hP hJ rfl hret1_14 hA' hret1_19
    obtain ⟨⟨-, -, ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, hV', -⟩, -⟩, -⟩ := id hJ'
    have h120' := hV'.2.1.2.2
    exact w2027_ok hH' k1 k2 (fn_2027 hlo hae hP hJ' (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x20 ..))
      (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..) ((Tactic.rf_get_x23 ..).trans h120') hRun hNF

/-- **The check's end** (labels 1764 to 1778), on `what`'s capacity: to 1731, or on a mismatch to 1964. -/
theorem a16_r5 {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top) {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat}
    {s : Model.WhirLocals} {c : E} {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads}
    {k : Nat} (kA : ∀ t' r M, A1731 X cfg sc ℓ s c al rs sub F k t' r M → AtV p i Q ret top rest 3462 r M)
    (kE : ∀ t' r M, E1964 X cfg sc ℓ s c al rs sub F k t' r M → AtV p i Q ret top rest 3928 r M)
    {t' : Model.TState} {r : Reg → Word} {M : MachineState} (hS : S1764 X cfg sc ℓ s c al rs sub F k t' r M) :
    AtV p i Q ret top rest 3528 r M := by
  obtain ⟨lv, bWd, bWh, v, e, hJ, hkv, hv, h20, h19, he, h10, h11, h18⟩ := hS
  obtain ⟨cap, hcap, hlt, hbuf⟩ := kv_buf hkv
  rcases hbuf with ⟨h0, rfl⟩ | ⟨hpos, b, rfl, hba, hbs⟩
  · exact a16_r5z hH kA kE hJ hkv hv h20 h19 he h10 h11 h18 (by rw [hcap, show cap = 0 by omega])
  · exact a16_r5f hH kA kE hJ hkv hv h20 h19 he h10 h11 h18 hcap hlt hpos hba hbs

/-- **The mismatch exit** (labels 1964 to 1980), on `what`'s capacity, then `w2027_ok`. -/
theorem a16_r6 {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top)
    (k1 : ∀ r M, D1At X r M → AtV p i Q ret top rest 3122 r M)
    (k2 : ∀ r M, D2At X r M → AtV p i Q ret top rest 3138 r M)
    {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E} {al : List E}
    {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {k : Nat} {t' : Model.TState} {r : Reg → Word}
    {M : MachineState} (hE : E1964 X cfg sc ℓ s c al rs sub F k t' r M) :
    AtV p i Q ret top rest 3928 r M := by
  obtain ⟨lv, bWd, bWh, hJ, hkv, h18, hRun, hNF⟩ := hE
  obtain ⟨cap, hcap, hlt, hbuf⟩ := kv_buf hkv
  rcases hbuf with ⟨h0, rfl⟩ | ⟨hpos, b, rfl, hba, hbs⟩
  · exact a16_r6z hH k1 k2 hJ (by rw [hcap, show cap = 0 by omega]) hRun hNF
  · exact a16_r6f hH k1 k2 hJ hcap hlt hpos hba hbs h18 hRun hNF

/-- **A16's second conjunct**: from check `k` to check `k + 1`, the exit (`a16_fr`), or on a mismatch to `D1`,
`D2`. -/
theorem a16_step {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top) {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat}
    {s : Model.WhirLocals} {c : E} {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads}
    {k : Nat} (k13 : ∀ t' r M, C13At X cfg sc ℓ s c al rs sub F (k + 1) t' r M → AtV p i Q ret top rest 3472 r M)
    (k14 : ∀ t' r M, C14At X cfg sc ℓ s c al rs sub F t' r M → AtV p i Q ret top rest 3608 r M)
    (k1 : ∀ r M, D1At X r M → AtV p i Q ret top rest 3122 r M)
    (k2 : ∀ r M, D2At X r M → AtV p i Q ret top rest 3138 r M)
    {t' : Model.TState} {r : Reg → Word} {M : MachineState} (hC : C13At X cfg sc ℓ s c al rs sub F k t' r M) :
    AtV p i Q ret top rest 3472 r M := by
  refine a16_r1 hH (fun _ _ _ h => ?_) hC
  refine a16_r2 hH (fun _ _ _ h => ?_) h
  refine a16_r3 hH (fun _ _ _ h => ?_) h
  refine a16_r4 hH (fun _ _ _ h => ?_) h
  exact a16_r5 hH (fun _ _ _ h => a16_r7 hH k13 (fun _ _ _ h => a16_fr hH k14 h) h)
    (fun _ _ _ h => a16_r6 hH k1 k2 h) h

theorem a16_proof : A16Goal env p i L n need := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hH =>
  ⟨fun k13 k14 _ _ _ hC => a16_c12 hH k13 k14 hC, fun _ k13 k14 k1 k2 _ _ _ hC => a16_step hH k13 k14 k1 k2 hC⟩

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a16_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a16_proof

end Rv64mc.ProofF.Whir.StackedOpening
