import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA8a

/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.PA8b

  **A8b** (labels 655 to 682, with the `Err` exits to 1494 and 1498): `read_ood(μ, 15)`, the OOD point stored at
  `0x70`, `0xc8`, `0x68` and its value in `x27`, `x19`, `grind_check(17)`, the bounds check to 2104 (dead: `ℓ + 1` is
  not `|queries| + 1`), and `queries[ℓ]` read from the static config into `x13`, to `S8c`.

  ## Main definitions

  * `K8`: `H8` unpacked, without the transcript
  * `afterOod`, `afterOodFail`: `nonFinalBody`'s rest and panic after `read_ood`

  ## Main results

  * `a8b_proof`
-/

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open LeanVM.Protocol.Verifier (FoldRound)

/-! ## The Model after `read_ood` -/

/-- `nonFinalBody` after `read_ood`: the grind, then `afterGrind`. -/
def afterOod (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (root : List (BitVec 8)) (high z : List E)
    (v : E) : Model.TM Unit := do
  Model.TM.grindCheck 17
  afterGrind X cfg sc ℓ s c al rs sub root high z v

/-- `afterOod`'s panic. -/
def afterOodFail (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (root : List (BitVec 8)) (high z : List E)
    (v : E) : Model.TState → Prop :=
  Then (Model.TM.grindCheck 17) (grindFail 17) fun _ => afterGrindFail X cfg sc ℓ s c al rs sub root high z v

section
variable {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
  {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {root : List (BitVec 8)} {high : List E}

theorem ood_nofail {vars : Nat} {t t' : Model.TState} {a : List E × E}
    (h : (Model.readOodRust vars 15).run t = some (a, t')) : ¬ readOodFail vars t := fun hf => by
  rw [readOod_none_of_fail hf] at h; cases h

theorem gr_nofail {bits : Nat} {t t' : Model.TState} (h : (Model.TM.grindCheck bits).run t = some ((), t')) :
    ¬ grindFail bits t := fun hf => by
  rw [grindFail_none hf] at h; cases h

/-- `read_ood`'s point has `vars` elements. -/
theorem ood_len {vars : Nat} {t t' : Model.TState} {z : List E} {v : E}
    (h : (Model.readOodRust vars 15).run t = some ((z, v), t')) : z.length = vars :=
  (Model.Returns.bindAll fun _ => Model.Returns.bind (Model.Returns.samples vars) fun z hz =>
    Model.Returns.bindAll fun v => Model.Returns.pure (R := fun a : List E × E => a.1.length = vars)
      (a := (z, v)) hz : Model.Returns (Model.readOodRust vars 15) fun a => a.1.length = vars) t _ t' h

theorem rest_ood {t t1 : Model.TState} {z : List E} {v : E}
    (h1 : (Model.readOodRust (X.logN - al.length) 15).run t = some ((z, v), t1))
    (h : Rest X (afterHigh X cfg sc ℓ s c al rs sub root high) t) :
    Rest X (afterOod X cfg sc ℓ s c al rs sub root high z v) t1 := by
  unfold Rest at *
  rw [h]
  unfold afterHigh
  rw [StateT.run_bind, h1]
  rfl

theorem prest_ood {t t1 : Model.TState} {z : List E} {v : E}
    (h1 : (Model.readOodRust (X.logN - al.length) 15).run t = some ((z, v), t1))
    (h : PRest X (afterHighFail X cfg sc ℓ s c al rs sub root high) t) :
    PRest X (afterOodFail X cfg sc ℓ s c al rs sub root high z v) t1 := by
  unfold PRest at *
  rw [h]
  unfold afterHighFail
  rw [then_some h1 (ood_nofail h1)]
  rfl

theorem run_none_ood {t : Model.TState} (h1 : (Model.readOodRust (X.logN - al.length) 15).run t = none)
    (h : Rest X (afterHigh X cfg sc ℓ s c al rs sub root high) t) : X.run = none := by
  unfold Rest at h
  rw [h]
  unfold afterHigh
  rw [StateT.run_bind, h1]
  rfl

theorem nofail_ood {t : Model.TState} (h1 : (Model.readOodRust (X.logN - al.length) 15).run t = none)
    (hf : ¬ readOodFail (X.logN - al.length) t) (h : PRest X (afterHighFail X cfg sc ℓ s c al rs sub root high) t) :
    ¬ vsoFail X.t X.d X.cs X.regs := by
  unfold PRest at h
  rw [h]
  unfold afterHighFail
  rintro (h' | ⟨a, t', ha, -⟩)
  · exact hf h'
  · rw [h1] at ha; cases ha

theorem stop_ood {t : Model.TState} (hf : readOodFail (X.logN - al.length) t)
    (h : PRest X (afterHighFail X cfg sc ℓ s c al rs sub root high) t) : vsoFail X.t X.d X.cs X.regs := by
  unfold PRest at h
  rw [h]
  exact .inl hf

variable {z : List E} {v : E}

theorem rest_g8 {t1 t2 : Model.TState} (h2 : (Model.TM.grindCheck 17).run t1 = some ((), t2))
    (h : Rest X (afterOod X cfg sc ℓ s c al rs sub root high z v) t1) :
    Rest X (afterGrind X cfg sc ℓ s c al rs sub root high z v) t2 := by
  unfold Rest at *
  rw [h]
  unfold afterOod
  rw [StateT.run_bind, h2]
  rfl

theorem prest_g8 {t1 t2 : Model.TState} (h2 : (Model.TM.grindCheck 17).run t1 = some ((), t2))
    (h : PRest X (afterOodFail X cfg sc ℓ s c al rs sub root high z v) t1) :
    PRest X (afterGrindFail X cfg sc ℓ s c al rs sub root high z v) t2 := by
  unfold PRest at *
  rw [h]
  unfold afterOodFail
  rw [then_some h2 (gr_nofail h2)]

theorem run_none_g8 {t1 : Model.TState} (h2 : (Model.TM.grindCheck 17).run t1 = none)
    (h : Rest X (afterOod X cfg sc ℓ s c al rs sub root high z v) t1) : X.run = none := by
  unfold Rest at h
  rw [h]
  unfold afterOod
  rw [StateT.run_bind, h2]
  rfl

theorem nofail_g8 {t1 : Model.TState} (h2 : (Model.TM.grindCheck 17).run t1 = none) (hf : ¬ grindFail 17 t1)
    (h : PRest X (afterOodFail X cfg sc ℓ s c al rs sub root high z v) t1) : ¬ vsoFail X.t X.d X.cs X.regs := by
  unfold PRest at h
  rw [h]
  unfold afterOodFail
  rintro (h' | ⟨a, t', ha, -⟩)
  · exact hf h'
  · rw [h2] at ha; cases ha

theorem stop_g8 {t1 : Model.TState} (hf : grindFail 17 t1)
    (h : PRest X (afterOodFail X cfg sc ℓ s c al rs sub root high z v) t1) : vsoFail X.t X.d X.cs X.regs := by
  unfold PRest at h
  rw [h]
  exact .inl hf

end

/-! ## `H8` unpacked -/

/-- The root the halves `hv` make. -/
abbrev rootOf (hv : List E) : List (BitVec 8) :=
  Model.digestFromHalvesRust (Model.limbs (hv.getD 0 0)) (Model.limbs (hv.getD 1 0))

/-- **`H8` unpacked but the frame, for its blocks `bRd`, `bSub`, `bH`, `bHi`**: `rounds`, the subspace, the halves `hv`
and their words, `high`, `F8`, and the registers `H8` names. -/
def K8r (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (s : Model.WhirLocals) (c : E) (al : List E)
    (rs : List FoldRound) (sub : Model.SubspaceRust) (hv high : List E) (bRd bSub bH bHi : List Hole)
    (r : Reg → Word) (M : MachineState) : Prop :=
  RdAt X M (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH M (X.at_ 0x220) sub bSub ∧ hv.length = 2 ∧
    SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x128 0x0 none hv bH ∧
    M.getMem (X.at_ 0x48) = (Model.limbs (hv.getD 0 0)).1 ∧ M.getMem (X.at_ 0x50) = (Model.limbs (hv.getD 0 0)).2 ∧
    M.getMem (X.at_ 0x58) = (Model.limbs (hv.getD 1 0)).1 ∧ r .x8 = (Model.limbs (hv.getD 1 0)).2 ∧
    SlotsVecH GenF.Layouts.E.byteSize EEl X M 0xa8 0x158 (some 0x150) high bHi ∧ high.length = foldOf cfg ℓ ∧
    F8 X cfg ℓ s c al rs sub M ∧ Kp X r ∧ r .x9 = BitVec.ofNat 64 (X.logN - al.length) ∧
    r .x18 = BitVec.ofNat 64 (leafWordsOf ℓ (foldOf cfg ℓ)) ∧ r .x20 = blOf X.logN (rateOf cfg ℓ) al ∧
    r .x21 = M.getMem (X.at_ 0x298)

/-- **`H8` unpacked, without the transcript**: the level's frame with the blocks `more` after `high`'s, and `K8r`. -/
def K8 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (hv high : List E) (more : List Hole) (δ : Nat)
    (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bRd bSub bH bHi, LvN X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bSub ++ bH ++ bHi ++ more) δ r M ∧
    K8r X cfg ℓ s c al rs sub hv high bRd bSub bH bHi r M

/-- The slots `K8` reads beside `LvN`'s. -/
def k8Slots : List Nat :=
  f8Slots ++ [0x290, 0x298, 0x2a0, 0x220, 0x228, 0x230, 0x238, 0x240, 0x248, 0x128, 0x0, 0x48, 0x50, 0x58, 0xa8, 0x158,
    0x150]

section
variable {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
  {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {hv high : List E} {more : List Hole} {δ : Nat}

theorem k8_of_h8 {root : List (BitVec 8)} {t : Model.TState} {r : Reg → Word} {M : MachineState}
    (h : H8 X cfg sc ℓ s c al rs sub root high more δ t r M) :
    ∃ hv, root = rootOf hv ∧ K8 X cfg sc ℓ s c al rs sub hv high more δ r M ∧ Tr X M t := by
  obtain ⟨h1, h2, ⟨bRd, bSub, bH, bHi, hv, ⟨o1, o2, bV, bS, bR, bF, bA, bG, hV, hLc, hHp, hT⟩, hRd, hSb, htl, hHv,
    hroot, w48, w50, w58, e8, hHi⟩, hfl, hrl, hCf, hc, hRp, hJ, hLl, hal, hgl, hK, e9, e18, e20, e21⟩ := h
  exact ⟨hv, hroot, ⟨bRd, bSub, bH, bHi, ⟨o1, o2, bV, bS, bR, bF, bA, bG, hV, hLc, hHp⟩, hRd, hSb, htl, hHv, w48,
    w50, w58, e8, hHi, hfl, ⟨h1, h2, hrl, hCf, hc, hRp, hJ, hLl, hal, hgl⟩, hK, e9, e18, e20, e21⟩, hT⟩

theorem h8_of_k8 {t : Model.TState} {r : Reg → Word} {M : MachineState}
    (h : K8 X cfg sc ℓ s c al rs sub hv high more δ r M) (hT : Tr X M t) :
    H8 X cfg sc ℓ s c al rs sub (rootOf hv) high more δ t r M := by
  obtain ⟨bRd, bSub, bH, bHi, hN, hRd, hSb, htl, hHv, w48, w50, w58, e8, hHi, hfl,
    ⟨h1, h2, hrl, hCf, hc, hRp, hJ, hLl, hal, hgl⟩, hK, e9, e18, e20, e21⟩ := h
  exact ⟨h1, h2, ⟨bRd, bSub, bH, bHi, hv, lv_of hN hT, hRd, hSb, htl, hHv, rfl, w48, w50, w58, e8, hHi⟩, hfl, hrl,
    hCf, hc, hRp, hJ, hLl, hal, hgl, hK, e9, e18, e20, e21⟩

/-- **An `E` vector's slots kept** where its slots and its blocks are. -/
theorem sv_agree {M M' : MachineState} {cs q : Nat} {l : Option Nat} {xs : List E} {bs : List Hole}
    (h : SlotsVecH GenF.Layouts.E.byteSize EEl X M cs q l xs bs)
    (hc : M'.getMem (X.at_ cs) = M.getMem (X.at_ cs)) (hq : M'.getMem (X.at_ q) = M.getMem (X.at_ q))
    (hl : ∀ o, l = some o → M'.getMem (X.at_ o) = M.getMem (X.at_ o))
    (hb : ∀ b ∈ bs, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) :
    SlotsVecH GenF.Layouts.E.byteSize EEl X M' cs q l xs bs :=
  SlotsVecH.agree h (by decide) hc hq hl hb fun p x hp ha he => by
    simp only [EEl, EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize] at he hp ha ⊢
    exact ⟨(agree_word ha (k := 0) (by omega) (by omega) (by omega)).trans he.1,
      (agree_word ha (k := 8) (by omega) (by omega) (by omega)).trans he.2⟩

/-- **`K8r` moved** by a step that keeps its slots, its blocks and the registers it names. -/
theorem k8r_move {bRd bSub bH bHi : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    (h : K8r X cfg ℓ s c al rs sub hv high bRd bSub bH bHi r M)
    (hag : ∀ b ∈ bRd ++ bSub ++ bH ++ bHi, Agree M M' (b.addr / 8 * 8) (b.addr + b.size))
    (hsl : ∀ o ∈ k8Slots, M'.getMem (X.at_ o) = M.getMem (X.at_ o))
    (r8 : r' .x8 = r .x8) (r9 : r' .x9 = r .x9) (r18 : r' .x18 = r .x18) (r20 : r' .x20 = r .x20)
    (r21 : r' .x21 = r .x21) (r23 : r' .x23 = r .x23) (r24 : r' .x24 = r .x24) (r25 : r' .x25 = r .x25) :
    K8r X cfg ℓ s c al rs sub hv high bRd bSub bH bHi r' M' := by
  obtain ⟨hRd, hSb, htl, hHv, w48, w50, w58, e8, hHi, hfl, hF8, ⟨k23, k24, k25⟩, e9, e18, e20, e21⟩ := h
  have sl : ∀ o, o ∈ k8Slots → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := hsl
  have hs6 : ∀ q ∈ [0x220, 0x228, 0x230, 0x238, 0x240, 0x248], M'.getMem (X.at_ q) = M.getMem (X.at_ q) := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact sl _ (by decide)
  exact ⟨RdAt.agree hRd (sl _ (by decide)) (sl _ (by decide)) (sl _ (by decide)) (fun b hb => hag b (by simp [hb])),
    sub_agree hSb hs6 (fun b hb => hag b (by simp [hb])), htl,
    hv_agree hHv (sl _ (by decide)) (sl _ (by decide)) (fun b hb => hag b (by simp [hb])),
    (sl _ (by decide)).trans w48, (sl _ (by decide)).trans w50, (sl _ (by decide)).trans w58, r8.trans e8,
    sv_agree hHi (sl _ (by decide)) (sl _ (by decide)) (fun o ho => by cases ho; exact sl _ (by decide))
      (fun b hb => hag b (by simp [hb])), hfl,
    f8_keep hF8 (fun q hq => sl q (List.mem_append_left _ hq)), ⟨r23.trans k23, r24.trans k24, r25.trans k25⟩,
    r9.trans e9, r18.trans e18, r20.trans e20, (r21.trans e21).trans (sl _ (by decide)).symm⟩

/-- **`K8` moved** by a step that keeps `K8`'s slots, the registers it names and, where `LvN` is moved (with the new
blocks `new`), the blocks of `more`. -/
theorem k8_move {new : List Hole} {δ' : Nat} {r r' : Reg → Word} {M M' : MachineState}
    (h : K8 X cfg sc ℓ s c al rs sub hv high more δ r M)
    (hN : ∀ ms, LvN X cfg sc ℓ al s.glued s.currentRoot ms δ r M →
      LvN X cfg sc ℓ al s.glued s.currentRoot (ms ++ new) δ' r' M' ∧
        ∀ b ∈ ms, Agree M M' (b.addr / 8 * 8) (b.addr + b.size))
    (hsl : ∀ o ∈ k8Slots, M'.getMem (X.at_ o) = M.getMem (X.at_ o))
    (r8 : r' .x8 = r .x8) (r9 : r' .x9 = r .x9) (r18 : r' .x18 = r .x18) (r20 : r' .x20 = r .x20)
    (r21 : r' .x21 = r .x21) (r23 : r' .x23 = r .x23) (r24 : r' .x24 = r .x24) (r25 : r' .x25 = r .x25) :
    K8 X cfg sc ℓ s c al rs sub hv high (more ++ new) δ' r' M' ∧
      ∀ b ∈ more, Agree M M' (b.addr / 8 * 8) (b.addr + b.size) := by
  obtain ⟨bRd, bSub, bH, bHi, hN0, hr⟩ := h
  obtain ⟨hN', hag⟩ := hN _ hN0
  exact ⟨⟨bRd, bSub, bH, bHi, by simpa only [List.append_assoc] using hN',
    k8r_move hr (fun b hb => hag b (List.mem_append_left _ hb)) hsl r8 r9 r18 r20 r21 r23 r24 r25⟩,
    fun b hb => hag b (List.mem_append_right _ hb)⟩

/-- **`LvN` for another register file** with the same stack pointer. -/
theorem lvN_regs {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {ms : List Hole} {r r' : Reg → Word}
    {M : MachineState} (h : LvN X cfg sc ℓ al gl root ms δ r M) (h2 : r' .x2 = X.sp) :
    LvN X cfg sc ℓ al gl root ms δ r' M := by
  obtain ⟨h1, hg, bV, bS, bR, bF, bA, bG, hV, hLc, hH⟩ := h
  exact ⟨h1, hg, bV, bS, bR, bF, bA, bG, ⟨⟨h2, hV.1.2⟩, hV.2⟩, hLc, hH⟩

/-- **What `D0` frees, from `K8`**, with `high` apart. -/
theorem b8_of_k8 {r : Reg → Word} {M : MachineState} (h : K8 X cfg sc ℓ s c al rs sub hv high more δ r M) :
    ∃ bHi, B8 X (bHi ++ more) r M ∧
      SlotsVecH GenF.Layouts.E.byteSize EEl X M 0xa8 0x158 (some 0x150) high bHi := by
  obtain ⟨bRd, bSub, bH, bHi, hN, hRd, hSb, -, hHv, -, -, -, -, hHi, -, hF8, ⟨k23, -, -⟩, -, -, -, e21⟩ := h
  obtain ⟨-, -, -, -, -, -, ⟨j1, j2, j3⟩, -, -, -⟩ := hF8
  refine ⟨bHi, ⟨cfg, sc, ℓ, al, s.glued, s.currentRoot, δ, foldOf cfg ℓ, rs, sub, bRd, bSub, bH, hv, ?_, hRd, hSb,
    hHv, ⟨j1, j2, j3⟩, e21, k23⟩, hHi⟩
  obtain ⟨-, -, bV, bS, bR, bF, bA, bG, hV, -⟩ := id hN
  exact lvE_of (by simpa only [List.append_assoc] using hN) hV.1.1

end

/-! ## `read_ood(μ, 15)` (labels 655 to 659) -/

theorem muNat {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {al : List E} (hOk : LvOk X cfg ℓ) :
    (BitVec.ofNat 64 (X.logN - al.length)).toNat = X.logN - al.length := by
  have := (foldsSum_le hOk).2.2
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **`read_ood` out of room: no room for `vsoP`.** -/
theorem a8_room3 {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {al : List E} {gl : List Model.GluedClaimRust}
    (hOk : LvOk X cfg ℓ) (hne : ℓ ≠ cfg.folds.length - 1) (hal : al.length = aBefore cfg ℓ + foldOf cfg ℓ)
    (hgl : gl.length = 2 * ℓ)
    (h : ¬ Room X.env.alloc (X.τ + (highP X cfg ℓ al + grownP al.length gl.length)) (readOodP (X.logN - al.length))) :
    ¬ Room X.env.alloc X.τ (vsoP X.logN X.rate X.cs) := by
  have hb := a8_budget hOk hne hal (a8_na hOk hal) (a3_ng hOk hgl)
  refine room_of ?_ h
  simp only [readsP] at hb
  simp only [highP]
  omega

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

/-- **After `read_ood`'s `Ok`** (label 660): the point `z` at `0x2c0` owning `bO`, its value at `0x2d8`, the
transcript at `t1`, the rest after `read_ood`. -/
def N660 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ t1 hv high z v bO, K8 X cfg sc ℓ s c al rs sub hv high bO (highP X cfg ℓ al + readOodP (X.logN - al.length)) r M ∧
    Tr X M t1 ∧ EVecAtH M (X.at_ 0x2c0) (z.map Model.limbs) bO ∧ EAtH M (X.at_ 0x2d8) (Model.limbs v) ∧
    z.length = X.logN - al.length ∧ Rest X (afterOod X cfg sc ℓ s c al rs sub (rootOf hv) high z v) t1 ∧
    PRest X (afterOodFail X cfg sc ℓ s c al rs sub (rootOf hv) high z v) t1

/-- **After `read_ood`'s `Err`** (label 660): the word at `0x2c8`, the niche at `0x2c0`, `K8` without new blocks. -/
def N660e (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ErrW X (M.getMem (X.at_ 0x2c8)) ∧ M.getMem (X.at_ 0x2c0) = 0xffffffffffffffff#64 ∧
    ∃ cfg sc ℓ s c al rs sub hv high δ, K8 X cfg sc ℓ s c al rs sub hv high [] δ r M

theorem k8_lt : ∀ o ∈ k8Slots, o + 8 ≤ 0x2c0 := by decide

/-- **After `read_ood`'s call** (label 660): `N660` on `Ok`, `N660e` on `Err`. -/
theorem n660_post {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {t : Model.TState} {hv high : List E}
    {r r' regs : Reg → Word} {M m1 : MachineState} {bV bS bR bF bA bG bRd bSub bH bHi lv : List Hole} {g : LHeap}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hOk : LvOk X cfg ℓ) (hG : ∀ g ∈ s.glued, GluedFits X cfg ℓ al g)
    (hV : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ al s.glued s.currentRoot bA bG)
    (hAt : AllocAt X.env.alloc M g lv)
    (hperm : lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bH ++ bHi ++ []) ++ X.live))
    (hfr : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bH ++ bHi ++ []), b ∉ X.live)
    (hhi' : g.list.hi ≤ X.τ + (highP X cfg ℓ al + grownP al.length s.glued.length))
    (hr : K8r X cfg ℓ s c al rs sub hv high bRd bSub bH bHi r M) (hTr : Tr X M t)
    (hRs : Rest X (afterHigh X cfg sc ℓ s c al rs sub (rootOf hv) high) t)
    (hPRs : PRest X (afterHighFail X cfg sc ℓ s c al rs sub (rootOf hv) high) t)
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x2c0) (h11 : regs .x11 = X.regs .x10)
    (h12 : regs .x12 = BitVec.ofNat 64 (X.logN - al.length))
    (hk : ∀ a, ¬ HeapW X.env lv [] (fun regs _ a =>
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecEE.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)) regs M a →
      m1.getMem a = M.getMem a)
    (hc : m1.code = M.code)
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧
      PostRel lv [] (X.τ + (highP X cfg ℓ al + grownP al.length s.glued.length))
        (readOodP (BitVec.ofNat 64 (X.logN - al.length)).toNat) live' ∧
      ReadOodPost X.env t X.bs lv regs M m1 live')
    (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r9 : r' .x9 = r .x9) (r18 : r' .x18 = r .x18)
    (r20 : r' .x20 = r .x20) (r21 : r' .x21 = r .x21) (r23 : r' .x23 = r .x23) (r24 : r' .x24 = r .x24)
    (r25 : r' .x25 = r .x25) :
    N660 X cfg sc ℓ s c al rs sub r' m1 ∨ N660e X r' m1 := by
  obtain ⟨h', live', hA', hpr, hm⟩ := hpost
  rw [muNat hOk] at hpr
  unfold ReadOodPost at hm
  rw [h12, muNat hOk, h10, h11] at hm
  have kr : ∀ (bufs : List Hole), (∀ q, q + 8 ≤ 0x380 → (q + 8 ≤ 0x2c0 ∨ 0x2c0 + 40 ≤ q) →
      m1.getMem (X.at_ q) = M.getMem (X.at_ q)) →
      (∀ b ∈ bRd ++ bSub ++ bH ++ bHi ++ [], Agree M m1 (b.addr / 8 * 8) (b.addr + b.size)) →
      K8r X cfg ℓ s c al rs sub hv high bRd bSub bH bHi r' m1 := fun _ hsl hag =>
    k8r_move hr (fun b hb => hag b (List.mem_append_left _ hb))
      (fun o ho => hsl o (by have := k8_lt o ho; omega) (.inl (k8_lt o ho))) r8 r9 r18 r20 r21 r23 r24 r25
  rcases hrun : (Model.readOodRust (X.logN - al.length) 15).run t with _ | ⟨⟨z, v⟩, t1⟩ <;>
    simp only [hrun] at hm
  · obtain ⟨hp', htag, hf0, hnf⟩ := hm
    obtain ⟨hN, hsl, hag⟩ := call_post (bufs := []) (n := GenF.Layouts.ResultVecEE.byteSize) hP hlo hhi (by decide)
      (by decide) (by decide) hOk hG hV hLc hAt hperm hfr hhi' h2 h10 h11 hk hc r2 hA' hpr
      (by simpa using hp') (by simp)
    rw [X.at_add] at hf0 htag
    right
    refine ⟨⟨run_none_ood hrun hRs, nofail_ood hrun hnf hPRs, hf0.ne_ok⟩, htag, cfg, sc, ℓ, s, c, al, rs, sub, hv,
      high, _, bRd, bSub, bH, bHi, by simpa only [List.append_nil] using hN, kr [] hsl hag⟩
  · obtain ⟨bufs, hp', hfrs, hev, -, hval, hT1, hq1⟩ := hm
    obtain ⟨hN, hsl, hag⟩ := call_post (n := GenF.Layouts.ResultVecEE.byteSize) hP hlo hhi (by decide)
      (by decide) (by decide) hOk hG hV hLc hAt hperm hfr hhi' h2 h10 h11 hk hc r2 hA' hpr hp' hfrs
    rw [X.at_add] at hev hval
    left
    exact ⟨t1, hv, high, z, v, bufs, ⟨bRd, bSub, bH, bHi, by simpa only [List.append_assoc, List.nil_append] using hN,
      kr bufs hsl hag⟩, ⟨hT1, hq1.trans hTr.2⟩, hev, hval, ood_len hrun, rest_ood hrun hRs, prest_ood hrun hPRs⟩

set_option rv_sym.heap true in
theorem a8b_r1 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub (hH : Hyp env p i L n need X Q ret top)
    (k660 : ∀ r M, N660 X cfg sc ℓ s c al rs sub r M → AtV p i Q ret top rest 1320 r M)
    (k660e : ∀ r M, N660e X r M → AtV p i Q ret top rest 1320 r M) (r : Reg → Word)
    (M : MachineState) (hC : S8b X cfg sc ℓ s c al rs sub r M) : AtV p i Q ret top rest 1310 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨t, root, high, hH8, hRs, hPRs⟩ := hC
  obtain ⟨hv, rfl, hK, hTr⟩ := k8_of_h8 hH8
  obtain ⟨bRd, bSub, bH, bHi, ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hAt, hperm, hfr, hhi⟩⟩, hr⟩ := hK
  obtain ⟨-, -, -, -, -, -, -, e8, -, -, hF8, ⟨k23, k24, k25⟩, e9, e18, e20, e21⟩ := id hr
  have hFr := hV.1
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hae := F.hae
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hroom := F.room
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have h2 : r .x2 = X.sp := hFr.1
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hal16 := F.al
  have hts := tslot_of (o := 0x2c0) (n := 40) hP hTr (fun b hb => hperm.symm.subset (List.mem_append_right _ hb))
    (by rw [hx2]; omega) (by rw [hx2]; omega) (by rw [hx2]; omega) (by decide) (by decide) (by decide)
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hR := And.intro h2 (And.intro k23 (And.intro k24 (And.intro k25 (And.intro e9 (And.intro e18
    (And.intro e20 (And.intro e21 e8)))))))
  have hOod := F.hOod t X.bs lv [] (X.τ + (highP X cfg ℓ al + grownP al.length s.glued.length))
  have hK' := Hid.mk andI[hFr, hP, hr, hTr, hRs, hPRs, hOk, hG, hV, hLc, hAt, hperm, hfr, hhi, hF8, e8, e9, e18,
    e20, e21, k23, k24, k25]
  clear * - hp hL hW hae hroom hal16 hx2 hsp hlo hhi2 hts hR hK' hS hOod k660 k660e
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1320] with [hL] using [hOod]
  all_goals obtain ⟨hFr, hP, hr, hTr, hRs, hPRs, hOk, hG, hV, hLc, hAt, hperm, hfr, hhi, hF8, e8, e9, e18, e20, e21,
    k23, k24, k25⟩ := hK'.get
  · exact hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hts.1
  · exact hts.2.1.1
  · exact hts.2.1.2.2.1
  · exact hts.2.1.2.2.2
  · exact hts.2.2.1
  · exact hts.2.2.2.1
  · exact hts.2.2.2.2.2.2.1
  · exact hts.2.2.2.2.2.2.2.1
  · exact hts.2.2.2.2.2.2.2.2.1
  · exact hts.2.2.2.2.2.2.2.2.2
  · exact ⟨g, hAt, by simp, hhi⟩
  · exact (hW.after hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).callee (by show X.sp.toNat ≤ top.toNat; omega)
  · intro fr st r' m' ⟨h10, hs⟩ ha
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, muNat hOk] at hs
    rcases hs with hr | hf
    · exact hS fr st r' m' ⟨h10, .inl (a8_room3 hOk hF8.2.1 hF8.2.2.2.2.2.2.2.2.1 hF8.2.2.2.2.2.2.2.2.2 hr)⟩ ha
    · exact hS fr st r' m' ⟨h10, .inr (stop_ood hf hPRs)⟩ ha
  · rcases n660_post hP hlo hhi2 hOk hG hV hLc hAt hperm hfr hhi hr hTr hRs hPRs rfl rfl rfl rfl hret1_14 hret1_17
      hret1_16 (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x8 ..).trans e8.symm) ((Tactic.rf_get_x9 ..).trans e9.symm)
      ((Tactic.rf_get_x18 ..).trans e18.symm) ((Tactic.rf_get_x20 ..).trans e20.symm)
      ((Tactic.rf_get_x21 ..).trans e21.symm) ((Tactic.rf_get_x23 ..).trans k23.symm)
      ((Tactic.rf_get_x24 ..).trans k24.symm) ((Tactic.rf_get_x25 ..).trans k25.symm) with h | h
    · exact k660 _ _ h
    · exact k660e _ _ h

/-! ## `read_ood`'s `Err` (labels 660 to 665): to 1494 -/

/-- **`K8` kept by stores to frame slots outside `LvN`'s and `K8`'s.** -/
theorem k8_stores {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {hv high : List E} {more : List Hole} {δ : Nat}
    {r r' : Reg → Word} {M M2 : MachineState} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hK : K8 X cfg sc ℓ s c al rs sub hv high more δ r M)
    (hk : FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) M M2)
    (hsl : ∀ o ∈ lvSlots ++ k8Slots, M2.getMem (X.at_ o) = M.getMem (X.at_ o)) (hc : M2.code = M.code)
    (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r9 : r' .x9 = r .x9) (r18 : r' .x18 = r .x18)
    (r20 : r' .x20 = r .x20) (r21 : r' .x21 = r .x21) (r23 : r' .x23 = r .x23) (r24 : r' .x24 = r .x24)
    (r25 : r' .x25 = r .x25) :
    K8 X cfg sc ℓ s c al rs sub hv high more δ r' M2 ∧ ∀ b ∈ more, Agree M M2 (b.addr / 8 * 8) (b.addr + b.size) := by
  have h := k8_move (new := []) hK (fun ms hN => by
      obtain ⟨hN', hag⟩ := lvN_storesT hlo hP hN hk (fun o ho => hsl o (List.mem_append_left _ ho)) r2 hc
      exact ⟨by simpa only [List.append_nil] using hN', hag⟩)
    (fun o ho => hsl o (List.mem_append_right _ ho)) r8 r9 r18 r20 r21 r23 r24 r25
  simpa only [List.append_nil] using h

/-- The slots labels 662, 664 and 666 store to are outside `LvN`'s and `K8`'s. -/
theorem k8_off : ∀ o ∈ lvSlots ++ k8Slots, o + 8 ≤ 0x380 ∧ o ≠ 0xc8 ∧ o ≠ 0x68 ∧ o ≠ 0x70 := by decide

/-- **1494 after the stores of labels 662 and 664.** -/
theorem e1494_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {hv high : List E} {δ : Nat}
    {r r' : Reg → Word} {M M2 : MachineState} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hK : K8 X cfg sc ℓ s c al rs sub hv high [] δ r M)
    (hk : FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) M M2)
    (hsl : ∀ o ∈ lvSlots ++ k8Slots, M2.getMem (X.at_ o) = M.getMem (X.at_ o)) (hc : M2.code = M.code)
    (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r9 : r' .x9 = r .x9) (r18 : r' .x18 = r .x18)
    (r20 : r' .x20 = r .x20) (r21 : r' .x21 = r .x21) (r23 : r' .x23 = r .x23) (r24 : r' .x24 = r .x24)
    (r25 : r' .x25 = r .x25) (hw : ErrW X (M2.getMem (X.at_ 0xc8))) : E1494 X r' M2 := by
  obtain ⟨hK2, -⟩ := k8_stores hlo hP hK hk hsl hc r2 r8 r9 r18 r20 r21 r23 r24 r25
  obtain ⟨bHi, hB, hHi⟩ := b8_of_k8 hK2
  exact ⟨high, bHi, by simpa only [List.append_nil] using hB, hHi, hw⟩

set_option rv_sym.heap true in
/-- **`read_ood`'s `Err` exit** (labels 660 to 665): to 1494. -/
theorem a8b_r1e (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k1494 : ∀ r M, E1494 X r M → AtV p i Q ret top rest 2988 r M) (r : Reg → Word) (M : MachineState)
    (hC : N660e X r M) : AtV p i Q ret top rest 1320 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨hw, htag, cfg, sc, ℓ, s, c, al, rs, sub, hv, high, δ, hK⟩ := hC
  obtain ⟨bRd, bSub, bH, bHi, ⟨-, -, bV, bS, bR, bF, bA, bG, hV, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨-, k24, -⟩,
    -⟩⟩ := id hK
  have hp := F.hp
  have hL := F.hL
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have h2 : r .x2 = X.sp := hV.1.1
  have hW := F.win
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := F.win.after hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hal16 := F.al
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hR := And.intro h2 k24
  have hK' := Hid.mk andI[hw, hP, hK]
  clear * - hp hL hWM hroom hal16 hx2 hsp hlo hhi2 hR hK' hS htag k1494
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [2988, 1332]
  all_goals obtain ⟨hw, hP, hK⟩ := hK'.get
  · refine k1494 _ _ (e1494_of hlo hP hK
      (fw_store (fw_store (fun _ _ => rfl) (at_stack hlo hhi2 (o := 0xc8) (by decide)))
        (at_stack hlo hhi2 (o := 0x68) (by decide)))
      (fun o ho => by
        obtain ⟨h1, h3, h4, -⟩ := k8_off o ho
        unfold Ctx.at_
        rw [sm_off (by omega) (by omega) (by omega), sm_off (by omega) (by omega) (by omega)])
      (by simp only [MachineState.code_setMem]) (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x23 ..)
      ((Tactic.rf_get_x24 ..).trans hR_2.symm) (Tactic.rf_get_x25 ..) ?_)
    unfold Ctx.at_
    rw [sm_off (by decide) (by decide) (by decide), MachineState.getMem_setMem_eq]
    exact hw
  · exact absurd htag hc

/-! ## The OOD point stored (labels 660 to 668) -/

/-- **Before `grind_check(17)`** (label 669): the point `z` at `0x70`, `0xc8`, `0x68` owning `bO`, its value in `x27`,
`x19`, the transcript at `t1`. -/
def N669 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ t1 hv high z v bO, K8 X cfg sc ℓ s c al rs sub hv high bO (highP X cfg ℓ al + readOodP (X.logN - al.length)) r M ∧
    Tr X M t1 ∧ SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x70 0xc8 (some 0x68) z bO ∧
    z.length = X.logN - al.length ∧ EReg r .x27 .x19 v ∧
    Rest X (afterOod X cfg sc ℓ s c al rs sub (rootOf hv) high z v) t1 ∧
    PRest X (afterOodFail X cfg sc ℓ s c al rs sub (rootOf hv) high z v) t1

/-- **`N669` from the state after the stores** of labels 662, 664 and 666 and the loads of 667, 668. -/
theorem n669_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {t1 : Model.TState} {hv high z : List E} {v : E}
    {bO : List Hole} {r r' : Reg → Word} {M M2 : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hK : K8 X cfg sc ℓ s c al rs sub hv high bO (highP X cfg ℓ al + readOodP (X.logN - al.length)) r M)
    (hTr : Tr X M t1) (hev : EVecAtH M (X.at_ 0x2c0) (z.map Model.limbs) bO) (hzl : z.length = X.logN - al.length)
    (hRs : Rest X (afterOod X cfg sc ℓ s c al rs sub (rootOf hv) high z v) t1)
    (hPRs : PRest X (afterOodFail X cfg sc ℓ s c al rs sub (rootOf hv) high z v) t1)
    (hk : FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) M M2)
    (hsl : ∀ o ∈ lvSlots ++ k8Slots, M2.getMem (X.at_ o) = M.getMem (X.at_ o)) (hc : M2.code = M.code)
    (w70 : M2.getMem (X.at_ 0x70) = M.getMem (X.at_ 0x2c0)) (wc8 : M2.getMem (X.at_ 0xc8) = M.getMem (X.at_ 0x2c8))
    (w68 : M2.getMem (X.at_ 0x68) = M.getMem (X.at_ 0x2d0))
    (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r9 : r' .x9 = r .x9) (r18 : r' .x18 = r .x18)
    (r20 : r' .x20 = r .x20) (r21 : r' .x21 = r .x21) (r23 : r' .x23 = r .x23) (r24 : r' .x24 = r .x24)
    (r25 : r' .x25 = r .x25) (r27 : r' .x27 = (Model.limbs v).1) (r19 : r' .x19 = (Model.limbs v).2) :
    N669 X cfg sc ℓ s c al rs sub r' M2 := by
  obtain ⟨hK2, hag⟩ := k8_stores hlo hP hK hk hsl hc r2 r8 r9 r18 r20 r21 r23 r24 r25
  obtain ⟨bRd, bSub, bH, bHi, hN, -⟩ := hK
  obtain ⟨-, hT2, -⟩ := lvN_stores hlo hae hP hN hTr hk (fun o ho => hsl o (List.mem_append_left _ ho)) r2 hc
  obtain ⟨cap, hcap, hlen, hbody⟩ := evec_facts hev
  rw [X.at_add, show 0x2c0 + 16 = 0x2d0 from rfl] at hlen
  rw [X.at_add, show 0x2c0 + 8 = 0x2c8 from rfl] at hbody
  exact ⟨t1, hv, high, z, v, bO, hK2, hT2, ⟨cap, w70.trans hcap, w68.trans hlen,
    by rw [wc8]; exact body_agree hbody hag⟩, hzl, ⟨r27, r19⟩, hRs, hPRs⟩

set_option rv_sym.heap true in
/-- **The OOD point stored** (labels 660 to 668): to `N669`; the `Err` branch at 665 is dead (`z`'s capacity is not
the niche). -/
theorem a8b_r2 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub (hH : Hyp env p i L n need X Q ret top)
    (k669 : ∀ r M, N669 X cfg sc ℓ s c al rs sub r M → AtV p i Q ret top rest 1338 r M) (r : Reg → Word)
    (M : MachineState) (hC : N660 X cfg sc ℓ s c al rs sub r M) : AtV p i Q ret top rest 1320 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨t1, hv, high, z, v, bO, hK, hTr, hev, hval, hzl, hRs, hPRs⟩ := hC
  obtain ⟨bRd, bSub, bH, bHi, ⟨-, -, bV, bS, bR, bF, bA, bG, hV, -⟩, ⟨-, -, -, -, -, -, -, e8, -, -, -,
    ⟨k23, k24, k25⟩, e9, e18, e20, e21⟩⟩ := id hK
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have h2 : r .x2 = X.sp := hV.1.1
  have hW := F.win
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := F.win.after hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hal16 := F.al
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  obtain ⟨cap, hcap, -, hbody⟩ := evec_facts hev
  have hcb : cap < 2 ^ 64 := hbody.2.1
  have hcb2 := hbody.2.2.1
  have hR := And.intro h2 (And.intro k23 (And.intro k24 (And.intro k25 (And.intro e9 (And.intro e18
    (And.intro e20 (And.intro e21 e8)))))))
  have hK' := Hid.mk andI[hP, hK, hTr, hev, hval, hzl, hRs, hPRs]
  clear * - hp hL hWM hae hroom hal16 hx2 hsp hlo hhi2 hR hK' hcap hcb hcb2 k669
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1338, 2988]
  all_goals obtain ⟨hP, hK, hTr, hev, hval, hzl, hRs, hPRs⟩ := hK'.get
  · exfalso
    rw [show X.sp + 704#64 = X.at_ 704 from rfl, hcap] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcb,
      show (18446744073709551615#64 : Word).toNat = 18446744073709551615 from rfl] at this
    simp only [GenF.Layouts.E.byteSize] at hcb2
    omega
  · have e0 := hval.1
    have e1 := hval.2
    rw [X.at_add] at e0 e1
    refine k669 _ _ (n669_of hlo hae hP hK hTr hev hzl hRs hPRs
      (fw_store (fw_store (fw_store (fun _ _ => rfl) (at_stack hlo hhi2 (o := 0xc8) (by decide)))
        (at_stack hlo hhi2 (o := 0x68) (by decide))) (at_stack hlo hhi2 (o := 0x70) (by decide)))
      (fun o ho => by
        obtain ⟨h1, h3, h4, h5⟩ := k8_off o ho
        unfold Ctx.at_
        rw [sm_off (by omega) (by omega) (by omega), sm_off (by omega) (by omega) (by omega),
          sm_off (by omega) (by omega) (by omega)])
      (by simp only [MachineState.code_setMem]) ?_ ?_ ?_ (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x8 ..).trans hR_9.symm)
      ((Tactic.rf_get_x9 ..).trans hR_5.symm) ((Tactic.rf_get_x18 ..).trans hR_6.symm)
      ((Tactic.rf_get_x20 ..).trans hR_7.symm) ((Tactic.rf_get_x21 ..).trans hR_8.symm)
      ((Tactic.rf_get_x23 ..).trans hR_2.symm) ((Tactic.rf_get_x24 ..).trans hR_3.symm)
      ((Tactic.rf_get_x25 ..).trans hR_4.symm) ((Tactic.rf_get_x27 ..).trans e0)
      ((Tactic.rf_get_x19 ..).trans e1))
    all_goals simp (disch := first | decide | omega) only [Ctx.at_, sm_off, MachineState.getMem_setMem_eq]

/-! ## `grind_check(17)` (labels 669 to 673) -/

/-- **`K8` kept by a call that writes only its stack and the caller's transcript**, and every frame slot. -/
theorem k8_callW {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {hv high : List E} {more : List Hole} {δ : Nat}
    {r r' : Reg → Word} {M M' : MachineState} (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hK : K8 X cfg sc ℓ s c al rs sub hv high more δ r M)
    (hk : FrameW (fun a => (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨
      ((X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize)) M M')
    (hc : M'.code = M.code) (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r9 : r' .x9 = r .x9)
    (r18 : r' .x18 = r .x18) (r20 : r' .x20 = r .x20) (r21 : r' .x21 = r .x21) (r23 : r' .x23 = r .x23)
    (r24 : r' .x24 = r .x24) (r25 : r' .x25 = r .x25) :
    K8 X cfg sc ℓ s c al rs sub hv high more δ r' M' ∧
      (∀ b ∈ more, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) ∧
      ∀ o, o < 0x380 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := by
  have sl : ∀ o, o < 0x380 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => callW_slot hP hlo hhi hk ho
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have h := k8_move (new := []) hK (fun ms hN => by
      obtain ⟨hN', hag⟩ := lvN_callW hlo hP hN (hk.mono fun a ha => ha.elim (fun h => .inl ⟨h.1, by omega⟩) .inr)
        (fun o ho => sl o (by simp only [lvSlots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega)) r2 hc
      exact ⟨by simpa only [List.append_nil] using hN', hag⟩)
    (fun o ho => sl o (by have := k8_lt o ho; omega)) r8 r9 r18 r20 r21 r23 r24 r25
  rw [List.append_nil] at h
  exact ⟨h.1, h.2, sl⟩

/-- **After `grind_check(17)`'s `Ok`** (label 674): the transcript at `t2`, the rest after the grind. -/
def N674 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ t2 hv high z v bO, K8 X cfg sc ℓ s c al rs sub hv high bO (highP X cfg ℓ al + readOodP (X.logN - al.length)) r M ∧
    Tr X M t2 ∧ SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x70 0xc8 (some 0x68) z bO ∧
    z.length = X.logN - al.length ∧ EReg r .x27 .x19 v ∧
    Rest X (afterGrind X cfg sc ℓ s c al rs sub (rootOf hv) high z v) t2 ∧
    PRest X (afterGrindFail X cfg sc ℓ s c al rs sub (rootOf hv) high z v) t2

/-- **1498 after the grind's `Err`.** -/
theorem e1498_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {hv high z : List E} {bO : List Hole} {δ : Nat}
    {r r' : Reg → Word} {M M' : MachineState} (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hK : K8 X cfg sc ℓ s c al rs sub hv high bO δ r M)
    (hZ : SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x70 0xc8 (some 0x68) z bO)
    (hk : FrameW (fun a => (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨
      ((X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize)) M M')
    (hc : M'.code = M.code) (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r9 : r' .x9 = r .x9)
    (r18 : r' .x18 = r .x18) (r20 : r' .x20 = r .x20) (r21 : r' .x21 = r .x21) (r23 : r' .x23 = r .x23)
    (r24 : r' .x24 = r .x24) (r25 : r' .x25 = r .x25) (hw : ErrW X (r' .x10)) : E1498 X r' M' := by
  obtain ⟨hK2, hag, sl⟩ := k8_callW hP hlo hhi hK hk hc r2 r8 r9 r18 r20 r21 r23 r24 r25
  obtain ⟨bHi, hB, hHi⟩ := b8_of_k8 hK2
  exact ⟨high, z, bHi, bO, hB, hHi, sv_agree hZ (sl _ (by decide)) (sl _ (by decide))
    (fun o ho => by cases ho; exact sl _ (by decide)) hag, hw⟩

/-- **`N674` after the grind's `Ok`.** -/
theorem n674_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {hv high z : List E} {v : E} {bO : List Hole}
    {t1 t2 : Model.TState} {r r' : Reg → Word} {M M' : MachineState}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hK : K8 X cfg sc ℓ s c al rs sub hv high bO (highP X cfg ℓ al + readOodP (X.logN - al.length)) r M)
    (hTr : Tr X M t1) (hZ : SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x70 0xc8 (some 0x68) z bO)
    (hzl : z.length = X.logN - al.length)
    (hRs : Rest X (afterGrind X cfg sc ℓ s c al rs sub (rootOf hv) high z v) t2)
    (hPRs : PRest X (afterGrindFail X cfg sc ℓ s c al rs sub (rootOf hv) high z v) t2)
    (hk : FrameW (fun a => (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨
      ((X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize)) M M')
    (hc : M'.code = M.code) (hT2 : TranscriptAtH X.env M' (X.regs .x10) t2 X.bs)
    (hq : proofAddr M' (X.regs .x10) = proofAddr M (X.regs .x10)) (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8)
    (r9 : r' .x9 = r .x9) (r18 : r' .x18 = r .x18) (r20 : r' .x20 = r .x20) (r21 : r' .x21 = r .x21)
    (r23 : r' .x23 = r .x23) (r24 : r' .x24 = r .x24) (r25 : r' .x25 = r .x25) (r27 : r' .x27 = (Model.limbs v).1)
    (r19 : r' .x19 = (Model.limbs v).2) : N674 X cfg sc ℓ s c al rs sub r' M' := by
  obtain ⟨hK2, hag, sl⟩ := k8_callW hP hlo hhi hK hk hc r2 r8 r9 r18 r20 r21 r23 r24 r25
  exact ⟨t2, hv, high, z, v, bO, hK2, ⟨hT2, hq.trans hTr.2⟩, sv_agree hZ (sl _ (by decide)) (sl _ (by decide))
    (fun o ho => by cases ho; exact sl _ (by decide)) hag, hzl, ⟨r27, r19⟩, hRs, hPRs⟩

set_option rv_sym.heap true in
/-- **`grind_check(17)`** (labels 669 to 673): to `N674`, 1498 or the stop. -/
theorem a8b_r3 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub (hH : Hyp env p i L n need X Q ret top)
    (k674 : ∀ r M, N674 X cfg sc ℓ s c al rs sub r M → AtV p i Q ret top rest 1348 r M)
    (k1498 : ∀ r M, E1498 X r M → AtV p i Q ret top rest 2996 r M) (r : Reg → Word) (M : MachineState)
    (hC : N669 X cfg sc ℓ s c al rs sub r M) : AtV p i Q ret top rest 1338 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨t1, hv, high, z, v, bO, hK, hTr, hZ, hzl, ⟨e27, e19⟩, hRs, hPRs⟩ := hC
  obtain ⟨bRd, bSub, bH, bHi, ⟨-, -, bV, bS, bR, bF, bA, bG, hV, -⟩, ⟨-, -, -, -, -, -, -, e8, -, -, -,
    ⟨k23, k24, k25⟩, e9, e18, e20, e21⟩⟩ := id hK
  have hFr := hV.1
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have h2 : r .x2 = X.sp := hFr.1
  have hpre := trPre_of hP hTr (by rw [hx2]; omega)
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hal16 := F.al
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hR := And.intro h2 (And.intro k23 (And.intro k24 (And.intro k25 (And.intro e9 (And.intro e18
    (And.intro e20 (And.intro e21 (And.intro e8 (And.intro e27 e19)))))))))
  have hGr := F.hGr t1 X.bs
  have hK' := Hid.mk andI[hFr, hP, hK, hTr, hZ, hzl, hRs, hPRs]
  clear * - hp hL hW hroom hal16 hx2 hsp hlo hhi2 hpre hR hK' hS hGr k674 k1498
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1348, 2996] with [hL] using [hGr]
  all_goals obtain ⟨hFr, hP, hK, hTr, hZ, hzl, hRs, hPRs⟩ := hK'.get
  · exact hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hpre.1
  · exact hpre.2.2.1
  · exact hpre.2.2.2
  · exact (hW.after hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).callee (by show X.sp.toNat ≤ top.toNat; omega)
  · intro fr st r' m' ⟨h10, hf⟩ ha
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, show (17#64 : Word).toNat = 17 from rfl] at hf
    exact hS fr st r' m' ⟨h10, .inr (stop_g8 hf hPRs)⟩ ha
  all_goals
    rw [show (17#64 : Word).toNat = 17 from rfl] at hret1_16
    rcases hgg : (Model.TM.grindCheck 17).run t1 with _ | ⟨⟨⟩, t2⟩ <;> rw [hgg] at hret1_16
  · exact k1498 _ _ (e1498_of hP hlo hhi2 hK hZ hret1_14 hret1_17 (Tactic.rf_get_x2 ..)
      ((Tactic.rf_get_x8 ..).trans hR_9.symm) ((Tactic.rf_get_x9 ..).trans hR_5.symm)
      ((Tactic.rf_get_x18 ..).trans hR_6.symm) ((Tactic.rf_get_x20 ..).trans hR_7.symm)
      ((Tactic.rf_get_x21 ..).trans hR_8.symm) ((Tactic.rf_get_x23 ..).trans hR_2.symm)
      ((Tactic.rf_get_x24 ..).trans hR_3.symm) ((Tactic.rf_get_x25 ..).trans hR_4.symm)
      ⟨run_none_g8 hgg hRs, nofail_g8 hgg hret1_16.2 hPRs,
        fun h => GrindCheckC.err_ne_ok hret1_16.1 ((Tactic.rf_get_x10 ..).symm.trans h)⟩)
  · exact absurd (hret1_16.1.trans (by decide)) hc
  · exact absurd (hc.trans (by decide)) (GrindCheckC.err_ne_ok hret1_16.1)
  · exact k674 _ _ (n674_of hP hlo hhi2 hK hTr hZ hzl (rest_g8 hgg hRs) (prest_g8 hgg hPRs) hret1_14 hret1_17
      hret1_16.2.1 hret1_16.2.2 (Tactic.rf_get_x2 ..)
      ((Tactic.rf_get_x8 ..).trans hR_9.symm) ((Tactic.rf_get_x9 ..).trans hR_5.symm)
      ((Tactic.rf_get_x18 ..).trans hR_6.symm) ((Tactic.rf_get_x20 ..).trans hR_7.symm)
      ((Tactic.rf_get_x21 ..).trans hR_8.symm) ((Tactic.rf_get_x23 ..).trans hR_2.symm)
      ((Tactic.rf_get_x24 ..).trans hR_3.symm) ((Tactic.rf_get_x25 ..).trans hR_4.symm)
      (Tactic.rf_get_x27 ..) (Tactic.rf_get_x19 ..))


/-- **`K8` for another register file** with the same stack pointer and the registers it names. -/
theorem k8_regs {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {hv high : List E} {more : List Hole} {δ : Nat}
    {r r' : Reg → Word} {M : MachineState} (h : K8 X cfg sc ℓ s c al rs sub hv high more δ r M)
    (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r9 : r' .x9 = r .x9) (r18 : r' .x18 = r .x18)
    (r20 : r' .x20 = r .x20) (r21 : r' .x21 = r .x21) (r23 : r' .x23 = r .x23) (r24 : r' .x24 = r .x24)
    (r25 : r' .x25 = r .x25) : K8 X cfg sc ℓ s c al rs sub hv high more δ r' M := by
  obtain ⟨bRd, bSub, bH, bHi, hN, hRd, hSb, htl, hHv, w48, w50, w58, e8, hHi, hfl, hF8, ⟨k23, k24, k25⟩, e9, e18,
    e20, e21⟩ := h
  exact ⟨bRd, bSub, bH, bHi, lvN_regs hN r2, hRd, hSb, htl, hHv, w48, w50, w58, r8.trans e8, hHi, hfl, hF8,
    ⟨r23.trans k23, r24.trans k24, r25.trans k25⟩, r9.trans e9, r18.trans e18, r20.trans e20, r21.trans e21⟩

/-- **The reads of labels 674 to 682**: `0xc0 = ℓ + 1` is not `0x90 = |queries| + 1`, and `queries[ℓ]`'s word, in a
window and aligned. -/
theorem q8_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {hv high : List E} {more : List Hole} {δ : Nat}
    {r : Reg → Word} {M : MachineState} {top : Word} (h : K8 X cfg sc ℓ s c al rs sub hv high more δ r M)
    (hW : WindowsH X.env top M) :
    M.getMem (X.sp + 192#64) ≠ M.getMem (X.sp + 144#64) ∧
      inWindow (M.getMem (X.sp + 152#64) + M.getMem (X.sp + 232#64) <<< 3) 8 = true ∧
      (M.getMem (X.sp + 152#64) + M.getMem (X.sp + 232#64) <<< 3).toNat % 8 = 0 ∧
      M.getMem (M.getMem (X.sp + 152#64) + M.getMem (X.sp + 232#64) <<< 3) =
        BitVec.ofNat 64 (cfg.queries.getD ℓ 0) := by
  obtain ⟨bRd, bSub, bH, bHi, ⟨hOk, -, bV, bS, bR, bF, bA, bG, ⟨hFr, -, -, -, hCf⟩, hLc, -⟩, -, -, -, -, -, -, -, -,
    -, -, hF8, -⟩ := h
  have hb := foldsSum_le hOk
  have hql := hOk.2.2.1
  have hlt : ℓ < cfg.queries.length := hql ▸ hOk.2.2.2
  have hdat := hCf.2.2.1 ℓ hlt
  have hsh : M.getMem (X.sp + 232#64) <<< 3 = BitVec.ofNat 64 (8 * ℓ) := by
    rw [show X.sp + 232#64 = X.at_ 0xe8 from rfl, hLc.1]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (show ℓ < 2 ^ 64 by omega)]
    omega
  rw [hsh, show X.sp + 152#64 = X.at_ 0x98 from rfl]
  refine ⟨?_, (hW.data_ok _ hdat).1, (hW.data_ok _ hdat).2, ?_⟩
  · rw [show X.sp + 192#64 = X.at_ 0xc0 from rfl, show X.sp + 144#64 = X.at_ 0x90 from rfl, hF8.2.2.2.1.2.2,
      hCf.2.2.2.2.2.2]
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  · rw [X.env.static_data M hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hdat, List.getD_eq_getElem _ _ hlt]

/-- **`S8c`** from `N674`'s pieces, the registers `K8` names kept and `x13 = queries[ℓ]`. -/
theorem s8c_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {hv high z : List E} {v : E} {bO : List Hole}
    {t2 : Model.TState} {r r' : Reg → Word} {M : MachineState}
    (hK : K8 X cfg sc ℓ s c al rs sub hv high bO (highP X cfg ℓ al + readOodP (X.logN - al.length)) r M)
    (hTr : Tr X M t2) (hZ : SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x70 0xc8 (some 0x68) z bO)
    (hzl : z.length = X.logN - al.length)
    (hRs : Rest X (afterGrind X cfg sc ℓ s c al rs sub (rootOf hv) high z v) t2)
    (hPRs : PRest X (afterGrindFail X cfg sc ℓ s c al rs sub (rootOf hv) high z v) t2)
    (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r9 : r' .x9 = r .x9) (r18 : r' .x18 = r .x18)
    (r20 : r' .x20 = r .x20) (r21 : r' .x21 = r .x21) (r23 : r' .x23 = r .x23) (r24 : r' .x24 = r .x24)
    (r25 : r' .x25 = r .x25) (r27 : r' .x27 = (Model.limbs v).1) (r19 : r' .x19 = (Model.limbs v).2)
    (r13 : r' .x13 = BitVec.ofNat 64 (cfg.queries.getD ℓ 0)) : S8c X cfg sc ℓ s c al rs sub r' M :=
  ⟨t2, rootOf hv, high, z, v, bO, h8_of_k8 (k8_regs hK r2 r8 r9 r18 r20 r21 r23 r24 r25) hTr, hZ, hzl, ⟨r27, r19⟩,
    r13, hRs, hPRs⟩

set_option rv_sym.heap true in
/-- **`queries[ℓ]`** (labels 674 to 682): to `S8c`; the bounds check's 2104 is dead (`ℓ + 1 ≠ |queries| + 1`). -/
theorem a8b_r4 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub (hH : Hyp env p i L n need X Q ret top)
    (k683 : ∀ r M, S8c X cfg sc ℓ s c al rs sub r M → AtV p i Q ret top rest 1366 r M) (r : Reg → Word)
    (M : MachineState) (hC : N674 X cfg sc ℓ s c al rs sub r M) : AtV p i Q ret top rest 1348 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨t2, hv, high, z, v, bO, hK, hTr, hZ, hzl, ⟨e27, e19⟩, hRs, hPRs⟩ := hC
  obtain ⟨bRd, bSub, bH, bHi, ⟨-, -, bV, bS, bR, bF, bA, bG, hV, -⟩, ⟨-, -, -, -, -, -, -, e8, -, -, -,
    ⟨k23, k24, k25⟩, e9, e18, e20, e21⟩⟩ := id hK
  have hp := F.hp
  have hL := F.hL
  have h2 : r .x2 = X.sp := hV.1.1
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := F.win.after hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hal16 := F.al
  obtain ⟨hne, hqw, hqa, hq⟩ := q8_of hK hWM
  have hR := And.intro h2 (And.intro k23 (And.intro k24 (And.intro k25 (And.intro e9 (And.intro e18
    (And.intro e20 (And.intro e21 (And.intro e8 (And.intro e27 e19)))))))))
  have hK' := Hid.mk andI[hK, hTr, hZ, hzl, hRs, hPRs]
  clear * - hp hL hWM hwf hroom hal16 hx2 hsp hR hK' hne hqw hqa hq k683
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1366, 4208]
  · exact hqw
  · obtain ⟨hK, hTr, hZ, hzl, hRs, hPRs⟩ := hK'.get
    exact k683 _ _ (s8c_of hK hTr hZ hzl hRs hPRs (Tactic.rf_get_x2 ..)
      ((Tactic.rf_get_x8 ..).trans hR_9.symm) ((Tactic.rf_get_x9 ..).trans hR_5.symm)
      ((Tactic.rf_get_x18 ..).trans hR_6.symm) ((Tactic.rf_get_x20 ..).trans hR_7.symm)
      ((Tactic.rf_get_x21 ..).trans hR_8.symm) ((Tactic.rf_get_x23 ..).trans hR_2.symm)
      ((Tactic.rf_get_x24 ..).trans hR_3.symm) ((Tactic.rf_get_x25 ..).trans hR_4.symm)
      (Tactic.rf_get_x27 ..) (Tactic.rf_get_x19 ..) ((Tactic.rf_get_x13 ..).trans hq))
  · exact (hne hc).elim

/-- **A8b** (labels 655 to 682): from `S8b` to `S8c`, or to 1494 or 1498 on a read's `Err`. -/
theorem a8b_proof (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub (hH : Hyp env p i L n need X Q ret top)
    (k683 : ∀ r M, S8c X cfg sc ℓ s c al rs sub r M → AtV p i Q ret top rest 1366 r M)
    (k1494 : ∀ r M, E1494 X r M → AtV p i Q ret top rest 2988 r M)
    (k1498 : ∀ r M, E1498 X r M → AtV p i Q ret top rest 2996 r M) (r : Reg → Word) (M : MachineState)
    (hC : S8b X cfg sc ℓ s c al rs sub r M) : AtV p i Q ret top rest 1310 r M :=
  a8b_r1 X Q ret top rest cfg sc ℓ s c al rs sub hH
    (a8b_r2 X Q ret top rest cfg sc ℓ s c al rs sub hH
      (a8b_r3 X Q ret top rest cfg sc ℓ s c al rs sub hH (a8b_r4 X Q ret top rest cfg sc ℓ s c al rs sub hH k683)
        k1498))
    (a8b_r1e X Q ret top rest hH k1494) r M hC

end Rv64mc.ProofF.Whir.StackedOpening

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a8b_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.StackedOpening.a8b_proof
