import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA16b
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA17x

/-!
# A16: one final check's calls (labels 1736 to 1763)

`J16` is C13 at check `k` with the body's blocks `ex` named. The check's four calls run one per lemma: `a16_r1`
(`lanes_of`, to `S1744`), `a16_r2` (`fold_row`, to `S1750`), `a16_r3` (`Subspace::at`, to `S1757`) and `a16_r4`
(`novel_eval`, to `S1764`).
-/

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open LeanVM.Protocol.Verifier (FoldRound)
open Rv64mc.ProofF.Shared.Contracts (ESliceH)

/-! ## The budgets and the state -/

/-- The budget at check `k`. -/
abbrev d16 (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (al : List E) (k : Nat) : Nat :=
  freadsP X cfg ℓ al + k * queryFP (foldOf cfg ℓ) (X.logN - al.length)

/-- The budget after check `k`'s lanes. -/
abbrev dL (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (al : List E) (k : Nat) : Nat :=
  d16 X cfg ℓ al k + lanesBP (foldOf cfg ℓ)

/-- The budget after check `k`'s `what`. -/
abbrev dW (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (al : List E) (k : Nat) : Nat :=
  dL X cfg ℓ al k + allocP (8 * rootsLen (X.logN - al.length))

/-- **Check `k`'s body**: C13's facts with the body's blocks `ex` and the budget `δ`. -/
def J16 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (k : Nat) (ex : List Hole)
    (δ : Nat) (t' : Model.TState) (r : Reg → Word) (M : MachineState) (lv bWd : List Hole) : Prop :=
  FNL X cfg sc ℓ s c al rs sub F true none ex δ t' r M lv bWd ∧ t'.checked = true ∧ k < F.queries.length ∧
    r .x22 = BitVec.ofNat 64 (16 * (F.queries.length - k)) ∧ r .x21 = BitVec.ofNat 64 (8 * (F.queries.length - k)) ∧
    r .x9 = BitVec.ofNat 64 (X.env.alloc.heap + 8) ∧ M.getMem (X.at_ 0x1b8) = 1#64 ∧
    r .x23 = M.getMem (X.at_ 0x1c0) + BitVec.ofNat 64 (16 * k) ∧ r .x25 = r .x26 + BitVec.ofNat 64 (8 * k) ∧
    Rest X (c13Rest X cfg sc ℓ s c al rs sub F k) t' ∧ PRest X (c13Fail X cfg sc s c al ℓ rs sub F k) t'

/-- The frame slots `J16` reads. -/
def j16Slots : List Nat := fnSlots ++ [0x1b8, 0x1c0]

theorem j16Slots_out : ∀ o ∈ j16Slots, o + 8 ≤ 0x380 ∧ (o + 8 ≤ 0x2c0 ∨ 0x2d8 ≤ o) := by decide

theorem elim_nn {a b : Word} {r r' : Reg → Word} (h : a = b) :
    (none : Option Reg).elim a r' = (none : Option Reg).elim b r := h

section Keep

variable {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
  {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {k : Nat} {t' : Model.TState}

theorem j16_of_c13 {r : Reg → Word} {M : MachineState} (h : C13At X cfg sc ℓ s c al rs sub F k t' r M) :
    ∃ lv bWd, J16 X cfg sc ℓ s c al rs sub F k [] (d16 X cfg ℓ al k) t' r M lv bWd := by
  obtain ⟨hFN, hck, hk, h22, h21, h9, h1b8, h23, h25, hR, hPR⟩ := h
  obtain ⟨lv, bWd, hN⟩ := fnl_of hFN
  exact ⟨lv, bWd, hN, hck, hk, h22, h21, h9, h1b8, h23, h25, hR, hPR⟩

/-- **`J16` kept** by a change off its slots and the blocks `own` (the last in use), the blocks in use those but
`own` and the fresh `exn`, its registers kept. -/
theorem j16_keep {ex own exn : List Hole} {δ δ' : Nat} {r r' : Reg → Word} {M M' : MachineState}
    {lv lv' bWd : List Hole} {g' : LHeap}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hJ : J16 X cfg sc ℓ s c al rs sub F k (ex ++ own) δ t' r M lv bWd)
    (hk : ∀ x, ¬ StepW X.env lv (X.regs .x2) x → (∀ b ∈ own, ¬ b.Mem x.toNat) → M'.getMem x = M.getMem x)
    (hsl : ∀ o ∈ j16Slots, M'.getMem (X.at_ o) = M.getMem (X.at_ o)) (hc : M'.code = M.code)
    (h2 : r' .x2 = X.sp) (e8 : r' .x8 = r .x8) (e9 : r' .x9 = r .x9) (e21 : r' .x21 = r .x21)
    (e22 : r' .x22 = r .x22) (e23 : r' .x23 = r .x23) (e24 : r' .x24 = r .x24) (e25 : r' .x25 = r .x25)
    (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27)
    (hA' : AllocAt X.env.alloc M' g' lv') (hlv' : lv'.Perm (exn ++ lv.filter fun b => b ∉ own))
    (hex : ∀ b ∈ exn, b ∉ lv) (hhi' : g'.list.hi ≤ X.τ + (δ' + grownP al.length s.glued.length)) :
    J16 X cfg sc ℓ s c al rs sub F k (ex ++ exn) δ' t' r' M' lv' bWd := by
  obtain ⟨hN, hck, hk', h22, h21, h9, h1b8, h23, h25, hR, hPR⟩ := hJ
  have s1c0 := hsl 0x1c0 (by decide)
  refine ⟨fnl_keepG (wp' := none) hlo hae hP hN hk (fun o ho => hsl o (List.mem_append_left _ ho)) hc h2 e8 e24
    e26 e27 (fun _ => elim_nn s1c0) hA' hlv' hex hhi', hck, hk', e22.trans h22, e21.trans h21, e9.trans h9,
    (hsl _ (by decide)).trans h1b8, by rw [e23, h23, s1c0], by rw [e25, e26, h25], hR, hPR⟩

end Keep

/-! ## The Model -/

theorem limbs_eq16 {x y : E} (h : Model.limbs x = Model.limbs y) : x = y := by
  have := congrArg Model.ofLimbsW h
  rwa [Model.ofLimbsW_limbs, Model.ofLimbsW_limbs] at this

theorem drop_zip16 {F : FReads} {k : Nat} (hk : k < F.queries.length) (hwl : F.words.length = F.queries.length) :
    (F.queries.zip F.words).drop k =
      (F.queries.getD k 0, F.words.getD k []) :: (F.queries.zip F.words).drop (k + 1) := by
  have hl : k < (F.queries.zip F.words).length := by simp; omega
  rw [List.drop_eq_getElem_cons hl, List.getElem_zip, List.getD_eq_getElem _ _ hk,
    List.getD_eq_getElem _ _ (show k < F.words.length by omega)]

/-- **A check that does not return panics.** -/
theorem fail_c13 {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {k : Nat} {t' : Model.TState}
    {qr : BitVec 64 × List (BitVec 64)}
    (hP : PRest X (c13Fail X cfg sc s c al ℓ rs sub F k) t')
    (hd : (F.queries.zip F.words).drop k = qr :: (F.queries.zip F.words).drop (k + 1))
    (h : ∀ v e, Model.foldRowRust (Model.lanesOfRust ℓ qr.2) (BF64.ofBitVec qr.1) rs = some v →
      Model.novelEvalRust F.folded (sub.at (BF64.ofBitVec qr.1)) = some e → False) :
    vsoFail X.t X.d X.cs X.regs := by
  unfold PRest c13Fail Then at hP
  rw [hP, hd]
  left
  dsimp only
  rw [checksFail]
  split
  · next v e hv he => exact (h v e hv he).elim
  · trivial

/-- The facts of the final level that no step changes, from `FNL`. -/
theorem p17_of_fnl {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {wo : Bool} {wp : Option Reg}
    {ex : List Hole} {δ : Nat} {t' : Model.TState} {r : Reg → Word} {M : MachineState} {lv bWd : List Hole}
    (h : FNL X cfg sc ℓ s c al rs sub F wo wp ex δ t' r M lv bWd) : P17 X cfg ℓ s al rs sub F := by
  obtain ⟨hsub, hℓ, ⟨_, _, _, _, _, _, _, _, _, _, _, hOk, hG, -⟩, hrs, hfl, -, -, -, -, -, -, hal, hgl, hql, -⟩ := h
  exact ⟨hOk, hG, hsub, hℓ, hrs, hfl, hal, hgl, hql⟩

/-- **A call of check `k` out of room** within the check's budget: no room for `vsoP`. -/
theorem a16_room {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {s : Model.WhirLocals} {al : List E}
    {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {k δ P : Nat}
    (h7 : P17 X cfg ℓ s al rs sub F) (hk : k < F.queries.length) (hP : δ + P ≤ d16 X cfg ℓ al (k + 1))
    (h : ¬ Room X.env.alloc (X.τ + (δ + grownP al.length s.glued.length)) P) :
    ¬ Room X.env.alloc X.τ (vsoP X.logN X.rate X.cs) := by
  have hq : d16 X cfg ℓ al (k + 1) ≤ c15P X cfg ℓ al := by
    have := Nat.mul_le_mul_right (queryFP (foldOf cfg ℓ) (X.logN - al.length))
      (show k + 1 ≤ cfg.queries.getD ℓ 0 by rw [← h7.2.2.2.2.2.2.2.2]; omega)
    unfold c15P d16; omega
  have hb := a17_budget (δ := d16 X cfg ℓ al (k + 1)) h7 hq
  unfold Room at h ⊢
  omega

theorem dW_le (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (al : List E) (k : Nat) :
    dW X cfg ℓ al k + novelP (2 ^ ((X.logN - al.length) % 64) + foldOf cfg ℓ)
      (List.replicate (rootsLen (X.logN - al.length)) 0) = d16 X cfg ℓ al (k + 1) := by
  simp only [dW, dL, d16, queryFP, Nat.succ_mul]
  omega

theorem step_room {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {al : List E} {k s : Nat}
    (h : s ≤ queryFP (foldOf cfg ℓ) (X.logN - al.length)) : d16 X cfg ℓ al k + s ≤ d16 X cfg ℓ al (k + 1) := by
  simp only [d16, Nat.succ_mul]
  omega

/-! ## `lanes_of` (labels 1736 to 1743) -/

/-- **After `lanes_of`** (label 1744): `J16` with the row's lanes at `0x2c0` owning `bLn`, the query in `x18`. -/
def S1744 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (k : Nat) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ lv bWd bLn, J16 X cfg sc ℓ s c al rs sub F k bLn (dL X cfg ℓ al k) t' r M lv bWd ∧
    EVecAtH M (X.at_ 0x2c0) ((Model.lanesOfRust ℓ (F.words.getD k [])).map Model.limbs) bLn ∧
    r .x18 = F.queries.getD k 0

/-- **A call writing the `Vec` slot at `0x2c0`**: its write set from the frame, and the other slots kept. -/
theorem sret_keep {X : Ctx} {lv : List Hole} {regs : Reg → Word} {M m1 : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (hk1 : ∀ a, ¬ HeapW X.env lv [] (SretOut GenF.Layouts.Vec.byteSize) regs M a → m1.getMem a = M.getMem a)
    (h2r : regs .x2 = X.sp) (h10r : regs .x10 = X.sp + 704#64) :
    (∀ x, ¬ StepW X.env lv (X.regs .x2) x → (∀ b ∈ ([] : List Hole), ¬ b.Mem x.toNat) →
      m1.getMem x = M.getMem x) ∧ ∀ o ∈ j16Slots, m1.getMem (X.at_ o) = M.getMem (X.at_ o) := by
  refine ⟨fun a ha _ => hk1 a fun hw => ha (lanesW hlo hhi2 h2r h10r hw), fun o ho => ?_⟩
  obtain ⟨h1, h3⟩ := j16Slots_out o ho
  refine slot_kept hlo hhi2 hk1 h2r (by omega) ?_
  have eo := Ctx.at_toNat hlo hhi2 (o := o) (by omega)
  have e3 := Ctx.at_toNat hlo hhi2 (o := 0x2c0) (by omega)
  unfold SretOut
  rw [h10r, show X.sp + 704#64 = X.at_ 0x2c0 from rfl, e3, eo]
  simp only [GenF.Layouts.Vec.byteSize]
  omega

/-- **S1744 from `lanes_of`'s return.** -/
theorem s1744_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {k : Nat} {t' : Model.TState}
    {r r' regs r1 : Reg → Word} {M m1 : MachineState} {lv bWd : List Hole} {g : LHeap}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hJ : J16 X cfg sc ℓ s c al rs sub F k [] (d16 X cfg ℓ al k) t' r M lv bWd)
    (hAt : AllocAt X.env.alloc M g lv)
    (hhi : g.list.hi ≤ X.τ + (d16 X cfg ℓ al k + grownP al.length s.glued.length))
    (hℓe : M.getMem (X.at_ 0xe8) = BitVec.ofNat 64 ℓ) (hℓ : ℓ < 2 ^ 64)
    (hrow : (F.words.getD k []).length = leafWordsOf ℓ (foldOf cfg ℓ))
    (hk1 : ∀ a, ¬ HeapW X.env lv [] (SretOut GenF.Layouts.Vec.byteSize) regs M a → m1.getMem a = M.getMem a)
    (hc1 : m1.code = M.code)
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧
      PostRel lv [] (X.τ + (d16 X cfg ℓ al k + grownP al.length s.glued.length))
        (lanesP (F.words.getD k []) regs M) live' ∧
      LanesPost (F.words.getD k []) lv [] (X.τ + (d16 X cfg ℓ al k + grownP al.length s.glued.length))
        regs M r1 m1 live')
    (h2r : regs .x2 = X.sp) (h10r : regs .x10 = X.sp + 704#64) (h11r : regs .x11 = M.getMem (X.sp + 232#64))
    (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r9 : r' .x9 = r .x9) (r21 : r' .x21 = r .x21)
    (r22 : r' .x22 = r .x22) (r23 : r' .x23 = r .x23) (r24 : r' .x24 = r .x24) (r25 : r' .x25 = r .x25)
    (r26 : r' .x26 = r .x26) (r27 : r' .x27 = r .x27) (r18 : r' .x18 = F.queries.getD k 0) :
    S1744 X cfg sc ℓ s c al rs sub F k t' r' m1 := by
  obtain ⟨h', live', hA1, hpr, bufs, hev, hfr1, hfr2⟩ := hpost
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  obtain ⟨hk1', hsl⟩ := sret_keep hlo hhi2 hk1 h2r h10r
  have hhi1 := hi_post hAt.1 hhi hA1.1 hpr hok.2.1
  have hl := lanes_le (m := M) hℓ (h11r.trans hℓe) hrow
  have hJ' := j16_keep (ex := []) (own := []) (exn := bufs) (δ' := dL X cfg ℓ al k) hlo hae hP hJ hk1' hsl hc1
    r2 r8 r9 r21 r22 r23 r24 r25 r26 r27 hA1 (by simpa using hfr1) hfr2 (by unfold dL; omega)
  rw [h10r, h11r, show X.sp + 232#64 = X.at_ 0xe8 from rfl, hℓe, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hℓ] at hev
  exact ⟨live', bWd, bufs, hJ', hev, r18⟩

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

set_option rv_sym.heap true in
/-- **`lanes_of`** (labels 1736 to 1743): the row's words and the query loaded through the cursors. -/
theorem a16_r1 {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top) {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat}
    {s : Model.WhirLocals} {c : E} {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads}
    {k : Nat} (k44 : ∀ t' r M, S1744 X cfg sc ℓ s c al rs sub F k t' r M → AtV p i Q ret top rest 3488 r M)
    {t' : Model.TState} {r : Reg → Word} {M : MachineState} (hC : C13At X cfg sc ℓ s c al rs sub F k t' r M) :
    AtV p i Q ret top rest 3472 r M := by
  obtain ⟨hXe, Fx, hEn, hS⟩ := hH
  subst hXe
  have hp := Fx.hp
  have hL := Fx.hL
  have hW := Fx.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := Fx.room
  have hx2 : X.regs .x2 = top := hEn.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := Fx.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hae := Fx.hae
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hEn.1.2.2.2.1.1.2
  obtain ⟨lv, bWd, hJ⟩ := j16_of_c13 hC
  clear hC
  obtain ⟨hN, -, hk, h22, -, -, -, h23, h25, -, -⟩ := id hJ
  have hq := fn_counts hN
  have h7 := p17_of_fnl hN
  obtain ⟨-, -, ⟨_, _, _, bQ, bV, bS, bR, bF, bA, bG, g, hOk, -, hV, hLc, hAt, hperm, -, hhi, -, -, -, -,
    ⟨qc, -, hbQ⟩, hWd⟩, -, -, -, -, -, -, -, -, -, -, -, hwl, hrows⟩ := id hN
  have h2 : r .x2 = X.sp := hV.1.1
  have hcode : M.code = X.m.code := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env top M := hW.after hcode
  have hSt : X.env.Static M := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsl := hWM.stackLimit_ge
  have hte := hWM.heapEnd_le
  have hfl := foldsSum_le hOk
  have hℓ64 : ℓ < 2 ^ 64 := by have := hOk.2.2.2; omega
  obtain ⟨capW, -, hbW⟩ := hWd.resolve_left (by decide)
  have hbW' : BodyAtH GenF.Layouts.SliceE.byteSize (KSliceAtH X.bs) M capW (M.getMem (X.at_ 0x1c0)) F.words bWd :=
    hbW
  obtain ⟨w8, wlo, whi, wkc, wel⟩ := body_at hbW' hAt (fun b hb => hperm.symm.subset (by simp [hb])) (k := k)
    (by omega) (by decide)
  obtain ⟨q8, qlo, qhi, qkc, qel⟩ := body_at hbQ hAt (fun b hb => hperm.symm.subset (by simp [hb])) (k := k) hk
    (by decide)
  simp only [GenF.Layouts.SliceE.byteSize] at whi wel
  have t23 : (r .x23).toNat = (M.getMem (X.at_ 0x1c0)).toNat + 16 * k := by
    rw [h23]; exact toNat_add_ofNat (by omega)
  have t23' : (r .x23 + 8#64).toNat = (M.getMem (X.at_ 0x1c0)).toNat + 16 * k + 8 := by
    rw [toNat_add_ofNat (by omega), t23]
  have t25 : (r .x25).toNat = (r .x26).toNat + 8 * k := by rw [h25]; exact toNat_add_ofNat (by omega)
  have w23 : inWindow (r .x23) 8 = true := hWM.heap (by omega) (by omega)
  have w23' : inWindow (r .x23 + 8#64) 8 = true := hWM.heap (by omega) (by omega)
  have w25 : inWindow (r .x25) 8 = true := hWM.heap (by omega) (by omega)
  have a23 : (r .x23).toNat % 8 = 0 := by omega
  have a23' : (r .x23 + 8#64).toNat % 8 = 0 := by omega
  have a25 : (r .x25).toNat % 8 = 0 := by omega
  have s23 : (r .x23).toNat < X.env.stackLimit.toNat := by omega
  have s23' : (r .x23 + 8#64).toNat < X.env.stackLimit.toNat := by omega
  have s25 : (r .x25).toNat < X.env.stackLimit.toNat := by omega
  have qv : M.getMem (r .x25) = F.queries.getD k 0 := by
    rw [h25, List.getD_eq_getElem _ _ hk]; exact qel
  have hkw : k < F.words.length := by omega
  obtain ⟨wr, wv⟩ := rowAt_of wel
  rw [← h23, ← List.getD_eq_getElem _ [] hkw] at wr wv
  have hrw := row_words hlo hhi2 hae hP hAt (fun b hb => hperm.symm.subset (List.mem_append_right _ hb)) wr
  have hrow : (F.words.getD k []).length = leafWordsOf ℓ (foldOf cfg ℓ) :=
    hrows _ (by rw [List.getD_eq_getElem _ _ hkw]; exact List.getElem_mem _)
  have hℓe : M.getMem (X.at_ 0xe8) = BitVec.ofNat 64 ℓ := hLc.1
  clear t23 t23' t25 wel qel
  have st2 := Stash.mk (And.intro w23 <| And.intro w23' <| And.intro w25 <| And.intro a23 <| And.intro a23' <|
    And.intro a25 <| And.intro s23 <| And.intro s23' <| And.intro s25 <| And.intro qv <| And.intro wv <|
    And.intro hrw <| And.intro hrow <| And.intro hℓe <| And.intro hℓ64 <| And.intro hq <| And.intro hk h7)
  have stash := Stash.mk (And.intro hJ <| And.intro hEn <| And.intro hS <| And.intro hae <| And.intro hP k44)
  clear w23 w23' w25 a23 a23' a25 s23 s23' s25 qv wv hrw hrow hℓe hℓ64 hq hk h7 hJ hEn hS hae hP k44 hN hV hLc
    hperm hbW hbW' hbQ hWd hOk hfl
  have hR := And.intro h2 h22
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [3488, 3574] with [hL]
    using [Fx.hLn (F.words.getD k []) lv [] (X.τ + (d16 X cfg ℓ al k + grownP al.length s.glued.length))]
  all_goals obtain ⟨w23, w23', w25, a23, a23', a25, s23, s23', s25, qv, wv, hrw, hrow, hℓe, hℓ64, hq, hk, h7⟩ :=
    Stash.out st2
  · exact absurd hc (cnt_ne hk hq)
  · exact w23
  · exact a23
  · exact w23'
  · exact a23'
  · exact w25
  · exact a25
  · exact wv
  · exact hrw
  · exact ⟨g, hAt, (fun b hb => by cases hb), hhi⟩
  · intro fr st r' m' ⟨h10, hs⟩ ha
    obtain ⟨-, -, hS, -⟩ := Stash.out stash
    exact hS fr st r' m' ⟨h10, .inl (a16_room h7 hk (step_room (le_trans (lanes_le hℓ64 hℓe hrow)
      (by unfold queryFP; omega))) hs)⟩ ha
  · obtain ⟨hJ, -, -, hae, hP, k44⟩ := Stash.out stash
    exact k44 _ _ _ (s1744_of hlo hhi2 hae hP hJ hAt hhi hℓe hℓ64 hrow hret1_14 hret1_17 hret1_16 rfl rfl rfl
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x21 ..)
      (by rw [Tactic.rf_get_x22]; exact h22.symm) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (by rw [Tactic.rf_get_x18]; exact qv))

/-! ## `fold_row` (labels 1744 to 1749) -/

/-- **After `fold_row`** (label 1750): `J16` with the lanes freed, the query in `x18`, the fold's value `v` in `x10`,
`x11`. -/
def S1750 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (k : Nat) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ lv bWd v, J16 X cfg sc ℓ s c al rs sub F k [] (dL X cfg ℓ al k) t' r M lv bWd ∧
    r .x18 = F.queries.getD k 0 ∧
    Model.foldRowRust (Model.lanesOfRust ℓ (F.words.getD k [])) (BF64.ofBitVec (F.queries.getD k 0)) rs = some v ∧
    r .x10 = (Model.limbs v).1 ∧ r .x11 = (Model.limbs v).2

/-- **`fold_row`'s rounds** from `FNL`: as `fold_pre`. -/
theorem fnl_fold_pre {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {wo : Bool} {wp : Option Reg}
    {ex own : List Hole} {δ : Nat} {t' : Model.TState} {r : Reg → Word} {M : MachineState} {lv bWd : List Hole}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hae : X.env.alloc = AllocEnv.image)
    (hN : FNL X cfg sc ℓ s c al rs sub F wo wp (ex ++ own) δ t' r M lv bWd) :
    M.getMem (X.at_ 0x1d8) = BitVec.ofNat 64 rs.length ∧
      Rv64mc.Spec.Whir.FoldRow.RoundsAt M (M.getMem (X.at_ 0x178)) rs ∧
      ReadOk X.env X.sp (M.getMem (X.at_ 0x178)) (GenF.Layouts.FoldRound.byteSize * rs.length) ∧
      ProtH X.env lv X.sp (M.getMem (X.at_ 0x178)) (GenF.Layouts.FoldRound.byteSize * rs.length) ∧
      (rs = [] ∨ (M.getMem (X.at_ 0x178)).toNat % 8 = 0 ∧
        OffBlocksH own (M.getMem (X.at_ 0x178)) (GenF.Layouts.FoldRound.byteSize * rs.length)) := by
  obtain ⟨-, -, ⟨bRd, bSub, bFo, bQ, bV, bS, bR, bF, bA, bG, g, -, -, -, -, hAt, hp, -, -, -, hRd, -, -, -, -⟩, hrl,
    -, -, -, -, hRp, -, ⟨-, l2, -, -⟩, -⟩ := hN
  have hnd := hp.nodup_iff.1 (canon_nodup hAt.1.2.2.1)
  obtain ⟨⟨cap, ptr, buf, ebs, -, hptr, -, hle, -, hfit, hbuf, hebl, hel, hbs⟩, -⟩ := hRd
  simp only [GenF.Layouts.Vec.ptr, X.at_add] at hptr
  have hp178 : M.getMem (X.at_ 0x178) = ptr := hRp.trans hptr
  rw [hp178]
  have hl := X.env.layout
  have hb0 : X.env.alloc.bottom = 0x20000000 := by rw [hae]; rfl
  have ht0 : X.env.alloc.top = 0x78000000 := by rw [hae]; rfl
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  simp only [GenF.Layouts.FoldRound.byteSize] at hfit hbuf hel ⊢
  have hRA : Rv64mc.Spec.Whir.FoldRow.RoundsAt M ptr rs := by
    unfold Rv64mc.Spec.Whir.FoldRow.RoundsAt
    simp only [Rv64mc.Layouts.FoldRound.byteSize]
    refine ⟨by omega, fun j hj => ?_⟩
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := (hel j hj (by omega)).1
    rw [add_add_ofNat ptr] at a1
    rw [add_add_ofNat ptr] at a2
    rw [add_add_ofNat ptr] at b1
    rw [add_add_ofNat ptr] at b2
    exact ⟨⟨a1, a2⟩, b1, b2⟩
  refine ⟨by rw [l2, hrl], hRA, ?_⟩
  rcases Nat.eq_zero_or_pos rs.length with hz | hz
  · have h0 : rs = [] := List.eq_nil_of_length_eq_zero hz
    refine ⟨.inl (by simp [hz]), ⟨by simp only [hz, Nat.mul_zero, Nat.add_zero]; omega, fun x h1 h2 => ?_⟩, .inl h0⟩
    simp only [hz, Nat.mul_zero, Nat.add_zero] at h2; omega
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbsz⟩
  · omega
  have hbl : b ∈ lv := hp.symm.subset (by simp [hbs])
  obtain ⟨h8, hb1, hb2⟩ := live_heap hAt hbl
  have hla := le_alignSize (32 * cap)
  have hownl : ∀ c ∈ own, c ∈ lv := fun c hc => hp.symm.subset (by simp [hc])
  have hbn : b ∉ own := fun hbo => by
    have hc' := List.nodup_iff_count_le_one.1 hnd b
    have h3 : 0 < List.count b bRd := List.count_pos_iff.2 (by simp [hbs])
    have h4 := List.count_pos_iff.2 hbo
    simp only [List.count_append] at hc'
    omega
  refine ⟨.inr ⟨(inWindow_iff (w := _)).2 (.inl ⟨?_, ?_⟩), .inl (by omega)⟩,
    ProtH.of_offFree (.inr (.inr ⟨b, hbl, by omega, by omega⟩)) (by omega)
      (fun c hc => by have := live_heap hAt hc; omega) (.inl (by omega)), .inr ⟨by omega, fun c hc => ?_⟩⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · have hcs := (hAt.1.2.2.1.block c (hownl c hc)).1
    simp only [minSize] at hcs
    simp only [Hole.stop]
    by_contra hcon
    rcases le_total ptr.toNat c.addr with h | h
    · exact not_own hAt hownl hbl hbn (x := c.addr) (by simp only [Hole.Mem, Hole.stop]; omega) c hc
        (by simp only [Hole.Mem, Hole.stop]; omega)
    · exact not_own hAt hownl hbl hbn (x := ptr.toNat) (by simp only [Hole.Mem, Hole.stop]; omega) c hc
        (by simp only [Hole.Mem, Hole.stop]; omega)

/-- **A call freeing the blocks `own`** (no result slot): its write set from the frame, and every slot kept. -/
theorem own_keep {X : Ctx} {lv own : List Hole} {regs : Reg → Word} {M m1 : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (hk1 : ∀ a, ¬ HeapW X.env lv own (fun _ _ _ => False) regs M a → m1.getMem a = M.getMem a)
    (h2r : regs .x2 = X.sp) :
    (∀ x, ¬ StepW X.env lv (X.regs .x2) x → (∀ b ∈ own, ¬ b.Mem x.toNat) → m1.getMem x = M.getMem x) ∧
      ∀ o, o < 0x380 → m1.getMem (X.at_ o) = M.getMem (X.at_ o) := by
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  refine ⟨fun x hx hb => hk1 x fun hw => ?_, fun o ho => hk1 _ fun hw => ?_⟩
  · unfold HeapW MayWriteH at hw
    rw [h2r] at hw
    rcases hw with h | h | h | ⟨w1, w2, hpw⟩
    · exact hx (.inl ⟨h.1, by omega⟩)
    · exact h
    · exact hx (.inr (.inr (.inl h)))
    · exact hx (.inr (.inr (.inr ⟨w1, w2, fun ⟨c, hc, _, hm⟩ => hpw ⟨c, hc, fun hco => hb c hco hm, hm⟩⟩)))
  · have e := Ctx.at_toNat hlo hhi2 (o := o) (by omega)
    have hl := X.env.layout
    have hss := X.env.stat_le_stack
    unfold HeapW MayWriteH at hw
    rw [h2r, e] at hw
    rcases hw with h | h | h | ⟨w1, w2, -⟩
    · omega
    · exact h
    · omega
    · omega

/-- **S1750 from `fold_row`'s return.** -/
theorem s1750_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {k : Nat} {t' : Model.TState}
    {r r' regs r1 : Reg → Word} {M m1 : MachineState} {lv bWd bLn : List Hole} {g : LHeap}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hJ : J16 X cfg sc ℓ s c al rs sub F k bLn (dL X cfg ℓ al k) t' r M lv bWd)
    (hAt : AllocAt X.env.alloc M g lv)
    (hhi : g.list.hi ≤ X.τ + (dL X cfg ℓ al k + grownP al.length s.glued.length))
    (h18 : r .x18 = F.queries.getD k 0)
    (hk1 : ∀ a, ¬ HeapW X.env lv bLn (fun _ _ _ => False) regs M a → m1.getMem a = M.getMem a)
    (hc1 : m1.code = M.code)
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧
      PostRel lv bLn (X.τ + (dL X cfg ℓ al k + grownP al.length s.glued.length)) 0 live' ∧
      FoldPost (Model.lanesOfRust ℓ (F.words.getD k [])) rs lv bLn
        (X.τ + (dL X cfg ℓ al k + grownP al.length s.glued.length)) regs M r1 m1 live')
    (h2r : regs .x2 = X.sp) (h11r : regs .x11 = r .x18)
    (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r9 : r' .x9 = r .x9) (r21 : r' .x21 = r .x21)
    (r22 : r' .x22 = r .x22) (r23 : r' .x23 = r .x23) (r24 : r' .x24 = r .x24) (r25 : r' .x25 = r .x25)
    (r26 : r' .x26 = r .x26) (r27 : r' .x27 = r .x27) (r18 : r' .x18 = r .x18) (r10 : r' .x10 = r1 .x10)
    (r11 : r' .x11 = r1 .x11) :
    S1750 X cfg sc ℓ s c al rs sub F k t' r' m1 := by
  obtain ⟨h', live', hA1, hpr, ⟨fv, hfv, hr10, hr11⟩, hlv'⟩ := hpost
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  obtain ⟨hkG, hsl⟩ := own_keep hlo hhi2 hk1 h2r
  have hhi1 := hi_post hAt.1 hhi hA1.1 hpr hok.2.1
  have hJ' := j16_keep (ex := []) (own := bLn) (exn := []) (δ' := dL X cfg ℓ al k) hlo hae hP hJ hkG
    (fun o ho => hsl o (by have := (j16Slots_out o ho).1; omega)) hc1 r2 r8 r9 r21 r22 r23 r24 r25 r26 r27 hA1 hlv'
    (fun b hb => by cases hb) (by omega)
  rw [h11r, h18] at hfv
  exact ⟨live', bWd, fv, hJ', r18.trans h18, hfv, r10.trans hr10, r11.trans hr11⟩

set_option rv_sym.heap true in
/-- **`fold_row`** (labels 1744 to 1749): the lanes folded at the query and freed. -/
theorem a16_r2 {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top) {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat}
    {s : Model.WhirLocals} {c : E} {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads}
    {k : Nat} (k50 : ∀ t' r M, S1750 X cfg sc ℓ s c al rs sub F k t' r M → AtV p i Q ret top rest 3500 r M)
    {t' : Model.TState} {r : Reg → Word} {M : MachineState} (hC : S1744 X cfg sc ℓ s c al rs sub F k t' r M) :
    AtV p i Q ret top rest 3488 r M := by
  obtain ⟨hXe, Fx, hEn, hS⟩ := hH
  subst hXe
  have hp := Fx.hp
  have hL := Fx.hL
  have hW := Fx.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := Fx.room
  have hx2 : X.regs .x2 = top := hEn.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := Fx.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hae := Fx.hae
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hEn.1.2.2.2.1.1.2
  obtain ⟨lv, bWd, bLn, hJ, hev, h18⟩ := hC
  obtain ⟨hN, -, hk, -, -, -, -, -, -, -, hPR⟩ := id hJ
  have h7 := p17_of_fnl hN
  obtain ⟨-, -, ⟨_, _, _, _, bV, bS, bR, bF, bA, bG, g, -, -, hV, -, hAt, hperm, -, hhi, -⟩, -, -, -, -, -, -, -, -, -,
    -, -, hwl, -⟩ := id hN
  have h2 : r .x2 = X.sp := hV.1.1
  have hcode : M.code = X.m.code := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWM : WindowsH X.env top M := hW.after hcode
  have hfp := fnl_fold_pre (ex := []) (own := bLn) hlo hae hN
  have hLl : ∀ b ∈ bLn, b ∈ lv := fun b hb => hperm.symm.subset (by simp [hb])
  have hd := drop_zip16 hk hwl
  have st2 := Stash.mk (And.intro hfp <| And.intro hLl <| And.intro hev <| And.intro hk <| And.intro h7 <|
    And.intro hd hPR)
  have stash := Stash.mk (And.intro hJ <| And.intro hEn <| And.intro hS <| And.intro hae <| And.intro hP k50)
  clear hfp hLl hev hk h7 hd hPR hJ hEn hS hae hP k50 hN hV hperm hwl
  have hR := And.intro h2 h18
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [3500] with [hL]
    using [Fx.hFr (Model.lanesOfRust ℓ (F.words.getD k [])) rs lv bLn (X.τ + (dL X cfg ℓ al k +
      grownP al.length s.glued.length))]
  all_goals obtain ⟨hfp, hLl, hev, hk, h7, hd, hPR⟩ := Stash.out st2
  · obtain ⟨cap, ptr, buf, ebs, e1, e2, e3, rest⟩ := hev
    simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, X.at_add] at e1 e2 e3
    exact ⟨cap, ptr, buf, ebs, e1, e2, e3, rest⟩
  · exact hfp.1
  · exact hfp.2.1.1
  · exact hfp.2.1.2
  · exact hfp.2.2.1
  · exact hfp.2.2.2.1.1
  · exact hfp.2.2.2.1.2
  · exact hfp.2.2.2.2
  · exact ⟨g, hAt, hLl, hhi⟩
  · intro fr st r' m' ⟨h10, hs⟩ ha
    obtain ⟨-, -, hS, -⟩ := Stash.out stash
    rcases hs with hs | hs
    · have hq := step_room (X := X) (cfg := cfg) (ℓ := ℓ) (al := al) (k := k) (s := lanesBP (foldOf cfg ℓ))
        (by unfold queryFP; omega)
      exact hS fr st r' m' ⟨h10, .inl (a16_room h7 hk (by unfold dL; omega) hs)⟩ ha
    · have hs' : Model.foldRowRust (Model.lanesOfRust ℓ (F.words.getD k [])) (BF64.ofBitVec (F.queries.getD k 0))
          rs = none := hs
      exact hS fr st r' m' ⟨h10, .inr (fail_c13 hPR hd fun v e hv _ => by
        rw [show (F.queries.getD k 0, F.words.getD k []).2 = F.words.getD k [] from rfl,
          show (F.queries.getD k 0, F.words.getD k []).1 = F.queries.getD k 0 from rfl, hs'] at hv
        cases hv)⟩ ha
  · obtain ⟨hJ, -, -, hae, hP, k50⟩ := Stash.out stash
    exact k50 _ _ _ (s1750_of hlo hhi2 hae hP hJ hAt hhi h18 hret1_14 hret1_17 hret1_16 rfl
      (by rw [h18]; rfl) (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (by rw [Tactic.rf_get_x18, h18])
      (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..))

/-! ## `Subspace::at` (labels 1750 to 1756) -/

/-- `what = subspace.at(x)` of check `k`, as words. -/
def whatF (sub : Model.SubspaceRust) (F : FReads) (k : Nat) : List Word :=
  (sub.at (BF64.ofBitVec (F.queries.getD k 0))).map BF64.toBitVec

/-- **After `Subspace::at`** (label 1757): `J16` with `what` at `0x2c0` owning `bWh`, the fold's value `v` in
`x20`, `x19`. -/
def S1757 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (k : Nat) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ lv bWd bWh v, J16 X cfg sc ℓ s c al rs sub F k bWh (dW X cfg ℓ al k) t' r M lv bWd ∧
    KVecAtH M (X.at_ 0x2c0) (whatF sub F k) bWh ∧
    Model.foldRowRust (Model.lanesOfRust ℓ (F.words.getD k [])) (BF64.ofBitVec (F.queries.getD k 0)) rs = some v ∧
    r .x20 = (Model.limbs v).1 ∧ r .x19 = (Model.limbs v).2

theorem at_eq {μ : Nat} {sub : Model.SubspaceRust} (h : Model.SubspaceRust.new μ = some sub) (regs : Reg → Word)
    (m : MachineState) : atP sub regs m = allocP (8 * rootsLen μ) := by
  obtain ⟨hsr, hrL, -⟩ := sub_len h
  simp only [atP, hsr, hrL]; rfl

/-- **S1757 from `Subspace::at`'s return.** -/
theorem s1757_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {k : Nat} {t' : Model.TState}
    {r r' regs r1 : Reg → Word} {M m1 : MachineState} {lv bWd : List Hole} {g : LHeap} {v : E}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hJ : J16 X cfg sc ℓ s c al rs sub F k [] (dL X cfg ℓ al k) t' r M lv bWd)
    (hAt : AllocAt X.env.alloc M g lv)
    (hhi : g.list.hi ≤ X.τ + (dL X cfg ℓ al k + grownP al.length s.glued.length))
    (hsub : Model.SubspaceRust.new (X.logN - al.length) = some sub)
    (hv : Model.foldRowRust (Model.lanesOfRust ℓ (F.words.getD k [])) (BF64.ofBitVec (F.queries.getD k 0)) rs =
      some v)
    (h10 : r .x10 = (Model.limbs v).1) (h11 : r .x11 = (Model.limbs v).2)
    (hk1 : ∀ a, ¬ HeapW X.env lv [] (SretOut GenF.Layouts.Vec.byteSize) regs M a → m1.getMem a = M.getMem a)
    (hc1 : m1.code = M.code)
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧
      PostRel lv [] (X.τ + (dL X cfg ℓ al k + grownP al.length s.glued.length)) (atP sub regs M) live' ∧
      AtPost sub lv [] (X.τ + (dL X cfg ℓ al k + grownP al.length s.glued.length)) regs M r1 m1 live')
    (h2r : regs .x2 = X.sp) (h10r : regs .x10 = X.sp + 704#64) (h12r : regs .x12 = F.queries.getD k 0)
    (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r9 : r' .x9 = r .x9) (r21 : r' .x21 = r .x21)
    (r22 : r' .x22 = r .x22) (r23 : r' .x23 = r .x23) (r24 : r' .x24 = r .x24) (r25 : r' .x25 = r .x25)
    (r26 : r' .x26 = r .x26) (r27 : r' .x27 = r .x27) (r20 : r' .x20 = r .x10) (r19 : r' .x19 = r .x11) :
    S1757 X cfg sc ℓ s c al rs sub F k t' r' m1 := by
  obtain ⟨h', live', hA1, hpr, bufs, hkv, hfr1, hfr2⟩ := hpost
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  obtain ⟨hk1', hsl⟩ := sret_keep hlo hhi2 hk1 h2r h10r
  have hhi1 := hi_post hAt.1 hhi hA1.1 hpr hok.2.1
  rw [at_eq hsub] at hhi1
  have hJ' := j16_keep (ex := []) (own := []) (exn := bufs) (δ' := dW X cfg ℓ al k) hlo hae hP hJ hk1' hsl hc1
    r2 r8 r9 r21 r22 r23 r24 r25 r26 r27 hA1 (by simpa using hfr1) hfr2 (by unfold dW; omega)
  rw [h10r, h12r] at hkv
  exact ⟨live', bWd, bufs, v, hJ', hkv, hv, r20.trans h10, r19.trans h11⟩

set_option rv_sym.heap true in
/-- **`Subspace::at`** (labels 1750 to 1756): `what` of the query. -/
theorem a16_r3 {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top) {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat}
    {s : Model.WhirLocals} {c : E} {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads}
    {k : Nat} (k57 : ∀ t' r M, S1757 X cfg sc ℓ s c al rs sub F k t' r M → AtV p i Q ret top rest 3514 r M)
    {t' : Model.TState} {r : Reg → Word} {M : MachineState} (hC : S1750 X cfg sc ℓ s c al rs sub F k t' r M) :
    AtV p i Q ret top rest 3500 r M := by
  obtain ⟨hXe, Fx, hEn, hS⟩ := hH
  subst hXe
  have hp := Fx.hp
  have hL := Fx.hL
  have hW := Fx.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := Fx.room
  have hx2 : X.regs .x2 = top := hEn.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := Fx.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have h16 : (X.regs .x2).toNat % 16 = 0 := by rw [hx2]; exact Fx.al
  have hae := Fx.hae
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hEn.1.2.2.2.1.1.2
  obtain ⟨lv, bWd, v, hJ, h18, hv, h10, h11⟩ := hC
  obtain ⟨hN, -, hk, -, -, -, -, -, -, -, -⟩ := id hJ
  have h7 := p17_of_fnl hN
  obtain ⟨hsub, -, ⟨_, bSub, _, _, bV, bS, bR, bF, bA, bG, g, -, -, hV, -, hAt, hperm, -, hhi, -, -, hSb, -⟩, -⟩ :=
    id hN
  have h2 : r .x2 = X.sp := hV.1.1
  have hcode : M.code = X.m.code := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWM : WindowsH X.env top M := hW.after hcode
  have hrd := readOk9 hWM hlo hhi2 h16 (o := 544) (k := GenF.Layouts.Subspace.byteSize) (by decide) (by decide)
    (by decide)
  have hSb' : ∃ bs, SubspaceAtH M (X.at_ 544) sub bs ∧ ∀ b ∈ bs, b ∈ lv :=
    ⟨bSub, hSb, fun b hb => hperm.symm.subset (by simp only [List.mem_append, hb, true_or, or_true])⟩
  have st2 := Stash.mk (And.intro hrd <| And.intro hSb' <| And.intro hk <| And.intro h7 <| And.intro hsub <|
    And.intro hv <| And.intro h10 h11)
  have stash := Stash.mk (And.intro hJ <| And.intro hEn <| And.intro hS <| And.intro hae <| And.intro hP k57)
  clear hrd hSb' hk h7 hsub hv h10 h11 hJ hEn hS hae hP k57 hN hV hperm hSb
  have hR := And.intro h2 h18
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [3514] with [hL]
    using [Fx.hAt sub lv [] (X.τ + (dL X cfg ℓ al k + grownP al.length s.glued.length))]
  all_goals obtain ⟨hrd, hSb', hk, h7, hsub, hv, h10, h11⟩ := Stash.out st2
  · exact hrd
  · exact hSb'
  · exact ⟨g, hAt, (fun b hb => by cases hb), hhi⟩
  · intro fr st r' m' ⟨h10, hs⟩ ha
    obtain ⟨-, -, hS, -⟩ := Stash.out stash
    have hq := step_room (X := X) (cfg := cfg) (ℓ := ℓ) (al := al) (k := k)
      (s := lanesBP (foldOf cfg ℓ) + allocP (8 * rootsLen (X.logN - al.length)))
      (by unfold queryFP; rw [show GenF.Layouts.K.byteSize = 8 from rfl]; omega)
    exact hS fr st r' m' ⟨h10, .inl (a16_room h7 hk (by rw [at_eq hsub]; exact (Nat.add_assoc _ _ _).trans_le hq)
      hs)⟩ ha
  · obtain ⟨hJ, -, -, hae, hP, k57⟩ := Stash.out stash
    exact k57 _ _ _ (s1757_of hlo hhi2 hae hP hJ hAt hhi hsub hv h10 h11 hret1_14 hret1_17 hret1_16 rfl rfl rfl
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x19 ..))

/-! ## `novel_eval` (labels 1757 to 1763) -/

/-- **After `novel_eval`** (label 1764): S1757's state, `what`'s pointer in `x18`, `novel_eval`'s value `e` in
`x10`, `x11`. -/
def S1764 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (k : Nat) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ lv bWd bWh v e, J16 X cfg sc ℓ s c al rs sub F k bWh (dW X cfg ℓ al k) t' r M lv bWd ∧
    KVecAtH M (X.at_ 0x2c0) (whatF sub F k) bWh ∧
    Model.foldRowRust (Model.lanesOfRust ℓ (F.words.getD k [])) (BF64.ofBitVec (F.queries.getD k 0)) rs = some v ∧
    r .x20 = (Model.limbs v).1 ∧ r .x19 = (Model.limbs v).2 ∧
    Model.novelEvalRust F.folded (sub.at (BF64.ofBitVec (F.queries.getD k 0))) = some e ∧
    r .x10 = (Model.limbs e).1 ∧ r .x11 = (Model.limbs e).2 ∧ r .x18 = M.getMem (X.at_ 0x2c8)

theorem whatF_map (sub : Model.SubspaceRust) (F : FReads) (k : Nat) :
    (whatF sub F k).map BF64.ofBitVec = sub.at (BF64.ofBitVec (F.queries.getD k 0)) := by
  simp only [whatF, List.map_map]
  exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id _)

/-- **`folded` as `novel_eval`'s slice**: its buffer in blocks in use. -/
theorem fo_slice {X : Ctx} {top : Word} {r : Reg → Word} {M : MachineState} {xs : List E} {bs lv : List Hole}
    {g : LHeap} (h : FoAt X r M xs bs) (hA : AllocAt X.env.alloc M g lv) (hsub : ∀ b ∈ bs, b ∈ lv)
    (hW : WindowsH X.env top M) :
    ESliceH X.env X.sp (r .x24) (r .x8) xs M ∧
      KeptH X.env lv [] X.sp (r .x24) (GenF.Layouts.E.byteSize * xs.length) := by
  obtain ⟨hB, hl⟩ := h
  obtain ⟨h1, h2⟩ := body_slice (sp := X.sp) hB hA hsub hW (by decide)
  obtain ⟨hle, -, hf, -, he⟩ := hB
  have hm : GenF.Layouts.E.byteSize * xs.length ≤ GenF.Layouts.E.byteSize * (M.getMem (X.at_ 0x128)).toNat :=
    Nat.mul_le_mul_left _ hle
  refine ⟨⟨hl, ⟨by simp only [List.length_map]; omega, fun j hj => ?_⟩, h1⟩, h2⟩
  simp only [List.length_map] at hj
  simp only [List.getElem_map]
  exact he j hj

/-- **`novel_eval`'s peak is the check budget's last part.** -/
theorem novelF_le {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {al : List E} {sub : Model.SubspaceRust}
    {F : FReads} (k q : Nat) (h : Model.SubspaceRust.new (X.logN - al.length) = some sub)
    (hfl : F.folded.length = 2 ^ ((X.logN - al.length) % 64) + foldOf cfg ℓ) :
    dW X cfg ℓ al k + novelP F.folded.length (whatF sub F q) ≤ d16 X cfg ℓ al (k + 1) := by
  obtain ⟨-, hrL, hat⟩ := sub_len h
  have hn : novelP F.folded.length (whatF sub F q) = novelP (2 ^ ((X.logN - al.length) % 64) + foldOf cfg ℓ)
      (List.replicate (rootsLen (X.logN - al.length)) 0) := by
    unfold novelP
    rw [hfl, novelGrowP_len _ (whatF sub F q) (List.replicate (rootsLen (X.logN - al.length)) 0) 1 1
      (by simp [whatF, hat, hrL])]
  rw [hn]
  exact (dW_le X cfg ℓ al k).le

/-- **S1764 from `novel_eval`'s return.** -/
theorem s1764_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {k : Nat} {t' : Model.TState}
    {r r' regs r1 : Reg → Word} {M m1 : MachineState} {lv bWd bWh : List Hole} {g : LHeap} {v : E}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hJ : J16 X cfg sc ℓ s c al rs sub F k bWh (dW X cfg ℓ al k) t' r M lv bWd)
    (hkv : KVecAtH M (X.at_ 0x2c0) (whatF sub F k) bWh) (hAt : AllocAt X.env.alloc M g lv)
    (hhi : g.list.hi ≤ X.τ + (dW X cfg ℓ al k + grownP al.length s.glued.length))
    (hv : Model.foldRowRust (Model.lanesOfRust ℓ (F.words.getD k [])) (BF64.ofBitVec (F.queries.getD k 0)) rs =
      some v)
    (h20 : r .x20 = (Model.limbs v).1) (h19 : r .x19 = (Model.limbs v).2)
    (hk1 : ∀ a, ¬ HeapW X.env lv [] (fun _ _ _ => False) regs M a → m1.getMem a = M.getMem a)
    (hc1 : m1.code = M.code)
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧
      PostRel lv [] (X.τ + (dW X cfg ℓ al k + grownP al.length s.glued.length)) 0 live' ∧ live' = lv ∧
      ∃ e, Model.novelEvalRust F.folded ((whatF sub F k).map BF64.ofBitVec) = some e ∧
        r1 .x10 = (Model.limbs e).1 ∧ r1 .x11 = (Model.limbs e).2)
    (h2r : regs .x2 = X.sp)
    (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r9 : r' .x9 = r .x9) (r21 : r' .x21 = r .x21)
    (r22 : r' .x22 = r .x22) (r23 : r' .x23 = r .x23) (r24 : r' .x24 = r .x24) (r25 : r' .x25 = r .x25)
    (r26 : r' .x26 = r .x26) (r27 : r' .x27 = r .x27) (r20 : r' .x20 = r .x20) (r19 : r' .x19 = r .x19)
    (r18 : r' .x18 = M.getMem (X.sp + 712#64)) (r10 : r' .x10 = r1 .x10) (r11 : r' .x11 = r1 .x11) :
    S1764 X cfg sc ℓ s c al rs sub F k t' r' m1 := by
  obtain ⟨h', live', hA1, hpr, hlv, e, hne, h10, h11⟩ := hpost
  subst hlv
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hk1' : FrameW (StepW X.env live' (X.regs .x2)) M m1 := fun a ha =>
    hk1 a fun hw => ha (plainW hlo h2r hw)
  have hsl : ∀ o, o < 0x380 → m1.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho =>
    slot_kept hlo hhi2 hk1 h2r ho id
  have hhi1 := hi_post hAt.1 hhi hA1.1 hpr hok.2.1
  have hJ0 := hJ
  obtain ⟨hN, -⟩ := hJ0
  obtain ⟨-, -, ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, hp, -⟩, -⟩ := hN
  have hsub : ∀ b ∈ bWh, b ∈ live' := fun b hb => hp.symm.subset
    (by simp only [List.mem_append, hb, true_or, or_true])
  have hJ' := j16_keep (ex := bWh) (own := []) (exn := []) (δ' := dW X cfg ℓ al k) hlo hae hP
    (by rw [List.append_nil]; exact hJ) (fun x hx _ => hk1' x hx) (fun o ho => hsl o (by
      have := (j16Slots_out o ho).1; omega)) hc1 r2 r8 r9 r21 r22 r23 r24 r25 r26 r27 hA1 (by simp)
    (fun b hb => by cases hb) (by omega)
  rw [List.append_nil] at hJ'
  rw [whatF_map] at hne
  exact ⟨live', bWd, bWh, v, e, hJ', kvec_keep hAt hlo' hk1' hsub (fun o ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl <;> exact hsl _ (by decide)) hkv, hv, r20.trans h20, r19.trans h19, hne,
    r10.trans h10, r11.trans h11, by rw [r18, hsl 0x2c8 (by decide)]; rfl⟩

set_option rv_sym.heap true in
/-- **`novel_eval`** (labels 1757 to 1763): `folded` evaluated at `what`. -/
theorem a16_r4 {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top) {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat}
    {s : Model.WhirLocals} {c : E} {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads}
    {k : Nat} (k64 : ∀ t' r M, S1764 X cfg sc ℓ s c al rs sub F k t' r M → AtV p i Q ret top rest 3528 r M)
    {t' : Model.TState} {r : Reg → Word} {M : MachineState} (hC : S1757 X cfg sc ℓ s c al rs sub F k t' r M) :
    AtV p i Q ret top rest 3514 r M := by
  obtain ⟨hXe, Fx, hEn, hS⟩ := hH
  subst hXe
  have hp := Fx.hp
  have hL := Fx.hL
  have hW := Fx.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := Fx.room
  have hx2 : X.regs .x2 = top := hEn.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := Fx.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hae := Fx.hae
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hEn.1.2.2.2.1.1.2
  obtain ⟨lv, bWd, bWh, v, hJ, hkv, hv, h20, h19⟩ := hC
  obtain ⟨hN, -, hk, -, -, -, -, -, -, -, hPR⟩ := id hJ
  have h7 := p17_of_fnl hN
  obtain ⟨hsub, -, ⟨_, _, _, _, bV, bS, bR, bF, bA, bG, g, -, -, hV, -, hAt, hperm, -, hhi, -, -, -, hFo, -⟩, -, hfl,
    -, -, -, -, -, -, -, -, -, hwl, -⟩ := id hN
  have h2 : r .x2 = X.sp := hV.1.1
  have hcode : M.code = X.m.code := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWM : WindowsH X.env top M := hW.after hcode
  have hsh := fo_slice hFo hAt (fun b hb => hperm.symm.subset (by simp only [List.mem_append, hb, true_or, or_true]))
    hWM
  have hsw := kvec_slice (sp := X.sp) hkv hAt (fun b hb => hperm.symm.subset
    (by simp only [List.mem_append, hb, true_or, or_true])) hWM
  have hd := drop_zip16 hk hwl
  have st2 := Stash.mk (And.intro hsh <| And.intro hsw <| And.intro hk <| And.intro h7 <| And.intro hsub <|
    And.intro hfl <| And.intro hd <| And.intro hPR hv)
  have stash := Stash.mk (And.intro hJ <| And.intro hEn <| And.intro hS <| And.intro hae <| And.intro hP <|
    And.intro hkv <| And.intro h20 <| And.intro h19 k64)
  clear hsh hsw hk h7 hsub hfl hd hPR hv hJ hEn hS hae hP hkv h20 h19 k64 hN hV hperm hFo hwl
  have hR := h2
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [3528] with [hL]
    using [Fx.hNv F.folded (whatF sub F k) lv [] (X.τ + (dW X cfg ℓ al k + grownP al.length s.glued.length))]
  all_goals obtain ⟨hsh, hsw, hk, h7, hsub, hfl, hd, hPR, hv⟩ := Stash.out st2
  · exact hsh.1.1
  · exact hsh.1.2.1.1
  · exact hsh.1.2.1.2
  · exact hsh.1.2.2
  · exact hsh.2
  · exact hsw.1.1
  · exact hsw.1.2.1.1
  · exact hsw.1.2.1.2
  · exact hsw.1.2.2
  · exact hsw.2
  · exact ⟨g, hAt, (fun b hb => by cases hb), hhi⟩
  · intro fr st r' m' ⟨h10, hs⟩ ha
    obtain ⟨-, -, hS, -⟩ := Stash.out stash
    rcases hs with hs | hs
    · exact hS fr st r' m' ⟨h10, .inl (a16_room h7 hk (novelF_le k k hsub hfl) hs)⟩ ha
    · rw [whatF_map] at hs
      exact hS fr st r' m' ⟨h10, .inr (fail_c13 hPR hd fun v' e hv' he => by
        rw [show (F.queries.getD k 0, F.words.getD k []).1 = F.queries.getD k 0 from rfl, hs] at he
        cases he)⟩ ha
  · obtain ⟨hJ, -, -, hae, hP, hkv, h20, h19, k64⟩ := Stash.out stash
    exact k64 _ _ _ (s1764_of hlo hhi2 hae hP hJ hkv hAt hhi hv h20 h19 hret1_14 hret1_17 hret1_16 rfl
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..))

end Rv64mc.ProofF.Whir.StackedOpening
