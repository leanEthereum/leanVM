/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.PA6

  **Part A6 of `verify_stacked_opening`** (labels 546 to 593, 220 to 303): `alpha` and the round pushed, the table
  freed, the claim reduced, to the next round's head or the rounds' exit.
-/

import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA5

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open LeanVM.Protocol.Verifier (FoldRound)
open Rv64mc.Spec.Field

/-- **At the reduction** (label 220): `alpha` and the round pushed, the table freed; `f - j` in `x27`, `u0` in
`0x1e0`, `0x1e8`, `alpha` times the inner sum's pieces, `beta * c0`'s pieces. -/
def N220 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (j : Nat) (c : E)
    (al : List E) (rs : List FoldRound) (table : List E) (alpha beta : E) (t' : Model.TState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  j < foldOf cfg ℓ ∧ (∃ bRd, Lv X cfg sc ℓ (al ++ [alpha]) s.glued s.currentRoot bRd (roundP X cfg ℓ (j + 1)) t' r M ∧
    RdAt X M (foldOf cfg ℓ) (rs ++ [⟨alpha, beta⟩]) bRd) ∧ rs.length = j ∧ RF X cfg ℓ M ∧ Kp X r ∧
    r .x27 = BitVec.ofNat 64 (foldOf cfg ℓ - j) ∧ RpAt X M ∧ M.getMem (X.at_ 0x170) = BitVec.ofNat 64 (al.length + 1) ∧
    M.getMem (X.at_ 0x1d8) = BitVec.ofNat 64 (j + 1) ∧ al.length = aBefore cfg ℓ + j ∧ s.glued.length = 2 * ℓ ∧
    ESl X M 0x1e0 0x1e8 (table.getD 0 0) ∧
    KaraAt X r M alpha (innerOf c table alpha beta) (.rg .x9, .rg .x18) (.rg .x21, .rg .x26) (.rg .x20, .rg .x19) ∧
    BetaC0At X r M table beta ∧
    Rest X (roundsRestOf X cfg sc ℓ s (j + 1) (roundClaim c table alpha beta) (al ++ [alpha])
      (rs ++ [⟨alpha, beta⟩])) t' ∧
    PRest X (roundsFailOf X cfg sc ℓ s (j + 1) (roundClaim c table alpha beta) (al ++ [alpha])
      (rs ++ [⟨alpha, beta⟩])) t'

/-- **`Lv` reads the registers only through `sp`.** -/
theorem lv_regs {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {more : List Hole} {δ : Nat} {t' : Model.TState}
    {r r' : Reg → Word} {M : MachineState} (h : Lv X cfg sc ℓ al gl root more δ t' r M) (h2 : r' .x2 = X.sp) :
    Lv X cfg sc ℓ al gl root more δ t' r' M := by
  obtain ⟨h1, hg, bV, bS, bR, bF, bA, bG, ⟨⟨-, hFr⟩, hV⟩, hLc, hHp, hTr⟩ := h
  exact ⟨h1, hg, bV, bS, bR, bF, bA, bG, ⟨⟨h2, hFr⟩, hV⟩, hLc, hHp, hTr⟩

/-- **The folded claim's limbs**: `u0 + beta c0` and `alpha` times the inner sum, added limb by limb. -/
theorem round_limbs (c : E) (table : List E) (alpha beta : E) : Model.limbs (roundClaim c table alpha beta) =
    Model.eAdd (Model.eAdd (Model.limbs (table.getD 0 0))
      (Model.eMul (Model.limbs beta) (Model.limbs (table.getD 2 0))))
      (Model.eMul (Model.limbs alpha) (Model.limbs (innerOf c table alpha beta))) := by
  rw [show roundClaim c table alpha beta = table.getD 0 0 + beta * table.getD 2 0 + alpha * innerOf c table alpha beta
    from rfl]
  simp only [← Model.eAdd_eq, ← Model.eMul_eq]

/-- A counter decremented by the code's `addi -1`. -/
theorem dec27 (a : Nat) : BitVec.ofNat 64 (a + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 a := by
  rw [BitVec.ofNat_add_ofNat, show a + 1 + 0xffffffffffffffff = a + 2 ^ 64 by omega]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.add_mod_right]

/-- The decremented counter is zero only from one. -/
theorem dec_one {a : Nat} (h : BitVec.ofNat 64 a + 0xffffffffffffffff#64 = 0#64) (ha : a < 2 ^ 64) : a = 1 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at this
  simp at this
  omega

set_option hygiene false in
/-- **The reduced claim's limb** (labels 220 to 302): the products' words read back, both products reduced and added
to `u0`. -/
local macro "a6_alg" : tactic => `(tactic| (
  set_option linter.unusedSimpArgs false in
  simp only [Tactic.rf_get_x22, Tactic.rf_get_x20, p0l, p0h, p1l, p1h, pml, pmh, q0l, q0h, q1l, q1h, qml, qmh, u1,
    u2]
  simp only [show ∀ x : BitVec 128, (x >>> 64).setWidth 64 = hi128 x from fun _ => rfl]
  simp only [show ∀ x : BitVec 128, x.setWidth 64 = lo128 x from fun _ => rfl]
  rw [round_limbs, eMul_eq_halves (Model.limbs beta), eMul_eq_halves (Model.limbs alpha)]
  simp only [Model.eAdd]
  field_norm
  generalize Model.clmul (Model.limbs alpha).1 _ = P0
  generalize Model.clmul (Model.limbs alpha).2 _ = P1
  generalize Model.clmul ((Model.limbs alpha).1 ^^^ (Model.limbs alpha).2) _ = PM
  generalize Model.clmul (Model.limbs beta).1 _ = Q0
  generalize Model.clmul (Model.limbs beta).2 _ = Q1
  generalize Model.clmul ((Model.limbs beta).1 ^^^ (Model.limbs beta).2) _ = QM
  ac_rfl))

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

set_option rv_sym.heap true in
/-- **The claim reduced** (labels 220 to 303): to the next round's head or the rounds' exit. -/
theorem a6_r3 (X : Ctx) Q ret top rest cfg sc ℓ s j c al rs table alpha beta (hH : Hyp env p i L n need X Q ret top)
    (k3 : ∀ t' r M, C3At X cfg sc ℓ s (j + 1) (roundClaim c table alpha beta) (al ++ [alpha])
      (rs ++ [⟨alpha, beta⟩]) t' r M → AtV p i Q ret top rest 608 r M)
    (k4 : ∀ t' r M, C4At X cfg sc ℓ s (roundClaim c table alpha beta) (al ++ [alpha]) (rs ++ [⟨alpha, beta⟩]) t' r M →
      AtV p i Q ret top rest 362 r M)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState)
    (hC : N220 X cfg sc ℓ s j c al rs table alpha beta t' r M) : AtV p i Q ret top rest 440 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨hj, ⟨bRd, hLv, hRd⟩, hrl, hRF, ⟨k23, k24, k25⟩, h27, hRp, h170, h1d8, hal, hgl, ⟨u1, u2⟩,
    ⟨⟨p0l, p0h⟩, ⟨p1l, p1h⟩, ⟨pml, pmh⟩⟩, ⟨⟨q0l, q0h⟩, ⟨q1l, q1h⟩, ⟨qml, qmh⟩⟩, hRs, hPRs⟩ := hC
  have hV := hLv.2.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hFr := hV.1
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env top M := hW.after hcode
  simp only [Pl.get] at p0l p0h p1l p1h pml pmh
  have hR := And.intro h2 (And.intro k23 (And.intro k24 (And.intro k25 (And.intro h27 (And.intro p0l (And.intro p0h
    (And.intro p1l (And.intro p1h (And.intro pml pmh)))))))))
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [362, 608] with [hL]
  all_goals have hf := foldOf_mem hLv.1
  all_goals simp only [Ctx.at_, Pl.get] at u1 u2 q0l q0h q1l q1h qml qmh
  · have h1 : foldOf cfg ℓ - j = 1 := dec_one hc (by omega)
    have h0 : foldOf cfg ℓ - (j + 1) = 0 := by omega
    have hjf : j + 1 = foldOf cfg ℓ := by omega
    refine k4 t' _ _ ⟨⟨bRd, by rw [← hjf]; exact lv_regs hLv (Tactic.rf_get_x2 ..), hRd⟩, by simp [hrl, hjf], hRF,
      ⟨Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., Tactic.rf_get_x25 ..⟩, ⟨?_, ?_⟩, by simpa using h170,
      by rw [h1d8, hjf], ?_, hRp, by simp only [List.length_append, List.length_singleton, hal]; omega, hgl, ?_, ?_⟩
    · a6_alg
    · a6_alg
    · rw [Tactic.rf_get_x27]; exact hc
    · unfold Rest roundsRestOf at hRs
      unfold Rest afterRoundsOf
      rw [hRs, h0]
      unfold roundsRest
      rw [Model.foldRoundsRust]
      rw [pure_bind]
      dsimp only
      rw [List.append_nil]
    · unfold PRest roundsFailOf at hPRs
      rw [h0] at hPRs
      exact hPRs
  · have hjf : j + 1 < foldOf cfg ℓ := by
      by_contra hn
      apply hc
      rw [show foldOf cfg ℓ - j = 0 + 1 by omega]
      exact dec27 0
    refine k3 t' _ _ ⟨hjf, ⟨bRd, lv_regs hLv (Tactic.rf_get_x2 ..), hRd⟩, by simp [hrl], hRF,
      ⟨Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., Tactic.rf_get_x25 ..⟩, ⟨?_, ?_⟩, ?_, hRp,
      by simp only [List.length_append, List.length_singleton, hal]; omega, hgl, hRs, hPRs⟩
    · a6_alg
    · a6_alg
    · rw [Tactic.rf_get_x27, show foldOf cfg ℓ - j = foldOf cfg ℓ - (j + 1) + 1 by omega]
      exact dec27 _

theorem ne_tn' {a b : Word} (h : a.toNat ≠ b.toNat) : a ≠ b := fun e => h (congrArg BitVec.toNat e)

/-- **A heap buffer with room for a push**: the `Vec`'s block `b` in use, the push's words at `ptr + sz |xs|`
inside it, below the stack. -/
theorem push_blk {α : Type} {sz : Nat} {El : MachineState → Word → α → Prop} {M : MachineState} {a : Word}
    {xs : List α} {bs : List Hole} {X : Ctx} {g : LHeap} {lv : List Hole} {C : Nat}
    (h : PVecAtH sz El M a xs bs) (hA : AllocAt X.env.alloc M g lv) (hbl : ∀ b ∈ bs, b ∈ lv)
    (hC : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 C) (hlt : xs.length < C)
    (hC64 : C < 2 ^ 64) (hsz : 0 < sz) :
    ∃ b, bs = [b] ∧ b ∈ lv ∧ b.addr = (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)).toNat ∧
      sz * C ≤ b.size ∧ X.env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ X.env.alloc.top ∧ b.addr % 8 = 0 := by
  obtain ⟨cap, ptr, buf, ebs, hcap, hptr, -, -, hlt', -, hbuf, hebl, he, rfl⟩ := h
  have hC' : cap = C := by
    have := congrArg BitVec.toNat (hcap.symm.trans hC)
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt', Nat.mod_eq_of_lt hC64] at this
  subst hC'
  have hf : ebs.flatten = [] := by
    rw [List.flatten_eq_nil_iff]
    intro l hl'
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl'
    exact (he k (by omega) hk).2
  rw [hf, List.append_nil]
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · exact absurd h0 (by have := Nat.mul_pos hsz (show 0 < cap by omega); omega)
  have hb : b ∈ lv := hbl b (by simp)
  have hm := hA.1.2.2.1.mem (List.mem_append_right _ hb)
  have e1 := hA.1.1
  have e2 := hA.1.2.1
  simp only [Hole.stop] at hm
  refine ⟨b, rfl, hb, by rw [hba, hptr], by rw [hbs]; exact le_alignSize _, by omega, by omega, by omega⟩

/-- **The level's frame, locals but `alphas`, and transcript kept** (`lvParts_keep`) by a change inside a step's
write set and the blocks `own` of `alphas`, that leaves `lvSlots` but `alphas`' header alone. -/
theorem lvParts_keepG3 {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {t' : Model.TState} {r r' : Reg → Word}
    {M M' : MachineState} {bV bS bR bF bA bG own : List Hole} {g : LHeap} {lv : List Hole} {ga : Nat}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hAt : AllocAt X.env.alloc M g lv) (hsub : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ X.live, b ∈ lv)
    (hown : ∀ b ∈ own, b ∈ lv) (hdis : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bG ++ X.live, b ∉ own)
    (hV : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ al gl root bA bG ga) (hT : Tr X M t')
    (hk : ∀ x, ¬ StepW X.env lv (X.regs .x2) x → (∀ b ∈ own, ¬ b.Mem x.toNat) → M'.getMem x = M.getMem x)
    (hsl : ∀ o ∈ lvSlots, o ≠ 0x260 → o ≠ 0x268 → o ≠ 0x270 → M'.getMem (X.at_ o) = M.getMem (X.at_ o))
    (h2 : r' .x2 = X.sp) (hc : M'.code = M.code) :
    VFr X cfg sc r' M' bV bS bR bF ∧ M'.getMem (X.at_ 0xe8) = BitVec.ofNat 64 ℓ ∧
      VecAtH GenF.Layouts.GluedClaim.byteSize GluedClaimAtH M' (X.at_ 0x278) gl bG ∧
      M'.getMem (X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (collectCap gl.length) ∧
      DigestAtH M' (X.regs .x11) root ∧ Tr X M' t' := by
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hsub b (by simp [hb])
  have hlvo : ∀ b ∈ X.live, b ∉ own := fun b hb => hdis b (by simp [hb])
  let W : Word → Prop := fun x => StepW X.env lv (X.regs .x2) x ∨ ∃ b ∈ own, b.Mem x.toNat
  have hkW : FrameW W M M' := fun x hx => hk x (fun h => hx (.inl h)) fun b hb hm => hx (.inr ⟨b, hb, hm⟩)
  have ag : ∀ b, b ∈ bV ++ bS ++ bR ++ bF ++ bG ++ X.live → Agree M M' (b.addr / 8 * 8) (b.addr + b.size) := by
    intro b hb x h1 h2
    have hbl : b ∈ lv := hsub b (by simp only [List.mem_append] at hb ⊢; tauto)
    have h8 := (hAt.1.2.2.1.block b hbl).2.1
    have hm : b.Mem x.toNat := by simp only [Hole.Mem, Hole.stop]; omega
    exact hk x (nW_of hAt hlo' (.inr (.inl ⟨b, hbl, hm⟩))) (not_own hAt hown hbl (hdis b hb) hm)
  have offW : ∀ {a : Word} {k : Nat}, OffFree X.env X.live a k → ∀ x : Word, a.toNat ≤ x.toNat →
      x.toNat < a.toNat + k → ¬ StepW X.env lv (X.regs .x2) x → ¬ W x := fun hO x t1 t2 hs => by
    rintro (h | ⟨b, hb, hm⟩)
    · exact hs h
    · simp only [Hole.Mem, Hole.stop] at hm
      exact off_not_own hAt.1 hlv hO (hown b hb) (fun h => hlvo b h hb) t1 t2 hm.1 hm.2
  have sl : ∀ o, o ∈ lvSlots → o ≠ 0x260 → o ≠ 0x268 → o ≠ 0x270 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := hsl
  have hd : ∀ o k, o + k ∈ lvSlots → o + k ≠ 0x260 → o + k ≠ 0x268 → o + k ≠ 0x270 →
      M'.getMem (X.at_ o + BitVec.ofNat 64 k) = M.getMem (X.at_ o + BitVec.ofNat 64 k) :=
    fun o k h h1 h2 h3 => by rw [X.at_add]; exact hsl _ h h1 h2 h3
  obtain ⟨hTP, hbsl, hOT, hOP, -, h11a, -, hD11, hO11, -⟩ := hP
  obtain ⟨⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, hFW, hS, hC⟩, ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩,
    ⟨hvb, hvlt, hvel⟩, ⟨hsv, s1, s2, s3⟩, ⟨hcR, hcF, hcq, c1, c2, c3, c4⟩⟩ := hV
  obtain ⟨l1, -, -, hlG, hlGc, hlD⟩ := hLc
  obtain ⟨hT1, hq⟩ := hT
  refine ⟨⟨⟨h2, (sl _ (by decide) (by decide) (by decide) (by decide)).trans f1,
    (sl _ (by decide) (by decide) (by decide) (by decide)).trans f2,
    (sl _ (by decide) (by decide) (by decide) (by decide)).trans f3,
      (sl _ (by decide) (by decide) (by decide) (by decide)).trans f4,
    (sl _ (by decide) (by decide) (by decide) (by decide)).trans f5,
      (sl _ (by decide) (by decide) (by decide) (by decide)).trans f6,
    (sl _ (by decide) (by decide) (by decide) (by decide)).trans f7,
      (sl _ (by decide) (by decide) (by decide) (by decide)).trans f8,
    (sl _ (by decide) (by decide) (by decide) (by decide)).trans f9,
      (sl _ (by decide) (by decide) (by decide) (by decide)).trans f10,
    (sl _ (by decide) (by decide) (by decide) (by decide)).trans f11,
      (sl _ (by decide) (by decide) (by decide) (by decide)).trans f12,
    (sl _ (by decide) (by decide) (by decide) (by decide)).trans f13, ?_, ?_, hc.trans hC⟩,
    ⟨⟨(sl _ (by decide) (by decide) (by decide) (by decide)).trans a1,
      (sl _ (by decide) (by decide) (by decide) (by decide)).trans a2,
      (sl _ (by decide) (by decide) (by decide) (by decide)).trans a3,
        (sl _ (by decide) (by decide) (by decide) (by decide)).trans a4⟩,
      (sl _ (by decide) (by decide) (by decide) (by decide)).trans a5,
        (sl _ (by decide) (by decide) (by decide) (by decide)).trans a6⟩, ?_,
    ⟨EVecAtH.agree hsv (hd _ _ (by decide) (by decide) (by decide) (by decide)) (hd _ _ (by decide) (by decide)
      (by decide) (by decide))
      (hd _ _ (by decide) (by decide) (by decide) (by decide)) (fun b hb => ag b (by simp [hb])),
      (sl _ (by decide) (by decide) (by decide) (by decide)).trans s1,
        (sl _ (by decide) (by decide) (by decide) (by decide)).trans s2,
      (sl _ (by decide) (by decide) (by decide) (by decide)).trans s3⟩,
    ⟨?_, ?_, by rw [sl 0x98 (by decide) (by decide) (by decide) (by decide)]; exact hcq,
      (sl _ (by decide) (by decide) (by decide) (by decide)).trans c1,
        (sl _ (by decide) (by decide) (by decide) (by decide)).trans c2,
      (sl _ (by decide) (by decide) (by decide) (by decide)).trans c3,
        (sl _ (by decide) (by decide) (by decide) (by decide)).trans c4⟩⟩,
    (sl _ (by decide) (by decide) (by decide) (by decide)).trans l1, ?_,
      (hd _ _ (by decide) (by decide) (by decide) (by decide)).trans hlGc,
    ?_, ?_⟩
  · refine hFW.trans hkW fun a ha => ?_
    unfold Ctx.Wr HeapW MayWriteH
    rcases ha with ha | ⟨b, hb, hm⟩
    · unfold StepW MayWriteH at ha
      rcases ha with h | h | h | ⟨h1, h2, h3⟩
      · exact .inl h
      · exact h.elim
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ => h3 ⟨b, hlv b hb, List.not_mem_nil, hm⟩⟩))
    · have hbl := hown b hb
      have hk' := hAt.1.2.2.1.block b hbl
      have e1 := hAt.1.1
      have e2 := hAt.1.2.1
      simp only [Hole.Mem, Hole.stop] at hk' hm
      refine .inr (.inr (.inr ⟨by omega, by omega, fun ⟨b', hb', _, hm'⟩ => hlvo b' hb' ?_⟩))
      rw [hAt.1.2.2.1.eq_of_mem (List.mem_append_right _ (hlv b' hb')) (List.mem_append_right _ hbl) hm'
        (by simp only [Hole.Mem, Hole.stop]; omega)]
      exact hb
  · refine X.env.static_frameW hS hkW fun a ha => ?_
    rcases ha with ha | ⟨b, hb, hm⟩
    · unfold StepW MayWriteH at ha
      rcases ha with h | h | h | ⟨h1, h2, -⟩
      · omega
      · exact h.elim
      · omega
      · omega
    · have hk' := hAt.1.2.2.1.block b (hown b hb)
      have e2 := hAt.1.2.1
      simp only [Hole.Mem, Hole.stop] at hk' hm
      omega
  · unfold ValsAt
    rw [sl 0x108 (by decide) (by decide) (by decide) (by decide)]
    refine ⟨hvb, hvlt, elist_agree (by simpa [Ctx.n] using hvb) (fun b hb => ag b (by simp [hb])) hvel⟩
  · refine SlotsVecH.agree hcR (by decide) (sl _ (by decide) (by decide) (by decide) (by decide))
      (sl _ (by decide) (by decide) (by decide) (by decide)) (fun o h => by cases h)
      (fun b hb => ag b (by simp [hb])) fun p x h1 h2 he => ⟨he.1, ?_⟩
    exact (h2 p (by omega) (by omega)).trans he.2
  · refine SlotsVecH.agree hcF (by decide) (sl _ (by decide) (by decide) (by decide) (by decide))
      (sl _ (by decide) (by decide) (by decide) (by decide))
      (fun o h => by cases h; exact sl _ (by decide) (by decide) (by decide) (by decide)) (fun b hb => ag b
        (by simp [hb]))
      fun p x h1 h2 he => ⟨he.1, ?_⟩
    exact (h2 p (by omega) (by omega)).trans he.2
  · exact VecAtH.agree hlG (by decide) (hd _ _ (by decide) (by decide) (by decide) (by decide))
      (hd _ _ (by decide) (by decide) (by decide) (by decide)) (hd _ _ (by decide) (by decide) (by decide) (by decide))
      (fun b hb => ag b (by simp [hb])) fun p x eb h1 h2 h3 he => GluedClaimAtH.agree h1 h2 h3 he
  · -- the root, on the caller's stack or in a block in use
    refine ⟨hlD.1, BytesAt.keep hlD.2 fun k hk' => getByte_congr (hkW _ ?_)⟩
    have hk32 : k < 32 := by simpa [hlD.1] using hk'
    have hn := hlD.2.1
    rw [hlD.1] at hn
    simp only [Layouts.Digest.byteSize] at hn
    have e : (alignToDword (X.regs .x11 + BitVec.ofNat 64 k)).toNat = ((X.regs .x11).toNat + k) / 8 * 8 := by
      rw [toNat_alignToDword, toNat_add_ofNat (by omega)]; omega
    have hO32 : OffFree X.env X.live (X.regs .x11) 32 := hO11
    refine offW hO32 _ (by rw [e]; omega) (by rw [e]; omega) (region_nW hAt hlo' hlv (k := 32)
      (by decide) h11a hD11 hO11 ?_ ?_) <;> rw [e] <;> omega
  · -- the transcript, its `Proof` and the proof's blocks
    have hTa := hT1.aligned
    have hTn := hT1.nowrap
    simp only [GenF.Layouts.Transcript.byteSize] at hTn
    have hTnW : ∀ x : Word, (X.regs .x10).toNat ≤ x.toNat →
        x.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize → ¬ W x :=
      fun x h1 h2 => offW hOT x h1 h2 (region_nW hAt hlo' hlv (by decide) hTa hTP.2.1 hOT h1 h2)
    have hpq : proofAddr M' (X.regs .x10) = proofAddr M (X.regs .x10) := by
      unfold proofAddr
      refine hkW _ (hTnW _ ?_ ?_) <;> rw [toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)] <;>
        simp only [GenF.Layouts.Transcript.proof, GenF.Layouts.Transcript.byteSize] <;> omega
    refine ⟨TranscriptAtH.keep hT1 hkW hTnW (fun x h1 h2 => ?_) (fun b hb x h1 h2 => ?_), hpq.trans hq⟩
    · rw [hq] at h1 h2
      rintro (hw | ⟨b, hb, hm⟩)
      · exact proof_nW hAt hlo' hlv hae (by decide) hTP.2.2.1 hOP h1 h2 hw
      · obtain ⟨-, h8, h8s, -⟩ := hAt.1.2.2.1.block b (hown b hb)
        simp only [Hole.Mem, Hole.stop] at hm
        simp only [GenF.Layouts.Proof.byteSize] at h1 h2
        exact off_not_own hAt.1 hlv hOP (hown b hb) (fun h => hlvo b h hb)
          (x := max x.toNat (proofAddr X.m (X.regs .x10)).toNat) (by omega)
          (by simp only [GenF.Layouts.Proof.byteSize]; omega) (by omega) (by omega)
    · have hbl := hlv b (hbsl b hb)
      have h8 := (hAt.1.2.2.1.block b hbl).2.1
      rintro (hw | ⟨b', hb', hm⟩)
      · exact nW_of hAt hlo' (.inr (.inl ⟨b, hbl, by simp only [Hole.Mem, Hole.stop]; omega⟩)) hw
      · exact not_own hAt hown hbl (hlvo b (hbsl b hb)) (x := x.toNat)
          (by simp only [Hole.Mem, Hole.stop]; omega) b' hb' hm

/-- **A push into a `Vec` with room**: the header's capacity and pointer kept, its length bumped, the old elements
kept, the new one at the end. -/
theorem pvec_push {α : Type} {sz : Nat} {El : MachineState → Word → α → Prop} {M M' : MachineState} {a : Word}
    {xs : List α} {x : α} {bs : List Hole} {C : Nat} (h : PVecAtH sz El M a xs bs)
    (hC : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 C) (hlt : xs.length < C)
    (hC64 : C < 2 ^ 64)
    (hc : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap))
    (hp : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
    (hl : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = BitVec.ofNat 64 (xs.length + 1))
    (hold : ∀ k (hk : k < xs.length),
      El M (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) + BitVec.ofNat 64 (sz * k)) xs[k] →
      El M' (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) + BitVec.ofNat 64 (sz * k)) xs[k])
    (hnew : El M' (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) + BitVec.ofNat 64 (sz * xs.length)) x) :
    PVecAtH sz El M' a (xs ++ [x]) bs := by
  obtain ⟨cap, ptr, buf, ebs, hcap, hptr, hlen, hle, hlt', hw, hbuf, hebl, he, rfl⟩ := h
  have hC' : cap = C := by
    have := congrArg BitVec.toNat (hcap.symm.trans hC)
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt', Nat.mod_eq_of_lt hC64] at this
  subst hC' hptr
  refine ⟨cap, M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr), buf, ebs ++ [[]], hc.trans hcap, hp,
    by rw [hl, List.length_append, List.length_singleton],
    by simp only [List.length_append, List.length_singleton]; omega,
    hlt', hw, hbuf, by simp [hebl], fun k hk hk' => ?_, by simp⟩
  simp only [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_or_ge k xs.length with h1 | h1
  · rw [List.getElem_append_left h1, List.getElem_append_left (by omega)]
    exact ⟨hold k h1 (he k h1 (by omega)).1, (he k h1 (by omega)).2⟩
  · have hk0 : k = xs.length := by omega
    subst hk0
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    exact ⟨hnew, by simp [hebl]⟩

theorem shlN (n k : Nat) : BitVec.ofNat 64 n <<< k = BitVec.ofNat 64 (2 ^ k * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

/-- **`alpha`'s slot in `alphas`' buffer** at C3c: 8-aligned, inside the heap. -/
theorem a6_A {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {j : Nat}
    {c : E} {al : List E} {rs : List FoldRound} {table : List E} {alpha beta : E} {t' : Model.TState}
    {r : Reg → Word} {M : MachineState} (hb0 : 268435456 ≤ X.env.alloc.bottom)
    (hT0 : X.env.alloc.top ≤ 2013265920) (hC : C3cAt X cfg sc ℓ s j c al rs table alpha beta t' r M) :
    (M.getMem (X.sp + 616#64) + BitVec.ofNat 64 al.length <<< 4).toNat % 8 = 0 ∧
      0x10000000 ≤ (M.getMem (X.sp + 616#64) + BitVec.ofNat 64 al.length <<< 4).toNat ∧
      (M.getMem (X.sp + 616#64) + BitVec.ofNat 64 al.length <<< 4).toNat + 16 ≤ 0x78000000 ∧
      (M.getMem (X.sp + 616#64) + BitVec.ofNat 64 al.length <<< 4 + 8#64).toNat =
        (M.getMem (X.sp + 616#64) + BitVec.ofNat 64 al.length <<< 4).toNat + 8 := by
  obtain ⟨⟨hj, -, ⟨bRd, bT, hLv, -, -⟩, -, -, -, -, -, -, hal, -, -, -⟩, -⟩ := hC
  obtain ⟨hOk, -, bV, bS, bR, bF, bA, bG, -, hLc, ⟨g, lv, hA, hperm, -, -⟩, -⟩ := hLv
  have hfs := foldsSum_le hOk
  have hna := a3_na hOk hj hal
  obtain ⟨-, hEV, hlAc, -⟩ := hLc
  have hcl := cap_le (n := al.length + 1) (by omega)
  have hle1 := (Transcript.NextScalars.le_collectCap (j := al.length + 1) (by omega) (by omega)).2
  obtain ⟨b, -, -, hba, hbs, hbb, hbt, hb8⟩ := push_blk hEV hA
    (fun b hb => hperm.symm.subset (by simp [hb])) hlAc (by simp; omega) (by omega) (by decide)
  have e616 : X.at_ 0x260 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = X.sp + 616#64 := by rw [X.at_add]; rfl
  rw [e616] at hba
  simp only [GenF.Layouts.E.byteSize] at hbs
  rw [shlN]
  have hAn : (M.getMem (X.sp + 616#64) + BitVec.ofNat 64 (2 ^ 4 * al.length)).toNat =
      (M.getMem (X.sp + 616#64)).toNat + 16 * al.length := toNat_add_ofNat (by omega)
  rw [hAn, toNat_add_ofNat (by omega), hAn]
  omega

theorem get4 {M : MachineState} {a b c d x v1 v2 v3 v4 : Word} (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) (hd : x ≠ d) :
    ((((M.setMem a v1).setMem b v2).setMem c v3).setMem d v4).getMem x = M.getMem x := by
  rw [MachineState.getMem_setMem_ne hd, MachineState.getMem_setMem_ne hc, MachineState.getMem_setMem_ne hb,
    MachineState.getMem_setMem_ne ha]

/-- **After `alpha`'s push** (label 558): `alphas` one longer at the level's `Lv`, the round's blocks, `rounds` and the
table as at C3c; `alpha` in `x24`, `x27`, `beta`'s high limb in `x23` (low in `0x190`), `|rs|` in `x22`, the
allocator's static in `x8`, the products' pieces. -/
def N558 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (j : Nat) (c : E)
    (al : List E) (rs : List FoldRound) (table : List E) (alpha beta : E) (t' : Model.TState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  j < foldOf cfg ℓ ∧ table.length = 4 ∧
    (∃ bRd bT, Lv X cfg sc ℓ (al ++ [alpha]) s.glued s.currentRoot (bRd ++ bT) (roundP X cfg ℓ (j + 1)) t' r M ∧
      RdAt X M (foldOf cfg ℓ) rs bRd ∧
      SlotsVecH GenF.Layouts.E.byteSize (fun M a e => EAtH M a (Model.limbs e)) X M 0x1c0 0x118 none table bT) ∧
    rs.length = j ∧ RF X cfg ℓ M ∧ ESl X M 0x1e0 0x1e8 (table.getD 0 0) ∧
    M.getMem (X.at_ 0x190) = (Model.limbs beta).1 ∧ M.getMem (X.at_ 0x1b8) = BitVec.ofNat 64 (foldOf cfg ℓ - j) ∧
    M.getMem (X.at_ 0x170) = BitVec.ofNat 64 (al.length + 1) ∧ al.length = aBefore cfg ℓ + j ∧
    s.glued.length = 2 * ℓ ∧
    Rest X (roundsRestOf X cfg sc ℓ s (j + 1) (roundClaim c table alpha beta) (al ++ [alpha])
      (rs ++ [⟨alpha, beta⟩])) t' ∧
    PRest X (roundsFailOf X cfg sc ℓ s (j + 1) (roundClaim c table alpha beta) (al ++ [alpha])
      (rs ++ [⟨alpha, beta⟩])) t' ∧
    EReg r .x24 .x27 alpha ∧ r .x23 = (Model.limbs beta).2 ∧ r .x22 = BitVec.ofNat 64 j ∧
    r .x8 = BitVec.ofNat 64 X.env.alloc.heap ∧
    KaraAt X r M alpha (innerOf c table alpha beta) (.rg .x9, .rg .x18) (.rg .x21, .rg .x26) (.rg .x20, .rg .x19) ∧
    BetaC0At X r M table beta

/-- **`N558` from C3c and the run's stores** (labels 546 to 557): `alpha`'s two words at the end of `alphas`'
buffer, `|al| + 1` in `0x170` and in `alphas`' length. -/
theorem n558_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {j : Nat}
    {c : E} {al : List E} {rs : List FoldRound} {table : List E} {alpha beta : E} {t' : Model.TState}
    {r0 r : Reg → Word} {M : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hT0 : X.env.alloc.top ≤ 2013265920) (hS0 : 2684354560 ≤ X.env.stackLimit.toNat)
    (hH0 : 2684354560 ≤ X.env.alloc.heap) (hC : C3cAt X cfg sc ℓ s j c al rs table alpha beta t' r0 M)
    (h2 : r .x2 = X.sp) (h24 : r .x24 = (Model.limbs alpha).1) (h27 : r .x27 = (Model.limbs alpha).2)
    (h23 : r .x23 = (Model.limbs beta).2)
    (h22 : r .x22 = M.getMem (X.sp + 672#64))
    (h8 : r .x8 = M.getMem (X.sp + 288#64))
    (h9 : r .x9 = r0 .x9) (h18 : r .x18 = r0 .x18) (h21 : r .x21 = r0 .x21) (h26 : r .x26 = r0 .x26)
    (h20 : r .x20 = r0 .x20) (h19 : r .x19 = r0 .x19) :
    N558 X cfg sc ℓ s j c al rs table alpha beta t' r
      ((((M.setMem (M.getMem (X.sp + 616#64) + BitVec.ofNat 64 al.length <<< 4) (Model.limbs alpha).1).setMem
        (M.getMem (X.sp + 616#64) + BitVec.ofNat 64 al.length <<< 4 + 8#64) (Model.limbs alpha).2).setMem
        (X.sp + 368#64) (BitVec.ofNat 64 al.length + 1#64)).setMem (X.sp + 624#64)
          (BitVec.ofNat 64 al.length + 1#64)) := by
  obtain ⟨⟨hj, htl, ⟨bRd, bT, hLv, hRd, hVt⟩, hrl, hRF, -, hu, -, h1b8, hal, hgl, hRs, hPRs⟩, ⟨a24, a27⟩, b23, b190,
    -, ⟨⟨k0l, k0h⟩, ⟨k1l, k1h⟩, ⟨k2l, k2h⟩⟩, hB⟩ := hC
  obtain ⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hVF, hLc, ⟨g, lv, hA, hperm, hfr, hhi'⟩, hTr⟩ := hLv
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hl := X.env.layout
  have hfs := foldsSum_le hOk
  have hna := a3_na hOk hj hal
  have hLc' := hLc
  obtain ⟨l1, hEV, hlAc, hlG, hlGc, hlD⟩ := hLc'
  have hcl := cap_le (n := al.length + 1) (by omega)
  have hle1 := (Transcript.NextScalars.le_collectCap (j := al.length + 1) (by omega) (by omega)).2
  have hEV' := hEV
  obtain ⟨b, hbA, hb, hba, hbs, hbb, hbt, hb8⟩ := push_blk hEV hA
    (fun b hb => hperm.symm.subset (by simp [hb])) hlAc (by simp; omega) (by omega) (by decide)

  have e616 : X.at_ 0x260 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = X.sp + 616#64 := by rw [X.at_add]; rfl
  rw [e616] at hba
  set P := M.getMem (X.sp + 616#64) with hP0
  have hm := hA.1.2.2.1.mem (List.mem_append_right _ hb)
  have hPt : P.toNat + 16 * al.length + 16 ≤ X.env.alloc.top := by
    have := hbs; simp only [GenF.Layouts.E.byteSize] at this; omega
  have hAe : P + BitVec.ofNat 64 al.length <<< 4 = P + BitVec.ofNat 64 (16 * al.length) := by rw [shlN]; rfl
  have hAn : (P + BitVec.ofNat 64 (16 * al.length)).toNat = P.toNat + 16 * al.length := toNat_add_ofNat (by omega)
  have hA8 : (P + BitVec.ofNat 64 (16 * al.length) + 8#64).toNat = P.toNat + 16 * al.length + 8 := by
    rw [toNat_add_ofNat (k := 8) (by omega), hAn]
  rw [hAe]
  set A := P + BitVec.ofNat 64 (16 * al.length) with hA0
  have hslA : ∀ o, o < 0x380 → X.at_ o ≠ A ∧ X.at_ o ≠ A + 8#64 := fun o ho => by
    have e := Ctx.at_toNat hlo hhi ho
    exact ⟨ne_tn' (by omega), ne_tn' (by omega)⟩
  have hsl : ∀ o, o < 0x380 → o ≠ 0x170 → o ≠ 0x270 → ((((M.setMem A (Model.limbs alpha).1).setMem (A + 8#64)
      (Model.limbs alpha).2).setMem (X.sp + 368#64) (BitVec.ofNat 64 al.length + 1#64)).setMem (X.sp + 624#64)
      (BitVec.ofNat 64 al.length + 1#64)).getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho h1 h3 => by
    have e := Ctx.at_toNat hlo hhi ho
    have e1 := Ctx.at_toNat hlo hhi (o := 0x170) (by decide)
    have e3 := Ctx.at_toNat hlo hhi (o := 0x270) (by decide)
    exact get4 (hslA o ho).1 (hslA o ho).2 (ne_tn' (by unfold Ctx.at_ at e1; omega))
      (ne_tn' (by unfold Ctx.at_ at e3; omega))

  set M1 := (((M.setMem A (Model.limbs alpha).1).setMem (A + 8#64) (Model.limbs alpha).2).setMem (X.sp + 368#64)
      (BitVec.ofNat 64 al.length + 1#64)).setMem (X.sp + 624#64) (BitVec.ofNat 64 al.length + 1#64) with hM1
  have hS368 := at_stack hlo hhi (o := 368) (by decide)
  have hS624 := at_stack hlo hhi (o := 624) (by decide)
  have hlv : ∀ c ∈ X.live, c ∈ lv := fun c hc => hperm.mem_iff.2 (List.mem_append_right _ hc)
  have hbl : ∀ c ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bT), c ∈ lv := fun c hc =>
    hperm.mem_iff.2 (List.mem_append_left _ hc)
  have hnd := hperm.nodup_iff.1 (canon_nodup hA.1.2.2.1)
  have hdis : ∀ c ∈ bV ++ bS ++ bR ++ bF ++ bG ++ (bRd ++ bT) ++ X.live, c ∉ bA := fun c hc hcA => by
    have hc' := List.nodup_iff_count_le_one.1 hnd c
    have h1 := List.count_pos_iff.2 hcA
    have h3 := List.count_pos_iff.2 hc
    simp only [List.count_append] at hc' h3
    omega
  have hbM : b.Mem A.toNat ∧ b.Mem (A + 8#64).toNat := by
    simp only [Hole.Mem, Hole.stop, hA8, hAn]
    have := hbs; simp only [GenF.Layouts.E.byteSize] at this; omega
  -- a word off `b`'s two words and the frame keeps its value
  have hoff : ∀ x : Word, ¬ b.Mem x.toNat → x ≠ X.sp + 368#64 → x ≠ X.sp + 624#64 → M1.getMem x = M.getMem x :=
    fun x hx h3 h4 => get4 (fun he => hx (he ▸ hbM.1)) (fun he => hx (he ▸ hbM.2)) h3 h4
  have hlow : ∀ x : Word, x.toNat < X.env.stackLimit.toNat → x ≠ X.sp + 368#64 ∧ x ≠ X.sp + 624#64 :=
    fun x hx => ⟨ne_tn' (by omega), ne_tn' (by omega)⟩
  have agc : ∀ c ∈ lv, c ≠ b → Agree M M1 (c.addr / 8 * 8) (c.addr + c.size) := fun c hc hcb x h1 h3 => by
    have hmc := hA.1.2.2.1.mem (List.mem_append_right _ hc)
    have e2 := hA.1.2.1
    simp only [Hole.stop] at hmc
    refine hoff x (fun hx => hcb (hA.1.2.2.1.eq_of_mem (List.mem_append_right _ hc) (List.mem_append_right _ hb)
      (x := x.toNat) (by simp only [Hole.Mem, Hole.stop]; omega) hx)) (hlow x (by omega)).1 (hlow x (by omega)).2
  have hbA' : ∀ c ∈ bA, c = b := fun c hc => by rw [hbA] at hc; simpa using hc
  have hkey : ∀ o ∈ lvSlots, o < 0x380 ∧ o ≠ 0x170 := by decide
  obtain ⟨hV', h0e8, hlG', hlGc', hlD', hT'⟩ := lvParts_keepG3 (own := bA) (r' := r) hlo hae hP hA
    (fun c hc => hperm.mem_iff.2 (((List.sublist_append_left _ (bRd ++ bT)).append_right X.live).subset hc))
    (fun c hc => hbl c (by simp [hc]))
    (fun c hc => hdis c (((List.sublist_append_left _ (bRd ++ bT)).append_right X.live).subset hc)) hVF hLc hTr
    (fun x hs ho => hoff x (ho b (by simp [hbA])) (fun he => hs (he ▸ StepW.stack hS368.1 hS368.2))
      (fun he => hs (he ▸ StepW.stack hS624.1 hS624.2)))
    (fun o ho h1 h3 h4 => hsl o (hkey o ho).1 (hkey o ho).2 h4) h2
    (by simp only [hM1, MachineState.code_setMem])

  have hlowA : ∀ x : Word, x.toNat < A.toNat → M1.getMem x = M.getMem x := fun x hx =>
    get4 (ne_tn' (by omega)) (ne_tn' (by omega)) (hlow x (by omega)).1 (hlow x (by omega)).2
  have hA1 : M1.getMem A = (Model.limbs alpha).1 := by
    rw [hM1, MachineState.getMem_setMem_ne (hlow A (by omega)).2, MachineState.getMem_setMem_ne (hlow A (by omega)).1,
      MachineState.getMem_setMem_ne (ne_tn' (by omega)), MachineState.getMem_setMem_eq]
  have hA2 : M1.getMem (A + 8#64) = (Model.limbs alpha).2 := by
    rw [hM1, MachineState.getMem_setMem_ne (hlow _ (by omega)).2, MachineState.getMem_setMem_ne (hlow _ (by omega)).1,
      MachineState.getMem_setMem_eq]
  have e624 : X.at_ 0x260 + BitVec.ofNat 64 GenF.Layouts.Vec.len = X.sp + 624#64 := by rw [X.at_add]; rfl
  have hEVn : EVecAtH M1 (X.at_ 0x260) ((al ++ [alpha]).map Model.limbs) bA := by
    rw [List.map_append, List.map_singleton]
    refine pvec_push (C := collectCap (al.length + 1)) hEV' hlAc (by simp; omega) (by omega)
      (by rw [X.at_add]; exact hsl _ (by decide) (by decide) (by decide))
      (by rw [X.at_add]; exact hsl _ (by decide) (by decide) (by decide))
      (by rw [e624, hM1, MachineState.getMem_setMem_eq, BitVec.ofNat_add_ofNat]; simp) (fun k hk he => ?_) ?_
    · rw [e616] at he ⊢
      simp only [List.length_map] at hk
      simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize] at he ⊢
      have t1 : (P + BitVec.ofNat 64 (16 * k)).toNat = P.toNat + 16 * k := toNat_add_ofNat (by omega)
      rw [hlowA _ (by rw [toNat_add_ofNat (by rw [t1]; omega), t1]; omega),
        hlowA _ (by rw [toNat_add_ofNat (by rw [t1]; omega), t1]; omega)]
      exact he
    · rw [e616]
      simp only [List.length_map, EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1]
      refine ⟨?_, hA2⟩
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hA1
  have hA1' : AllocAt X.env.alloc M1 g lv := by
    have hss := X.env.stat_le_stack
    refine Auto.allocAt_setMem (Auto.allocAt_setMem (Auto.allocAt_setMem (Auto.allocAt_setMem hA
      (Auto.keepA_live hA.1 (by omega) hb hbM.1)) (Auto.keepA_live hA.1 (by omega) hb hbM.2))
      (Auto.keepA_out hA.1 ⟨Or.inr (by omega), Or.inr (by omega)⟩))
      (Auto.keepA_out hA.1 ⟨Or.inr (by omega), Or.inr (by omega)⟩)

  have hbA0 : b ∈ bA := by rw [hbA]; exact List.mem_singleton_self _
  have agm : ∀ c ∈ bRd ++ bT, Agree M M1 (c.addr / 8 * 8) (c.addr + c.size) := fun c hc =>
    agc c (hbl c (List.mem_append_right _ hc))
      fun e => hdis c (List.mem_append_left _ (List.mem_append_right _ hc)) (e ▸ hbA0)
  have hlen : M.getMem (X.sp + 672#64) = BitVec.ofNat 64 j := by
    obtain ⟨-, -, -, -, -, -, hl3, -⟩ := hRd.1
    rw [← hrl, ← hl3, X.at_add]; rfl
  obtain ⟨⟨q0l, q0h⟩, ⟨q1l, q1h⟩, ⟨q2l, q2h⟩⟩ := hB
  refine ⟨hj, htl, ⟨bRd, bT, ⟨hOk, fun g hg => (hGF g hg).mono (by simp), bV, bS, bR, bF, bA, bG, hV',
      ⟨h0e8, hEVn, ?_, hlG', hlGc', hlD'⟩, ⟨g, lv, hA1', hperm, hfr,
        by simp only [List.length_append, List.length_singleton, Nat.add_zero]; exact hhi'⟩, hT'⟩,
      RdAt.agree hRd (hsl _ (by decide) (by decide) (by decide)) (hsl _ (by decide) (by decide) (by decide))
        (hsl _ (by decide) (by decide) (by decide)) fun c hc => agm c (List.mem_append_left _ hc), ?_⟩,
    hrl, rf_keep hRF fun o ho => ?_, ⟨(hsl _ (by decide) (by decide) (by decide)).trans hu.1,
      (hsl _ (by decide) (by decide) (by decide)).trans hu.2⟩, (hsl _ (by decide) (by decide) (by decide)).trans b190,
    (hsl _ (by decide) (by decide) (by decide)).trans h1b8, ?_, hal, hgl, hRs, hPRs, ⟨h24, h27⟩,
    h23, h22.trans hlen, ?_, ⟨⟨h9.trans k0l, h18.trans k0h⟩, ⟨h21.trans k1l, h26.trans k1h⟩,
      ⟨h20.trans k2l, h19.trans k2h⟩⟩,
    ⟨⟨(hsl _ (by decide) (by decide) (by decide)).trans q0l, (hsl _ (by decide) (by decide) (by decide)).trans q0h⟩,
      ⟨(hsl _ (by decide) (by decide) (by decide)).trans q1l, (hsl _ (by decide) (by decide) (by decide)).trans q1h⟩,
      ⟨(hsl _ (by decide) (by decide) (by decide)).trans q2l, (hsl _ (by decide) (by decide) (by decide)).trans q2h⟩⟩⟩
  · rw [X.at_add, hsl _ (by decide) (by decide) (by decide), ← X.at_add, hlAc]
    simp
  · refine SlotsVecH.agree hVt (by decide) (hsl _ (by decide) (by decide) (by decide))
      (hsl _ (by decide) (by decide) (by decide)) (fun o h => by cases h)
      (fun c hc => agm c (List.mem_append_right _ hc)) fun p x hp ha he => ?_
    simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize] at he hp ha ⊢
    exact ⟨(agree_word ha (k := 0) (by omega) (by omega) (by omega)).trans he.1,
      (agree_word ha (k := 8) (by omega) (by omega) (by omega)).trans he.2⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl <;> exact hsl _ (by decide) (by decide) (by decide)
  · show M1.getMem (X.sp + 368#64) = _
    have e1 := Ctx.at_toNat hlo hhi (o := 368) (by decide)
    have e3 := Ctx.at_toNat hlo hhi (o := 624) (by decide)
    unfold Ctx.at_ at e1 e3
    rw [hM1, MachineState.getMem_setMem_ne (ne_tn' (by omega)), MachineState.getMem_setMem_eq,
      BitVec.ofNat_add_ofNat]
  · rw [h8]
    exact hVF.2.1.2.2

set_option rv_sym.heap true in
/-- **`alpha` pushed** (labels 546 to 557): to `N558`; the grow of `rounds` (590) is refuted by `j < f`. -/
theorem a6_r1 (X : Ctx) Q ret top rest cfg sc ℓ s j c al rs table alpha beta (hH : Hyp env p i L n need X Q ret top)
    (t' : Model.TState)
    (k : ∀ r M, N558 X cfg sc ℓ s j c al rs table alpha beta t' r M → AtV p i Q ret top rest 1116 r M)
    (r : Reg → Word) (M : MachineState) (hC : C3cAt X cfg sc ℓ s j c al rs table alpha beta t' r M) :
    AtV p i Q ret top rest 1092 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hC' := hC
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨hA8, hAlo, hAhi, hA8'⟩ := a6_A hwf.2.2.2.2.1 hwf.2.2.2.2.2.2.1 hC
  obtain ⟨⟨hj, -, ⟨bRd, bT, hLv, hRd, -⟩, hrl, -⟩, ⟨a24, a27⟩, b23, -, h8, -⟩ := hC
  have hFr := hLv.2.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1.1
  have hp := F.hp
  have hL := F.hL
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := hW.after hcode
  have hlen : M.getMem (X.sp + 672#64) = BitVec.ofNat 64 j := by
    obtain ⟨-, -, -, -, -, -, hl3, -⟩ := hRd.1
    rw [← hrl, ← hl3, X.at_add]; rfl
  have hcap : M.getMem (X.sp + 656#64) = BitVec.ofNat 64 (foldOf cfg ℓ) := hRd.2
  have hfo := foldOf_mem hLv.1
  have hR := And.intro h2 (And.intro a24 (And.intro a27 (And.intro b23 h8)))
  clear hLv hRd
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1116, 1180] with [hL]
  · exfalso
    rw [hlen, hcap] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  · apply k
    refine n558_of hlo hhi2 F.hae hP hwf.2.2.2.2.2.2.1 hwf.1 hwf.2.2.1 hC' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact Tactic.rf_get_x2 ..
    · exact Tactic.rf_get_x24 ..
    · exact Tactic.rf_get_x27 ..
    · exact Tactic.rf_get_x23 ..
    · exact Tactic.rf_get_x22 ..
    · exact Tactic.rf_get_x8 ..
    · exact Tactic.rf_get_x9 ..
    · exact Tactic.rf_get_x18 ..
    · exact Tactic.rf_get_x21 ..
    · exact Tactic.rf_get_x26 ..
    · exact Tactic.rf_get_x20 ..
    · exact Tactic.rf_get_x19 ..

/-- **Round `j`'s slot in `rounds`' buffer** after `alpha`'s push: 8-aligned, inside the heap. -/
theorem a6_B {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {j : Nat}
    {c : E} {al : List E} {rs : List FoldRound} {table : List E} {alpha beta : E} {t' : Model.TState}
    {r : Reg → Word} {M : MachineState} (hb0 : 268435456 ≤ X.env.alloc.bottom)
    (hT0 : X.env.alloc.top ≤ 2013265920) (hN : N558 X cfg sc ℓ s j c al rs table alpha beta t' r M) :
    (M.getMem (X.sp + 664#64) + BitVec.ofNat 64 j <<< 5).toNat % 8 = 0 ∧
      0x10000000 ≤ (M.getMem (X.sp + 664#64) + BitVec.ofNat 64 j <<< 5).toNat ∧
      (M.getMem (X.sp + 664#64) + BitVec.ofNat 64 j <<< 5).toNat + 32 ≤ 0x78000000 ∧
      (M.getMem (X.sp + 664#64) + BitVec.ofNat 64 j <<< 5 + 8#64).toNat =
        (M.getMem (X.sp + 664#64) + BitVec.ofNat 64 j <<< 5).toNat + 8 ∧
      (M.getMem (X.sp + 664#64) + BitVec.ofNat 64 j <<< 5 + 16#64).toNat =
        (M.getMem (X.sp + 664#64) + BitVec.ofNat 64 j <<< 5).toNat + 16 ∧
      (M.getMem (X.sp + 664#64) + BitVec.ofNat 64 j <<< 5 + 24#64).toNat =
        (M.getMem (X.sp + 664#64) + BitVec.ofNat 64 j <<< 5).toNat + 24 := by
  obtain ⟨hj, -, ⟨bRd, bT, hLv, hRd, -⟩, hrl, -⟩ := hN
  obtain ⟨hOk, -, bV, bS, bR, bF, bA, bG, -, -, ⟨g, lv, hA, hperm, -, -⟩, -⟩ := hLv
  have hfs := foldsSum_le hOk
  have hfo := foldOf_mem hOk
  have hc0 : M.getMem (X.at_ 0x290 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (foldOf cfg ℓ) := by
    rw [X.at_add]; exact hRd.2
  obtain ⟨b, -, -, hba, hbs, hbb, hbt, hb8⟩ := push_blk hRd.1 hA
    (fun b hb => hperm.symm.subset (by simp [hb])) hc0 (by omega) (by omega) (by decide)
  have e664 : X.at_ 0x290 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = X.sp + 664#64 := by rw [X.at_add]; rfl
  rw [e664] at hba
  simp only [GenF.Layouts.FoldRound.byteSize] at hbs
  rw [shlN]
  have hAn : (M.getMem (X.sp + 664#64) + BitVec.ofNat 64 (2 ^ 5 * j)).toNat =
      (M.getMem (X.sp + 664#64)).toNat + 32 * j := toNat_add_ofNat (by omega)
  subst hrl
  refine ⟨by rw [hAn]; omega, by rw [hAn]; omega, by rw [hAn]; omega, ?_, ?_, ?_⟩
  · rw [toNat_add_ofNat (k := 8) (by rw [hAn]; omega), hAn]
  · rw [toNat_add_ofNat (k := 16) (by rw [hAn]; omega), hAn]
  · rw [toNat_add_ofNat (k := 24) (by rw [hAn]; omega), hAn]

theorem get7 {M : MachineState} {a1 a2 a3 a4 a5 a6 a7 x v1 v2 v3 v4 v5 v6 v7 : Word} (h1 : x ≠ a1) (h2 : x ≠ a2)
    (h3 : x ≠ a3) (h4 : x ≠ a4) (h5 : x ≠ a5) (h6 : x ≠ a6) (h7 : x ≠ a7) :
    (((((((M.setMem a1 v1).setMem a2 v2).setMem a3 v3).setMem a4 v4).setMem a5 v5).setMem a6 v6).setMem a7 v7).getMem
      x = M.getMem x := by
  rw [MachineState.getMem_setMem_ne h7, MachineState.getMem_setMem_ne h6, MachineState.getMem_setMem_ne h5,
    MachineState.getMem_setMem_ne h4, MachineState.getMem_setMem_ne h3, MachineState.getMem_setMem_ne h2,
    MachineState.getMem_setMem_ne h1]

/-- A step's write set over `lv` without `b` is within `lv`'s from a higher stack top, or inside `b`. -/
theorem stepW_erase {env : EnvH} {lv : List Hole} {b : Hole} {sp sp' a : Word} (h : StepW env (lv.erase b) sp a)
    (hsp : sp.toNat ≤ sp'.toNat) : StepW env lv sp' a ∨ b.Mem a.toNat := by
  by_cases hb : b.Mem a.toNat
  · exact .inr hb
  refine .inl ?_
  rcases h with h | h | h | ⟨h1, h2, hp⟩
  · exact .inl ⟨h.1, by omega⟩
  · exact h.elim
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨c, hc, _, hm⟩ => hp ⟨c,
    (List.mem_erase_of_ne (fun e => hb (by rw [← e]; exact hm))).2 hc,
      by simp, hm⟩⟩))

/-- **`N220` after the round's record and the table's free** (labels 558 to 585). -/
theorem n220_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {j : Nat}
    {c : E} {al : List E} {rs : List FoldRound} {table : List E} {alpha beta : E} {t' : Model.TState}
    {r r2 : Reg → Word} {M M1 m1 : MachineState} {bV bS bR bF bA bG bRd : List Hole} {b : Hole} {lv : List Hole}
    {g g' : LHeap} {w : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hT0 : X.env.alloc.top ≤ 2013265920) (hS0 : 2684354560 ≤ X.env.stackLimit.toNat)
    (hH0 : 2684354560 ≤ X.env.alloc.heap)
    (hj : j < foldOf cfg ℓ) (hOk : LvOk X cfg ℓ) (hGF : ∀ g ∈ s.glued, GluedFits X cfg ℓ (al ++ [alpha]) g)
    (hVF : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ (al ++ [alpha]) s.glued s.currentRoot bA bG)
    (hA : AllocAt X.env.alloc M g lv) (hperm : lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ [b]) ++ X.live))
    (hfr : ∀ c ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ [b]), c ∉ X.live)
    (hhi' : g.list.hi ≤ X.τ + (roundP X cfg ℓ (j + 1) + grownP ((al ++ [alpha]).length + 0) s.glued.length))
    (hTr : Tr X M t') (hRd : RdAt X M (foldOf cfg ℓ) rs bRd) (hrl : rs.length = j) (hRF : RF X cfg ℓ M)
    (hu0 : ESl X M 0x1e0 0x1e8 (table.getD 0 0)) (h190 : M.getMem (X.at_ 0x190) = (Model.limbs beta).1)
    (h1b8 : M.getMem (X.at_ 0x1b8) = BitVec.ofNat 64 (foldOf cfg ℓ - j))
    (h170 : M.getMem (X.at_ 0x170) = BitVec.ofNat 64 (al.length + 1)) (hal : al.length = aBefore cfg ℓ + j)
    (hgl : s.glued.length = 2 * ℓ)
    (hRs : Rest X (roundsRestOf X cfg sc ℓ s (j + 1) (roundClaim c table alpha beta) (al ++ [alpha])
      (rs ++ [⟨alpha, beta⟩])) t')
    (hPRs : PRest X (roundsFailOf X cfg sc ℓ s (j + 1) (roundClaim c table alpha beta) (al ++ [alpha])
      (rs ++ [⟨alpha, beta⟩])) t')
    (hK : KaraAt X r M alpha (innerOf c table alpha beta) (.rg .x9, .rg .x18) (.rg .x21, .rg .x26) (.rg .x20, .rg .x19))
    (hBt : BetaC0At X r M table beta)
    (hM1 : M1 = (((((((M.setMem (X.sp + 376#64) (M.getMem (X.sp + 664#64))).setMem
      (M.getMem (X.sp + 664#64) + BitVec.ofNat 64 j <<< 5) (Model.limbs alpha).1).setMem
      (M.getMem (X.sp + 664#64) + BitVec.ofNat 64 j <<< 5 + 8#64) (Model.limbs alpha).2).setMem
      (M.getMem (X.sp + 664#64) + BitVec.ofNat 64 j <<< 5 + 16#64) (M.getMem (X.sp + 400#64))).setMem
      (M.getMem (X.sp + 664#64) + BitVec.ofNat 64 j <<< 5 + 24#64) (Model.limbs beta).2).setMem
      (X.sp + 472#64) (BitVec.ofNat 64 j + 1#64)).setMem (X.sp + 672#64) (BitVec.ofNat 64 j + 1#64)))
    (hk : ∀ a, ¬ StepW X.env (lv.erase b) X.sp a → m1.getMem a = M1.getMem a)
    (hA2 : AllocAt X.env.alloc (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w) g' (lv.erase b))
    (hc : m1.code = M1.code)
    (h2 : r2 .x2 = X.sp) (h23 : r2 .x23 = BitVec.ofNat 64 X.env.alloc.heap)
    (h24 : r2 .x24 = 0xffffffffffffffff#64) (h25 : r2 .x25 = M.getMem (X.sp + 256#64))
    (h27 : r2 .x27 = M.getMem (X.sp + 440#64))
    (h9 : r2 .x9 = r .x9) (h18 : r2 .x18 = r .x18) (h21 : r2 .x21 = r .x21) (h26 : r2 .x26 = r .x26)
    (h20 : r2 .x20 = r .x20) (h19 : r2 .x19 = r .x19) :
    N220 X cfg sc ℓ s j c al rs table alpha beta t' r2 (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w) := by
  set M2 := m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w with hM2
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hl := X.env.layout
  have hss := X.env.stat_le_stack
  have hsl := X.env.stackLimit.isLt
  have hs0 : 0 < X.env.alloc.statSize := by rw [hae]; decide
  have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hfs := foldsSum_le hOk
  have hfo := foldOf_mem hOk
  have hnd := hperm.nodup_iff.1 (canon_nodup hA.1.2.2.1)
  have hdis : ∀ c ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ X.live, c ∉ bRd ++ [b] := fun c hc hco => by
    have hc' := List.nodup_iff_count_le_one.1 hnd c
    have h1 := List.count_pos_iff.2 hco
    have h3 := List.count_pos_iff.2 hc
    simp only [List.count_append] at hc' h1 h3
    omega
  have hbR : b ∉ bRd := fun h => by
    have hc' := List.nodup_iff_count_le_one.1 hnd b
    have h1 := List.count_pos_iff.2 h
    simp only [List.count_append, List.count_singleton_self] at hc'
    omega
  have hbl : ∀ c ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ [b]), c ∈ lv := fun c hc =>
    hperm.mem_iff.2 (List.mem_append_left _ hc)
  have hlv : ∀ c ∈ X.live, c ∈ lv := fun c hc => hperm.mem_iff.2 (List.mem_append_right _ hc)
  -- the rounds' block and round `j`'s four words in it
  have hc0 : M.getMem (X.at_ 0x290 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (foldOf cfg ℓ) := by
    rw [X.at_add]; exact hRd.2
  obtain ⟨br, hbRd, hbr, hbra, hbrs, hbrb, hbrt, hbr8⟩ := push_blk hRd.1 hA
    (fun c hc => hbl c (by simp [hc])) hc0 (by omega) (by omega) (by decide)
  have e664 : X.at_ 0x290 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = X.sp + 664#64 := by rw [X.at_add]; rfl
  rw [e664] at hbra
  simp only [GenF.Layouts.FoldRound.byteSize] at hbrs
  set P := M.getMem (X.sp + 664#64) with hP0
  have hAe : P + BitVec.ofNat 64 j <<< 5 = P + BitVec.ofNat 64 (32 * j) := by rw [shlN]; rfl
  rw [hAe] at hM1
  set A := P + BitVec.ofNat 64 (32 * j) with hA0
  have hAn : A.toNat = P.toNat + 32 * j := toNat_add_ofNat (by omega)
  have hA8 : (A + 8#64).toNat = P.toNat + 32 * j + 8 := by rw [toNat_add_ofNat (k := 8) (by omega), hAn]
  have hA16 : (A + 16#64).toNat = P.toNat + 32 * j + 16 := by rw [toNat_add_ofNat (k := 16) (by omega), hAn]
  have hA24 : (A + 24#64).toNat = P.toNat + 32 * j + 24 := by rw [toNat_add_ofNat (k := 24) (by omega), hAn]
  have hbrM : ∀ x : Word,
      P.toNat ≤ x.toNat → x.toNat < P.toNat + 32 * foldOf cfg ℓ → br.Mem x.toNat := fun x h1 h3 => by
    simp only [Hole.Mem, Hole.stop]; omega
  have hcs : ∀ o, o < 0x380 → (X.at_ o).toNat = (X.regs .x2).toNat - 0x380 + o := fun o ho => by
    have e := Ctx.at_toNat hlo hhi ho
    unfold Ctx.at_ at e ⊢; omega
  have hlowS : ∀ x : Word, x.toNat < X.env.stackLimit.toNat → ∀ o, o < 0x380 → x ≠ X.at_ o := fun x hx o ho =>
    ne_tn' (by rw [hcs o ho]; omega)
  have hsS : ∀ o o', o < 0x380 → o' < 0x380 → o ≠ o' → X.at_ o ≠ X.at_ o' := fun o o' ho ho' hne =>
    ne_tn' (by rw [hcs o ho, hcs o' ho']; omega)
  -- `M1` off the seven stores
  have hM1o : ∀ x : Word, x ≠ X.at_ 0x178 → x ≠ X.at_ 0x1d8 → x ≠ X.at_ 0x2a0 → x ≠ A → x ≠ A + 8#64 →
      x ≠ A + 16#64 → x ≠ A + 24#64 → M1.getMem x = M.getMem x := fun x t1 t2 t3 t4 t5 t6 t7 => by
    rw [hM1]; exact get7 t1 t4 t5 t6 t7 t2 t3
  have hsl1 : ∀ o, o < 0x380 → o ≠ 0x178 → o ≠ 0x1d8 → o ≠ 0x2a0 → M1.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho n1 n2 n3 => hM1o _ (hsS _ _ ho (by decide) n1) (hsS _ _ ho (by decide) n2) (hsS _ _ ho (by decide) n3)
      (ne_tn' (by rw [hcs o ho, hAn]; omega)) (ne_tn' (by rw [hcs o ho, hA8]; omega))
      (ne_tn' (by rw [hcs o ho, hA16]; omega)) (ne_tn' (by rw [hcs o ho, hA24]; omega))
  -- `M2` over `M1`: the call's frame and the static's word
  have hheapW : StepW X.env lv (X.regs .x2) (BitVec.ofNat 64 X.env.alloc.heap) :=
    StepW.static (by rw [hAd]) (by rw [hAd]; omega)
  have hM21 : ∀ x : Word, ¬ StepW X.env lv (X.regs .x2) x → ¬ b.Mem x.toNat → M2.getMem x = M1.getMem x :=
    fun x hx hb => by
      rw [hM2, MachineState.getMem_setMem_ne (fun e => hx (by rw [e]; exact hheapW))]
      exact hk x fun h => (stepW_erase h (by omega)).elim hx hb
  have hsl2 : ∀ o, o < 0x380 → M2.getMem (X.at_ o) = M1.getMem (X.at_ o) := fun o ho => by
    rw [hM2, MachineState.getMem_setMem_ne (ne_tn' (by rw [hcs o ho, hAd]; omega))]
    exact hk _ (slot_nW hlo hhi ho)
  have hsl : ∀ o, o < 0x380 → o ≠ 0x178 → o ≠ 0x1d8 → o ≠ 0x2a0 → M2.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho n1 n2 n3 => (hsl2 o ho).trans (hsl1 o ho n1 n2 n3)
  have hbrb : br ≠ b := fun e => hbR (e ▸ hbRd ▸ List.mem_singleton_self _)
  -- a word of the rounds' block keeps `M1`'s
  have hbr21 : ∀ x : Word, br.Mem x.toNat → M2.getMem x = M1.getMem x := fun x hx => hM21 x
    (nW_of hA hlo' (.inr (.inl ⟨br, hbr, hx⟩))) fun hb => hbrb (hA.1.2.2.1.eq_of_mem (List.mem_append_right _ hbr)
      (List.mem_append_right _ (hbl b (by simp))) hx hb)
  have hown : ∀ c ∈ bRd ++ [b], c ∈ lv := fun c hc => hbl c (List.mem_append_right _ hc)
  have hkM : ∀ x, ¬ StepW X.env lv (X.regs .x2) x → (∀ c ∈ bRd ++ [b], ¬ c.Mem x.toNat) →
      M2.getMem x = M.getMem x := fun x hx ho => by
    have hS : ∀ o, o + 8 ≤ 0x380 → x ≠ X.at_ o := fun o ho' he => hx (he ▸ StepW.stack (at_stack hlo hhi ho').1
      (at_stack hlo hhi ho').2)
    have hnb : ∀ y : Word, br.Mem y.toNat → x ≠ y := fun y hy he => ho br (by simp [hbRd]) (he ▸ hy)
    rw [hM21 x hx (ho b (by simp)), hM1o x (hS _ (by decide)) (hS _ (by decide)) (hS _ (by decide))
      (hnb _ (hbrM _ (by omega) (by omega))) (hnb _ (hbrM _ (by omega) (by omega)))
      (hnb _ (hbrM _ (by omega) (by omega))) (hnb _ (hbrM _ (by omega) (by omega)))]
  have hdis' : ∀ c ∈ bV ++ bS ++ bR ++ bF ++ bG ++ X.live, c ∉ bRd ++ [b] := fun c hc => hdis c (by
    simp only [List.mem_append] at hc ⊢
    rcases hc with ((((h | h) | h) | h) | h) | h <;> simp only [h, true_or, or_true])
  have hkey : ∀ o ∈ lvSlots, o < 0x380 ∧ o ≠ 0x178 ∧ o ≠ 0x1d8 ∧ o ≠ 0x2a0 := by decide
  have hc2 : M2.code = M.code := by simp only [hM2, MachineState.code_setMem, hc, hM1]
  obtain ⟨hV', h0e8, hlG', hlGc', hlD', hT'⟩ := lvParts_keepG3 (own := bRd ++ [b]) (r' := r2) hlo hae hP hA
    (fun c hc => by
      rcases List.mem_append.1 hc with hc | hc
      · exact hbl c (List.mem_append_left _ hc)
      · exact hlv c hc) hown hdis' hVF hLc hTr hkM
    (fun o ho _ _ _ => hsl o (hkey o ho).1 (hkey o ho).2.1 (hkey o ho).2.2.1 (hkey o ho).2.2.2) h2 hc2
  have ag : ∀ c ∈ bA, Agree M M2 (c.addr / 8 * 8) (c.addr + c.size) := fun c hc x t1 t3 => by
    have hcl : c ∈ lv := hbl c (by simp [hc])
    have h8 := (hA.1.2.2.1.block c hcl).2.1
    have hm : c.Mem x.toNat := by simp only [Hole.Mem, Hole.stop]; omega
    exact hkM x (nW_of hA hlo' (.inr (.inl ⟨c, hcl, hm⟩)))
      (not_own hA hown hcl (hdis c (by simp [hc])) hm)
  obtain ⟨-, hEV, hlAc, -⟩ := hLc
  have hd : ∀ k, 0x260 + k ∈ [0x260, 0x268, 0x270] →
      M2.getMem (X.at_ 0x260 + BitVec.ofNat 64 k) = M.getMem (X.at_ 0x260 + BitVec.ofNat 64 k) := fun k hk => by
    rw [X.at_add]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with h | h | h <;> rw [h] <;> exact hsl _ (by decide) (by decide) (by decide) (by decide)
  have hEV' := EVecAtH.agree hEV (hd _ (by decide)) (hd _ (by decide)) (hd _ (by decide)) ag
  -- the rounds' words below round `j`'s keep `M`'s
  have hlowA : ∀ x : Word, P.toNat ≤ x.toNat → x.toNat < A.toNat → M2.getMem x = M.getMem x := fun x t1 t3 => by
    rw [hbr21 x (hbrM x t1 (by omega))]
    exact hM1o x (hlowS x (by omega) _ (by decide)) (hlowS x (by omega) _ (by decide))
      (hlowS x (by omega) _ (by decide)) (ne_tn' (by omega)) (ne_tn' (by omega)) (ne_tn' (by omega))
      (ne_tn' (by omega))
  have ea : ∀ a b : Nat, A + BitVec.ofNat 64 a + BitVec.ofNat 64 b = A + BitVec.ofNat 64 (a + b) := fun a b => by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have hAS : ∀ y : Word, P.toNat ≤ y.toNat → y.toNat < P.toNat + 32 * foldOf cfg ℓ → ∀ o, o < 0x380 →
      y ≠ X.sp + BitVec.ofNat 64 o := fun y t1 t3 o ho => hlowS y (by omega) o ho
  have r0 : M2.getMem A = (Model.limbs alpha).1 := by
    rw [hbr21 A (hbrM A (by omega) (by omega)), hM1,
      MachineState.getMem_setMem_ne (hAS A (by omega) (by omega) 0x2a0 (by decide)),
      MachineState.getMem_setMem_ne (hAS A (by omega) (by omega) 0x1d8 (by decide)),
      MachineState.getMem_setMem_ne (ne_tn' (by omega)), MachineState.getMem_setMem_ne (ne_tn' (by omega)),
      MachineState.getMem_setMem_ne (ne_tn' (by omega)), MachineState.getMem_setMem_eq]
  have r8 : M2.getMem (A + 8#64) = (Model.limbs alpha).2 := by
    rw [hbr21 (A + 8#64) (hbrM (A + 8#64) (by omega) (by omega)), hM1,
      MachineState.getMem_setMem_ne (hAS (A + 8#64) (by omega) (by omega) 0x2a0 (by decide)),
      MachineState.getMem_setMem_ne (hAS (A + 8#64) (by omega) (by omega) 0x1d8 (by decide)),
      MachineState.getMem_setMem_ne (ne_tn' (by omega)), MachineState.getMem_setMem_ne (ne_tn' (by omega)),
      MachineState.getMem_setMem_eq]
  have r16 : M2.getMem (A + 16#64) = (Model.limbs beta).1 := by
    rw [hbr21 (A + 16#64) (hbrM (A + 16#64) (by omega) (by omega)), hM1,
      MachineState.getMem_setMem_ne (hAS (A + 16#64) (by omega) (by omega) 0x2a0 (by decide)),
      MachineState.getMem_setMem_ne (hAS (A + 16#64) (by omega) (by omega) 0x1d8 (by decide)),
      MachineState.getMem_setMem_ne (ne_tn' (by omega)), MachineState.getMem_setMem_eq]
    exact h190
  have r24 : M2.getMem (A + 24#64) = (Model.limbs beta).2 := by
    rw [hbr21 (A + 24#64) (hbrM (A + 24#64) (by omega) (by omega)), hM1,
      MachineState.getMem_setMem_ne (hAS (A + 24#64) (by omega) (by omega) 0x2a0 (by decide)),
      MachineState.getMem_setMem_ne (hAS (A + 24#64) (by omega) (by omega) 0x1d8 (by decide)),
      MachineState.getMem_setMem_eq]
  have e672 : X.at_ 0x290 + BitVec.ofNat 64 GenF.Layouts.Vec.len = X.at_ 0x2a0 := by rw [X.at_add]; rfl
  have hRd' : RdAt X M2 (foldOf cfg ℓ) (rs ++ [⟨alpha, beta⟩]) bRd := by
    refine ⟨pvec_push hRd.1 hc0 (by omega) (by omega)
      (by rw [X.at_add]; exact hsl _ (by decide) (by decide) (by decide) (by decide))
      (by rw [X.at_add]; exact hsl _ (by decide) (by decide) (by decide) (by decide)) ?_ (fun k hk he => ?_) ?_,
      (hsl _ (by decide) (by decide) (by decide) (by decide)).trans hRd.2⟩
    · rw [e672, hsl2 _ (by decide)]
      show M1.getMem (X.sp + 672#64) = _
      rw [hM1, MachineState.getMem_setMem_eq, BitVec.ofNat_add_ofNat, hrl]
    · rw [e664] at he ⊢
      simp only [FoldRoundAtH, EAtH, GenF.Layouts.FoldRound.alpha, GenF.Layouts.FoldRound.beta, GenF.Layouts.E.c0,
        GenF.Layouts.E.c1, GenF.Layouts.FoldRound.byteSize] at he ⊢
      have t : ∀ a b : Nat, a + b ≤ 24 → (P + BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 a + BitVec.ofNat 64 b).toNat =
          P.toNat + 32 * k + a + b := fun a b hab => by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hlowA _ (by rw [t _ _ (by omega)]; omega) (by rw [t _ _ (by omega)]; omega),
        hlowA _ (by rw [t _ _ (by omega)]; omega) (by rw [t _ _ (by omega)]; omega),
        hlowA _ (by rw [t _ _ (by omega)]; omega) (by rw [t _ _ (by omega)]; omega),
        hlowA _ (by rw [t _ _ (by omega)]; omega) (by rw [t _ _ (by omega)]; omega)]
      exact he
    · rw [e664, hrl]
      simp only [FoldRoundAtH, EAtH, GenF.Layouts.FoldRound.alpha, GenF.Layouts.FoldRound.beta, GenF.Layouts.E.c0,
        GenF.Layouts.E.c1, GenF.Layouts.FoldRound.byteSize]
      rw [ea, ea, ea, ea]
      simp only [Nat.add_zero, Nat.zero_add, Nat.reduceAdd, BitVec.add_zero]
      exact ⟨⟨r0, r8⟩, r16, r24⟩
  -- the allocator without the table's block
  have hpe : (lv.erase b).Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ bRd ++ X.live) := by
    have h3 : (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ [b]) ++ X.live).Perm
        (b :: (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ bRd ++ X.live)) := by
      simpa only [List.append_assoc, List.singleton_append] using
        (List.perm_middle (l₁ := bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ bRd) (a := b) (l₂ := X.live))
    have h4 := h3.erase b
    rw [List.erase_cons_head] at h4
    exact (hperm.erase b).trans h4
  have hbt : X.env.alloc.bottom ≤ X.env.alloc.top := by rw [hae]; decide
  have hhi2 : g'.list.hi ≤ g.list.hi := by
    have e1 := hA.1.1
    have e2 := hA.1.2.1
    have e3 := hA2.1.1
    have e4 := hA2.1.2.1
    have := GhostOk.bottom_le_hi hA.1 hbt
    have := hA.1.2.2.1.hi_le_top
    exact hA2.1.2.2.1.hi_le (by omega) (by omega) fun c hc => hA.1.2.2.1.stop_le_hi (List.mem_of_mem_erase hc)
  obtain ⟨⟨k0l, k0h⟩, ⟨k1l, k1h⟩, ⟨k2l, k2h⟩⟩ := hK
  obtain ⟨⟨q0l, q0h⟩, ⟨q1l, q1h⟩, ⟨q2l, q2h⟩⟩ := hBt
  have hs : ∀ o, o < 0x380 → o ≠ 0x178 → o ≠ 0x1d8 → o ≠ 0x2a0 → M2.getMem (X.at_ o) = M.getMem (X.at_ o) := hsl
  refine ⟨hj, ⟨bRd, ⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hV',
      ⟨h0e8, hEV', ?_, hlG', hlGc', hlD'⟩, ⟨g', lv.erase b, hA2, hpe, fun c hc => hfr c ?_, by omega⟩, hT'⟩, hRd'⟩,
    hrl, rf_keep hRF fun o ho => ?_, ⟨h23, h24, h25.trans hVF.2.1.2.1⟩, h27.trans h1b8, ?_,
    (hs _ (by decide) (by decide) (by decide) (by decide)).trans h170, ?_, hal, hgl,
    ⟨(hs _ (by decide) (by decide) (by decide) (by decide)).trans hu0.1,
      (hs _ (by decide) (by decide) (by decide) (by decide)).trans hu0.2⟩,
    ⟨⟨h9.trans k0l, h18.trans k0h⟩, ⟨h21.trans k1l, h26.trans k1h⟩, ⟨h20.trans k2l, h19.trans k2h⟩⟩,
    ⟨⟨(hs _ (by decide) (by decide) (by decide) (by decide)).trans q0l,
      (hs _ (by decide) (by decide) (by decide) (by decide)).trans q0h⟩,
      ⟨(hs _ (by decide) (by decide) (by decide) (by decide)).trans q1l,
        (hs _ (by decide) (by decide) (by decide) (by decide)).trans q1h⟩,
      ⟨(hs _ (by decide) (by decide) (by decide) (by decide)).trans q2l,
        (hs _ (by decide) (by decide) (by decide) (by decide)).trans q2h⟩⟩, hRs, hPRs⟩
  · rw [X.at_add, hs _ (by decide) (by decide) (by decide) (by decide), ← X.at_add, hlAc]
  · simp only [List.mem_append] at hc ⊢
    rcases hc with ((((((h | h) | h) | h) | h) | h) | h) <;> simp only [h, true_or, or_true]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl <;> exact hs _ (by decide) (by decide) (by decide) (by decide)
  · unfold RpAt
    rw [hsl2 _ (by decide), hs _ (by decide) (by decide) (by decide) (by decide)]
    show M1.getMem (X.sp + 376#64) = P
    have n1 : X.sp + 376#64 ≠ X.sp + 672#64 := hsS 0x178 0x2a0 (by decide) (by decide) (by decide)
    have n2 : X.sp + 376#64 ≠ X.sp + 472#64 := hsS 0x178 0x1d8 (by decide) (by decide) (by decide)
    rw [hM1, MachineState.getMem_setMem_ne n1, MachineState.getMem_setMem_ne n2,
      MachineState.getMem_setMem_ne (hAS (A + 24#64) (by omega) (by omega) 0x178 (by decide)).symm,
      MachineState.getMem_setMem_ne (hAS (A + 16#64) (by omega) (by omega) 0x178 (by decide)).symm,
      MachineState.getMem_setMem_ne (hAS (A + 8#64) (by omega) (by omega) 0x178 (by decide)).symm,
      MachineState.getMem_setMem_ne (hAS A (by omega) (by omega) 0x178 (by decide)).symm,
      MachineState.getMem_setMem_eq]
  · rw [hsl2 _ (by decide)]
    show M1.getMem (X.sp + 472#64) = _
    have n1 : X.sp + 472#64 ≠ X.sp + 672#64 := hsS 0x1d8 0x2a0 (by decide) (by decide) (by decide)
    rw [hM1, MachineState.getMem_setMem_ne n1, MachineState.getMem_setMem_eq, BitVec.ofNat_add_ofNat]

set_option maxHeartbeats 310000 in -- one executor run through the stores and the table's `deallocate`
set_option rv_sym.heap true in
/-- **Round `j`'s record and the table's free** (labels 558 to 585): to `N220`. -/
theorem a6_r2 (X : Ctx) Q ret top rest cfg sc ℓ s j c al rs table alpha beta (hH : Hyp env p i L n need X Q ret top)
    (t' : Model.TState)
    (k : ∀ r M, N220 X cfg sc ℓ s j c al rs table alpha beta t' r M → AtV p i Q ret top rest 440 r M)
    (r : Reg → Word) (M : MachineState) (hN : N558 X cfg sc ℓ s j c al rs table alpha beta t' r M) :
    AtV p i Q ret top rest 1116 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hN' := hN
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hae := F.hae
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨hB8, hBlo, hBhi, hB8a, hB16, hB24⟩ := a6_B hwf.2.2.2.2.1 hwf.2.2.2.2.2.2.1 hN
  obtain ⟨hj, htl, ⟨bRd, bT, hLv, hRd, hVt⟩, hrl, hRF, hu0, h190, h1b8, h170, hal, hgl, hRs, hPRs, ⟨h24, h27⟩,
    h23, h22, h8, hK, hBt⟩ := hN
  obtain ⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hVF, hLc, ⟨g, lv, hA, hperm, hfr, hhi⟩, hTr⟩ := hLv
  obtain ⟨cap, hcap, -, hlen, hcl, hpl, hbuf, -⟩ := hVt
  have hFr := hVF.1
  have hp := F.hp
  have hL := F.hL
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := hW.after hcode
  rw [htl] at hlen
  simp only [GenF.Layouts.E.byteSize] at hpl hbuf
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · omega
  have hb : b ∈ lv := hperm.symm.subset (by simp)
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
  have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    have := X.env.stat_le_stack
    have := X.env.stackLimit.isLt
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hgD := F.hD.site hae (b := b) (lv := lv) hb rfl hd' hAd
  have hc16 : (BitVec.ofNat 64 cap <<< 4).toNat = 16 * cap := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hcl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hfs := foldsSum_le hOk
  have hfo := foldOf_mem hOk
  have hc0 : M.getMem (X.at_ 0x290 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (foldOf cfg ℓ) := by
    rw [X.at_add]; exact hRd.2
  obtain ⟨br, -, hbr, hbra, hbrs, -, hbrt, -⟩ := push_blk hRd.1 hA
    (fun c hc => hperm.symm.subset (by simp [hc])) hc0 (by omega) (by omega) (by decide)
  have e664 : X.at_ 0x290 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = X.sp + 664#64 := by rw [X.at_add]; rfl
  rw [e664] at hbra
  simp only [GenF.Layouts.FoldRound.byteSize] at hbrs
  have hAn : (M.getMem (X.sp + 664#64) + BitVec.ofNat 64 j <<< 5).toNat =
      (M.getMem (X.sp + 664#64)).toNat + 32 * j := by
    rw [shlN]; exact toNat_add_ofNat (by omega)
  have hl := X.env.layout
  have hss := X.env.stat_le_stack
  have hkA : ∀ x : Word, (M.getMem (X.sp + 664#64)).toNat + 32 * j ≤ x.toNat →
      x.toNat < (M.getMem (X.sp + 664#64)).toNat + 32 * j + 32 → Auto.KeepA X.env g x := fun x t1 t3 =>
    Auto.keepA_live hA.1 (.inl (by omega)) hbr (by simp only [Hole.Mem, Hole.stop]; omega)
  have hkS : ∀ o, o + 8 ≤ 0x380 → Auto.KeepA X.env g (X.sp + BitVec.ofNat 64 o) := fun o ho => by
    have := at_stack hlo hhi2 ho
    exact Auto.keepA_out hA.1 ⟨Or.inr (by omega), Or.inr (by omega)⟩
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR := And.intro h2 (And.intro h22 (And.intro h24 (And.intro h27 (And.intro h23 h8))))
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [440] with [hL] using [hgD]
  · exfalso
    rw [show X.sp + 448#64 = X.at_ 448 from rfl, hcap] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl] at this
    simp at this
    omega
  · have k0 := hkA (M.getMem (X.sp + 664#64) + BitVec.ofNat 64 j <<< 5) (by omega) (by omega)
    have k1 := hkA (M.getMem (X.sp + 664#64) + BitVec.ofNat 64 j <<< 5 + 8#64) (by omega) (by omega)
    have k2 := hkA (M.getMem (X.sp + 664#64) + BitVec.ofNat 64 j <<< 5 + 16#64) (by omega) (by omega)
    have k3 := hkA (M.getMem (X.sp + 664#64) + BitVec.ofNat 64 j <<< 5 + 24#64) (by omega) (by omega)
    exact ⟨Auto.allocAt_setMem (Auto.allocAt_setMem (Auto.allocAt_setMem (Auto.allocAt_setMem (Auto.allocAt_setMem
      (Auto.allocAt_setMem (Auto.allocAt_setMem hA (hkS 376 (by decide))) k0) k1) k2) k3)
      (hkS 472 (by decide))) (hkS 672 (by decide))⟩
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    exact hba.symm
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [show X.sp + 448#64 = X.at_ 448 from rfl, hcap, hc16, hbs]
  · apply k
    refine n220_of hlo hhi2 hae hP hwf.2.2.2.2.2.2.1 hwf.1 hwf.2.2.1 hj hOk hGF hVF hLc hA hperm hfr hhi hTr hRd hrl
      hRF hu0 h190 h1b8 h170 hal hgl hRs hPRs hK hBt rfl hret1_14 hret1_18.get
      (by simp only [MachineState.code_setMem]; exact hret1_19) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact Tactic.rf_get_x2 ..
    · exact Tactic.rf_get_x23 ..
    · exact Tactic.rf_get_x24 ..
    · exact Tactic.rf_get_x25 ..
    · exact Tactic.rf_get_x27 ..
    · exact Tactic.rf_get_x9 ..
    · exact Tactic.rf_get_x18 ..
    · exact Tactic.rf_get_x21 ..
    · exact Tactic.rf_get_x26 ..
    · exact Tactic.rf_get_x20 ..
    · exact Tactic.rf_get_x19 ..

theorem a6_proof : A6Goal env p i L n need := by
  intro X Q ret top rest cfg sc ℓ s j c al rs table alpha beta hH k3 k4 t' r M hC
  exact a6_r1 X Q ret top rest cfg sc ℓ s j c al rs table alpha beta hH t'
    (a6_r2 X Q ret top rest cfg sc ℓ s j c al rs table alpha beta hH t'
      (fun r M => a6_r3 X Q ret top rest cfg sc ℓ s j c al rs table alpha beta hH k3 k4 t' r M)) r M hC

end Rv64mc.ProofF.Whir.StackedOpening

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a6_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.StackedOpening.a6_proof
