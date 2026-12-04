import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA8I
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA7

/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.PA8a

  **A8a** (labels 620 to 654, with the `Err` exits through 1488 to `D3` and through 1490 to `D0`): a non-final
  level's next root read by `next_scalars(2)` (the halves, their words stored, the bounds checks to 2092 and 2098
  dead), then `high` by `next_scalars(f)`, to `S8b`.

  ## Main results

  * `a8a_proof`
-/

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Auto (allocFacts)
open Rv64mc.ProofF.Shared.Contracts (powersP)
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open LeanVM.Protocol.Verifier (FoldRound)

/-- **A fact the executor's `omega` does not read**: an `inductive`, so its fact gathering (`arithFacts`) neither
unfolds nor projects it. A run hides the facts only its continuations need, which keeps each `omega` call small. -/
inductive Hid (P : Prop) : Prop
  | mk : P → Hid P

theorem Hid.get {P : Prop} (h : Hid P) : P := by cases h; assumption

/-- `andI[h₁, …, hₙ]`: the facts' conjunction, right-nested (what `Hid.mk` takes). -/
syntax "andI[" term,+ "]" : term

macro_rules
  | `(andI[$x]) => `($x)
  | `(andI[$x, $xs,*]) => `(And.intro $x andI[$xs,*])

/-! ## The Model -/

/-- The transcript after `commit`: `next_scalars(2)`'s, with the root kept as a ghost. -/
def cmOf (h w : Nat) (hv : List E) (t : Model.TState) : Model.TState :=
  { t with roots := t.roots ++ [(LeanVM.Protocol.KeccakHash.digestFromHalves (hv.getD 0 0, hv.getD 1 0), h, w)] }

theorem commit_run {h w : Nat} {t0 t1 : Model.TState} {hv : List E}
    (h1 : (Model.TM.nextScalars 2).run t0 = some (hv, t1)) :
    (Model.TM.commit h w).run t0 =
      some (Model.digestFromHalvesRust (Model.limbs (hv.getD 0 0)) (Model.limbs (hv.getD 1 0)), cmOf h w hv t1) := by
  unfold Model.TM.commit
  rw [StateT.run_bind, h1]
  rfl

theorem commit_none {h w : Nat} {t0 : Model.TState} (h1 : (Model.TM.nextScalars 2).run t0 = none) :
    (Model.TM.commit h w).run t0 = none := by
  unfold Model.TM.commit
  rw [StateT.run_bind, h1]
  rfl

/-- `TranscriptAtH` does not read the ghost roots. -/
theorem tr_cm {env : EnvH} {M : MachineState} {a : Word} {h w : Nat} {hv : List E} {t : Model.TState}
    {bs : List Hole} (ht : TranscriptAtH env M a t bs) : TranscriptAtH env M a (cmOf h w hv t) bs :=
  ⟨ht.1, ht.2, ht.3, ht.4, ht.5, ht.6, ht.7, ht.8, ht.9, ht.10⟩

/-- The next level's commit's tree shape at level `ℓ`. -/
abbrev hgtOf (cfg : Model.WhirConfigRust) (ℓ mu : Nat) : Nat :=
  mu - cfg.folds.getD (ℓ + 1) 0 + cfg.logInvRates.getD (ℓ + 1) 0

abbrev wdOf (cfg : Model.WhirConfigRust) (ℓ : Nat) : Nat := 2 * 2 ^ cfg.folds.getD (ℓ + 1) 0

/-- **The rest after `high`** (`Rest` at C5 to `S8b`'s). -/
theorem rest_a8a {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {t0 t1 t2 : Model.TState} {hv high : List E}
    (h1 : (Model.TM.nextScalars 2).run t0 = some (hv, t1))
    (h2 : (Model.TM.nextScalars (foldOf cfg ℓ)).run
      (cmOf (hgtOf cfg ℓ (X.logN - al.length)) (wdOf cfg ℓ) hv t1) = some (high, t2))
    (h : Rest X (nonFinalBody X.logN cfg (basisRust X.cs sc) ℓ (foldOf cfg ℓ) ((pairsOf cfg).drop (ℓ + 1)) s c al rs
      (X.logN - al.length) sub (blOf X.logN (rateOf cfg ℓ) al) (leafWordsOf ℓ (foldOf cfg ℓ))) t0) :
    Rest X (afterHigh X cfg sc ℓ s c al rs sub
      (Model.digestFromHalvesRust (Model.limbs (hv.getD 0 0)) (Model.limbs (hv.getD 1 0))) high) t2 := by
  unfold Rest at *
  rw [h]
  unfold nonFinalBody
  rw [StateT.run_bind, commit_run h1]
  dsimp only [Bind.bind, Option.bind]
  change (Model.TM.nextScalars (foldOf cfg ℓ) >>= _).run _ = _
  rw [StateT.run_bind, h2]
  rfl

section
variable {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
  {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust}

local notation "NFB" => nonFinalBody X.logN cfg (basisRust X.cs sc) ℓ (foldOf cfg ℓ) (List.drop (ℓ + 1) (pairsOf cfg))
  s c al rs (X.logN - al.length) sub (blOf X.logN (rateOf cfg ℓ) al) (leafWordsOf ℓ (foldOf cfg ℓ))
local notation "NFF" => nonFinalBodyFail (nextOf X cfg sc ℓ) cfg ℓ (foldOf cfg ℓ) s c al rs (X.logN - al.length) sub
  (blOf X.logN (rateOf cfg ℓ) al) (leafWordsOf ℓ (foldOf cfg ℓ))
local notation "CM" => cmOf (hgtOf cfg ℓ (X.logN - al.length)) (wdOf cfg ℓ)

theorem ns_nofail {n : Nat} {t t' : Model.TState} {v : List E} (h : (Model.TM.nextScalars n).run t = some (v, t')) :
    ¬ nextScalarsFail n t := fun hf => by rw [nextScalarsFail_none _ _ hf] at h; cases h

/-- **The panic after `high`** (`PRest` at C5 to `S8b`'s). -/
theorem prest_a8a {t0 t1 t2 : Model.TState} {hv high : List E}
    (h1 : (Model.TM.nextScalars 2).run t0 = some (hv, t1))
    (h2 : (Model.TM.nextScalars (foldOf cfg ℓ)).run (CM hv t1) = some (high, t2)) (h : PRest X NFF t0) :
    PRest X (afterHighFail X cfg sc ℓ s c al rs sub
      (Model.digestFromHalvesRust (Model.limbs (hv.getD 0 0)) (Model.limbs (hv.getD 1 0))) high) t2 := by
  unfold PRest at *
  rw [h]
  unfold nonFinalBodyFail
  rw [then_some (commit_run h1) (ns_nofail h1), then_some h2 (ns_nofail h2)]
  rfl

/-- **The halves' `Err`**: the Model `none` from C5. -/
theorem run_none_c {t0 : Model.TState} (h1 : (Model.TM.nextScalars 2).run t0 = none) (h : Rest X NFB t0) :
    X.run = none := by
  unfold Rest at h
  rw [h]
  unfold nonFinalBody
  rw [StateT.run_bind, commit_none h1]
  rfl

theorem nofail_c {t0 : Model.TState} (h1 : (Model.TM.nextScalars 2).run t0 = none) (hf : ¬ nextScalarsFail 2 t0)
    (h : PRest X NFF t0) : ¬ vsoFail X.t X.d X.cs X.regs := by
  unfold PRest at h
  rw [h]
  unfold nonFinalBodyFail
  rintro (h' | ⟨a, t', ha, -⟩)
  · exact hf h'
  · rw [commit_none h1] at ha; cases ha

theorem stop_c {t0 : Model.TState} (hf : nextScalarsFail 2 t0) (h : PRest X NFF t0) :
    vsoFail X.t X.d X.cs X.regs := by
  unfold PRest at h
  rw [h]
  exact .inl hf

/-- **`high`'s `Err`**: the Model `none` from C5. -/
theorem run_none_h {t0 t1 : Model.TState} {hv : List E} (h1 : (Model.TM.nextScalars 2).run t0 = some (hv, t1))
    (h2 : (Model.TM.nextScalars (foldOf cfg ℓ)).run (CM hv t1) = none) (h : Rest X NFB t0) : X.run = none := by
  unfold Rest at h
  rw [h]
  unfold nonFinalBody
  rw [StateT.run_bind, commit_run h1]
  dsimp only [Bind.bind, Option.bind]
  change (Model.TM.nextScalars (foldOf cfg ℓ) >>= _).run _ = _
  rw [StateT.run_bind, h2]
  rfl

theorem nofail_h {t0 t1 : Model.TState} {hv : List E} (h1 : (Model.TM.nextScalars 2).run t0 = some (hv, t1))
    (h2 : (Model.TM.nextScalars (foldOf cfg ℓ)).run (CM hv t1) = none)
    (hf : ¬ nextScalarsFail (foldOf cfg ℓ) (CM hv t1)) (h : PRest X NFF t0) : ¬ vsoFail X.t X.d X.cs X.regs := by
  unfold PRest at h
  rw [h]
  unfold nonFinalBodyFail
  rw [then_some (commit_run h1) (ns_nofail h1)]
  rintro (h' | ⟨a, t', ha, -⟩)
  · exact hf h'
  · rw [h2] at ha; cases ha

theorem stop_h {t0 t1 : Model.TState} {hv : List E} (h1 : (Model.TM.nextScalars 2).run t0 = some (hv, t1))
    (hf : nextScalarsFail (foldOf cfg ℓ) (CM hv t1)) (h : PRest X NFF t0) : vsoFail X.t X.d X.cs X.regs := by
  unfold PRest at h
  rw [h]
  unfold nonFinalBodyFail
  rw [then_some (commit_run h1) (ns_nofail h1)]
  exact .inl hf

end

/-! ## The budget -/

/-- **The budget covers a non-final level's reads**: `readsP` and the growth so far are within `vsoP`. -/
theorem a8_budget {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ na ng : Nat} {al : List E} (hOk : LvOk X cfg ℓ)
    (hne : ℓ ≠ cfg.folds.length - 1) (hal : al.length = aBefore cfg ℓ + foldOf cfg ℓ) (hna : na ≤ cfg.folds.sum)
    (hng : ng ≤ 2 * (cfg.folds.length - 1)) : readsP X cfg ℓ al + grownP na ng ≤ vsoP X.logN X.rate X.cs := by
  have hgr := grownP_le hna hng
  obtain ⟨hd, hr, -, hl⟩ := hOk
  have hp := prefix_levels (logN := X.logN) (cs := X.cs) hr ℓ hl
  have hge : commonP (foldOf cfg ℓ) (X.logN - al.length) + collectP 2 + collectP (foldOf cfg ℓ) +
      readOodP (X.logN - al.length) + allocP (8 * cfg.queries.getD ℓ 0) + powersP (cfg.queries.getD ℓ 0) +
      merkleP (leafWordsOf ℓ (foldOf cfg ℓ)) (cfg.queries.getD ℓ 0) ≤
      levelsP X.logN cfg X.cs ((pairsOf cfg).drop ℓ) ℓ (aBefore cfg ℓ) (prevOf X.logN cfg ℓ) := by
    rw [drop_pairs hr hl]
    simp only [levelsP, hne, ↓reduceIte, nonFinalP, ← hal]
    omega
  simp only [vsoP, prefixP, baseP, hd, pairsOf, readsP] at hp hge ⊢
  linarith

/-- **A call out of room past a budget within `vsoP`: no room for `vsoP`.** -/
theorem room_of {X : Ctx} {δ P : Nat} (hb : δ + P ≤ vsoP X.logN X.rate X.cs)
    (h : ¬ Room X.env.alloc (X.τ + δ) P) : ¬ Room X.env.alloc X.τ (vsoP X.logN X.rate X.cs) := by
  unfold Room at h ⊢
  omega

/-! ## A transcript method's call with its slot at `0x2c0` -/

/-- **The write set of a call with an `n`-byte slot at `o`**, from the frame: a step's at the entry's top, or the
caller's transcript. -/
theorem slotW {X : Ctx} {lv : List Hole} {regs : Reg → Word} {M : MachineState} {a : Word} {o n : Nat}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (ho : o + n ≤ 0x380) (hn : 0 < n) (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ o)
    (h11 : regs .x11 = X.regs .x10)
    (hw : HeapW X.env lv [] (fun regs _ a =>
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + n) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)) regs M a) :
    StepW X.env lv (X.regs .x2) a ∨ ((X.regs .x10).toNat ≤ a.toNat ∧
      a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize) := by
  have e := Ctx.at_toNat hlo hhi (o := o) (by omega)
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  unfold HeapW MayWriteH at hw
  simp only [] at hw
  rw [h2, h10, h11] at hw
  rcases hw with h | (h | h) | h | h
  · exact .inl (.inl ⟨h.1, by omega⟩)
  · exact .inl (.inl ⟨by omega, by omega⟩)
  · exact .inr h
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr h)))

/-- **A frame slot outside a call's `n`-byte slot at `o`** is kept by it. -/
theorem slotK {X : Ctx} {lv : List Hole} {regs : Reg → Word} {M m1 : MachineState} {o n : Nat}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (ho : o + n ≤ 0x380) (hn : 0 < n)
    (hk : ∀ a, ¬ HeapW X.env lv [] (fun regs _ a =>
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + n) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)) regs M a →
      m1.getMem a = M.getMem a)
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ o) (h11 : regs .x11 = X.regs .x10) {q : Nat}
    (hq : q + 8 ≤ 0x380) (hs : q + 8 ≤ o ∨ o + n ≤ q) : m1.getMem (X.at_ q) = M.getMem (X.at_ q) := by
  refine slot_kept hlo hhi hk h2 (by omega) ?_
  have e := Ctx.at_toNat hlo hhi (o := q) (by omega)
  have e2 := Ctx.at_toNat hlo hhi (o := o) (by omega)
  rintro (h | h)
  · rw [h10, e2] at h; omega
  · rw [h11] at h; exact at_not_tr hP hlo hhi (by omega) h

/-- **After a transcript method's call with its slot at `o`** (`n` bytes, top bound `τ + δ + G`, drift `D`): the
level's frame (`LvN`) with the blocks `bufs` the call made in use (the top now `δ + D`), every frame slot outside the
slot kept, the blocks of `more` kept. -/
theorem call_post {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {more : List Hole} {δ D o n : Nat}
    {r r' regs : Reg → Word} {M m1 : MachineState} {bV bS bR bF bA bG lv : List Hole} {g : LHeap}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (ho : o + n ≤ 0x318) (hn : 0 < n) (hs : 0x2a0 ≤ o) (hOk : LvOk X cfg ℓ) (hG : ∀ g ∈ gl, GluedFits X cfg ℓ al g)
    (hV : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ al gl root bA bG)
    (hAt : AllocAt X.env.alloc M g lv) (hperm : lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ more ++ X.live))
    (hfr : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ more, b ∉ X.live)
    (hhi' : g.list.hi ≤ X.τ + (δ + grownP al.length gl.length))
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ o) (h11 : regs .x11 = X.regs .x10)
    (hk : ∀ a, ¬ HeapW X.env lv [] (fun regs _ a =>
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + n) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)) regs M a →
      m1.getMem a = M.getMem a)
    (hc : m1.code = M.code) (r2 : r' .x2 = X.sp) {h' : LHeap} {live' bufs : List Hole}
    (hA' : AllocAt X.env.alloc m1 h' live')
    (hpr : PostRel lv [] (X.τ + (δ + grownP al.length gl.length)) D live')
    (hlv' : live'.Perm (bufs ++ lv)) (hfrs : ∀ b ∈ bufs, b ∉ lv) :
    LvN X cfg sc ℓ al gl root (more ++ bufs) (δ + D) r' m1 ∧
      (∀ q, q + 8 ≤ 0x380 → (q + 8 ≤ o ∨ o + n ≤ q) → m1.getMem (X.at_ q) = M.getMem (X.at_ q)) ∧
      ∀ b ∈ more, Agree M m1 (b.addr / 8 * 8) (b.addr + b.size) := by
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  have hsub : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ more, b ∈ lv := fun b hb =>
    hperm.symm.subset (List.mem_append_left _ hb)
  have hk' : FrameW (fun a => StepW X.env lv (X.regs .x2) a ∨ ((X.regs .x10).toNat ≤ a.toNat ∧
      a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize)) M m1 := fun a ha =>
    hk a fun hw => ha (slotW hlo hhi (by omega) hn h2 h10 h11 hw)
  have hsl : ∀ q, q + 8 ≤ 0x380 → (q + 8 ≤ o ∨ o + n ≤ q) → m1.getMem (X.at_ q) = M.getMem (X.at_ q) :=
    fun q hq hs => slotK hP hlo hhi (by omega) hn hk h2 h10 h11 hq hs
  have hkey : ∀ q ∈ lvSlots, q + 8 ≤ 0x380 ∧ (q + 8 ≤ 0x2a0 ∨ 0x318 ≤ q) := by decide
  obtain ⟨hV', hLc'⟩ := lvParts_keepT (r' := r') hlo hP hAt.1
    (fun b hb => by
      rcases List.mem_append.1 hb with hb | hb
      · exact hsub b (List.mem_append_left _ hb)
      · exact hlv b hb)
    (fun b hb => hfr b (List.mem_append_left _ hb)) hV hLc hk'
    (fun q hq => hsl q (hkey q hq).1 (by have := hkey q hq; omega)) r2 hc
  have hhi2 := hi_post hAt.1 hhi' hA'.1 hpr hok.2.1
  refine ⟨⟨hOk, hG, bV, bS, bR, bF, bA, bG, hV', hLc', h', live', hA', ?_, fun b hb => ?_, by omega⟩, hsl,
    fun b hb => own_agreeT hAt.1 hlo' hlv hP.2.2.1 hk' (hsub b (List.mem_append_right _ hb))
      (hfr b (List.mem_append_right _ hb))⟩
  · refine hlv'.trans ((hperm.append_left bufs).trans (List.perm_iff_count.2 fun a => ?_))
    simp only [List.count_append]
    omega
  · rw [← List.append_assoc] at hb
    rcases List.mem_append.1 hb with hb | hb
    · exact hfr b hb
    · exact fun hl => hfrs b hb (hlv b hl)

/-! ## The states of A8a -/

/-- C5's rest (`nonFinalBody`). -/
abbrev nfb (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) : Model.TM Unit :=
  nonFinalBody X.logN cfg (basisRust X.cs sc) ℓ (foldOf cfg ℓ) ((pairsOf cfg).drop (ℓ + 1)) s c al rs
    (X.logN - al.length) sub (blOf X.logN (rateOf cfg ℓ) al) (leafWordsOf ℓ (foldOf cfg ℓ))

/-- C5's panic. -/
abbrev nff (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) : Model.TState → Prop :=
  nonFinalBodyFail (nextOf X cfg sc ℓ) cfg ℓ (foldOf cfg ℓ) s c al rs (X.logN - al.length) sub
    (blOf X.logN (rateOf cfg ℓ) al) (leafWordsOf ℓ (foldOf cfg ℓ))

/-- **`Sub`'s frame facts A8 keeps** (all but `RF`, the registers and the blocks). -/
def F8 (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (s : Model.WhirLocals) (c : E) (al : List E)
    (rs : List FoldRound) (sub : Model.SubspaceRust) (M : MachineState) : Prop :=
  Model.SubspaceRust.new (X.logN - al.length) = some sub ∧ ℓ ≠ cfg.folds.length - 1 ∧ rs.length = foldOf cfg ℓ ∧
    Cf1 X M cfg (ℓ + 1) ∧ ESl X M 0x1d0 0x1c8 c ∧ RpAt X M ∧ JAt X M ∧
    LvlAt X M al (some (foldOf cfg ℓ)) (X.logN - al.length) ∧ al.length = aBefore cfg ℓ + foldOf cfg ℓ ∧
    s.glued.length = 2 * ℓ

/-- The slots `F8` reads. -/
def f8Slots : List Nat :=
  [0x78, 0x80, 0xc0, 0x1d0, 0x1c8, 0x178, 0x298, 0x130, 0x240, 0x138, 0x238, 0x40, 0x170, 0x1d8, 0x160]

theorem f8_keep {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {s : Model.WhirLocals} {c : E} {al : List E}
    {rs : List FoldRound} {sub : Model.SubspaceRust} {M M' : MachineState} (h : F8 X cfg ℓ s c al rs sub M)
    (hs : ∀ q ∈ f8Slots, M'.getMem (X.at_ q) = M.getMem (X.at_ q)) : F8 X cfg ℓ s c al rs sub M' := by
  obtain ⟨h1, h2, h3, ⟨c1, c2, c3⟩, ⟨e1, e2⟩, hRp, ⟨j1, j2, j3⟩, ⟨l1, l2, l3, l4⟩, h9, h10⟩ := h
  simp only [f8Slots, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  obtain ⟨s78, s80, sc0, s1d0, s1c8, s178, s298, s130, s240, s138, s238, s40, s170, s1d8, s160⟩ := hs
  refine ⟨h1, h2, h3, ⟨s78.trans c1, s80.trans c2, sc0.trans c3⟩, ⟨s1d0.trans e1, s1c8.trans e2⟩,
    rp_keep hRp s178 s298, ⟨by rw [s130, s240, j1], by rw [s138, s238, j2], by rw [s40, s138, j3]⟩,
    ⟨s170.trans l1, by simpa only [Option.elim] using s1d8.trans l2, s40.trans l3, s160.trans l4⟩, h9, h10⟩

/-- **The subspace kept** where its six header words and its blocks are. -/
theorem sub_agree {X : Ctx} {M M' : MachineState} {sub : Model.SubspaceRust} {bSub : List Hole}
    (h : SubspaceAtH M (X.at_ 0x220) sub bSub)
    (hs : ∀ q ∈ [0x220, 0x228, 0x230, 0x238, 0x240, 0x248], M'.getMem (X.at_ q) = M.getMem (X.at_ q))
    (hb : ∀ b ∈ bSub, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) : SubspaceAtH M' (X.at_ 0x220) sub bSub := by
  obtain ⟨b1, b2, h1, h2, rfl⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  refine ⟨b1, b2, kvec_agree h1 ?_ ?_ ?_ (fun b hb' => hb b (List.mem_append_left _ hb')),
    kvec_agree h2 ?_ ?_ ?_ (fun b hb' => hb b (List.mem_append_right _ hb')), rfl⟩ <;>
    simp only [GenF.Layouts.Subspace.roots, GenF.Layouts.Subspace.inverses, GenF.Layouts.Vec.cap,
      GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, Ctx.at_add] <;> simp only [hs]

/-- **After `next_scalars(2)`'s `Ok`** (label 625): the halves at `0x2c0` owning `bH`, the transcript after
`commit`. -/
def N625 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ t0 t1 hv bRd bSub bH, (Model.TM.nextScalars 2).run t0 = some (hv, t1) ∧
    Rest X (nfb X cfg sc ℓ s c al rs sub) t0 ∧ PRest X (nff X cfg sc ℓ s c al rs sub) t0 ∧
    LvN X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bSub ++ bH)
      (prefixP X.logN cfg X.cs ℓ + commonP (foldOf cfg ℓ) (X.logN - al.length) + collectP 2) r M ∧
    Tr X M (cmOf (hgtOf cfg ℓ (X.logN - al.length)) (wdOf cfg ℓ) hv t1) ∧ RdAt X M (foldOf cfg ℓ) rs bRd ∧
    SubspaceAtH M (X.at_ 0x220) sub bSub ∧ EVecAtH M (X.at_ 0x2c0) (hv.map Model.limbs) bH ∧
    F8 X cfg ℓ s c al rs sub M ∧ M.getMem (X.at_ 0xc8) = BitVec.ofNat 64 (foldOf cfg ℓ) ∧ Kp X r ∧
    r .x9 = BitVec.ofNat 64 (X.logN - al.length) ∧ r .x18 = BitVec.ofNat 64 (leafWordsOf ℓ (foldOf cfg ℓ)) ∧
    r .x20 = blOf X.logN (rateOf cfg ℓ) al ∧ r .x21 = M.getMem (X.at_ 0x298)

/-- **On the way to `D3`** (labels 625 to 628, 1488, 1489): the level's frame with `rounds` and the subspace, the
word at `0x2c8` an `Err`, the niche at `0x2c0`. -/
def N625e (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ErrW X (M.getMem (X.at_ 0x2c8)) ∧ M.getMem (X.at_ 0x2c0) = 0xffffffffffffffff#64 ∧
    r .x24 = 0xffffffffffffffff#64 ∧
    ∃ cfg sc ℓ al gl root δ f rs sub bRd bSub, LvN X cfg sc ℓ al gl root (bRd ++ bSub) δ r M ∧
      RdAt X M f rs bRd ∧ SubspaceAtH M (X.at_ 0x220) sub bSub ∧ JAt X M ∧ r .x21 = M.getMem (X.at_ 0x298) ∧
      r .x23 = BitVec.ofNat 64 X.env.alloc.heap

theorem e2c0 (X : Ctx) : X.sp + 704#64 = X.at_ 0x2c0 := rfl

/-- **The facts `F8` reads from C5's `Sub`.** -/
theorem f8_of {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {s : Model.WhirLocals} {c : E} {al : List E}
    {rs : List FoldRound} {sub : Model.SubspaceRust} {M : MachineState}
    (h1 : Model.SubspaceRust.new (X.logN - al.length) = some sub) (h2 : ℓ ≠ cfg.folds.length - 1)
    (h3 : rs.length = foldOf cfg ℓ) (hRF : RF X cfg ℓ M) (hc : ESl X M 0x1d0 0x1c8 c) (hRp : RpAt X M)
    (hJ : JAt X M) (hLl : LvlAt X M al (some (foldOf cfg ℓ)) (X.logN - al.length))
    (hal : al.length = aBefore cfg ℓ + foldOf cfg ℓ) (hgl : s.glued.length = 2 * ℓ) :
    F8 X cfg ℓ s c al rs sub M :=
  ⟨h1, h2, h3, hRF.1, hc, hRp, hJ, hLl, hal, hgl⟩

/-- **After `next_scalars(2)`'s call** (label 625): `N625` on `Ok`, `N625e` on `Err`. -/
theorem n625_post {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {t' : Model.TState} {r' regs : Reg → Word}
    {M m1 : MachineState} {bV bS bR bF bA bG bRd bSub lv : List Hole} {g : LHeap} {r : Reg → Word}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hOk : LvOk X cfg ℓ) (hG : ∀ g ∈ s.glued, GluedFits X cfg ℓ al g)
    (hV : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ al s.glued s.currentRoot bA bG)
    (hAt : AllocAt X.env.alloc M g lv)
    (hperm : lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub) ++ X.live))
    (hfr : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub), b ∉ X.live)
    (hhi' : g.list.hi ≤ X.τ + (prefixP X.logN cfg X.cs ℓ + commonP (foldOf cfg ℓ) (X.logN - al.length) +
      grownP al.length s.glued.length))
    (hTr : Tr X M t') (hRd : RdAt X M (foldOf cfg ℓ) rs bRd) (hSub : SubspaceAtH M (X.at_ 0x220) sub bSub)
    (hF8 : F8 X cfg ℓ s c al rs sub M) (hc8 : M.getMem (X.at_ 0xc8) = BitVec.ofNat 64 (foldOf cfg ℓ))
    (hRs : Rest X (nfb X cfg sc ℓ s c al rs sub) t') (hPRs : PRest X (nff X cfg sc ℓ s c al rs sub) t')
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x2c0) (h11 : regs .x11 = X.regs .x10)
    (hk : ∀ a, ¬ HeapW X.env lv [] (fun regs _ a =>
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)) regs M a →
      m1.getMem a = M.getMem a)
    (hc : m1.code = M.code)
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧
      PostRel lv [] (X.τ + (prefixP X.logN cfg X.cs ℓ + commonP (foldOf cfg ℓ) (X.logN - al.length) +
        grownP al.length s.glued.length)) (collectP (2#64 : Word).toNat) live' ∧
      match (Model.TM.nextScalars (2#64 : Word).toNat).run t' with
      | some (vs, t'') => ∃ bufs, live'.Perm (bufs ++ lv) ∧ (∀ b ∈ bufs, b ∉ lv) ∧
          ResultVecEAt m1 (X.sp + 704#64) (some (vs.map Model.limbs)) bufs ∧
          m1.getMem (X.sp + 704#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) =
            BitVec.ofNat 64 (collectCap (2#64 : Word).toNat) ∧
          TranscriptAtH X.env m1 (X.regs .x10) t'' X.bs ∧ proofAddr m1 (X.regs .x10) = proofAddr M (X.regs .x10)
      | none => live'.Perm lv ∧ ResultVecEAt m1 (X.sp + 704#64) none [] ∧
          m1.getMem (X.sp + 704#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0) =
            BitVec.ofNat 64 GenF.Layouts.VerifierError.StreamExhausted.tag ∧
          ¬ nextScalarsFail (2#64 : Word).toNat t')
    (r2 : r' .x2 = X.sp) (rK : Kp X r') (r9 : r' .x9 = BitVec.ofNat 64 (X.logN - al.length))
    (r18 : r' .x18 = BitVec.ofNat 64 (leafWordsOf ℓ (foldOf cfg ℓ))) (r20 : r' .x20 = blOf X.logN (rateOf cfg ℓ) al)
    (r21 : r' .x21 = M.getMem (X.at_ 0x298)) :
    N625 X cfg sc ℓ s c al rs sub r' m1 ∨ N625e X r' m1 := by
  simp only [show (2#64 : Word).toNat = 2 from rfl] at hpost
  obtain ⟨h', live', hA', hpr, hm⟩ := hpost
  have keep : ∀ (bufs : List Hole), (∀ q, q + 8 ≤ 0x380 → (q + 8 ≤ 0x2c0 ∨ 0x2c0 + 24 ≤ q) →
      m1.getMem (X.at_ q) = M.getMem (X.at_ q)) → (∀ b ∈ bRd ++ bSub, Agree M m1 (b.addr / 8 * 8) (b.addr + b.size)) →
      RdAt X m1 (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH m1 (X.at_ 0x220) sub bSub ∧ F8 X cfg ℓ s c al rs sub m1 ∧
        m1.getMem (X.at_ 0xc8) = M.getMem (X.at_ 0xc8) ∧ m1.getMem (X.at_ 0x298) = M.getMem (X.at_ 0x298) := by
    intro _ hsl hag
    have sl : ∀ q, q + 8 ≤ 0x2c0 → m1.getMem (X.at_ q) = M.getMem (X.at_ q) := fun q hq =>
      hsl q (by omega) (.inl hq)
    have hs6 : ∀ q ∈ [0x220, 0x228, 0x230, 0x238, 0x240, 0x248], m1.getMem (X.at_ q) = M.getMem (X.at_ q) := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact sl _ (by decide)
    have hs8 : ∀ q ∈ f8Slots, m1.getMem (X.at_ q) = M.getMem (X.at_ q) := by
      intro q hq
      simp only [f8Slots, List.mem_cons, List.not_mem_nil, or_false] at hq
      exact sl q (by omega)
    exact ⟨RdAt.agree hRd (sl _ (by decide)) (sl _ (by decide)) (sl _ (by decide))
        (fun b hb => hag b (List.mem_append_left _ hb)),
      sub_agree hSub hs6 (fun b hb => hag b (List.mem_append_right _ hb)), f8_keep hF8 hs8, sl _ (by decide),
      sl _ (by decide)⟩
  rcases hrun : (Model.TM.nextScalars 2).run t' with _ | ⟨hv, t1⟩ <;> simp only [hrun] at hm
  · obtain ⟨hp', ⟨-, htag⟩, hf0, hnf⟩ := hm
    obtain ⟨hN, hsl, hag⟩ := call_post (bufs := []) (n := GenF.Layouts.ResultVecE.byteSize) hP hlo hhi (by decide)
      (by decide) (by decide) hOk hG hV hLc hAt hperm hfr hhi' h2 h10 h11 hk hc r2 hA' hpr
      (by simpa using hp') (by simp)
    obtain ⟨hRd', hSub', hF8', -, e298⟩ := keep [] hsl hag
    rw [e2c0, X.at_add, show 704 + GenF.Layouts.ResultVecE.Err.f0 = 0x2c8 from rfl] at hf0
    rw [e2c0, X.at_add, show 704 + GenF.Layouts.ResultVecE.tagOffset = 0x2c0 from rfl] at htag
    have hf0' := hf0
    have htag' : m1.getMem (X.at_ 0x2c0) = 0xffffffffffffffff#64 := htag
    right
    refine ⟨⟨run_none_c hrun hRs, nofail_c hrun hnf hPRs, by rw [hf0']; decide⟩, htag', rK.2.1,
      cfg, sc, ℓ, al, s.glued, s.currentRoot, _, _, rs, sub, bRd, bSub, by simpa using hN, hRd', hSub',
      hF8'.2.2.2.2.2.2.1, r21.trans e298.symm, rK.1⟩
  · obtain ⟨bufs, hp', hfrs, hev, -, hT1, hq1⟩ := hm
    obtain ⟨hN, hsl, hag⟩ := call_post (n := GenF.Layouts.ResultVecE.byteSize) hP hlo hhi (by decide)
      (by decide) (by decide) hOk hG hV hLc hAt hperm hfr hhi' h2 h10 h11 hk hc r2 hA' hpr hp' hfrs
    obtain ⟨hRd', hSub', hF8', ec8, e298⟩ := keep bufs hsl hag
    left
    exact ⟨t', t1, hv, bRd, bSub, bufs, hrun, hRs, hPRs, by simpa only [List.append_assoc] using hN,
      ⟨tr_cm hT1, hq1.trans hTr.2⟩, hRd', hSub', hev, hF8', ec8.trans hc8, rK, r9, r18, r20, r21.trans e298.symm⟩


theorem a8_na {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {al : List E} (hOk : LvOk X cfg ℓ)
    (hal : al.length = aBefore cfg ℓ + foldOf cfg ℓ) : al.length ≤ cfg.folds.sum := by
  have hl := hOk.2.2.2
  have h1 : aBefore cfg ℓ + foldOf cfg ℓ = (cfg.folds.take (ℓ + 1)).sum := by
    simp only [aBefore, foldOf, List.getD_eq_getElem?_getD, Option.getD_some, List.take_add_one, List.sum_append,
      List.getElem?_eq_getElem hl, Option.toList_some, List.sum_singleton]
  have h2 : (cfg.folds.take (ℓ + 1)).sum ≤ cfg.folds.sum :=
    (List.take_sublist _ _).sum_le_sum fun _ _ => Nat.zero_le _
  omega

/-- **`next_scalars(2)` out of room: no room for `vsoP`.** -/
theorem a8_room1 {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {al : List E} {gl : List Model.GluedClaimRust}
    (hOk : LvOk X cfg ℓ) (hne : ℓ ≠ cfg.folds.length - 1) (hal : al.length = aBefore cfg ℓ + foldOf cfg ℓ)
    (hgl : gl.length = 2 * ℓ)
    (h : ¬ Room X.env.alloc (X.τ + (prefixP X.logN cfg X.cs ℓ + commonP (foldOf cfg ℓ) (X.logN - al.length) +
      grownP al.length gl.length)) (collectP 2)) : ¬ Room X.env.alloc X.τ (vsoP X.logN X.rate X.cs) := by
  have hb := a8_budget hOk hne hal (a8_na hOk hal) (a3_ng hOk hgl)
  refine room_of ?_ h
  simp only [readsP] at hb
  omega

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

-- The symbolic run through `next_scalars(2)`'s contract at the call.
set_option rv_sym.heap true in
theorem a8a_r1 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub (hH : Hyp env p i L n need X Q ret top)
    (k625 : ∀ r M, N625 X cfg sc ℓ s c al rs sub r M → AtV p i Q ret top rest 1250 r M)
    (k625e : ∀ r M, N625e X r M → AtV p i Q ret top rest 1250 r M) (t' : Model.TState) (r : Reg → Word)
    (M : MachineState) (hC : C5At X cfg sc ℓ s c al rs sub t' r M) : AtV p i Q ret top rest 1240 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨⟨hsub, ⟨bRd, bSub, ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hAt, hperm, hfr, hhi⟩, hTr⟩, hRd,
    hSb⟩, hrl, hRF, ⟨k23, k24, k25⟩, hc, e22, e9, e160, e40, e20, e18, e21, hRp, hJ, hLl, hal, hgl⟩, hne, hRs,
    hPRs⟩ := hC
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
  have hts := tslot_of (o := 0x2c0) (n := 24) hP hTr (fun b hb => hperm.symm.subset (List.mem_append_right _ hb))
    (by rw [hx2]; omega) (by rw [hx2]; omega) (by rw [hx2]; omega) (by decide) (by decide) (by decide)
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hF8 := f8_of hsub hne hrl hRF hc hRp hJ hLl hal hgl
  have hc8 := hRF.2.2
  have hR := And.intro h2 (And.intro k23 (And.intro k24 (And.intro k25 (And.intro e9 (And.intro e18
    (And.intro e20 e21))))))
  have hNs := F.hNs t' X.bs lv [] (X.τ + (prefixP X.logN cfg X.cs ℓ + commonP (foldOf cfg ℓ) (X.logN - al.length) +
    grownP al.length s.glued.length))
  have hK := Hid.mk andI[hFr, hts, hlo, hhi2, hP, hOk, hG, hV, hLc, hAt, hperm, hfr, hhi, hTr, hRd, hSb, hF8, hc8,
    hRs, hPRs, hne, hal, hgl]
  clear * - hp hL hW hae hroom hal16 hx2 hsp hlo hhi2 hts hR hK hS hNs k625 k625e
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1250] with [hL] using [hNs]
  all_goals obtain ⟨hFr, hts, hlo, hhi2, hP, hOk, hG, hV, hLc, hAt, hperm, hfr, hhi, hTr, hRd, hSb, hF8, hc8, hRs,
    hPRs, hne, hal, hgl⟩ := hK.get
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
  · exact ⟨g, hAt, by simp, by simpa using hhi⟩
  · exact (hW.after hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).callee (by show X.sp.toNat ≤ top.toNat; omega)
  · intro fr st r' m' ⟨h10, hs⟩ ha
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, show (2#64 : Word).toNat = 2 from rfl] at hs
    rcases hs with hr | hf
    · exact hS fr st r' m' ⟨h10, .inl (a8_room1 hOk hne hal hgl hr)⟩ ha
    · exact hS fr st r' m' ⟨h10, .inr (stop_c hf hPRs)⟩ ha
  · rcases n625_post hP hlo hhi2 hOk hG hV hLc hAt hperm hfr (by simpa using hhi) hTr hRd hSb hF8 hc8 hRs hPRs
      rfl rfl rfl hret1_14 hret1_17 hret1_16 (Tactic.rf_get_x2 ..)
      ⟨Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., Tactic.rf_get_x25 ..⟩ (Tactic.rf_get_x9 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) with h | h
    · exact k625 _ _ h
    · exact k625e _ _ h

/-- **A level's frame for another register file** with the same stack pointer. -/
theorem lvE_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {more : List Hole} {δ : Nat} {r r' : Reg → Word}
    {M : MachineState} (h : LvN X cfg sc ℓ al gl root more δ r M) (h2 : r' .x2 = X.sp) :
    LvE X cfg sc ℓ al gl root more δ r' M := by
  obtain ⟨h1, hg, bV, bS, bR, bF, bA, bG, hV, hLc, hH⟩ := h
  exact ⟨h1, hg, bV, bS, bR, bF, bA, bG, ⟨⟨h2, hV.1.2⟩, hV.2⟩, hLc, hH⟩

theorem res_of {X : Ctx} {w : Word} {M : MachineState} (hw : ErrW X w) : Res X w M :=
  ⟨fun he => (hw.2.2 he).elim, fun _ => hw.1, fun _ => hw.2.1⟩

set_option rv_sym.heap true in
/-- **A8a's first `Err` exit** (labels 625 to 628, 1488, 1489): to `D3`. -/
theorem a8a_r1e (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (kD3 : ∀ r M, D3At X r M → AtV p i Q ret top rest 3142 r M) (r : Reg → Word) (M : MachineState)
    (hC : N625e X r M) : AtV p i Q ret top rest 1250 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨hw, htag, h24, cfg, sc, ℓ, al, gl, root, δ, f, rs, sub, bRd, bSub, hN, hRd, hSb, hJ, h21, h23⟩ := hC
  have hp := F.hp
  have hL := F.hL
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨-, -, bV, bS, bR, bF, bA, bG, hV, -⟩ := id hN
  have h2 : r .x2 = X.sp := hV.1.1
  have hW := F.win
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := F.win.after hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hR := And.intro h2 (And.intro h24 (And.intro h21 h23))
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [3142, 1258]
  · exact kD3 _ _ (d3At_of hP.2.2.2.2.2.2.2.2.2.2.2.2.1 (lvE_of hN (Tactic.rf_get_x2 ..)) hRd hSb hJ
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x23 ..) (res_of hw))
  · exact absurd htag hc

/-! ## The halves stored (labels 625 to 643) -/

/-- **The halves' `Vec`**: its capacity, length 2, its buffer, and its four words in the heap's windows. -/
theorem hv_facts {X : Ctx} {top : Word} {m0 M : MachineState} {a : Word} {hv : List E} {bH lv : List Hole}
    {h : LHeap} (hW : WindowsH X.env top m0) (hA : AllocAt X.env.alloc M h lv) (hsub : ∀ b ∈ bH, b ∈ lv)
    (hev : EVecAtH M a (hv.map Model.limbs) bH) (hl : hv.length = 2) :
    ∃ cap, M.getMem a = BitVec.ofNat 64 cap ∧ M.getMem (a + 16#64) = 2#64 ∧ 2 ≤ cap ∧
      BodyAtH GenF.Layouts.E.byteSize EEl M cap (M.getMem (a + 8#64)) hv bH ∧
      ∀ k, k < 4 → inWindow (M.getMem (a + 8#64) + BitVec.ofNat 64 (8 * k)) 8 = true ∧
        (M.getMem (a + 8#64) + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0 ∧
        (M.getMem (a + 8#64) + BitVec.ofNat 64 (8 * k)).toNat + 8 ≤ X.env.alloc.top := by
  obtain ⟨cap, ptr, buf, ebs, hcap, hptr, hlen, hle, hlt, hw, hbuf, hebl, he, rfl⟩ := hev
  have hnil : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl' => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl'
    exact (he k (by rw [hebl] at hk; exact hk) hk).2
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero] at hcap hptr hlen
  simp only [List.length_map, hl] at hle hlen
  rw [hnil, List.append_nil] at hsub ⊢
  simp only [GenF.Layouts.E.byteSize] at hw hbuf ⊢
  refine ⟨cap, hcap, hlen, hle, ⟨by omega, hlt, by rw [hptr]; exact hw, by rw [hptr]; exact hbuf, fun k hk => ?_⟩,
    fun k hk => ?_⟩
  · have := (he k (by simpa using hk) (by rw [hebl]; simpa using hk)).1
    rw [hptr]
    simpa [EEl, GenF.Layouts.E.byteSize] using this
  · rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, ha, hs⟩
    · omega
    · have hm := hA.1.2.2.1.mem (List.mem_append_right _ (hsub b (by simp)))
      have e1 := hA.1.1
      have e2 := hA.1.2.1
      have := le_alignSize (16 * cap)
      simp only [Hole.stop] at hm
      rw [hptr]
      have ht : (ptr + BitVec.ofNat 64 (8 * k)).toNat = ptr.toNat + 8 * k := toNat_add_ofNat (by omega)
      refine ⟨hW.heap (by rw [ht]; omega) (by rw [ht]; omega), by rw [ht]; omega, by rw [ht]; omega⟩

/-- **At label 644**: the halves at `0x128`, `0x0` owning `bH`, their first three words at `0x48`, `0x50`, `0x58`
and the fourth in `x8`; `f` in `x12`. -/
def N644 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ t0 t1 hv bRd bSub bH, (Model.TM.nextScalars 2).run t0 = some (hv, t1) ∧
    Rest X (nfb X cfg sc ℓ s c al rs sub) t0 ∧ PRest X (nff X cfg sc ℓ s c al rs sub) t0 ∧
    LvN X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bSub ++ bH)
      (prefixP X.logN cfg X.cs ℓ + commonP (foldOf cfg ℓ) (X.logN - al.length) + collectP 2) r M ∧
    Tr X M (cmOf (hgtOf cfg ℓ (X.logN - al.length)) (wdOf cfg ℓ) hv t1) ∧ RdAt X M (foldOf cfg ℓ) rs bRd ∧
    SubspaceAtH M (X.at_ 0x220) sub bSub ∧ hv.length = 2 ∧
    SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x128 0x0 none hv bH ∧
    M.getMem (X.at_ 0x48) = (Model.limbs (hv.getD 0 0)).1 ∧ M.getMem (X.at_ 0x50) = (Model.limbs (hv.getD 0 0)).2 ∧
    M.getMem (X.at_ 0x58) = (Model.limbs (hv.getD 1 0)).1 ∧ r .x8 = (Model.limbs (hv.getD 1 0)).2 ∧
    F8 X cfg ℓ s c al rs sub M ∧ M.getMem (X.at_ 0xc8) = BitVec.ofNat 64 (foldOf cfg ℓ) ∧
    r .x12 = BitVec.ofNat 64 (foldOf cfg ℓ) ∧ Kp X r ∧
    r .x9 = BitVec.ofNat 64 (X.logN - al.length) ∧ r .x18 = BitVec.ofNat 64 (leafWordsOf ℓ (foldOf cfg ℓ)) ∧
    r .x20 = blOf X.logN (rateOf cfg ℓ) al ∧ r .x21 = M.getMem (X.at_ 0x298)

/-- A store to the frame's slot `0` keeps another slot. -/
theorem sm_off0 {M : MachineState} {t v : Word} {c : Nat} (hc : c < 2 ^ 64) (h : c ≠ 0) :
    (M.setMem t v).getMem (t + BitVec.ofNat 64 c) = M.getMem (t + BitVec.ofNat 64 c) := by
  have := sm_off (M := M) (t := t) (v := v) hc (d := 0) (by decide) h
  simpa using this

/-- A store to the frame's slot `0` keeps a word below the stack. -/
theorem sm_low0 {X : Ctx} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) {M : MachineState} {q v : Word}
    (hq : q.toNat < X.env.stackLimit.toNat) : (M.setMem X.sp v).getMem q = M.getMem q := by
  have := sm_low hlo hhi (M := M) (o := 0) (v := v) (by decide) hq
  simpa using this

/-- The slots written at labels 632 to 642. -/
def a8Slots : List Nat := [0x128, 0x48, 0x50, 0x58, 0x0]

/-- **`N644` from the state after the loads and the stores** of labels 625 to 643. -/
theorem n644_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {t0 t1 : Model.TState} {hv : List E}
    {bRd bSub bH : List Hole} {cap : Nat} {r r' : Reg → Word} {M M2 : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hrun : (Model.TM.nextScalars 2).run t0 = some (hv, t1))
    (hRs : Rest X (nfb X cfg sc ℓ s c al rs sub) t0) (hPRs : PRest X (nff X cfg sc ℓ s c al rs sub) t0)
    (hN : LvN X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bSub ++ bH)
      (prefixP X.logN cfg X.cs ℓ + commonP (foldOf cfg ℓ) (X.logN - al.length) + collectP 2) r M)
    (hTr : Tr X M (cmOf (hgtOf cfg ℓ (X.logN - al.length)) (wdOf cfg ℓ) hv t1))
    (hRd : RdAt X M (foldOf cfg ℓ) rs bRd) (hSub : SubspaceAtH M (X.at_ 0x220) sub bSub) (hl : hv.length = 2)
    (hcap : M.getMem (X.at_ 0x2c0) = BitVec.ofNat 64 cap)
    (hbody : BodyAtH GenF.Layouts.E.byteSize EEl M cap (M.getMem (X.at_ 0x2c8)) hv bH)
    (hF8 : F8 X cfg ℓ s c al rs sub M) (hc8 : M.getMem (X.at_ 0xc8) = BitVec.ofNat 64 (foldOf cfg ℓ))
    (hk : FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) M M2)
    (hsl : ∀ o, o + 8 ≤ 0x380 → o ∉ a8Slots → M2.getMem (X.at_ o) = M.getMem (X.at_ o)) (hc : M2.code = M.code)
    (w128 : M2.getMem (X.at_ 0x128) = M.getMem (X.at_ 0x2c0))
    (w0 : M2.getMem (X.at_ 0x0) = M.getMem (X.at_ 0x2c8))
    (w48 : M2.getMem (X.at_ 0x48) = (Model.limbs (hv.getD 0 0)).1)
    (w50 : M2.getMem (X.at_ 0x50) = (Model.limbs (hv.getD 0 0)).2)
    (w58 : M2.getMem (X.at_ 0x58) = (Model.limbs (hv.getD 1 0)).1)
    (r2 : r' .x2 = X.sp) (rK : Kp X r') (r8 : r' .x8 = (Model.limbs (hv.getD 1 0)).2)
    (r12 : r' .x12 = M.getMem (X.at_ 0xc8)) (r9 : r' .x9 = BitVec.ofNat 64 (X.logN - al.length))
    (r18 : r' .x18 = BitVec.ofNat 64 (leafWordsOf ℓ (foldOf cfg ℓ))) (r20 : r' .x20 = blOf X.logN (rateOf cfg ℓ) al)
    (r21 : r' .x21 = M.getMem (X.at_ 0x298)) :
    N644 X cfg sc ℓ s c al rs sub r' M2 := by
  have hkey : ∀ o ∈ lvSlots, o + 8 ≤ 0x380 ∧ o ∉ a8Slots := by decide
  obtain ⟨hN', hT', hag⟩ := lvN_stores hlo hae hP hN hTr hk (fun o ho => hsl o (hkey o ho).1 (hkey o ho).2) r2 hc
  have sl : ∀ o, o + 8 ≤ 0x380 → o ∉ a8Slots → M2.getMem (X.at_ o) = M.getMem (X.at_ o) := hsl
  have hs6 : ∀ q ∈ [0x220, 0x228, 0x230, 0x238, 0x240, 0x248], M2.getMem (X.at_ q) = M.getMem (X.at_ q) := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact sl _ (by decide) (by decide)
  have hs8 : ∀ q ∈ f8Slots, M2.getMem (X.at_ q) = M.getMem (X.at_ q) := by
    intro q hq
    simp only [f8Slots, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact sl _ (by decide) (by decide)
  refine ⟨t0, t1, hv, bRd, bSub, bH, hrun, hRs, hPRs, hN', hT',
    RdAt.agree hRd (sl _ (by decide) (by decide)) (sl _ (by decide) (by decide)) (sl _ (by decide) (by decide))
      (fun b hb => hag b (by simp [hb])),
    sub_agree hSub hs6 (fun b hb => hag b (by simp [hb])), hl, ⟨cap, by rw [w128, hcap], trivial, ?_⟩, w48, w50,
    w58, r8, f8_keep hF8 hs8, (sl _ (by decide) (by decide)).trans hc8, r12.trans hc8, rK, r9, r18, r20,
    r21.trans (sl _ (by decide) (by decide)).symm⟩
  rw [w0]
  exact body_agree hbody fun b hb => hag b (by simp [hb])

-- The symbolic run through the halves' loads and the stores of labels 625 to 643.
set_option maxHeartbeats 450000 in -- the stores' simp
set_option rv_sym.heap true in
theorem a8a_r2 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub (hH : Hyp env p i L n need X Q ret top)
    (k644 : ∀ r M, N644 X cfg sc ℓ s c al rs sub r M → AtV p i Q ret top rest 1288 r M) (r : Reg → Word)
    (M : MachineState) (hC : N625 X cfg sc ℓ s c al rs sub r M) : AtV p i Q ret top rest 1250 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨t0, t1, hv, bRd, bSub, bH, hrun, hRs, hPRs, ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hV, hLc,
    ⟨g, lv, hAt, hperm, hfr, hhi⟩⟩, hTr, hRd, hSb, hev, hF8, hc8, ⟨k23, k24, k25⟩, e9, e18, e20, e21⟩ := hC
  have hFr := hV.1
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have h2 : r .x2 = X.sp := hFr.1
  have hWM : WindowsH X.env top M := hW.after hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have htl : hv.length = 2 := Model.Returns.nextScalars 2 t0 hv t1 hrun
  obtain ⟨cap, hcap, hlen, hc2, hbody, hwin⟩ := hv_facts hW hAt (fun b hb => hperm.symm.subset (by simp [hb])) hev htl
  have e8 : X.at_ 0x2c0 + 8#64 = X.sp + 712#64 := by
    unfold Ctx.at_; rw [BitVec.add_assoc]; rfl
  have e16 : X.at_ 0x2c0 + 16#64 = X.sp + 720#64 := by
    unfold Ctx.at_; rw [BitVec.add_assoc]; rfl
  rw [e8] at hwin hbody
  rw [e16] at hlen
  have w0 := hwin 0 (by decide)
  have w1 := hwin 1 (by decide)
  have w2 := hwin 2 (by decide)
  have w3 := hwin 3 (by decide)
  simp only [Nat.reduceMul, BitVec.add_zero] at w0 w1 w2 w3
  have hR := And.intro h2 (And.intro k23 (And.intro k24 (And.intro k25 (And.intro e9 (And.intro e18
    (And.intro e20 e21))))))
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1288, 2976, 4184, 4196]
  · exfalso
    rw [show X.sp + 704#64 = X.at_ 704 from rfl, hcap] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbody.2.1,
      show (18446744073709551615#64 : Word).toNat = 18446744073709551615 from rfl] at this
    have := hbody.2.2.1
    simp only [GenF.Layouts.E.byteSize] at this
    omega
  · exact w0.1
  · exact w1.1
  · exact w2.1
  · exact w3.1
  · have hae := F.hae
    have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
    have hwf := hW.winFacts
    unfold WinFacts at hwf
    have hal16 := F.al
    have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
    have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
    refine k644 _ _ (n644_of hlo hae hP hrun hRs hPRs
      ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hAt, hperm, hfr, hhi⟩⟩ hTr hRd hSb htl hcap hbody hF8 hc8
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · have h0 := at_stack hlo hhi2 (o := 0) (by decide)
      rw [BitVec.add_zero] at h0
      exact fw_store (fw_store (fw_store (fw_store (fw_store (fun _ _ => rfl)
        (at_stack hlo hhi2 (o := 296) (by decide))) (at_stack hlo hhi2 (o := 72) (by decide)))
        (at_stack hlo hhi2 (o := 80) (by decide))) (at_stack hlo hhi2 (o := 88) (by decide))) h0
    · intro o ho hn
      simp only [a8Slots, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      unfold Ctx.at_
      rw [sm_off0 (by omega) (by omega), sm_off (by omega) (by omega) (by omega),
        sm_off (by omega) (by omega) (by omega), sm_off (by omega) (by omega) (by omega),
        sm_off (by omega) (by omega) (by omega)]
    · simp only [MachineState.code_setMem]
    all_goals
      obtain ⟨af1, af2, af3, af4⟩ := allocFacts X.env hWM
      have q0 := w0.2.2
      have q1 := w1.2.2
      have q2 := w2.2.2
      have q3 := w3.2.2
      replace q0 : _ < X.env.stackLimit.toNat := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right
        (by decide)) q0) af3
      replace q1 : _ < X.env.stackLimit.toNat := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right
        (by decide)) q1) af3
      replace q2 : _ < X.env.stackLimit.toNat := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right
        (by decide)) q2) af3
      replace q3 : _ < X.env.stackLimit.toNat := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right
        (by decide)) q3) af3
      have b0 := body_val hbody (k := 0) (by omega)
      have b1 := body_val hbody (k := 1) (by omega)
      simp only [Nat.reduceMul, Nat.reduceAdd, BitVec.add_zero] at b0 b1
      simp (disch := first | decide | assumption | omega) only [Ctx.at_, sm_off, sm_off0, sm_low hlo hhi2,
        sm_low0 hlo hhi2, MachineState.getMem_setMem_eq, BitVec.add_zero, Kp, Tactic.rf_get_x2, Tactic.rf_get_x8,
        Tactic.rf_get_x9,
        Tactic.rf_get_x12, Tactic.rf_get_x18, Tactic.rf_get_x20, Tactic.rf_get_x21, Tactic.rf_get_x23,
        Tactic.rf_get_x24, Tactic.rf_get_x25, b0.1, b0.2, b1.1, b1.2, and_self]
  · rw [hlen] at hc; exact absurd hc (by decide)
  · rw [hlen] at hc; exact absurd hc (by decide)

/-! ## `high` read (labels 644 to 647) -/

theorem fofNat {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} (hOk : LvOk X cfg ℓ) :
    (BitVec.ofNat 64 (foldOf cfg ℓ)).toNat = foldOf cfg ℓ := by
  have h64 : foldOf cfg ℓ < 2 ^ 64 := by have := (foldOf_mem hOk).2; omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]

/-- **`next_scalars(f)` out of room: no room for `vsoP`.** -/
theorem a8_room2 {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {al : List E} {gl : List Model.GluedClaimRust}
    (hOk : LvOk X cfg ℓ) (hne : ℓ ≠ cfg.folds.length - 1) (hal : al.length = aBefore cfg ℓ + foldOf cfg ℓ)
    (hgl : gl.length = 2 * ℓ)
    (h : ¬ Room X.env.alloc (X.τ + (prefixP X.logN cfg X.cs ℓ + commonP (foldOf cfg ℓ) (X.logN - al.length) +
      collectP 2 + grownP al.length gl.length)) (collectP (foldOf cfg ℓ))) :
    ¬ Room X.env.alloc X.τ (vsoP X.logN X.rate X.cs) := by
  have hb := a8_budget hOk hne hal (a8_na hOk hal) (a3_ng hOk hgl)
  refine room_of ?_ h
  simp only [readsP] at hb
  omega

/-- **The halves' slots kept** where their two slots and their blocks are. -/
theorem hv_agree {X : Ctx} {M M' : MachineState} {hv : List E} {bH : List Hole}
    (h : SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x128 0x0 none hv bH)
    (h1 : M'.getMem (X.at_ 0x128) = M.getMem (X.at_ 0x128)) (h2 : M'.getMem (X.at_ 0x0) = M.getMem (X.at_ 0x0))
    (hb : ∀ b ∈ bH, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) :
    SlotsVecH GenF.Layouts.E.byteSize EEl X M' 0x128 0x0 none hv bH := by
  obtain ⟨cap, hc, -, hbd⟩ := h
  exact ⟨cap, by rw [h1, hc], trivial, by rw [h2]; exact body_agree hbd hb⟩

/-- **After `next_scalars(f)`'s `Ok`** (label 648): `high` at `0x2c0` owning `bHi`, the transcript at `t2`, the rest
after `high`. -/
def N648 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ t2 hv high bRd bSub bH bHi,
    Rest X (afterHigh X cfg sc ℓ s c al rs sub
      (Model.digestFromHalvesRust (Model.limbs (hv.getD 0 0)) (Model.limbs (hv.getD 1 0))) high) t2 ∧
    PRest X (afterHighFail X cfg sc ℓ s c al rs sub
      (Model.digestFromHalvesRust (Model.limbs (hv.getD 0 0)) (Model.limbs (hv.getD 1 0))) high) t2 ∧
    high.length = foldOf cfg ℓ ∧ hv.length = 2 ∧
    LvN X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bSub ++ bH ++ bHi) (highP X cfg ℓ al) r M ∧ Tr X M t2 ∧
    RdAt X M (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH M (X.at_ 0x220) sub bSub ∧
    SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x128 0x0 none hv bH ∧
    M.getMem (X.at_ 0x48) = (Model.limbs (hv.getD 0 0)).1 ∧ M.getMem (X.at_ 0x50) = (Model.limbs (hv.getD 0 0)).2 ∧
    M.getMem (X.at_ 0x58) = (Model.limbs (hv.getD 1 0)).1 ∧ r .x8 = (Model.limbs (hv.getD 1 0)).2 ∧
    EVecAtH M (X.at_ 0x2c0) (high.map Model.limbs) bHi ∧ F8 X cfg ℓ s c al rs sub M ∧ Kp X r ∧
    r .x9 = BitVec.ofNat 64 (X.logN - al.length) ∧ r .x18 = BitVec.ofNat 64 (leafWordsOf ℓ (foldOf cfg ℓ)) ∧
    r .x20 = blOf X.logN (rateOf cfg ℓ) al ∧ r .x21 = M.getMem (X.at_ 0x298)

/-- **On the way to `D0`** (labels 648 to 653, 1490 to 1493): `N625e`'s with the halves at `0x128`, `0x0`. -/
def N648e (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ErrW X (M.getMem (X.at_ 0x2c8)) ∧ M.getMem (X.at_ 0x2c0) = 0xffffffffffffffff#64 ∧
    r .x24 = 0xffffffffffffffff#64 ∧
    ∃ cfg sc ℓ al gl root δ f rs sub hv bRd bSub bH, LvN X cfg sc ℓ al gl root (bRd ++ bSub ++ bH) δ r M ∧
      RdAt X M f rs bRd ∧ SubspaceAtH M (X.at_ 0x220) sub bSub ∧
      SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x128 0x0 none hv bH ∧ JAt X M ∧
      r .x21 = M.getMem (X.at_ 0x298) ∧ r .x23 = BitVec.ofNat 64 X.env.alloc.heap

/-- **After `next_scalars(f)`'s call** (label 648): `N648` on `Ok`, `N648e` on `Err`. -/
theorem n648_post {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {t0 t1 : Model.TState} {hv : List E}
    {r' regs : Reg → Word} {M m1 : MachineState} {bV bS bR bF bA bG bRd bSub bH lv : List Hole} {g : LHeap}
    {r : Reg → Word}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hOk : LvOk X cfg ℓ) (hG : ∀ g ∈ s.glued, GluedFits X cfg ℓ al g)
    (hV : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ al s.glued s.currentRoot bA bG)
    (hAt : AllocAt X.env.alloc M g lv)
    (hperm : lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bH) ++ X.live))
    (hfr : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bH), b ∉ X.live)
    (hhi' : g.list.hi ≤ X.τ + (prefixP X.logN cfg X.cs ℓ + commonP (foldOf cfg ℓ) (X.logN - al.length) +
      collectP 2 + grownP al.length s.glued.length))
    (hTr : Tr X M (cmOf (hgtOf cfg ℓ (X.logN - al.length)) (wdOf cfg ℓ) hv t1))
    (hrun : (Model.TM.nextScalars 2).run t0 = some (hv, t1))
    (hRs : Rest X (nfb X cfg sc ℓ s c al rs sub) t0) (hPRs : PRest X (nff X cfg sc ℓ s c al rs sub) t0)
    (htl : hv.length = 2) (hRd : RdAt X M (foldOf cfg ℓ) rs bRd) (hSub : SubspaceAtH M (X.at_ 0x220) sub bSub)
    (hHv : SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x128 0x0 none hv bH)
    (w48 : M.getMem (X.at_ 0x48) = (Model.limbs (hv.getD 0 0)).1)
    (w50 : M.getMem (X.at_ 0x50) = (Model.limbs (hv.getD 0 0)).2)
    (w58 : M.getMem (X.at_ 0x58) = (Model.limbs (hv.getD 1 0)).1)
    (hF8 : F8 X cfg ℓ s c al rs sub M)
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x2c0) (h11 : regs .x11 = X.regs .x10)
    (hk : ∀ a, ¬ HeapW X.env lv [] (fun regs _ a =>
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)) regs M a →
      m1.getMem a = M.getMem a)
    (hc : m1.code = M.code)
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧
      PostRel lv [] (X.τ + (prefixP X.logN cfg X.cs ℓ + commonP (foldOf cfg ℓ) (X.logN - al.length) + collectP 2 +
        grownP al.length s.glued.length)) (collectP (foldOf cfg ℓ)) live' ∧
      match (Model.TM.nextScalars (foldOf cfg ℓ)).run (cmOf (hgtOf cfg ℓ (X.logN - al.length)) (wdOf cfg ℓ) hv t1)
        with
      | some (vs, t'') => ∃ bufs, live'.Perm (bufs ++ lv) ∧ (∀ b ∈ bufs, b ∉ lv) ∧
          ResultVecEAt m1 (X.sp + 704#64) (some (vs.map Model.limbs)) bufs ∧
          m1.getMem (X.sp + 704#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) =
            BitVec.ofNat 64 (collectCap (foldOf cfg ℓ)) ∧
          TranscriptAtH X.env m1 (X.regs .x10) t'' X.bs ∧ proofAddr m1 (X.regs .x10) = proofAddr M (X.regs .x10)
      | none => live'.Perm lv ∧ ResultVecEAt m1 (X.sp + 704#64) none [] ∧
          m1.getMem (X.sp + 704#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0) =
            BitVec.ofNat 64 GenF.Layouts.VerifierError.StreamExhausted.tag ∧
          ¬ nextScalarsFail (foldOf cfg ℓ) (cmOf (hgtOf cfg ℓ (X.logN - al.length)) (wdOf cfg ℓ) hv t1))
    (r2 : r' .x2 = X.sp) (rK : Kp X r') (r8 : r' .x8 = (Model.limbs (hv.getD 1 0)).2)
    (r9 : r' .x9 = BitVec.ofNat 64 (X.logN - al.length))
    (r18 : r' .x18 = BitVec.ofNat 64 (leafWordsOf ℓ (foldOf cfg ℓ))) (r20 : r' .x20 = blOf X.logN (rateOf cfg ℓ) al)
    (r21 : r' .x21 = M.getMem (X.at_ 0x298)) :
    N648 X cfg sc ℓ s c al rs sub r' m1 ∨ N648e X r' m1 := by
  obtain ⟨h', live', hA', hpr, hm⟩ := hpost
  have keep : ∀ (bufs : List Hole), (∀ q, q + 8 ≤ 0x380 → (q + 8 ≤ 0x2c0 ∨ 0x2c0 + 24 ≤ q) →
      m1.getMem (X.at_ q) = M.getMem (X.at_ q)) →
      (∀ b ∈ bRd ++ bSub ++ bH, Agree M m1 (b.addr / 8 * 8) (b.addr + b.size)) →
      RdAt X m1 (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH m1 (X.at_ 0x220) sub bSub ∧ F8 X cfg ℓ s c al rs sub m1 ∧
        SlotsVecH GenF.Layouts.E.byteSize EEl X m1 0x128 0x0 none hv bH ∧
        m1.getMem (X.at_ 0x48) = (Model.limbs (hv.getD 0 0)).1 ∧
        m1.getMem (X.at_ 0x50) = (Model.limbs (hv.getD 0 0)).2 ∧
        m1.getMem (X.at_ 0x58) = (Model.limbs (hv.getD 1 0)).1 ∧
        m1.getMem (X.at_ 0x298) = M.getMem (X.at_ 0x298) := by
    intro _ hsl hag
    have sl : ∀ q, q + 8 ≤ 0x2c0 → m1.getMem (X.at_ q) = M.getMem (X.at_ q) := fun q hq =>
      hsl q (by omega) (.inl hq)
    have hs6 : ∀ q ∈ [0x220, 0x228, 0x230, 0x238, 0x240, 0x248], m1.getMem (X.at_ q) = M.getMem (X.at_ q) := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact sl _ (by decide)
    have hs8 : ∀ q ∈ f8Slots, m1.getMem (X.at_ q) = M.getMem (X.at_ q) := by
      intro q hq
      simp only [f8Slots, List.mem_cons, List.not_mem_nil, or_false] at hq
      exact sl q (by omega)
    exact ⟨RdAt.agree hRd (sl _ (by decide)) (sl _ (by decide)) (sl _ (by decide))
        (fun b hb => hag b (by simp [hb])),
      sub_agree hSub hs6 (fun b hb => hag b (by simp [hb])), f8_keep hF8 hs8,
      hv_agree hHv (sl _ (by decide)) (sl _ (by decide)) (fun b hb => hag b (by simp [hb])),
      (sl _ (by decide)).trans w48, (sl _ (by decide)).trans w50, (sl _ (by decide)).trans w58, sl _ (by decide)⟩
  rcases hrun2 : (Model.TM.nextScalars (foldOf cfg ℓ)).run
    (cmOf (hgtOf cfg ℓ (X.logN - al.length)) (wdOf cfg ℓ) hv t1) with _ | ⟨high, t2⟩ <;> simp only [hrun2] at hm
  · obtain ⟨hp', ⟨-, htag⟩, hf0, hnf⟩ := hm
    obtain ⟨hN, hsl, hag⟩ := call_post (bufs := []) (n := GenF.Layouts.ResultVecE.byteSize) hP hlo hhi (by decide)
      (by decide) (by decide) hOk hG hV hLc hAt hperm hfr hhi' h2 h10 h11 hk hc r2 hA' hpr
      (by simpa using hp') (by simp)
    obtain ⟨hRd', hSub', hF8', hHv', -, -, -, e298⟩ := keep [] hsl hag
    rw [e2c0, X.at_add, show 704 + GenF.Layouts.ResultVecE.Err.f0 = 0x2c8 from rfl] at hf0
    rw [e2c0, X.at_add, show 704 + GenF.Layouts.ResultVecE.tagOffset = 0x2c0 from rfl] at htag
    have hf0' := hf0
    have htag' : m1.getMem (X.at_ 0x2c0) = 0xffffffffffffffff#64 := htag
    right
    refine ⟨⟨run_none_h hrun hrun2 hRs, nofail_h hrun hrun2 hnf hPRs, by rw [hf0']; decide⟩, htag', rK.2.1,
      cfg, sc, ℓ, al, s.glued, s.currentRoot, _, _, rs, sub, hv, bRd, bSub, bH, by simpa using hN, hRd', hSub',
      hHv', hF8'.2.2.2.2.2.2.1, r21.trans e298.symm, rK.1⟩
  · obtain ⟨bufs, hp', hfrs, hev, -, hT1, hq1⟩ := hm
    obtain ⟨hN, hsl, hag⟩ := call_post (n := GenF.Layouts.ResultVecE.byteSize) hP hlo hhi (by decide)
      (by decide) (by decide) hOk hG hV hLc hAt hperm hfr hhi' h2 h10 h11 hk hc r2 hA' hpr hp' hfrs
    obtain ⟨hRd', hSub', hF8', hHv', e48, e50, e58, e298⟩ := keep bufs hsl hag
    left
    exact ⟨t2, hv, high, bRd, bSub, bH, bufs, rest_a8a hrun hrun2 hRs, prest_a8a hrun hrun2 hPRs,
      Model.Returns.nextScalars _ _ high t2 hrun2, htl, by simpa only [highP, List.append_assoc] using hN,
      ⟨hT1, hq1.trans hTr.2⟩, hRd', hSub', hHv', e48, e50, e58, r8, hev, hF8', rK, r9, r18, r20,
      r21.trans e298.symm⟩

-- The symbolic run through `next_scalars(f)`'s contract at the call.
set_option rv_sym.heap true in
theorem a8a_r3 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub (hH : Hyp env p i L n need X Q ret top)
    (k648 : ∀ r M, N648 X cfg sc ℓ s c al rs sub r M → AtV p i Q ret top rest 1296 r M)
    (k648e : ∀ r M, N648e X r M → AtV p i Q ret top rest 1296 r M)
    (r : Reg → Word) (M : MachineState) (hC : N644 X cfg sc ℓ s c al rs sub r M) :
    AtV p i Q ret top rest 1288 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨t0, t1, hv, bRd, bSub, bH, hrun, hRs, hPRs, ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hV, hLc,
    ⟨g, lv, hAt, hperm, hfr, hhi⟩⟩, hTr, hRd, hSb, htl, hHv, w48, w50, w58, e8, hF8, hc8, e12, ⟨k23, k24, k25⟩, e9,
    e18, e20, e21⟩ := hC
  have hFr := hV.1
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hW := F.win
  have hroom := F.room
  have hal16 := F.al
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have h2 : r .x2 = X.sp := hFr.1
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hts := tslot_of (o := 0x2c0) (n := 24) hP hTr (fun b hb => hperm.symm.subset (List.mem_append_right _ hb))
    (by rw [hx2]; omega) (by rw [hx2]; omega) (by rw [hx2]; omega) (by decide) (by decide) (by decide)
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hR := And.intro h2 (And.intro k23 (And.intro k24 (And.intro k25 (And.intro e9 (And.intro e18
    (And.intro e20 (And.intro e21 (And.intro e8 e12))))))))
  have hNs := F.hNs (cmOf (hgtOf cfg ℓ (X.logN - al.length)) (wdOf cfg ℓ) hv t1) X.bs lv []
    (X.τ + (prefixP X.logN cfg X.cs ℓ + commonP (foldOf cfg ℓ) (X.logN - al.length) + collectP 2 +
      grownP al.length s.glued.length))
  have hK := Hid.mk andI[hFr, hP, hOk, hG, hV, hLc, hAt, hperm, hfr, hhi, hTr, hrun, hRs, hPRs, htl, hRd, hSb, hHv,
    w48, w50, w58, hF8]
  clear * - hp hL hW hae hroom hal16 hx2 hsp hlo hhi2 hts hR hK hS hNs k648 k648e
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1296] with [hL] using [hNs]
  all_goals obtain ⟨hFr, hP, hOk, hG, hV, hLc, hAt, hperm, hfr, hhi, hTr, hrun, hRs, hPRs, htl, hRd, hSb, hHv,
    w48, w50, w58, hF8⟩ := hK.get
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
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, fofNat hOk] at hs
    rcases hs with hr | hf
    · exact hS fr st r' m' ⟨h10, .inl (a8_room2 hOk hF8.2.1 hF8.2.2.2.2.2.2.2.2.1 hF8.2.2.2.2.2.2.2.2.2 hr)⟩ ha
    · exact hS fr st r' m' ⟨h10, .inr (stop_h hrun hf hPRs)⟩ ha
  · simp only [fofNat hOk] at hret1_16
    rcases n648_post hP hlo hhi2 hOk hG hV hLc hAt hperm hfr hhi hTr hrun hRs hPRs htl hRd hSb hHv w48 w50 w58 hF8
      rfl rfl rfl hret1_14 hret1_17 hret1_16 (Tactic.rf_get_x2 ..)
      ⟨Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., Tactic.rf_get_x25 ..⟩ (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) with h | h
    · exact k648 _ _ h
    · exact k648e _ _ h

/-! ## The exits after stores to the frame -/

/-- **Stores to frame slots outside `lvSlots`** keep `LvN` and the blocks of `more`, without a transcript. -/
theorem lvN_storesT {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {more : List Hole} {δ : Nat}
    {r r' : Reg → Word} {M M' : MachineState} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hN : LvN X cfg sc ℓ al gl root more δ r M)
    (hk : FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) M M')
    (hsl : ∀ o ∈ lvSlots, M'.getMem (X.at_ o) = M.getMem (X.at_ o)) (h2 : r' .x2 = X.sp) (hc : M'.code = M.code) :
    LvN X cfg sc ℓ al gl root more δ r' M' ∧ ∀ b ∈ more, Agree M M' (b.addr / 8 * 8) (b.addr + b.size) := by
  obtain ⟨h1, h2', bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hAt, hperm, hfr, hhi'⟩⟩ := hN
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hk' : FrameW (StepW X.env lv (X.regs .x2)) M M' := hk.mono fun a ha => .inl ha
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  obtain ⟨hV', hLc'⟩ := lvParts_keepT (r' := r') hlo hP hAt.1
    (fun b hb => hperm.symm.subset (by
      rcases List.mem_append.1 hb with hb | hb
      · exact List.mem_append_left _ (List.mem_append_left _ hb)
      · exact List.mem_append_right _ hb))
    (fun b hb => hfr b (List.mem_append_left _ hb)) hV hLc (hk.mono fun a ha => .inl (.inl ha)) hsl h2 hc
  have hA' : AllocAt X.env.alloc M' g lv := allocAt_keep hAt hk fun a ha => ⟨by omega, by omega⟩
  exact ⟨⟨h1, h2', bV, bS, bR, bF, bA, bG, hV', hLc', ⟨g, lv, hA', hperm, hfr, hhi'⟩⟩,
    fun b hb => blk_agree hAt hlo' hk' (hperm.symm.subset (by simp [hb]))⟩

/-- **`D0` after stores to `0x158` and `0x150`** (labels 650, 652): the level's frame, `rounds`, the subspace and
the halves kept. -/
theorem d0_stores {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {δ f : Nat} {rs : List FoldRound}
    {sub : Model.SubspaceRust} {hv : List E} {bRd bSub bH : List Hole} {r r' : Reg → Word} {M M2 : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hN : LvN X cfg sc ℓ al gl root (bRd ++ bSub ++ bH) δ r M) (hRd : RdAt X M f rs bRd)
    (hS : SubspaceAtH M (X.at_ 0x220) sub bSub) (hHv : SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x128 0x0 none hv bH)
    (hJ : JAt X M)
    (hk : FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) M M2)
    (hsl : ∀ o, o + 8 ≤ 0x380 → o ≠ 0x158 → o ≠ 0x150 → M2.getMem (X.at_ o) = M.getMem (X.at_ o))
    (hc : M2.code = M.code) (r2 : r' .x2 = X.sp) (h18 : r' .x18 = M2.getMem (X.at_ 0x40))
    (h21 : r' .x21 = M.getMem (X.at_ 0x298)) (h23 : r' .x23 = BitVec.ofNat 64 X.env.alloc.heap)
    (hR : Res X (r' .x9) M2) : D0At X r' M2 := by
  have hkey : ∀ o ∈ lvSlots, o + 8 ≤ 0x380 ∧ o ≠ 0x158 ∧ o ≠ 0x150 := by decide
  obtain ⟨hN', hag⟩ := lvN_storesT hlo hP hN hk
    (fun o ho => hsl o (hkey o ho).1 (hkey o ho).2.1 (hkey o ho).2.2) r2 hc
  have sl : ∀ o, o + 8 ≤ 0x380 → o ≠ 0x158 → o ≠ 0x150 → M2.getMem (X.at_ o) = M.getMem (X.at_ o) := hsl
  have hs6 : ∀ q ∈ [0x220, 0x228, 0x230, 0x238, 0x240, 0x248], M2.getMem (X.at_ q) = M.getMem (X.at_ q) := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact sl _ (by decide) (by decide) (by decide)
  have hJ' : JAt X M2 := by
    obtain ⟨j1, j2, j3⟩ := hJ
    have s130 := sl 0x130 (by decide) (by decide) (by decide)
    have s240 := sl 0x240 (by decide) (by decide) (by decide)
    have s138 := sl 0x138 (by decide) (by decide) (by decide)
    have s238 := sl 0x238 (by decide) (by decide) (by decide)
    have s40 := sl 0x40 (by decide) (by decide) (by decide)
    exact ⟨by rw [s130, s240, j1], by rw [s138, s238, j2], by rw [s40, s138, j3]⟩
  exact d0At_of hP.2.2.2.2.2.2.2.2.2.2.2.2.1 (lvE_of hN' r2)
    (RdAt.agree hRd (sl _ (by decide) (by decide) (by decide)) (sl _ (by decide) (by decide) (by decide))
      (sl _ (by decide) (by decide) (by decide)) (fun b hb => hag b (by simp [hb])))
    (sub_agree hS hs6 (fun b hb => hag b (by simp [hb])))
    (hv_agree hHv (sl _ (by decide) (by decide) (by decide)) (sl _ (by decide) (by decide) (by decide))
      (fun b hb => hag b (by simp [hb]))) hJ' h18
    (h21.trans (sl _ (by decide) (by decide) (by decide)).symm) h23 hR

set_option rv_sym.heap true in
/-- **A8a's second `Err` exit** (labels 648 to 653, 1490 to 1493): to `D0`. -/
theorem a8a_r3e (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (kD0 : ∀ r M, D0At X r M → AtV p i Q ret top rest 3112 r M) (r : Reg → Word) (M : MachineState)
    (hC : N648e X r M) : AtV p i Q ret top rest 1296 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨hw, htag, h24, cfg, sc, ℓ, al, gl, root, δ, f, rs, sub, hv, bRd, bSub, bH, hN, hRd, hSb, hHv, hJ, h21,
    h23⟩ := hC
  have hp := F.hp
  have hL := F.hL
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨-, -, bV, bS, bR, bF, bA, bG, hV, -⟩ := id hN
  have h2 : r .x2 = X.sp := hV.1.1
  have hW := F.win
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := F.win.after hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hR := And.intro h2 (And.intro h24 (And.intro h21 h23))
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [3112, 1308]
  · have hwf := hW.winFacts
    unfold WinFacts at hwf
    have hal16 := F.al
    have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
    have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
    refine kD0 _ _ (d0_stores hlo hP hN hRd hSb hHv hJ ?_ ?_ ?_ (Tactic.rf_get_x2 ..) ?_ (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x23 ..) (res_of hw))
    · exact fw_store (fw_store (fun _ _ => rfl) (at_stack hlo hhi2 (o := 344) (by decide)))
        (at_stack hlo hhi2 (o := 336) (by decide))
    · intro o ho h1 h3
      unfold Ctx.at_
      rw [sm_off (by omega) (by omega) (by omega), sm_off (by omega) (by omega) (by omega)]
    · simp only [MachineState.code_setMem]
    · refine (Tactic.rf_get_x18 ..).trans ?_
      unfold Ctx.at_
      rw [sm_off (by decide) (by decide) (by decide), sm_off (by decide) (by decide) (by decide)]
  · exact absurd htag hc

/-! ## `high` stored (labels 648 to 654) -/

/-- **An `E` vector's three words**: its capacity, its length and its buffer. -/
theorem evec_facts {M : MachineState} {a : Word} {xs : List E} {bs : List Hole}
    (hev : EVecAtH M a (xs.map Model.limbs) bs) :
    ∃ cap, M.getMem a = BitVec.ofNat 64 cap ∧ M.getMem (a + BitVec.ofNat 64 16) = BitVec.ofNat 64 xs.length ∧
      BodyAtH GenF.Layouts.E.byteSize EEl M cap (M.getMem (a + BitVec.ofNat 64 8)) xs bs := by
  obtain ⟨cap, ptr, buf, ebs, hcap, hptr, hlen, hle, hlt, hw, hbuf, hebl, he, rfl⟩ := hev
  have hnil : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl' => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl'
    exact (he k (by rw [hebl] at hk; exact hk) hk).2
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero] at hcap hptr hlen
  simp only [List.length_map] at hle hlen
  rw [hnil, List.append_nil]
  simp only [GenF.Layouts.E.byteSize] at hw hbuf ⊢
  refine ⟨cap, hcap, hlen, ⟨by omega, hlt, by rw [hptr]; exact hw, by rw [hptr]; exact hbuf, fun k hk => ?_⟩⟩
  have := (he k (by simpa using hk) (by rw [hebl]; simpa using hk)).1
  rw [hptr]
  simpa [EEl, GenF.Layouts.E.byteSize] using this

/-- The slots written at labels 650, 652 and 654. -/
def a8Slots2 : List Nat := [0x158, 0x150, 0xa8]

/-- **`S8b` from the state after the stores** of labels 648 to 654. -/
theorem s8b_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {t2 : Model.TState} {hv high : List E}
    {bRd bSub bH bHi : List Hole} {r r' : Reg → Word} {M M2 : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hRs : Rest X (afterHigh X cfg sc ℓ s c al rs sub
      (Model.digestFromHalvesRust (Model.limbs (hv.getD 0 0)) (Model.limbs (hv.getD 1 0))) high) t2)
    (hPRs : PRest X (afterHighFail X cfg sc ℓ s c al rs sub
      (Model.digestFromHalvesRust (Model.limbs (hv.getD 0 0)) (Model.limbs (hv.getD 1 0))) high) t2)
    (hfl : high.length = foldOf cfg ℓ) (htl : hv.length = 2)
    (hN : LvN X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bSub ++ bH ++ bHi) (highP X cfg ℓ al) r M)
    (hTr : Tr X M t2) (hRd : RdAt X M (foldOf cfg ℓ) rs bRd) (hSub : SubspaceAtH M (X.at_ 0x220) sub bSub)
    (hHv : SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x128 0x0 none hv bH)
    (w48 : M.getMem (X.at_ 0x48) = (Model.limbs (hv.getD 0 0)).1)
    (w50 : M.getMem (X.at_ 0x50) = (Model.limbs (hv.getD 0 0)).2)
    (w58 : M.getMem (X.at_ 0x58) = (Model.limbs (hv.getD 1 0)).1)
    (hev : EVecAtH M (X.at_ 0x2c0) (high.map Model.limbs) bHi) (hF8 : F8 X cfg ℓ s c al rs sub M)
    (hk : FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) M M2)
    (hsl : ∀ o, o + 8 ≤ 0x380 → o ∉ a8Slots2 → M2.getMem (X.at_ o) = M.getMem (X.at_ o)) (hc : M2.code = M.code)
    (wa8 : M2.getMem (X.at_ 0xa8) = M.getMem (X.at_ 0x2c0))
    (w158 : M2.getMem (X.at_ 0x158) = M.getMem (X.at_ 0x2c8))
    (w150 : M2.getMem (X.at_ 0x150) = M.getMem (X.at_ 0x2d0))
    (r2 : r' .x2 = X.sp) (rK : Kp X r') (r8 : r' .x8 = (Model.limbs (hv.getD 1 0)).2)
    (r9 : r' .x9 = BitVec.ofNat 64 (X.logN - al.length))
    (r18 : r' .x18 = BitVec.ofNat 64 (leafWordsOf ℓ (foldOf cfg ℓ))) (r20 : r' .x20 = blOf X.logN (rateOf cfg ℓ) al)
    (r21 : r' .x21 = M.getMem (X.at_ 0x298)) :
    S8b X cfg sc ℓ s c al rs sub r' M2 := by
  have hkey : ∀ o ∈ lvSlots, o + 8 ≤ 0x380 ∧ o ∉ a8Slots2 := by decide
  obtain ⟨hN', hT', hag⟩ := lvN_stores hlo hae hP hN hTr hk (fun o ho => hsl o (hkey o ho).1 (hkey o ho).2) r2 hc
  have sl : ∀ o, o + 8 ≤ 0x380 → o ∉ a8Slots2 → M2.getMem (X.at_ o) = M.getMem (X.at_ o) := hsl
  have hs6 : ∀ q ∈ [0x220, 0x228, 0x230, 0x238, 0x240, 0x248], M2.getMem (X.at_ q) = M.getMem (X.at_ q) := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact sl _ (by decide) (by decide)
  have hs8 : ∀ q ∈ f8Slots, M2.getMem (X.at_ q) = M.getMem (X.at_ q) := by
    intro q hq
    simp only [f8Slots, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact sl _ (by decide) (by decide)
  have hF8' := f8_keep hF8 hs8
  obtain ⟨cap, hcap, hlen, hbody⟩ := evec_facts hev
  rw [X.at_add, show 0x2c0 + 16 = 0x2d0 from rfl] at hlen
  rw [X.at_add, show 0x2c0 + 8 = 0x2c8 from rfl] at hbody
  obtain ⟨h1, h2, h3, hCf, hc', hRp, hJ, hLl, hal, hgl⟩ := hF8'
  refine ⟨t2, _, high, ⟨h1, h2, ⟨bRd, bSub, bH, bHi, hv, lv_of (by simpa only [List.append_nil] using hN') hT',
    RdAt.agree hRd (sl _ (by decide) (by decide)) (sl _ (by decide) (by decide)) (sl _ (by decide) (by decide))
      (fun b hb => hag b (by simp [hb])),
    sub_agree hSub hs6 (fun b hb => hag b (by simp [hb])), htl,
    hv_agree hHv (sl _ (by decide) (by decide)) (sl _ (by decide) (by decide)) (fun b hb => hag b (by simp [hb])),
    rfl, (sl _ (by decide) (by decide)).trans w48, (sl _ (by decide) (by decide)).trans w50,
    (sl _ (by decide) (by decide)).trans w58, r8,
    ⟨cap, wa8.trans hcap, w150.trans hlen, by rw [w158]; exact body_agree hbody fun b hb => hag b (by simp [hb])⟩⟩,
    hfl, h3, hCf, hc', hRp, hJ, hLl, hal, hgl, rK, r9, r18, r20, r21.trans (sl _ (by decide) (by decide)).symm⟩,
    hRs, hPRs⟩

-- The symbolic run through the stores of labels 648 to 654.
set_option rv_sym.heap true in
theorem a8a_r4 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub (hH : Hyp env p i L n need X Q ret top)
    (k655 : ∀ r M, S8b X cfg sc ℓ s c al rs sub r M → AtV p i Q ret top rest 1310 r M) (r : Reg → Word)
    (M : MachineState) (hC : N648 X cfg sc ℓ s c al rs sub r M) : AtV p i Q ret top rest 1296 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨t2, hv, high, bRd, bSub, bH, bHi, hRs, hPRs, hfl, htl, hN, hTr, hRd, hSb, hHv, w48, w50, w58, e8, hev, hF8,
    ⟨k23, k24, k25⟩, e9, e18, e20, e21⟩ := hC
  obtain ⟨-, -, bV, bS, bR, bF, bA, bG, hV, -⟩ := id hN
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have h2 : r .x2 = X.sp := hV.1.1
  have hWM : WindowsH X.env top M := hW.after hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨cap, hcap, -, hbody⟩ := evec_facts hev
  have hR := And.intro h2 (And.intro k23 (And.intro k24 (And.intro k25 (And.intro e9 (And.intro e18
    (And.intro e20 (And.intro e21 e8)))))))
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1310, 2980]
  · exfalso
    rw [show X.sp + 704#64 = X.at_ 704 from rfl, hcap] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbody.2.1,
      show (18446744073709551615#64 : Word).toNat = 18446744073709551615 from rfl] at this
    have := hbody.2.2.1
    simp only [GenF.Layouts.E.byteSize] at this
    omega
  · have hae := F.hae
    have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
    have hwf := hW.winFacts
    unfold WinFacts at hwf
    have hal16 := F.al
    have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
    have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
    refine k655 _ _ (s8b_of hlo hae hP hRs hPRs hfl htl hN hTr hRd hSb hHv w48 w50 w58 hev hF8 ?_ ?_ ?_ ?_ ?_ ?_
      (Tactic.rf_get_x2 ..) ⟨Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., Tactic.rf_get_x25 ..⟩
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x20 ..)
      (Tactic.rf_get_x21 ..))
    · exact fw_store (fw_store (fw_store (fun _ _ => rfl) (at_stack hlo hhi2 (o := 344) (by decide)))
        (at_stack hlo hhi2 (o := 336) (by decide))) (at_stack hlo hhi2 (o := 168) (by decide))
    · intro o ho hn
      simp only [a8Slots2, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      unfold Ctx.at_
      rw [sm_off (by omega) (by omega) (by omega), sm_off (by omega) (by omega) (by omega),
        sm_off (by omega) (by omega) (by omega)]
    · simp only [MachineState.code_setMem]
    all_goals
      simp (disch := first | decide | omega) only [Ctx.at_, sm_off, MachineState.getMem_setMem_eq]

/-- **A8a** (labels 620 to 654): from C5 to `S8b`, or through the `Err` exits to `D3` and `D0`. -/
theorem a8a_proof (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub (hH : Hyp env p i L n need X Q ret top)
    (k655 : ∀ r M, S8b X cfg sc ℓ s c al rs sub r M → AtV p i Q ret top rest 1310 r M)
    (kD0 : ∀ r M, D0At X r M → AtV p i Q ret top rest 3112 r M)
    (kD3 : ∀ r M, D3At X r M → AtV p i Q ret top rest 3142 r M) (t' : Model.TState) (r : Reg → Word)
    (M : MachineState) (hC : C5At X cfg sc ℓ s c al rs sub t' r M) : AtV p i Q ret top rest 1240 r M :=
  a8a_r1 X Q ret top rest cfg sc ℓ s c al rs sub hH
    (a8a_r2 X Q ret top rest cfg sc ℓ s c al rs sub hH
      (a8a_r3 X Q ret top rest cfg sc ℓ s c al rs sub hH (a8a_r4 X Q ret top rest cfg sc ℓ s c al rs sub hH k655)
        (a8a_r3e X Q ret top rest hH kD0)))
    (a8a_r1e X Q ret top rest hH kD3) t' r M hC

end Rv64mc.ProofF.Whir.StackedOpening

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a8a_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.StackedOpening.a8a_proof
