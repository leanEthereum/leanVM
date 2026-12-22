/-
  LeanVM.Compiler.Sound.Branches

  A placed `if` and `match`, a chain of `match`es included, from their blocks.
-/

module

public import LeanVM.Compiler.Sound.Nodes
public import LeanVM.Compiler.Check.Sound.Parts

/-!
# Placed branches

What a placed `if` (`ite_sem`, `ite_sem_else`) and a placed `match` mean, from what the blocks of their branches do. An
arm is its block, then an exit (`ArmP`). The stages of a chain of `match`es are taken from the last one (`tail_closed`,
`tail_open`) to the head (`chain_sem`).
-/

namespace LeanVM.Compiler

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core
open CheckS (Exit)

@[expose] public section

variable {κ : ℕ} {Γ : Site κ} {fp : K} {F : VMap Loc} {ctx : Ctx} {C : CallRel}
  {U : FnId → List E → Prop} {slots : Array KVal} {B : ℕ}

/-! ## `if` -/

section

variable (env : PlaceEnv Γ fp ctx C U slots B) {c : V} {z nz rest : List Stmt} {hints : List LHint}
  {lc bdest sfp edest one : Cell} {zero nonzero : List PStmt}
include env

/-- A branch with an `else` block: the block the condition selects runs, then the code after. -/
theorem ite_sem_else (hlc : wd Γ.L fp lc = valP Γ.L fp F c) (hsfp : wd Γ.L fp sfp = ofK fp)
    (hone : wd Γ.L fp one = 1) (hbz : BlockSem Γ fp ctx slots B zero (OB Γ fp F C U z) (HB Γ fp F C z))
    (hbnz : BlockSem Γ fp ctx slots B nonzero (OB Γ fp F C U nz) (HB Γ fp F C nz)) :
    BlockSem Γ fp ctx slots B [.ite hints lc bdest sfp zero true edest one nonzero]
      (Obl C U Γ.L.read (valP Γ.L fp F) (.ite c z nz)) (StmtS C Γ.L.read (valP Γ.L fp F) (.ite c z nz) rest) := by
  intro pos N kj kretP khalt g next kret hB hfill hsem hG hnext hret _
  simp only [PStmt.SemList, PStmt.Sem, ↓reduceIte] at hsem
  obtain ⟨hset, hj⟩ := hsem
  obtain ⟨hK, -, hfall, htaken⟩ := jumpAt_wd hj
  have hBs : pos + (2 + blockSize zero + (2 + blockSize nonzero)) ≤ B := by
    simpa [blockSize, stmtSize] using hB
  have hpc := env.pcLt
  simp only [blockFills, stmtFills, List.append_nil, ↓reduceIte] at hfill
  have hbd := holds_set_local env.pow (by simp only [elseAt, ↓reduceIte]; omega) hset
  rw [hlc] at hK hfall htaken
  obtain ⟨hGz, hGnz⟩ := hG hK
  refine ⟨hK, fun h0 => ?_, fun hne => ?_⟩
  · refine hbz (pos + 2) _ kj kretP khalt g next kret (by omega) hfill.left (hfall h0) (hGz h0)
      (fun hN' hg => ?_) hret
    obtain ⟨hset', hj'⟩ := hN'
    obtain ⟨-, -, -, htk⟩ := jumpAt_wd hj'
    exact hnext (htk (by rw [hone]; exact one_ne_zero)
      (holds_set_local env.pow (by simp only [elseAt, ↓reduceIte]; omega) hset') hsfp) hg
  · exact hbnz _ N kj kretP khalt g next kret (by simp only [elseAt, ↓reduceIte]; omega)
      hfill.right (htaken hne hbd hsfp) (hGnz hne) hnext hret

/-- A branch with no `else` block, whatever the fields of one hold. -/
theorem ite_sem (hlc : wd Γ.L fp lc = valP Γ.L fp F c) (hsfp : wd Γ.L fp sfp = ofK fp)
    (hbz : BlockSem Γ fp ctx slots B zero (OB Γ fp F C U z) (HB Γ fp F C z)) :
    BlockSem Γ fp ctx slots B [.ite hints lc bdest sfp zero false edest one nonzero]
      (Obl C U Γ.L.read (valP Γ.L fp F) (.ite c z [])) (StmtS C Γ.L.read (valP Γ.L fp F) (.ite c z []) rest) := by
  intro pos N kj kretP khalt g next kret hB hfill hsem hG hnext hret _
  simp only [PStmt.SemList, PStmt.Sem, Bool.false_eq_true, ↓reduceIte] at hsem
  obtain ⟨hset, hj⟩ := hsem
  obtain ⟨hK, -, hfall, htaken⟩ := jumpAt_wd hj
  have hBs : pos + (2 + blockSize zero) ≤ B := by simpa [blockSize, stmtSize] using hB
  have hpc := env.pcLt
  simp only [blockFills, stmtFills, List.append_nil, Bool.false_eq_true, ↓reduceIte] at hfill
  have hbd := holds_set_local env.pow (by simp only [elseAt, Bool.false_eq_true, ↓reduceIte]; omega) hset
  rw [hlc] at hK hfall htaken
  obtain ⟨hGz, hGnz⟩ := hG hK
  exact ⟨hK, fun h0 => hbz (pos + 2) _ kj kretP khalt g next kret (by omega) hfill (hfall h0) (hGz h0) hnext hret,
    fun hne => hnext (htaken hne hbd hsfp) (hGnz hne)⟩

end

/-! ## Arms -/

/-- The statements of an exit. -/
def ExitTail : Exit → List PStmt → Prop
  | .last, t => t = []
  | .join j one sfp, t => t = [.op [] (.jump one j sfp)]
  | .next lx nf one sfp, t => ∃ e, t = [.op [] (.slot lx nf e), .op [] (.jump one e sfp)]

section

variable (Γ fp F ctx C U slots B)

/-- One arm: its block, then the exit. -/
def ArmP (ex : Exit) (a : List Stmt) (b : List PStmt) : Prop :=
  ∃ blk t, b = blk ++ t ∧ ExitTail ex t ∧ BlockSem Γ fp ctx slots B blk (OB Γ fp F C U a) (HB Γ fp F C a)

/-- Arms in order, all but the last leaving by `ex`, the last by `exL`. -/
def ArmsP (ex exL : Exit) : List (List Stmt) → List (List PStmt) → Prop
  | [], [] => True
  | a :: as, b :: bs =>
      ArmP Γ fp F ctx C U slots B (match as with | [] => exL | _ => ex) a b ∧ ArmsP ex exL as bs
  | _, _ => False

end

/-- **Runs of arms glue**: a run that is not the last, then the others. -/
theorem ArmsP.append {ex exL : Exit} : ∀ {as as' : List (List Stmt)} {bs bs' : List (List PStmt)}, as' ≠ [] →
    ArmsP Γ fp F ctx C U slots B ex ex as bs → ArmsP Γ fp F ctx C U slots B ex exL as' bs' →
    ArmsP Γ fp F ctx C U slots B ex exL (as ++ as') (bs ++ bs')
  | [], _, [], _, _, _, h' => h'
  | [], _, _ :: _, _, _, h, _ => h.elim
  | _ :: _, _, [], _, _, h, _ => h.elim
  | a :: as, as', b :: bs, bs', hne, h, h' => by
    refine ⟨?_, ArmsP.append hne h.2 h'⟩
    have h1 := h.1
    cases as with
    | nil => cases as' with
      | nil => exact absurd rfl hne
      | cons => exact h1
    | cons => exact h1

theorem ArmsP.get {ex exL : Exit} : ∀ {as : List (List Stmt)} {bs : List (List PStmt)},
    ArmsP Γ fp F ctx C U slots B ex exL as bs → as.length = bs.length ∧ ∀ j (h : j < as.length) (h' : j < bs.length),
      ArmP Γ fp F ctx C U slots B (if j + 1 = as.length then exL else ex) as[j] bs[j]
  | [], [], _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | a :: as, b :: bs, h => by
    obtain ⟨hl, hg⟩ := ArmsP.get h.2
    refine ⟨by simp [hl], fun j h1 h2 => ?_⟩
    cases j with
    | zero =>
      have h1 := h.1
      cases as <;> simpa using h1
    | succ j => simpa using hg j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

theorem armsSize_take_le : ∀ (as : List (List PStmt)) (j : ℕ),
    armsSize (as.take j) ≤ armsSize as
  | [], _ => by simp [armsSize]
  | a :: as, 0 => by simp [armsSize]
  | a :: as, j + 1 => by
      have := armsSize_take_le as j
      simp only [List.take_succ_cons, armsSize]
      omega

section

variable {kj : E → E → Prop} {kretP : Prop} {khalt : E → E → Prop}

/-- A jump to arm `j`'s first instruction runs arm `j`. -/
theorem armsJump_get : ∀ (as : List (List PStmt)) (pos j : ℕ) (hj : j < as.length) {d f : E},
    PStmt.ArmsJump Γ fp as pos kj kretP khalt d f → d = Γ.tgt (pos + armsSize (as.take j)) →
    f = ofK fp →
    PStmt.SemList Γ fp as[j] (pos + armsSize (as.take j))
      (kj (Γ.tgt (pos + armsSize (as.take j) + blockSize as[j])) (ofK fp)) kj kretP khalt
  | [], _, _, hj, _, _, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | a :: as, pos, 0, _, d, f, h, hd, hf => by
      simp only [PStmt.ArmsJump] at h
      simpa [armsSize] using h.1 (by simpa [armsSize] using hd) hf
  | a :: as, pos, j + 1, hj, d, f, h, hd, hf => by
      simp only [PStmt.ArmsJump] at h
      have e : pos + blockSize a + armsSize (as.take j) =
          pos + armsSize ((a :: as).take (j + 1)) := by
        simp only [List.take_succ_cons, armsSize]
        omega
      have := armsJump_get as (pos + blockSize a) j (Nat.lt_of_succ_lt_succ hj) h.2
        (by rw [e]; exact hd) hf
      rw [e] at this
      exact this

end

theorem oblArms_get {rd : Reader} {σ : Val} {x : V} {g : Prop} : ∀ (arms : List (List Stmt))
    (j₀ : ℕ), OblArms C U rd σ x j₀ arms g → ∀ j (h : j < arms.length),
      σ x = ofK (addressOfIndex (j₀ + j)) → OblList C U rd σ arms[j] g
  | [], _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | a :: as, j₀, hobl, 0, _, hx => hobl.1 (by simpa using hx)
  | a :: as, j₀, hobl, j + 1, h, hx => by
      have := oblArms_get as (j₀ + 1) hobl.2 j (Nat.lt_of_succ_lt_succ h)
        (by rw [hx]; congr 2; omega)
      simpa using this

/-- **The arm the selector names runs**, then its exit, which goes on to the statements after the `match`. -/
theorem stage_run {ex exL : Exit} {x : V} {arms : List (List Stmt)} {rest : List Stmt} {blocks : List (List PStmt)}
    {pos nf : ℕ} {kj : E → E → Prop} {kretP : Prop} {khalt : E → E → Prop} {g next : Prop} {kret : List E → Prop}
    {d f : E} (harms : ArmsP Γ fp F ctx C U slots B ex exL arms blocks) (hB : pos + armsSize blocks ≤ B)
    (hfill : FillsIn slots (armsFills ctx.id nf blocks 0 pos)) (hgo : PStmt.ArmsJump Γ fp blocks pos kj kretP khalt d f)
    (hf : f = ofK fp)
    (hd : ∀ j, j < arms.length → valP Γ.L fp F x = ofK (addressOfIndex j) →
      d = Γ.tgt (pos + armsSize (blocks.take j)))
    (hG : OB Γ fp F C U (.match_ x arms :: rest) g) (hret : ctx.isMain = true ∨ kretP → kret (retWords Γ fp ctx))
    (hexit : ∀ j < arms.length, ∀ t, ExitTail (if j + 1 = arms.length then exL else ex) t →
      ∀ p, p + blockSize t = pos + armsSize (blocks.take (j + 1)) → p + blockSize t ≤ pos + armsSize blocks →
      PStmt.SemList Γ fp t p (kj (Γ.tgt (p + blockSize t)) (ofK fp)) kj kretP khalt → OB Γ fp F C U rest g →
      HB Γ fp F C rest next kret) :
    HB Γ fp F C (.match_ x arms :: rest) next kret := by
  obtain ⟨⟨j, hjlt, hxj⟩, hGarms⟩ := hG
  obtain ⟨hlen, hget⟩ := harms.get
  have hjb : j < blocks.length := hlen ▸ hjlt
  obtain ⟨blk, t, hblk, ht, hbs⟩ := hget j hjlt hjb
  have hsucc := armsSize_take_succ blocks j hjb
  have hle := armsSize_take_le blocks (j + 1)
  obtain ⟨-, hbf⟩ := armsFills_mem ctx.id nf blocks 0 pos j hjb
  have hsem := armsJump_get blocks pos j hjb hgo (hd j hjlt hxj) hf
  have hsize : blockSize blocks[j] = blockSize blk + blockSize t := by rw [hblk, blockSize_append]
  have hbfj : FillsIn slots (blockFills ctx.id blk (pos + armsSize (blocks.take j))) := fun y hy =>
    hfill y (hbf y (by rw [hblk, blockFills_append]; exact List.mem_append_left _ hy))
  rw [hblk, semList_append, blockSize_append, ← Nat.add_assoc] at hsem
  exact (holds_match_iff x arms _ kret).mpr ⟨j, hjlt, hxj, hbs _ _ _ kretP khalt _ _ kret (by omega) hbfj hsem
    (oblArms_get arms 0 hGarms j hjlt (by simpa using hxj)) (hexit j hjlt t ht _ (by omega) (by omega)) hret⟩

/-! ## Chains -/

/-- **A table read at a selector in range**: the cell holds the pc of the arm the slot names. -/
theorem slot_entry (env : PlaceEnv Γ fp ctx C U slots B) {pc lx first e : ℕ} {x : V} {j i : ℕ}
    (hslot : Holds Γ.L pc fp (Γ.R (.slot lx first e)))
    (hlx : wd Γ.L fp lx = valP Γ.L fp F x) (hxj : valP Γ.L fp F x = ofK (addressOfIndex j))
    (hfill : slots[first + j]? = some (.at ctx.id i)) (hi : Γ.pc0 + i < 2 ^ 128) :
    wd Γ.L fp e = Γ.tgt i := by
  have hread := (holds_slot hslot).2
  rw [hlx, hxj] at hread
  have e' : (ofK (addressOfIndex j)).limb 0 * addressOfIndex (Γ.l.tablesBase + first) =
      addressOfIndex (Γ.l.tablesBase + (first + j)) := by
    simp only [limb_ofK, Fin.val_zero, ↓reduceIte, addressOfIndex, ← pow_add]
    congr 1
    omega
  rw [e', env.jt _ _ _ hfill rfl, env.self] at hread
  exact (Option.some.inj hread).symm.trans (Γ.l.immediateWord_pow env.pow hi)

/-- **What the stages of a chain from one `match` on mean**: a jump into them at the arm the selector of `match x arms`
names satisfies the core block `match x arms :: ms`. -/
def TailOK (Γ : Site κ) (fp : K) (F : VMap Loc) (ctx : Ctx) (C : CallRel) (U : FnId → List E → Prop)
    (slots : Array KVal) (B : ℕ) (join : Cell) (nf : ℕ) (x : V) (arms : List (List Stmt)) (ms : List Stmt)
    (F' : List ℕ) (blocks : List (List PStmt)) (Sg : List (List (List PStmt))) : Prop :=
  arms.length = blocks.length ∧ ∀ (pos : ℕ) (N kretP : Prop) (khalt : E → E → Prop) (g next : Prop)
    (kret : List E → Prop) (d f : E), pos + stagesSize (blocks :: Sg) ≤ B →
    FillsIn slots (stagesFills ctx.id (nf :: F') (blocks :: Sg) pos) →
    wd Γ.L fp join = Γ.tgt (pos + stagesSize (blocks :: Sg)) →
    PStmt.StagesJump Γ fp (blocks :: Sg) pos N kretP khalt d f → f = ofK fp →
    (∀ j, j < arms.length → valP Γ.L fp F x = ofK (addressOfIndex j) →
      d = Γ.tgt (pos + armsSize (blocks.take j))) →
    OB Γ fp F C U (.match_ x arms :: ms) g → (N → g → next) →
    (ctx.isMain = true ∨ kretP → kret (retWords Γ fp ctx)) → HB Γ fp F C (.match_ x arms :: ms) next kret

section

variable {join one sfp lx entry : Cell} {nf : ℕ} {x : V} {arms : List (List Stmt)} {blocks : List (List PStmt)}
  (hone : wd Γ.L fp one = 1) (hsfp : wd Γ.L fp sfp = ofK fp)
include hone hsfp

/-- **The last stage of a chain**: its arms jump to the join. -/
theorem tail_closed (harms : ArmsP Γ fp F ctx C U slots B (.join join one sfp) .last arms blocks) :
    TailOK Γ fp F ctx C U slots B join nf x arms [] [] blocks [] := by
  refine ⟨harms.get.1, fun pos N kretP khalt g next kret d f hB hfill hjoin hgo hf hd hG hnext hret => ?_⟩
  simp only [stagesSize, Nat.add_zero] at hB hjoin
  simp only [PStmt.StagesJump] at hgo
  refine stage_run harms hB (nf := nf) (by simpa [stagesFills] using hfill) hgo.1 hf hd hG hret
    fun j hj t ht p hp _ hs hg => hnext ?_ hg
  split at ht
  · next h =>
    obtain rfl : t = [] := ht
    rw [h, harms.get.1, List.take_length] at hp
    exact hs (by rw [hp]) rfl
  · obtain rfl : t = _ := ht
    exact (jumpAt_wd hs).2.2.2 (by rw [hone]; exact one_ne_zero) hjoin hsfp

variable (env : PlaceEnv Γ fp ctx C U slots B)
include env

/-- **A stage whose arms dispatch into the next**: the arm the selector names runs, reads the next stage's table at the
next selector and jumps into the stages after it. -/
theorem tail_open {nf' : ℕ} {x' : V} {arms' : List (List Stmt)} {ms : List Stmt} {F' : List ℕ}
    {blocks' : List (List PStmt)} {Sg : List (List (List PStmt))} (hlx : wd Γ.L fp lx = valP Γ.L fp F x')
    (harms : ArmsP Γ fp F ctx C U slots B (.next lx nf' one sfp) (.next lx nf' one sfp) arms blocks)
    (htail : TailOK Γ fp F ctx C U slots B join nf' x' arms' ms F' blocks' Sg) :
    TailOK Γ fp F ctx C U slots B join nf x arms (.match_ x' arms' :: ms) (nf' :: F') blocks (blocks' :: Sg) := by
  refine ⟨harms.get.1, fun pos N kretP khalt g next kret d f hB hfill hjoin hgo hf hd hG hnext hret => ?_⟩
  have e : pos + stagesSize (blocks :: blocks' :: Sg) = pos + armsSize blocks + stagesSize (blocks' :: Sg) := by
    simp only [stagesSize]
    omega
  rw [e] at hB hjoin
  have hpc := env.pcLt
  rw [stagesFills, List.headD_cons, List.tail_cons] at hfill
  rw [PStmt.StagesJump] at hgo
  refine stage_run harms (by omega) hfill.left hgo.1 hf hd hG hret fun j hj t ht p hp hp' hs hg => ?_
  rw [ite_self] at ht
  obtain ⟨e₁, rfl⟩ := ht
  obtain ⟨hsl, hjmp⟩ := hs
  refine htail.2 (pos + armsSize blocks) N kretP khalt g next kret _ _ hB hfill.right hjoin
    ((jumpAt_wd hjmp).2.2.2 (by rw [hone]; exact one_ne_zero)) hsfp (fun j' hj' hx' => ?_) hg hnext hret
  have hjb : j' < blocks'.length := htail.1 ▸ hj'
  have hle := armsSize_take_le blocks' j'
  have hss : stagesSize (blocks' :: Sg) = armsSize blocks' + stagesSize Sg := rfl
  have hfill' := hfill.right
  rw [stagesFills] at hfill'
  exact slot_entry env hsl hlx hx'
    (by simpa using hfill'.left _ (armsFills_mem ctx.id nf' blocks' 0 (pos + armsSize blocks) j' hjb).1) (by omega)

/-- **A chain of `match`es**: the table jump at the first selector enters the stages. -/
theorem chain_sem {ms : List Stmt} {hints : List LHint} {F' : List ℕ} {Sg : List (List (List PStmt))}
    (hlx : wd Γ.L fp lx = valP Γ.L fp F x) (htail : TailOK Γ fp F ctx C U slots B join nf x arms ms F' blocks Sg) :
    BlockSem Γ fp ctx slots B [.chain hints join lx entry one sfp (nf :: F') (blocks :: Sg)]
      (OB Γ fp F C U (.match_ x arms :: ms)) (HB Γ fp F C (.match_ x arms :: ms)) := by
  intro pos N kj kretP khalt g next kret hB hfill hsem hG hnext hret
  simp only [PStmt.SemList, PStmt.Sem, List.headD_cons] at hsem
  obtain ⟨hsetj, hslot, hj⟩ := hsem
  have hpc := env.pcLt
  have hBs : pos + 3 + stagesSize (blocks :: Sg) ≤ B := by
    have : pos + (3 + stagesSize (blocks :: Sg)) ≤ B := by simpa [blockSize, stmtSize] using hB
    omega
  simp only [blockFills, stmtFills, List.append_nil] at hfill
  have hss : stagesSize (blocks :: Sg) = armsSize blocks + stagesSize Sg := rfl
  refine htail.2 (pos + 3) N kretP khalt g next kret _ _ hBs hfill (holds_set_local env.pow (by omega) hsetj)
    ((jumpAt_wd hj).2.2.2 (by rw [hone]; exact one_ne_zero)) hsfp (fun j hj hxj => ?_) hG hnext hret
  have hjb : j < blocks.length := htail.1 ▸ hj
  have hle := armsSize_take_le blocks j
  rw [stagesFills] at hfill
  exact slot_entry env hslot hlx hxj
    (by simpa using hfill.left _ (armsFills_mem ctx.id nf blocks 0 (pos + 3) j hjb).1) (by omega)

end

end
end LeanVM.Compiler
