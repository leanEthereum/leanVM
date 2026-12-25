/-
  LeanVM.Compiler.Check.Complete.Frame.Sound

  What the walk accepts has its words.
-/

module

public import LeanVM.Compiler.Check.Complete.Frame.Chain
public import LeanVM.Compiler.Check.Complete.Frame.Closing
public import LeanVM.Compiler.Check.Complete.Frame.Dispatch

/-!
# The walk is right

`ckL_ok`: a run of statements the walk `ckL` accepts is accepted (`Walks`), from the lemma of each statement.
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Compiler.Kernel LeanVM.Core LeanVM.Core.Memory LeanVM.Semantics LeanVM.Compiler.Complete

@[expose] public section

variable {e : Env}

theorem isNil_iff {α : Type} {l : List α} : isNil l = true ↔ l = [] := by cases l <;> simp [isNil]

/-- An atom, by its instructions or by its cells. -/
theorem Walks.atomI {ss : List Stmt} {st st1 : CSt} {a : Atom} {ps ps1 : List PStmt}
    (h : atomI e ss st a ps = some (st1, ps1)) : Walks e [.atom a] st ps (.fall st1 ps1) ss :=
  Walks.atom fun hO hi ht hes hu htm => atomI_ok hO hi ht hes hu htm h

theorem Walks.atomD {ss : List Stmt} {st st1 : CSt} {a : Atom} {ps : List PStmt} (h : atomD e ss st a = some st1) :
    Walks e [.atom a] st ps (.fall st1 ps) ss := Walks.atom fun hO hi ht hes _ _ => atomD_ok hO hi ht hes h

/-- One arm, then the others of its run. -/
theorem Runs.cons {ex exl : Leave} {a : List Stmt} {as : List (List Stmt)} {b : List PStmt} {bs : List (List PStmt)}
    {st : CSt} {r : Res} {m m1 : Sm} (h : Walks e a st b r) (hm : (ife (isNil bs) exl ex).out e r = some m)
    (h1 : Runs e ex exl as bs st m1) : Runs e ex exl (a :: as) (b :: bs) st (m.join m1) := by
  cases bs with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp h1.1
    exact (Runs.one h hm).imp fun _ _ _ h => h.left m1
  | cons b1 bs => exact Runs.append (Runs.one (ex := ex) h hm) (List.cons_ne_nil _ _) h1

/-- **A block entered by an open chain**, from the arms of its first statement and the walk after it. -/
theorem ckO_cons {s : Stmt} {ss : List Stmt} {o : Och} {st : CSt} {ps : List PStmt} {r : Res}
    (hM : ∀ ex exl bs m, ckM e s ex exl bs st = some m → ∃ x arms, s = .match_ x arms ∧ Runs e ex exl arms bs st m)
    (hL : ∀ st1, ckL e ss st1 ps = some r → Walks e ss st1 ps r)
    (hO : ∀ o st1, ckO e ss o st1 ps = some r → WalksO e ss o st1 ps r) (h : ckO e (s :: ss) o st ps = some r) :
    WalksO e (s :: ss) o st ps r := by
  obtain ⟨jn, one, sfp, firsts, stages⟩ := o
  rw [ckO] at h
  unfold stageC at h
  dsimp only at h
  split at h
  · cases h
  · next blocks =>
    cases hm : ckM e s (.join jn one sfp) .fall blocks st with
    | none => rw [hm] at h; cases h
    | some m =>
      rw [hm] at h
      obtain ⟨x, arms, rfl, hR⟩ := hM _ _ _ _ hm
      exact WalksO.stage (Sg := []) hR ⟨rfl, rfl, fun W L K he => hL _ (go_some h W L K he)⟩
  · next blocks b Sg =>
    split at h
    · next c0 nf fs x1 hn =>
      cases hm : ckM e s (.next x1 nf one sfp) (.next x1 nf one sfp) blocks st with
      | none => rw [hm] at h; cases h
      | some m =>
        rw [hm] at h
        obtain ⟨x, arms, rfl, hR⟩ := hM _ _ _ _ hm
        exact WalksO.stage (Sg := b :: Sg) hR
          ⟨x1, c0, nf, fs, hn, rfl, rfl, rfl, fun W L K he => hO _ _ (go_some h W L K he)⟩
    · cases h

/-- What the walk does with a statement that is no atom. -/
theorem ckL_other {s : Stmt} {ss : List Stmt} {st : CSt} {ps : List PStmt} {r : Res} (hs : ∀ a, s ≠ .atom a)
    (h : ckL e (s :: ss) st ps = some r) : ∃ st1 ps1, drain e ps st = (st1, ps1) ∧
      (closeS e s ss st1 ps1 = some r ∨
      (∃ o st2 ps2, openAt e s ss st1 ps1 = some (o, st2, ps2) ∧ ckO e (s :: ss) o st2 ps2 = some r) ∨
      (∃ st2 ps2, ckS e s ss st1 ps1 = some (.fall st2 ps2) ∧ ckL e ss st2 ps2 = some r) ∨
      ckS e s ss st1 ps1 = some .ret ∧ r = .ret) := by
  cases s with
  | atom a => exact absurd rfl (hs a)
  | _ =>
    rw [ckL] at h
    · split at h
      next st1 ps1 hd =>
      refine ⟨st1, ps1, hd, ?_⟩
      split at h
      · next h1 => cases h; exact Or.inl h1
      · split at h
        · next h1 => exact Or.inr (Or.inl ⟨_, _, _, h1, by rw [ckO]; exact h⟩)
        · split at h
          · next h1 => exact Or.inr (Or.inr (Or.inl ⟨_, _, h1, h⟩))
          · cases r with
            | ret => exact Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))
            | fall st2 ps2 => next h1 => exact absurd h (h1 st2 ps2)
    · exact fun a h => by cases h

mutual

/-- **An accepted run of statements has its words.** -/
theorem ckL_ok : ∀ (ss : List Stmt) (st : CSt) (ps : List PStmt) (r : Res), ckL e ss st ps = some r → Walks e ss st ps r
  | [], st, ps, r, h => by
    rw [ckL] at h
    rcases ife_cases h with ⟨ht, h⟩ | ⟨-, h⟩
    · cases h; exact Walks.tabs ht
    cases hd : drain e ps st with
    | mk st1 ps1 => rw [hd] at h; cases h; exact Walks.drain hd Walks.nil
  | s :: ss, st, ps, r, h => by
    by_cases hs : ∃ a, s = .atom a
    · obtain ⟨a, rfl⟩ := hs
      rw [ckL] at h
      split at h
      · next h1 => exact Walks.append (Walks.atomI h1) (ckL_ok ss _ _ r h)
      · split at h
        next st1 ps1 hd =>
        refine Walks.drain hd ?_
        split at h
        · next h1 => exact Walks.append (Walks.atomD h1) (ckL_ok ss _ _ r h)
        · split at h
          · next h1 => exact Walks.append (Walks.atomI h1) (ckL_ok ss _ _ r h)
          · cases h
    · obtain ⟨st1, ps1, hd, h⟩ := ckL_other (fun a h => hs ⟨a, h⟩) h
      refine Walks.drain hd ?_
      rcases h with h | ⟨o, st2, ps2, h1, h⟩ | ⟨st2, ps2, h1, h⟩ | ⟨h1, rfl⟩
      · unfold closeS at h
        split at h
        · exact Walks.closing h
        · cases h
      · have hO : WalksO e (s :: ss) o st2 ps2 r := ckO_cons (fun ex exl bs m => ckM_ok s ex exl bs st2 m)
          (fun st1 => ckL_ok ss st1 ps2 r) (fun o st1 => ckO_ok ss o st1 ps2 r) h
        unfold openAt at h1
        split at h1
        · split at h1
          · split at h1
            · next hb =>
              cases h1
              obtain ⟨hlen, hb⟩ := ife_some hb
              exact Walks.chain hb hlen hO
            · cases h1
          · cases h1
        · cases h1
      · exact Walks.append (ckS_ok s ss _ _ _ h1) (ckL_ok ss _ _ r h)
      · exact Walks.append_ret (ckS_ok s ss _ _ _ h1)

/-- **An accepted statement.** -/
theorem ckS_ok : ∀ (s : Stmt) (ss : List Stmt) (st : CSt) (ps : List PStmt) (r : Res), ckS e s ss st ps = some r →
    Walks e [s] st ps r ss
  | .ite c z n, ss, st, ps, r, h => by
    rw [ckS.eq_def] at h; dsimp only at h
    split at h
    · next h0 lc bd sfp zb he ed one nb ps =>
      obtain ⟨hb, h⟩ := ife_some h
      simp only [band_iff] at hb
      obtain ⟨hlc, hbd, hsf, hx⟩ := hb
      split at h
      · next rz hz =>
        split at h
        · next m hm =>
          split at h
          · next rn hn =>
            split at h
            · next m1 hm1 =>
              rw [ife_ite] at hm hn
              refine Walks.ite hlc hbd hsf (fun h => by rw [h] at hx; exact hx)
                (fun h => by rw [h] at hx; exact isNil_iff.mp hx) (ckL_ok z _ _ _ hz) hm (ckL_ok n _ _ _ hn) hm1
                fun W L K he => (Option.some.inj (go_some h W L K he)).symm
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  | .call f args rets, ss, st, ps, r, h => by
    rw [ckS.eq_def] at h; dsimp only at h
    split at h
    · next h0 c ps =>
      obtain ⟨hb, h⟩ := ife_some h
      simp only [band_iff, bor_iff, bnot_iff, Nat.beq_eq, beq_false] at hb
      obtain ⟨hcal, hself, htail, hloop, hone, hargs⟩ := hb
      split at h
      · next st1 hn =>
        unfold fallAt at h
        split at h
        · next st2 hr =>
          cases h
          exact Walks.call (hcal ▸ hself) hcal htail
            (fun hl => hloop.resolve_left fun h => by rw [h] at hl; cases hl) hone hargs hn hr
        · cases h
      · cases h
    · cases h
  | .ret vs, ss, st, ps, r, h => by
    rw [ckS.eq_def] at h; dsimp only at h
    split at h
    · obtain ⟨hb, h⟩ := ife_some h
      cases h
      simp only [band_iff, bnot_iff, beq_false] at hb
      exact Walks.ret hb.1 hb.2.1 hb.2.2
    · obtain ⟨hb, h⟩ := ife_some h
      cases h
      simp only [band_iff, Nat.beq_eq] at hb
      exact Walks.halt hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
    · cases h
  | .callIf c f args, ss, st, ps, r, h => by
    rw [ckS.eq_def] at h; dsimp only at h
    split at h
    · obtain ⟨hb, h⟩ := ife_some h
      simp only [band_iff, bnot_iff, beq_false] at hb
      unfold fallAt at h
      split at h
      · next hs => cases h; exact Walks.callIf hb.1 hb.2 hs
      · cases h
    · cases h
  | .dispatch x fs args rets, ss, st, ps, r, h => Walks.dispatch (by rwa [ckS] at h)
  | .atom _, _, _, _, _, h | .match_ _ _, _, _, _, _, h => by rw [ckS.eq_def] at h; cases h

/-- **An accepted block entered by an open chain.** -/
theorem ckO_ok : ∀ (ss : List Stmt) (o : Och) (st : CSt) (ps : List PStmt) (r : Res), ckO e ss o st ps = some r →
    WalksO e ss o st ps r
  | [], _, _, _, _, h => by rw [ckO] at h; cases h
  | s :: ss, o, st, ps, r, h => ckO_cons (fun ex exl bs m => ckM_ok s ex exl bs st m)
      (fun st1 => ckL_ok ss st1 ps r) (fun o st1 => ckO_ok ss o st1 ps r) h

theorem ckM_ok : ∀ (s : Stmt) (ex exl : Leave) (bs : List (List PStmt)) (st : CSt) (m : Sm),
    ckM e s ex exl bs st = some m → ∃ x arms, s = .match_ x arms ∧ Runs e ex exl arms bs st m
  | .match_ x arms, ex, exl, bs, st, m, h => ⟨x, arms, rfl, ckRun_ok arms ex exl bs st m (by rwa [ckM] at h)⟩
  | .atom _, _, _, _, _, _, h | .ite _ _ _, _, _, _, _, _, h | .call _ _ _, _, _, _, _, _, h | .ret _, _, _, _, _, _, h
  | .callIf _ _ _, _, _, _, _, _, h | .dispatch _ _ _ _, _, _, _, _, _, h => by rw [ckM.eq_def] at h; cases h

/-- **An accepted run of arms.** -/
theorem ckRun_ok : ∀ (arms : List (List Stmt)) (ex exl : Leave) (bs : List (List PStmt)) (st : CSt) (m : Sm),
    ckRun e ex exl arms bs st = some m → Runs e ex exl arms bs st m
  | [], ex, exl, [], st, m, _ => Runs.nil
  | a :: as, ex, exl, b :: bs, st, m, h => by
    rw [ckRun] at h
    split at h
    · next r hr =>
      split at h
      · next m1 hm =>
        split at h
        · next m2 h2 => cases h; exact Runs.cons (ckL_ok a _ _ _ hr) hm (ckRun_ok as ex exl bs st m2 h2)
        · cases h
      · cases h
    · cases h
  | [], _, _, _ :: _, _, _, h | _ :: _, _, _, [], _, _, h => by rw [ckRun.eq_def] at h; cases h

end

end
end LeanVM.Compiler.CheckC
