module

public import X86.Pilot.FvPGKit

/-!
# `leanvm_fv_prove`'s guest: the instructions' loop in the model

`loopR_add`: a loop of `a + b` turns is `a` then `b`. `opsPre_succ`: one more instruction read; `ops_none`: an
instruction's read failing makes `compiledOf` `none`. `opR_run`: an instruction's read over twelve words (`opW`).
-/

namespace X86.Pilot.FvPG

open X86 X86.Pilot.FvPModel X86.Pilot.FvPCuts

@[expose] public section

theorem loopR_add {α : Type} (f : Rd α) : ∀ (a b : Nat) (acc : List α),
    loopR f (a + b) acc = loopR f a acc >>= fun acc' => loopR f b acc'
  | 0, b, acc => by rw [Nat.zero_add]; show loopR f b acc = pure acc >>= _; rw [pure_bind]
  | a + 1, b, acc => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    show (f >>= fun x => loopR f (a + b) (acc ++ [x])) = (f >>= fun x => loopR f a (acc ++ [x])) >>= _
    rw [bind_assoc]
    congr 1
    funext x
    exact loopR_add f a b _

theorem loopR_one {α : Type} (f : Rd α) (acc : List α) : loopR f 1 acc = f >>= fun x => pure (acc ++ [x]) := rfl

/-- The twelve words of an instruction record. -/
def opW (g : List UInt8) : List Nat := (chunks 4 12 (g.take (4 * 12))).map Nat.ofBytes

theorem opR_run {g : List UInt8} (h : 48 ≤ g.length) :
    opR.run g = if opOk (opW g) then some ((opW g).take (opLen (opW g)), g.drop 48) else none := by
  unfold opR
  rw [StateT.run_bind, FvPG.words_run (n := 12) h]
  show (if opOk (opW g) then (pure ((opW g).take (opLen (opW g))) : Rd _) else failR).run (g.drop (4 * 12)) = _
  split <;> rfl

theorem opR_short {g : List UInt8} (h : g.length < 48) : opR.run g = none := by
  unfold opR
  rw [StateT.run_bind, FvPG.words_none (n := 12) h]
  rfl

section
variable {i : Nat} {g : List UInt8} {hd : List Nat} {ops : List (List Nat)} {rest : List UInt8}

/-- **One more instruction read.** -/
theorem opsPre_succ (h : (opsPre i).run g = some ((hd, ops), rest)) {w : List Nat} {rest' : List UInt8}
    (hw : opR.run rest = some (w, rest')) : (opsPre (i + 1)).run g = some ((hd, ops ++ [w]), rest') := by
  unfold opsPre at h ⊢
  obtain ⟨hd', g1, h1, h2⟩ := FvPHd.run_bind.mp h
  obtain ⟨ops', g2, h3, h4⟩ := FvPHd.run_bind.mp h2
  obtain ⟨e, he⟩ := FvPHd.run_pure.mp h4
  cases e
  subst he
  refine FvPHd.run_bind.mpr ⟨hd, g1, h1,
    FvPHd.run_bind.mpr ⟨ops ++ [w], rest', ?_, FvPHd.run_pure.mpr ⟨rfl, rfl⟩⟩⟩
  rw [loopR_add opR i 1]
  exact FvPHd.run_bind.mpr ⟨ops, g2, h3, FvPHd.run_bind.mpr ⟨w, rest', hw, FvPHd.run_pure.mpr ⟨rfl, rfl⟩⟩⟩

/-- **An instruction's read failing**: no program. -/
theorem ops_none (h : (opsPre i).run g = some ((hd, ops), rest)) (hi : i < hd.getD 1 0) (hn : opR.run rest = none) :
    compiledOf g = none := by
  unfold opsPre at h
  obtain ⟨hd', g1, h1, h2⟩ := FvPHd.run_bind.mp h
  obtain ⟨ops', g2, h3, h4⟩ := FvPHd.run_bind.mp h2
  obtain ⟨e, he⟩ := FvPHd.run_pure.mp h4
  cases e
  subst he
  have hp : programR.run g = none := by
    cases hc : programR.run g with
    | none => rfl
    | some cr =>
      exfalso
      obtain ⟨c, r⟩ := cr
      unfold programR at hc
      obtain ⟨hd2, g1', h1', h2'⟩ := FvPHd.run_bind.mp hc
      rw [h1] at h1'
      cases h1'
      obtain ⟨ops2, g3, h3', -⟩ := FvPHd.run_bind.mp h2'
      rw [show hd.getD 1 0 = i + ((hd.getD 1 0 - i - 1) + 1) by omega, loopR_add] at h3'
      obtain ⟨ops3, g4, h5, h6⟩ := FvPHd.run_bind.mp h3'
      rw [h3] at h5
      cases h5
      obtain ⟨w, g5, h7, -⟩ := FvPHd.run_bind.mp h6
      rw [hn] at h7
      cases h7
  unfold compiledOf
  rw [hp]

end

end

end X86.Pilot.FvPG
