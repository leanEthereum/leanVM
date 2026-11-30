module

public import X86Bridge.DecodeInput
public import X86.Pilot.FvPModel

/-!
# `fv_entry::decode`: the x86 contract's model is the bridge's

`FvPModel` (`formal/x86`) restates the bridge's `decode` model (`X86Bridge.Decode.decodeW`) over its own types,
definition for definition. Each reader of the bridge's is the x86 one's mapped into the bridge's types (`pathOf`,
`proofOf`, `claimsOf`, `inputOf`), by the monad laws: `decodeW_eq`.
-/

@[expose] public section

namespace X86Bridge.EndDecode

open X86.Pilot.FvPModel

/-! ## The values -/

def pathOf (q : PathW) : Decode.PathW := ⟨q.leafIndex, q.leaf, q.siblings⟩

def proofOf (p : ProofW) : Decode.ProofW := ⟨p.point, p.stream, p.openings.map (·.map pathOf)⟩

def claimsOf (c : ClaimsW) : Decode.ClaimsW := ⟨c.xmss, c.sphincs, c.da⟩

def childOf (c : ClaimsW × ProofW) : Decode.ClaimsW × Decode.ProofW := (claimsOf c.1, proofOf c.2)

/-- **The decoded input** in the bridge's types. -/
def inputOf (i : InputW) : Decode.InputW := ⟨i.logInvRate, i.children.map childOf, i.xmss, i.sphincs⟩

/-! ## The readers -/

theorem chunks_eq : chunks = Decode.chunksW := by
  funext N n
  induction n with
  | zero => rfl
  | succ n ih =>
    funext bs
    show bs.take N :: chunks N n (bs.drop N) = bs.take N :: Decode.chunksW N n (bs.drop N)
    rw [ih]

theorem itemsR_eq (N : Nat) : itemsR N = Decode.itemsW N := by
  unfold itemsR Decode.itemsW
  rw [chunks_eq]
  rfl

theorem wordR_eq : wordR = Decode.wordW := rfl

/-- A loop of a mapped step is the loop mapped. -/
theorem loop_map {α β : Type} (f : Rd α) (g : α → β) :
    ∀ (n : Nat) (acc : List α), Decode.loopW (g <$> f) n (acc.map g) = List.map g <$> loopR f n acc
  | 0, acc => by
    show pure (acc.map g) = List.map g <$> pure acc
    rw [map_pure]
  | n + 1, acc => by
    show ((g <$> f) >>= fun x => Decode.loopW (g <$> f) n (acc.map g ++ [x])) =
      List.map g <$> (f >>= fun x => loopR f n (acc ++ [x]))
    rw [bind_map_left, map_bind]
    congr 1
    funext x
    rw [← loop_map f g n (acc ++ [x]), List.map_append, List.map_cons, List.map_nil]

theorem loop_map0 {α β : Type} (f : Rd α) (g : α → β) (n : Nat) :
    Decode.loopW (g <$> f) n [] = List.map g <$> loopR f n [] :=
  loop_map f g n []

theorem loop_id {α : Type} (f : Rd α) : ∀ (n : Nat) (acc : List α), Decode.loopW f n acc = loopR f n acc
  | 0, _ => rfl
  | n + 1, acc => by
    show (f >>= fun x => Decode.loopW f n (acc ++ [x])) = (f >>= fun x => loopR f n (acc ++ [x]))
    congr 1
    funext x
    exact loop_id f n _

theorem pathW_eq : Decode.pathW = pathOf <$> pathW := by
  simp only [Decode.pathW, pathW, itemsR_eq, map_bind, map_pure]
  rfl

theorem openingsW_eq : Decode.openingsW = List.map (List.map pathOf) <$> openingsW := by
  unfold Decode.openingsW openingsW
  rw [map_bind]
  show (lenR >>= fun n => Decode.loopW (do Decode.loopW Decode.pathW (← lenR) []) n []) = _
  congr 1
  funext n
  have hstep : (do Decode.loopW Decode.pathW (← lenR) [] : Decode.RdW (List Decode.PathW)) =
      List.map pathOf <$> (do loopR pathW (← lenR) []) := by
    rw [map_bind]
    congr 1
    funext k
    rw [pathW_eq, loop_map0]
  rw [hstep, loop_map0]

theorem map_failR {α β : Type} (f : α → β) : f <$> (failR : Rd α) = (failure : Decode.RdW β) := by
  funext s
  show StateT.run (f <$> failR) s = StateT.run failure s
  rw [StateT.run_map, StateT.run_failure]
  rfl

theorem map_ite_rd {α β : Type} (f : α → β) (c : Prop) [Decidable c] (x y : Rd α) :
    f <$> (if c then x else y) = if c then f <$> x else f <$> y := by
  split <;> rfl

theorem proofW_eq (v : Nat) : Decode.proofW v = proofOf <$> proofW v := by
  simp only [Decode.proofW, proofW, itemsR_eq, openingsW_eq, map_bind, bind_map_left, map_ite_rd, map_pure,
    map_failR]
  rfl

theorem claimsFromBytesW_eq (bs : List UInt8) :
    Decode.claimsFromBytesW bs = (claimsFromBytesW bs).map claimsOf := by
  have hd : decodeClaimsW = Decode.decodeClaimsW := by
    funext b
    unfold decodeClaimsW Decode.decodeClaimsW
    rw [chunks_eq]
    rfl
  have hda : daW = Decode.daW := rfl
  unfold Decode.claimsFromBytesW claimsFromBytesW
  rw [hd, hda, ← Option.map_eq_map, map_bind]
  congr 1
  funext ⟨xs, r1⟩
  dsimp only
  rw [map_bind]
  congr 1
  funext ⟨ss, r2⟩
  dsimp only
  rw [map_bind]
  congr 1

theorem childW_eq (v : Nat) : Decode.childW v = childOf <$> childW v := by
  unfold Decode.childW childW
  rw [map_bind]
  show (bytesR >>= _) = (bytesR >>= _)
  congr 1
  funext b
  rw [claimsFromBytesW_eq]
  cases claimsFromBytesW b with
  | none =>
    simp only [Option.map_none]
    funext s
    show StateT.run _ s = StateT.run _ s
    rw [StateT.run_map, StateT.run_failure, StateT.run_failure]
    rfl
  | some c =>
    simp only [Option.map_some, proofW_eq, map_bind, map_pure, bind_map_left]
    rfl

theorem childrenW_eq (v : Nat) : Decode.childrenW v = List.map childOf <$> childrenW v := by
  unfold Decode.childrenW childrenW
  rw [map_bind]
  show (lenR >>= _) = (lenR >>= _)
  congr 1
  funext n
  rw [childW_eq, loop_map0]

theorem signersW_eq (k : Nat) : Decode.signersW k = signersW k := by
  unfold Decode.signersW signersW
  show (lenR >>= _) = (lenR >>= _)
  congr 1
  funext n
  exact loop_id _ n []

theorem inputW_eq (v : Nat) : Decode.inputW v = inputOf <$> inputW v := by
  simp only [Decode.inputW, inputW, childrenW_eq, signersW_eq, map_bind, map_pure, bind_map_left]
  rfl

/-- **`decode`'s model in `FvPModel` is the bridge's.** -/
theorem decodeW_eq (v : Nat) (input : List UInt8) : Decode.decodeW v input = (decodeW v input).map inputOf := by
  unfold Decode.decodeW decodeW
  rw [inputW_eq, StateT.run_map]
  cases (inputW v).run input with
  | none => rfl
  | some p =>
    obtain ⟨i, rest⟩ := p
    cases rest <;> rfl

end X86Bridge.EndDecode

end
