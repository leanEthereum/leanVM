/-
  LeanVM.Guest.Emit.Fast

  The emitter's checks as the kernel evaluates them in fewer steps (`kernel_copy`), each equal to its original.
-/

module

public import LeanVM.Guest.Emit.WinC
public import LeanVM.Guest.Emit.ShareK
meta import LeanVM.Guest.KernelCopy

/-!
# The emitter's checks, for the kernel

The packs decide the emitter's checks (`emitOkK2CLS`, completeness's and sharing's in one run, or a window's walk
`walkPH` with the hooks `CplK.hooks` or `ShareK.hooks`) by the kernel's evaluation. `kernel_copy` copies every
definition of the emitter they reach without the kernel's detours (matchers, `cond`, `&&`, projection functions,
structure updates; see `LeanVM.Guest.KernelCopy`), and states each check's copy equal to it (`emitOkK2CLS.kc_eq`,
…), which the kernel checks: a pack rewrites its check to the copy and decides that.

Two passes over the body, `B2C.lastOkC` and `CplK.selsL` (in `CplK.qOf`), are replaced by their forms on the
recursor (`lastOkCK`, `selsLK`): the copies that reach them are equal to their originals by these equations
(`kernel_copy`'s `replace`), the others definitionally.

The statements' handlers keep their matchers (`matches_kept`): the kernel evaluates a walk lazily from its last
state, and with them unfolded a long body's walk recurses past the kernel's stack.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Guest

@[expose] public section

/-! ## Passes over the body, on the recursors

`B2C.lastOkC` and `CplK.selsL` are structural recursions, which the kernel evaluates through `brecOn`; the forms
below walk the body on `Core.Stmt.rec`, equal to them (`lastOkCK_eq`, `selsLK_eq`), and the copies use them. -/

/-- `Stmt.noRet` on the recursor. -/
noncomputable def noRetSK : Core.Stmt → Bool :=
  Core.Stmt.rec (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ false) true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- `Stmt.noRetList` on the recursor. -/
noncomputable def noRetLK : List Core.Stmt → Bool :=
  Core.Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ false) true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- `Stmt.noRetArms` on the recursor. -/
noncomputable def noRetAK : List (List Core.Stmt) → Bool :=
  Core.Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ false) true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

mutual
theorem noRetSK_eq : ∀ s, noRetSK s = Core.Stmt.noRet s
  | .atom _ => by simp only [Core.Stmt.noRet]; rfl
  | .ite _ z n => by
      show (noRetLK z && noRetLK n) = _
      rw [noRetLK_eq z, noRetLK_eq n, Core.Stmt.noRet]
  | .match_ _ arms => by
      show noRetAK arms = _
      rw [noRetAK_eq arms, Core.Stmt.noRet]
  | .call _ _ _ => by simp only [Core.Stmt.noRet]; rfl
  | .callIf _ _ _ => by simp only [Core.Stmt.noRet]; rfl
  | .dispatch _ _ _ _ => by simp only [Core.Stmt.noRet]; rfl
  | .ret _ => by simp only [Core.Stmt.noRet]; rfl

theorem noRetLK_eq : ∀ b, noRetLK b = Core.Stmt.noRetList b
  | [] => by simp only [Core.Stmt.noRetList]; rfl
  | s :: ss => by
      show (noRetSK s && noRetLK ss) = _
      rw [noRetSK_eq s, noRetLK_eq ss, Core.Stmt.noRetList]

theorem noRetAK_eq : ∀ as, noRetAK as = Core.Stmt.noRetArms as
  | [] => by simp only [Core.Stmt.noRetArms]; rfl
  | a :: as => by
      show (noRetLK a && noRetAK as) = _
      rw [noRetLK_eq a, noRetAK_eq as, Core.Stmt.noRetArms]
end

/-- `B2C.lastOkC` on the recursor: the body ends with a `ret`, and has none before. -/
noncomputable def lastOkCK (b : List Core.Stmt) : Bool :=
  List.rec (motive := fun _ ↦ Bool) false
    (fun s ss r ↦ List.rec (motive := fun _ ↦ Bool) (isRet s) (fun _ _ _ ↦ noRetSK s && r) ss) b

theorem lastOkCK_eq' : ∀ b, lastOkCK b = B2C.lastOkC b
  | [] => by simp only [B2C.lastOkC]; rfl
  | [s] => by cases s <;> simp [lastOkCK, B2C.lastOkC, isRet, Core.Stmt.noRet]
  | s :: t :: ss => by
      show (noRetSK s && lastOkCK (t :: ss)) = _
      rw [lastOkCK_eq' (t :: ss), noRetSK_eq]
      cases s <;> simp [B2C.lastOkC]

theorem lastOkCK_eq : @lastOkCK = @B2C.lastOkC := funext lastOkCK_eq'

/-- `CplK.selsS` on the recursor. -/
noncomputable def selsSK : Core.Stmt → ℕ → ℕ :=
  Core.Stmt.rec (motive_1 := fun _ ↦ ℕ → ℕ) (motive_2 := fun _ ↦ ℕ → ℕ) (motive_3 := fun _ ↦ ℕ → ℕ)
    (fun _ acc ↦ acc) (fun _ _ _ rz rn acc ↦ rn (rz acc)) (fun x _ ra acc ↦ ra (setb acc x.idx))
    (fun _ _ _ acc ↦ acc) (fun _ _ _ acc ↦ acc) (fun x _ _ _ acc ↦ setb acc x.idx) (fun _ acc ↦ acc)
    (fun acc ↦ acc) (fun _ _ rs rss acc ↦ rss (rs acc)) (fun acc ↦ acc) (fun _ _ ra ras acc ↦ ras (ra acc))

/-- `CplK.selsL` on the recursor. -/
noncomputable def selsLK : List Core.Stmt → ℕ → ℕ :=
  Core.Stmt.rec_1 (motive_1 := fun _ ↦ ℕ → ℕ) (motive_2 := fun _ ↦ ℕ → ℕ) (motive_3 := fun _ ↦ ℕ → ℕ)
    (fun _ acc ↦ acc) (fun _ _ _ rz rn acc ↦ rn (rz acc)) (fun x _ ra acc ↦ ra (setb acc x.idx))
    (fun _ _ _ acc ↦ acc) (fun _ _ _ acc ↦ acc) (fun x _ _ _ acc ↦ setb acc x.idx) (fun _ acc ↦ acc)
    (fun acc ↦ acc) (fun _ _ rs rss acc ↦ rss (rs acc)) (fun acc ↦ acc) (fun _ _ ra ras acc ↦ ras (ra acc))

/-- `CplK.selsA` on the recursor. -/
noncomputable def selsAK : List (List Core.Stmt) → ℕ → ℕ :=
  Core.Stmt.rec_2 (motive_1 := fun _ ↦ ℕ → ℕ) (motive_2 := fun _ ↦ ℕ → ℕ) (motive_3 := fun _ ↦ ℕ → ℕ)
    (fun _ acc ↦ acc) (fun _ _ _ rz rn acc ↦ rn (rz acc)) (fun x _ ra acc ↦ ra (setb acc x.idx))
    (fun _ _ _ acc ↦ acc) (fun _ _ _ acc ↦ acc) (fun x _ _ _ acc ↦ setb acc x.idx) (fun _ acc ↦ acc)
    (fun acc ↦ acc) (fun _ _ rs rss acc ↦ rss (rs acc)) (fun acc ↦ acc) (fun _ _ ra ras acc ↦ ras (ra acc))

mutual
theorem selsSK_eq : ∀ (s : Core.Stmt) (acc : ℕ), selsSK s acc = CplK.selsS s acc
  | .atom _, _ => by simp only [CplK.selsS]; rfl
  | .ite _ z n, acc => by
      show selsLK n (selsLK z acc) = _
      rw [selsLK_eq' z, selsLK_eq' n, CplK.selsS]
  | .match_ x arms, acc => by
      show selsAK arms (setb acc x.idx) = _
      rw [selsAK_eq arms, CplK.selsS]
  | .call _ _ _, _ => by simp only [CplK.selsS]; rfl
  | .callIf _ _ _, _ => by simp only [CplK.selsS]; rfl
  | .dispatch _ _ _ _, _ => by simp only [CplK.selsS]; rfl
  | .ret _, _ => by simp only [CplK.selsS]; rfl

theorem selsLK_eq' : ∀ (b : List Core.Stmt) (acc : ℕ), selsLK b acc = CplK.selsL b acc
  | [], _ => by simp only [CplK.selsL]; rfl
  | s :: ss, acc => by
      show selsLK ss (selsSK s acc) = _
      rw [selsSK_eq s acc, selsLK_eq' ss, CplK.selsL]

theorem selsAK_eq : ∀ (as : List (List Core.Stmt)) (acc : ℕ), selsAK as acc = CplK.selsA as acc
  | [], _ => by simp only [CplK.selsA]; rfl
  | a :: as, acc => by
      show selsAK as (selsLK a acc) = _
      rw [selsLK_eq' a acc, selsAK_eq as, CplK.selsA]
end

theorem selsLK_eq : @selsLK = @CplK.selsL := funext fun b ↦ funext (selsLK_eq' b)

/-! ## The tail call's next cells, on the recursors

`B2C.nextCells` reads each tail argument's cell by `List.getD` from the certificate's cells, a structural recursion
the kernel evaluates through `brecOn`; `nextCellsK` reads it on the recursors (`nextCellsK_eq`), each step through a
constant so that the kernel's head reduction walks a long list an entry at a time. A long function's windows state
its completeness data as data (`emitQ`), which a pack checks equal to `CplK.qOf`'s by this form. -/

/-- `getK`'s step: the entry, or the rest's at `i - 1`. -/
def getStepK (a : ℕ) (r : ℕ → ℕ) (i : ℕ) : ℕ := Nat.rec (motive := fun _ ↦ ℕ) a (fun m _ ↦ r m) i

/-- `l.getD i 0` on the recursors. -/
def getK (l : List ℕ) (i : ℕ) : ℕ :=
  List.rec (motive := fun _ ↦ ℕ → ℕ) (fun _ ↦ 0) (fun a _ r i ↦ getStepK a r i) l i

theorem getK_eq : ∀ (l : List ℕ) (i : ℕ), getK l i = l.getD i 0
  | [], _ => by simp [getK]
  | a :: l, 0 => by show a = _; simp
  | a :: l, i + 1 => by show getK l i = _; rw [getK_eq l i]; simp

/-- `B2C.nextCells` from the tail argument at position `p` on. -/
noncomputable def nxFromK (locs : List ℕ) (n : ℕ) (ta : List Core.V) (p : ℕ) : List ℕ :=
  List.rec (motive := fun _ ↦ ℕ → List ℕ) (fun _ ↦ [])
    (fun v _ r p ↦ bif Nat.beq (getK locs v.idx) (n + (2 + p)) then (n + (2 + p)) :: r (p + 1) else r (p + 1)) ta p

/-- `B2C.nextCells` on the recursors. -/
noncomputable def nextCellsK (locs : List ℕ) (n : ℕ) (ta : List Core.V) : List ℕ := nxFromK locs n ta 0

theorem nxFromK_eq (locs : List ℕ) (n : ℕ) : ∀ (ta : List Core.V) (p : ℕ), nxFromK locs n ta p =
    (ta.zipIdx p).filterMap fun q ↦ bif Nat.beq (locs.getD q.1.idx 0) (n + (2 + q.2)) then some (n + (2 + q.2))
      else none
  | [], _ => rfl
  | v :: ta, p => by
    show (bif Nat.beq (getK locs v.idx) (n + (2 + p)) then (n + (2 + p)) :: nxFromK locs n ta (p + 1)
      else nxFromK locs n ta (p + 1)) = _
    rw [getK_eq, nxFromK_eq locs n ta (p + 1), List.zipIdx_cons, List.filterMap_cons]
    cases Nat.beq (locs.getD v.idx 0) (n + (2 + p)) <;> rfl

theorem nextCellsK_eq : @nextCellsK = @B2C.nextCells :=
  funext fun locs ↦ funext fun n ↦ funext fun ta ↦ nxFromK_eq locs n ta 0


end

kernel_copy emitOkK2CLS walkPH CplK.hooks ShareK.hooks within LeanVM.Guest.Emit LeanVM.Guest.Check.setF
  keep LocT.locOk
  unfold List.isEmpty Option.getD Exec.Trie.seq
  matches_kept sIte sIteH sMatch sMatchH sCall sCallIf sDispatch sRet pop plumb1 matchHead aCons aConsH semCallOk
    semDispOk
  rebuild St Scope CplK.CS
  replace lastOkCK_eq selsLK_eq

end LeanVM.Guest.Emit
