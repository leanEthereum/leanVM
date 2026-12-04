/-
  Guest.Emit.Fast

  The emitter's checks as the kernel evaluates them in fewer steps (`kernel_copy`), each equal to its original.
-/

module

public import Guest.Emit.WinC
public import Guest.Emit.ShareK
meta import Guest.KernelCopy

/-!
# The emitter's checks, for the kernel

The packs decide the emitter's checks (`emitOkK2CLS`, completeness's and sharing's in one run, or a window's walk
`walkPH` with the hooks `CplK.hooks` or `ShareK.hooks`) by the kernel's evaluation. `kernel_copy` copies every
definition of the emitter they reach without the kernel's detours (matchers, `cond`, `&&`, projection functions,
structure updates; see `Guest.KernelCopy`), and states each check's copy equal to it (`emitOkK2CLS.kc_eq`,
…), which the kernel checks: a pack rewrites its check to the copy and decides that.

Two passes over the body, `BytecodeLevel.lastOkC` and `CplK.selsL` (in `CplK.qOf`), are replaced by their forms on the
recursor (`lastOkCK`, `selsLK`): the copies that reach them are equal to their originals by these equations
(`kernel_copy`'s `replace`), the others definitionally.

The statements' handlers keep their matchers (`matches_kept`): the kernel evaluates a walk lazily from its last
state, and with them unfolded a long body's walk recurses past the kernel's stack.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Guest

@[expose] public section

/-! ## Passes over the body, on the recursors

`BytecodeLevel.lastOkC` and `CplK.selsL` are structural recursions, which the kernel evaluates through `brecOn`; the forms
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

/-- `BytecodeLevel.lastOkC` on the recursor: the body ends with a `ret`, and has none before. -/
noncomputable def lastOkCK (b : List Core.Stmt) : Bool :=
  List.rec (motive := fun _ ↦ Bool) false
    (fun s ss r ↦ List.rec (motive := fun _ ↦ Bool) (isRet s) (fun _ _ _ ↦ noRetSK s && r) ss) b

theorem lastOkCK_eq' : ∀ b, lastOkCK b = BytecodeLevel.lastOkC b
  | [] => by simp only [BytecodeLevel.lastOkC]; rfl
  | [s] => by cases s <;> simp [lastOkCK, BytecodeLevel.lastOkC, isRet, Core.Stmt.noRet]
  | s :: t :: ss => by
      show (noRetSK s && lastOkCK (t :: ss)) = _
      rw [lastOkCK_eq' (t :: ss), noRetSK_eq]
      cases s <;> simp [BytecodeLevel.lastOkC]

theorem lastOkCK_eq : @lastOkCK = @BytecodeLevel.lastOkC := funext lastOkCK_eq'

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


end

kernel_copy emitOkK2CLS walkPH CplK.hooks ShareK.hooks within LeanVM.Guest.Emit LeanVM.Guest.Check.setF
  keep LocT.locOk
  unfold List.isEmpty Option.getD Exec.Trie.seq
  matches_kept sIte sIteH sMatch sMatchH sCall sCallIf sDispatch sRet pop plumb1 matchHead aCons aConsH semCallOk
    semDispOk
  rebuild St Scope CplK.CS
  replace lastOkCK_eq selsLK_eq

end LeanVM.Guest.Emit
