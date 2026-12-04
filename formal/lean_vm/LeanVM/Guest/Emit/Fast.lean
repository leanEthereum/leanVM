/-
  LeanVM.Guest.Emit.Fast

  The emitter's checks as the kernel evaluates them in fewer steps (`kernel_copy`), each equal to its original.
-/

module

public import LeanVM.Guest.Emit.WinC
public import LeanVM.Guest.Emit.ShareK
public import LeanVM.Guest.ListK
public import LeanVM.Guest.CheckFast
meta import LeanVM.Guest.KernelCopy

/-!
# The emitter's checks, for the kernel

The packs decide the emitter's checks (`emitOkK2CLS`, completeness's and sharing's in one run, or a window's walk
`walkPH` with the hooks `CplK.hooks` or `ShareK.hooks`) by the kernel's evaluation. `kernel_copy` copies every
definition of the emitter they reach without the kernel's detours (matchers, `cond`, `&&`, projection functions,
structure updates; see `LeanVM.Guest.KernelCopy`), and states each check's copy equal to it (`emitOkK2CLS.kc_eq`,
…), which the kernel checks: a pack rewrites its check to the copy and decides that.

Two passes over the body, `B2C.lastOkC` and `CplK.selsL` (in `CplK.qOf`), the cells of an atom's or a call's
values (`cellsOfK`) and `List.all`, `any`, `filter`, `find?` and `foldl` are replaced by their forms on the recursor
(`lastOkCK`, `selsLK`, `cellsOfR`, `ListK`): the copies are equal to their originals by these equations and theirs
(`kernel_copy`'s `replace`).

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

/-! ## A long function's body checks in one walk

A windowed function's `EmitWin` decides `B2C.lastOkC`, `retOkK` and `arityOkK` of its body, three walks over it.
`bodyK` is one: no `ret` but the last statement, which returns `n` values, and every call's arity
(`hr_of_bodyK`). -/

/-- A statement without `ret` whose calls have their callees' arities. -/
noncomputable def okSK (p : FnId → ℕ → ℕ → Bool) : Core.Stmt → Bool :=
  Core.Stmt.rec (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ rz rn ↦ rz && rn) (fun _ _ ra ↦ ra)
    (fun f args rets ↦ p f args.length rets.length) (fun _ f args ↦ p f args.length 0)
    (fun _ fs args rets ↦ allSigK p args.length rets.length fs) (fun _ ↦ false) true
    (fun _ _ rs rss ↦ rs && rss) true (fun _ _ ra ras ↦ ra && ras)

/-- `okSK` of a block. -/
noncomputable def okLK (p : FnId → ℕ → ℕ → Bool) : List Core.Stmt → Bool :=
  Core.Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ rz rn ↦ rz && rn) (fun _ _ ra ↦ ra)
    (fun f args rets ↦ p f args.length rets.length) (fun _ f args ↦ p f args.length 0)
    (fun _ fs args rets ↦ allSigK p args.length rets.length fs) (fun _ ↦ false) true
    (fun _ _ rs rss ↦ rs && rss) true (fun _ _ ra ras ↦ ra && ras)

/-- `okSK` of a `match`'s arms. -/
noncomputable def okAK (p : FnId → ℕ → ℕ → Bool) : List (List Core.Stmt) → Bool :=
  Core.Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ rz rn ↦ rz && rn) (fun _ _ ra ↦ ra)
    (fun f args rets ↦ p f args.length rets.length) (fun _ f args ↦ p f args.length 0)
    (fun _ fs args rets ↦ allSigK p args.length rets.length fs) (fun _ ↦ false) true
    (fun _ _ rs rss ↦ rs && rss) true (fun _ _ ra ras ↦ ra && ras)

mutual
theorem okSK_spec (n : ℕ) (p : FnId → ℕ → ℕ → Bool) : ∀ s, okSK p s = true →
    noRetSK s = true ∧ retsSK n s = true ∧ aritiesSK p s = true
  | .atom _, _ => ⟨rfl, rfl, rfl⟩
  | .ite _ z m, h => by
      change (okLK p z && okLK p m) = true at h
      rw [Bool.and_eq_true] at h
      obtain ⟨a1, b1, c1⟩ := okLK_spec n p z h.1
      obtain ⟨a2, b2, c2⟩ := okLK_spec n p m h.2
      exact ⟨show (noRetLK z && noRetLK m) = true by rw [a1, a2]; rfl,
        show (retsK n z && retsK n m) = true by rw [b1, b2]; rfl,
        show (aritiesK p z && aritiesK p m) = true by rw [c1, c2]; rfl⟩
  | .match_ _ arms, h => okAK_spec n p arms h
  | .call _ _ _, h => ⟨rfl, rfl, h⟩
  | .callIf _ _ _, h => ⟨rfl, rfl, h⟩
  | .dispatch _ _ _ _, h => ⟨rfl, rfl, h⟩
  | .ret _, h => absurd h Bool.false_ne_true

theorem okLK_spec (n : ℕ) (p : FnId → ℕ → ℕ → Bool) : ∀ b, okLK p b = true →
    noRetLK b = true ∧ retsK n b = true ∧ aritiesK p b = true
  | [], _ => ⟨rfl, rfl, rfl⟩
  | s :: b, h => by
      change (okSK p s && okLK p b) = true at h
      rw [Bool.and_eq_true] at h
      obtain ⟨a1, b1, c1⟩ := okSK_spec n p s h.1
      obtain ⟨a2, b2, c2⟩ := okLK_spec n p b h.2
      exact ⟨show (noRetSK s && noRetLK b) = true by rw [a1, a2]; rfl,
        show (retsSK n s && retsK n b) = true by rw [b1, b2]; rfl,
        show (aritiesSK p s && aritiesK p b) = true by rw [c1, c2]; rfl⟩

theorem okAK_spec (n : ℕ) (p : FnId → ℕ → ℕ → Bool) : ∀ as, okAK p as = true →
    noRetAK as = true ∧ retsAK n as = true ∧ aritiesAK p as = true
  | [], _ => ⟨rfl, rfl, rfl⟩
  | a :: as, h => by
      change (okLK p a && okAK p as) = true at h
      rw [Bool.and_eq_true] at h
      obtain ⟨a1, b1, c1⟩ := okLK_spec n p a h.1
      obtain ⟨a2, b2, c2⟩ := okAK_spec n p as h.2
      exact ⟨show (noRetLK a && noRetAK as) = true by rw [a1, a2]; rfl,
        show (retsK n a && retsAK n as) = true by rw [b1, b2]; rfl,
        show (aritiesK p a && aritiesAK p as) = true by rw [c1, c2]; rfl⟩
end

/-- A last statement `ret` of `n` values. -/
def retLastK (n : ℕ) (s : Core.Stmt) : Bool :=
  Core.Stmt.casesOn (motive_1 := fun _ ↦ Bool) s (fun _ ↦ false) (fun _ _ _ ↦ false) (fun _ _ ↦ false)
    (fun _ _ _ ↦ false) (fun _ _ _ ↦ false) (fun _ _ _ _ ↦ false) (fun vs ↦ Nat.beq vs.length n)

/-- **A body's checks in one walk**: its statements but the last `okSK`, the last a `ret` of `n` values. -/
noncomputable def bodyK (n : ℕ) (p : FnId → ℕ → ℕ → Bool) (b : List Core.Stmt) : Bool :=
  List.rec (motive := fun _ ↦ Bool) false
    (fun s t r ↦ List.casesOn (motive := fun _ ↦ Bool) t (retLastK n s) fun _ _ ↦ okSK p s && r) b

theorem bodyK_spec (n : ℕ) (p : FnId → ℕ → ℕ → Bool) : ∀ b, bodyK n p b = true →
    lastOkCK b = true ∧ lastRetK b = true ∧ retsK n b = true ∧ aritiesK p b = true
  | [], h => absurd h Bool.false_ne_true
  | [s], h => by
      cases s with
      | ret vs =>
        have hv : Nat.beq vs.length n = true := h
        exact ⟨rfl, rfl, show (Nat.beq vs.length n && true) = true by rw [hv]; rfl, rfl⟩
      | _ => exact absurd h Bool.false_ne_true
  | s :: t :: b, h => by
      change (okSK p s && bodyK n p (t :: b)) = true at h
      rw [Bool.and_eq_true] at h
      obtain ⟨a1, b1, c1⟩ := okSK_spec n p s h.1
      obtain ⟨a2, l2, b2, c2⟩ := bodyK_spec n p (t :: b) h.2
      exact ⟨show (noRetSK s && lastOkCK (t :: b)) = true by rw [a1, a2]; rfl, l2,
        show (retsSK n s && retsK n (t :: b)) = true by rw [b1, b2]; rfl,
        show (aritiesSK p s && aritiesK p (t :: b)) = true by rw [c1, c2]; rfl⟩

/-- **A windowed function's body checks from one walk** (`emitOkK2CLS_of_winsRCS`'s `hr`). -/
theorem hr_of_bodyK {cf : Core.Fn} {C : Check.Cert} {ss : List Check.Sig} {b e1 e2 : Bool}
    (h : (bodyK C.nret (sigIsT (sigT ss)) cf.body && (Nat.blt 0 C.nret || C.post.isEmpty) &&
      (!C.facts.fpOne || Nat.beq C.nret 0) &&
      b && e1 && e2) = true) :
    (B2C.lastOkC cf.body && b && retOkK cf C && arityOkK cf ss && e1 && e2) = true := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hb, hp⟩, hf⟩, h1⟩, h2⟩, h3⟩ := h
  obtain ⟨hl, hr, hs, ha⟩ := bodyK_spec _ _ _ hb
  rw [← lastOkCK_eq]
  simp only [retOkK, arityOkK, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨hl, h1⟩, ⟨⟨hr, hs⟩, hp⟩, hf⟩, ha⟩, h2⟩, h3⟩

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

/-- `cellsOfK` on the recursor: `List.map` goes through its structural recursion's `brecOn` at each value. -/
noncomputable def cellsOfR (cl : Core.V → ℕ) : List Core.V → List ℕ :=
  List.rec (motive := fun _ ↦ List ℕ) [] fun v _ r ↦ cl v :: r

theorem cellsOfR_eq : @cellsOfR = @cellsOfK := by
  funext cl vs
  induction vs with
  | nil => rfl
  | cons v vs ih => exact congrArg (cl v :: ·) ih

theorem nextCellsK_eq : @nextCellsK = @B2C.nextCells :=
  funext fun locs ↦ funext fun n ↦ funext fun ta ↦ nxFromK_eq locs n ta 0


end

kernel_copy emitOkK2CLS walkPH CplK.hooks ShareK.hooks within LeanVM.Guest.Emit LeanVM.Guest.B2C.ShareW
  LeanVM.Guest.B2C.bitN
  keep LocT.locOk
  unfold List.isEmpty Option.getD Exec.Trie.seq
  matches_kept sIte sIteH sMatch sMatchH sCall sCallIf sDispatch sRet pop plumb1 matchHead aCons aConsH semCallOk
    semDispOk
  rebuild St Scope CplK.CS
  replace lastOkCK_eq selsLK_eq cellsOfR_eq ListK.allK_eq ListK.anyK_eq ListK.filterK_eq ListK.findK_eq ListK.foldlK_eq
    Check.setF.kc_eq

end LeanVM.Guest.Emit
