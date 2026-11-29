/-
  LeanVM.Guest.Emit.WinK

  The windows' kernel forms: a window's run by `emitFK` and its code by `lockstepK`, equal to
  `emitF` and `lockstep`, which `Emit/Win.lean` reads; windows whose boundary states are printed
  literals, each checked by one Bool.
-/

module

public import LeanVM.Guest.Emit.Win
public import LeanVM.Guest.Emit.EmitK2
public import LeanVM.Guest.Emit.StEq

/-!
# The windows' kernel forms

A window module (`Pack/*/EmitW*`, `scripts/emit/packs.py`) runs its statements by `emitFK` (track F's
walk, the state forced at each statement, the value cells read through a printed trie) from the
previous window's boundary state, a literal the generator prints, and decides in one `winOkK` that the state reached is the next literal up to its
output and sites (`stEqK`), that it popped all of its sites, and that its output is its code
(`lockstepK` over `revK`): the kernel walks once. `WinsL` chains such windows; `WinsL.winsS` gives
`Emit/Win.lean`'s `WinsS` over the states with their output and sites emptied, `emitOk_of_winsL` the
function's `emitOk`, and `emitOk_and_of_winsL` a pack's whole statement, the last state's tests and
the returns', arities' and entry's checks in one more Bool (`winEndK`). A wrong literal fails a
window's check, never soundness.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Guest.Exec LeanVM.Guest.Check

@[expose] public section

/-- A window's run by the kernel's walk is `emitF`. -/
theorem emitFK_eq (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    ∀ (ss : List Core.Stmt) (st : St), emitFK X (cellOf loc) fs np ss st = emitF X loc fs np ss st
  | [], st => by rw [emitFK_nil]; rfl
  | s :: ss, st => by rw [emitFK_cons, emitFK_eq X loc fs np ss]; rfl

/-- A window's code by the kernel's lockstep. -/
theorem lockstep_of_K {X : Ctx} {c : List OffsetInstruction} {o : List EInstr}
    (h : lockstepK X c (revK o []) = true) : lockstep X c o.reverse = true := by
  rw [lockstepK_eq, revK_eq, List.append_nil] at h
  exact h

/-- The state with its output and sites emptied: what a printed boundary state stands for. -/
def St.bare (st : St) : St := { st with out := [], sites := [] }

/-- **A window's check, one Bool**: from `st` with its output emptied and the sites `W`, the walk over
`ss` reaches `S` up to output and sites, pops every site, and emits the code `c`. -/
noncomputable def winOkK (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) (ss : List Core.Stmt) (W : List Site)
    (c : List OffsetInstruction) (st S : St) : Bool :=
  let E := emitFK X cl fs np ss { st with out := [], sites := W }
  stEqK E S && E.sites.isEmpty && lockstepK X c (revK E.out [])

/-- **A window's check gives `WinsS`'s premises.** -/
theorem winOkK_sound {X : Ctx} {loc : Trie ℕ} {fs np : ℕ} {ss : List Core.Stmt} {W : List Site}
    {c : List OffsetInstruction} {st S : St} (h : winOkK X (cellOf loc) fs np ss W c st S = true) :
    (emitF X loc fs np ss { st with out := [], sites := W }).bare = S.bare ∧
      (emitF X loc fs np ss { st with out := [], sites := W }).sites = [] ∧
      lockstep X c (emitF X loc fs np ss { st with out := [], sites := W }).out.reverse = true := by
  simp only [winOkK, emitFK_eq, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨stEqK_sound _ _ h1, h2, lockstep_of_K h3⟩

/-- **Windows with literal boundaries**: from `st`, the blocks `ws` run to `fin`, window `ss` from the
previous boundary with its output emptied and its own sites `W`, which it pops exactly, its output the
code `c`; each boundary stands for the state up to its output and sites (`St.bare`). -/
inductive WinsL (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) :
    List (List Core.Stmt) → List (List Site) → List (List OffsetInstruction) → St → St → Prop
  | nil (st : St) : WinsL X cl fs np [] [] [] st st
  | cons {ss : List Core.Stmt} {W : List Site} {c : List OffsetInstruction} {st S fin : St}
      {ws : List (List Core.Stmt)} {Ws : List (List Site)} {cs : List (List OffsetInstruction)} :
      winOkK X cl fs np ss W c st S = true → nSites ss = W.length → WinsL X cl fs np ws Ws cs S fin →
      WinsL X cl fs np (ss :: ws) (W :: Ws) (c :: cs) st fin

/-- **Literal windows are windows** (`WinsS`), over the boundaries with their output and sites emptied. -/
theorem WinsL.winsS {X : Ctx} {loc : Trie ℕ} {fs np : ℕ} {ws : List (List Core.Stmt)} {Ws : List (List Site)}
    {cs : List (List OffsetInstruction)} {st fin : St} (h : WinsL X (cellOf loc) fs np ws Ws cs st fin) :
    WinsS X loc fs np ws Ws cs st.bare fin.bare := by
  induction h with
  | nil st => exact .nil _
  | @cons ss W c st S fin ws Ws cs hok hn _ ih =>
    obtain ⟨h1, h2, h3⟩ := winOkK_sound hok
    have hst : { st.bare with sites := W } = { st with out := [], sites := W } := rfl
    refine .cons ss W c st.bare _ fin.bare ws Ws cs rfl hn ?_ ?_ ?_
    · rw [hst]; exact h2
    · rw [hst]; exact h3
    · rw [hst]
      have : (emitF X loc fs np ss { st with out := [], sites := W }).strip = S.bare := by
        rw [← h1]
        revert h2
        generalize emitF X loc fs np ss { st with out := [], sites := W } = r
        intro h2
        cases r
        simp_all [St.strip, St.bare]
      rw [this]
      exact ih

/-- **A function's `emitOk` from literal windows**, as `emitOk_of_winsS` from `WinsS`. -/
theorem emitOk_of_winsL {X : Ctx} {cf : Core.Fn} {A : Choices} {code : List OffsetInstruction}
    {ws : List (List Core.Stmt)} {Ws : List (List Site)} {cs : List (List OffsetInstruction)} {fin : St}
    (h : WinsL X (cellOf (locTrieFrom A.locs 0 .nil)) A.fs cf.params.length ws Ws cs
      (init cf.params.length X.main A.fp0 []) fin)
    (hb : cf.body = ws.flatten) (hs : A.sites = Ws.flatten) (hc : code = cs.flatten) (hfin : fin.chain = [])
    (htail : fin.tail = false) (hfas : fasOk fin fin.fas = true) :
    emitOk X cf A code = true ∧ (run X cf A).tbl = fin.tbl := by
  have h' := h.winsS
  have hi : (init cf.params.length X.main A.fp0 []).bare = init cf.params.length X.main A.fp0 [] := by
    unfold init; rfl
  rw [hi] at h'
  exact emitOk_of_winsS (fin := fin.bare) h' hb hs hc hfin htail hfas

/-- **The tests at a windowed function's last state** `fin`, with the returns', arities' and entry's
checks (`emitOkK2`'s): no chain or tail call pending, the frame addresses written, the jump-table
obligations held; and the value-to-cell trie `T` the windows read, a printed literal, `mkT`'s. -/
noncomputable def winEndK (X : Ctx) (jt : Trie ℕ) (cf : Core.Fn) (A : Choices) (C : Cert) (ss : List Sig)
    (T : Trie ℕ) (fin : St) : Bool :=
  Nat.blt A.locs.length 1048576 && trieEqK Nat.beq T (mkT indexDepth A.locs) && fin.chain.isEmpty && !fin.tail &&
    fasOk fin fin.fas && tblOkK X jt fin.tbl && retOkK cf C && arityOkK cf ss &&
    entryOkT cf C A (cellOf (mkT indexDepth A.locs))

/-- **A pack's statement from literal windows**: `emitOk_and_of`'s, the windows reading the value
cells through a trie `T`, `mkT`'s (`winEndK`). -/
theorem emitOk_and_of_winsL {X : Ctx} {jt : Trie ℕ} {cf : Core.Fn} {A : Choices} {code : List OffsetInstruction}
    {C : Cert} {ss : List Sig} {s : Bool} {T : Trie ℕ} {ws : List (List Core.Stmt)} {Ws : List (List Site)}
    {cs : List (List OffsetInstruction)} {fin : St}
    (h : WinsL X (cellOf T) A.fs cf.params.length ws Ws cs
      (init cf.params.length X.main A.fp0 []) fin)
    (hb : cf.body = ws.flatten) (hs : A.sites = Ws.flatten) (hc : code = cs.flatten) (hl : A.locs = C.locs)
    (hend : winEndK X jt cf A C ss T fin = true) (hs' : s = true) :
    (emitOk X cf A code && tablesOk X jt cf A && s && retOk cf C && (arityOk cf ss && entryOk cf C A)) = true := by
  simp only [winEndK, Bool.and_eq_true] at hend
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, hT⟩, hch⟩, ht⟩, hf⟩, htb⟩, hr⟩, ha⟩, he⟩ := hend
  rw [trieEqK_sound natBeq_sound _ _ hT] at h
  have hl' : A.locs.length < 2 ^ indexDepth := by
    have := Nat.blt_eq.mp hn
    unfold indexDepth
    omega
  rw [cellOf_mkT hl'] at h
  obtain ⟨h1, h2⟩ := emitOk_of_winsL h hb hs hc (List.isEmpty_iff.mp hch) (by simpa using ht) hf
  have htab : tablesOk X jt cf A = true := by
    unfold tablesOk
    rw [h2]
    rw [tblOkK_eq] at htb
    exact htb
  rw [hl] at he hl'
  rw [entryOkT_eq _ _ _ hl'] at he
  rw [retOkK_eq] at hr
  rw [arityOkK_eq] at ha
  rw [h1, htab, hs', hr, ha, he]
  rfl

end
end LeanVM.Guest.Emit
