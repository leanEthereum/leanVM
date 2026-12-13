/-
  Guest.Bridge.FnChk

  A compiled function's allocation, witness and computed hints' checks together, from one kernel decision.
-/

module

public import Guest.Bridge.AllocFast
public import Guest.Bridge.CalRows
public import Guest.Bridge.PairFast
public import Guest.Bridge.WitDefs
public import Guest.Bridge.JumpCellsDefs

/-!
# A function's bridge checks together

`FnChk X n cf P code d cs extra locs`: function `cf`, of context `X`, frame size `n`, plumbing `P`, code
`code` and advice `d`, passes the allocation hints' checks (`allocShape`, `allocRest`, `curBody`, `frChk`
with callees `cs`), the witness hints' (`witChk`) and the computed hints' (`pairChk` over the hint-only cells
`extra` and cells `locs`).

The kernel shares nothing between declarations, and the checks read the same context, body and code, so the
generated checks (`Bridge/AllocChk/`, `Bridge/ChkLit.lean`'s `bridge_chk%`) decide their kernel forms in one
conjunction with the jump cells' (`fnChkJcK`), and `fnChkJc_of_K` gives `FnChk` and `jcDataD` from it, through
`fnChk_of_K`: the allocation hints' (`Bridge/AllocFast.lean`, `frChkT` over the callees' rows by index, the loop flag
read by index, `loop_of_idx`), the witness atoms' (`witChk_eq_K`) and the computed hints', by a trie when `fast`
(`pairChk_of_K`, `pairChk_of_fast`), these two and the jump cells' conditions and selectors in one walk of the body
(`witPairJcK`, `blockS`). A window's function walks its packed context so (`witPairJc_of_eq`).
-/

namespace LeanVM.Guest.Bridge

open LeanVM.Guest.Core
open LeanVM.Guest.Check (getF)

@[expose] public section

/-- **A function passes the allocation, witness and computed hints' checks.** -/
structure FnChk (X : AlignCtx) (n : ℕ) (cf : Core.Fn) (P : BytecodeLevel.Plumb) (code : List OffsetInstruction)
    (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) (cs : List ℕ) (extra : List (ℕ × ℕ)) (locs : List ℕ) : Prop where
  shape : allocShape cf.body = true
  rest : allocRest X n cf.loop P cf.body code d = true
  body : curBody X P cf.body code d = true
  fr : frChk X n cs cf.params cf.body d = true
  wit : witChk X n cf.body = true
  pair : pairChk extra locs n cf.body = true

/-- The computed hints' kernel form: by a trie when `fast`. -/
noncomputable def pairChkKF (fast : Bool) (extra : List (ℕ × ℕ)) (locs : List ℕ) (n : ℕ) (body : List Stmt) : Bool :=
  bif fast then pairChkF extra locs n body else pairChkK extra (locs.getD · 0) n body

/-- The witness and computed hints' kernel forms in one walk of the body, over the cell map `loc`. -/
noncomputable def witPairAt (X : AlignCtx) (n : ℕ) (extra : List (ℕ × ℕ)) (loc : ℕ → ℕ) (body : List Stmt) : Bool :=
  blockAll (fun a ↦ witAtomK X n a &&
    pairAtomK extra loc n ((spine body).filterMap allocOf) ((spine body).filterMap Memory.atomHeapDest?) a) body

/-- `witPairAt` over the certificate's cells: by a trie of them when `fast`. -/
noncomputable def witPairK (fast : Bool) (X : AlignCtx) (n : ℕ) (extra : List (ℕ × ℕ)) (locs : List ℕ)
    (body : List Stmt) : Bool :=
  bif fast then locOkK locs && (buildT 32 (packGoK locs 0 0)).seq fun t ↦ witPairAt X n extra (locT t) body
  else witPairAt X n extra (locs.getD · 0) body

/-- **The witness and computed hints' checks from one walk** over a context whose cell trie is the certificate's
cells packed, each within its digit. -/
theorem witPair_of_ctx {X : AlignCtx} {n : ℕ} {extra : List (ℕ × ℕ)} {locs : List ℕ} {body : List Stmt}
    (hl : X.loc = buildT 32 (packGoK locs 0 0)) (hok : locOkK locs = true)
    (h : witPairAt X n extra (locT X.loc) body = true) : witChk X n body = true ∧ pairChk extra locs n body = true := by
  simp only [witPairAt, blockAll_and, Bool.and_eq_true] at h
  refine ⟨by rw [witChk_eq_K]; exact h.1, pairChk_of_fast ?_⟩
  rw [locOkK_eq] at hok
  rw [hl, packGoK_eq] at h
  simp only [pairChkF, pairChkK, Exec.Trie.seq_eq, hok, Bool.true_and]
  exact h.2

/-- `witPair_of_ctx` for a context equal to a function's (`AlignCtx.ofData`) whose cells fit (a window's context
with its cells packed ahead). -/
theorem witPair_of_eq {locs : List ℕ} {ex : List (ℕ × ℕ)} {entry : ℕ} {main : Bool} {p : BytecodeLevel.Plumb}
    {pows : Exec.PowTree} {jt : Exec.Trie ℕ} {ents : List (FnId × ℕ)} {halt len : ℕ} {Y : AlignCtx} {n : ℕ}
    {extra : List (ℕ × ℕ)} {body : List Stmt} (hY : AlignCtx.ofData locs ex entry main p pows jt ents halt len = Y)
    (hok : Y.locOk = true) (h : witPairAt Y n extra (locT Y.loc) body = true) :
    witChk Y n body = true ∧ pairChk extra locs n body = true := by
  subst hY
  exact witPair_of_ctx rfl hok h

/-- **The checks' kernel forms**, of function `c` by index. -/
noncomputable def fnChkK (fast : Bool) (c : ℕ) (X : AlignCtx) (n : ℕ) (cf : Core.Fn) (P : BytecodeLevel.Plumb)
    (code : List OffsetInstruction) (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) (cs : List ℕ)
    (extra : List (ℕ × ℕ)) (locs : List ℕ) : Bool :=
  allocShapeK cf.body && ((Nat.ble 1 c && Nat.blt c nFns) &&
    (allocRestK X n (Data.loopsJ (c - 1)).1 P cf.body code d && (curBodyK X P cf.body code d &&
    (frChkT X n cs (calRowsOf cs) cf.params cf.body d && witPairK fast X n extra locs cf.body))))

/-- The witness and computed hints' atoms and the jump cells' conditions and selectors (`blockB`) in one walk of the
body, over the cell map `loc`. -/
noncomputable def witPairJcAt (X : AlignCtx) (n : ℕ) (extra : List (ℕ × ℕ)) (loc : ℕ → ℕ) (C : Check.Cert)
    (body : List Stmt) : Bool :=
  blockS (fun a ↦ witAtomK X n a &&
    pairAtomK extra loc n ((spine body).filterMap allocOf) ((spine body).filterMap Memory.atomHeapDest?) a)
    (condOk C n) (fun x _ ↦ numbered x) body

/-- `witPairJcAt` over the certificate's cells: by a trie of them when `fast`. -/
noncomputable def witPairJcK (fast : Bool) (X : AlignCtx) (n : ℕ) (extra : List (ℕ × ℕ)) (locs : List ℕ)
    (C : Check.Cert) (body : List Stmt) : Bool :=
  bif fast then locOkK locs && (buildT 32 (packGoK locs 0 0)).seq fun t ↦ witPairJcAt X n extra (locT t) C body
  else witPairJcAt X n extra (locs.getD · 0) C body

/-- `fnChkJcK`'s checks with one left as the argument `w`: the walk over the witness and computed
hints and the jump cells' conditions. -/
noncomputable def fnChkJcW (c : ℕ) (X : AlignCtx) (n : ℕ) (cf : Core.Fn) (P : BytecodeLevel.Plumb)
    (code : List OffsetInstruction) (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) (cs : List ℕ)
    (extra : List (ℕ × ℕ)) (C : Check.Cert) (main : Bool) (w : Bool) : Bool :=
  allocShapeK cf.body && ((Nat.ble 1 c && Nat.blt c nFns) &&
    (allocRestK X n (Data.loopsJ (c - 1)).1 P cf.body code d && (curBodyK X P cf.body code d &&
    (frChkT X n cs (calRowsOf cs) cf.params cf.body d && (jcRestK P n C extra cf code main && w)))))

/-- **A function's checks and its jump cells' check, the kernel forms in one conjunction**, the body walked once for
the witness and computed hints and the jump cells' conditions (`fnChkJc_of_K`). -/
noncomputable def fnChkJcK (fast : Bool) (c : ℕ) (X : AlignCtx) (n : ℕ) (cf : Core.Fn) (P : BytecodeLevel.Plumb)
    (code : List OffsetInstruction) (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) (cs : List ℕ)
    (extra : List (ℕ × ℕ)) (locs : List ℕ) (C : Check.Cert) (main : Bool) : Bool :=
  fnChkJcW c X n cf P code d cs extra C main (witPairJcK fast X n extra locs C cf.body)

end

public section

/-- **The checks from their kernel forms**, function `cf` entry `c` of `idxCores`. -/
theorem fnChk_of_K {fast : Bool} {c : ℕ} {X : AlignCtx} {n : ℕ} {cf : Core.Fn} {P : BytecodeLevel.Plumb}
    {code : List OffsetInstruction} {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)} {cs : List ℕ}
    {extra : List (ℕ × ℕ)} {locs : List ℕ} (hc : (getF idxCores c).getD default = cf)
    (h : fnChkK fast c X n cf P code d cs extra locs = true) : FnChk X n cf P code d cs extra locs := by
  simp only [fnChkK, Bool.and_eq_true] at h
  obtain ⟨hs, ⟨hi1, hi2⟩, hr, hb, hf, hw⟩ := h
  have hr' : allocRest X n cf.loop P cf.body code d = true := by
    rw [loop_of_idx hc (by rw [hi1, hi2]; rfl)]
    exact allocRest_of_K hr
  have hwp : blockAll (witAtomK X n) cf.body = true ∧ pairChkKF fast extra locs n cf.body = true := by
    cases fast
    · simp only [witPairK, witPairAt, blockAll_and, Bool.and_eq_true, Bool.cond_false] at hw
      exact hw
    · simp only [witPairK, witPairAt, blockAll_and, Bool.and_eq_true, Bool.cond_true, Exec.Trie.seq_eq, locOkK_eq,
        packGoK_eq] at hw
      refine ⟨hw.2.1, ?_⟩
      simp only [pairChkKF, pairChkF, pairChkK, Exec.Trie.seq_eq, Bool.cond_true, Bool.and_eq_true]
      exact ⟨hw.1, hw.2.2⟩
  refine ⟨allocShape_of_K hs, hr', curBody_of_K (allocShape_of_K hs) hr' hb, frChk_of_rows hf, ?_, ?_⟩
  · rw [witChk_eq_K]; exact hwp.1
  · cases fast
    · exact pairChk_of_K hwp.2
    · exact pairChk_of_fast hwp.2

section

variable {X : AlignCtx} {n : ℕ} {extra : List (ℕ × ℕ)} {C : Check.Cert} {body : List Stmt}

private theorem witPairJcAt_split {loc : ℕ → ℕ} (h : witPairJcAt X n extra loc C body = true) :
    witPairAt X n extra loc body = true ∧ blockB (condOk C n) body = true := by
  refine ⟨?_, ?_⟩
  · rw [witPairAt, ← blockS_all]
    exact blockS_imp (fun _ h ↦ h) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) body h
  · show blockS (fun _ ↦ true) (condOk C n) (fun x _ ↦ numbered x) body = true
    exact blockS_imp (fun _ _ ↦ rfl) (fun _ h ↦ h) (fun _ _ h ↦ h) body h

private theorem witPairJcK_split {fast : Bool} {locs : List ℕ} (h : witPairJcK fast X n extra locs C body = true) :
    witPairK fast X n extra locs body = true ∧ blockB (condOk C n) body = true := by
  cases fast
  · exact witPairJcAt_split h
  · simp only [witPairJcK, witPairK, Bool.cond_true, Exec.Trie.seq_eq, Bool.and_eq_true] at h ⊢
    obtain ⟨h1, h2⟩ := witPairJcAt_split h.2
    exact ⟨⟨h.1, h1⟩, h2⟩

end

/-- **A window's witness, computed hints' and jump cells' checks from one walk** over a context equal to the
function's (`AlignCtx.ofData`) whose cells fit, its cells packed ahead. -/
theorem witPairJc_of_eq {locs : List ℕ} {ex : List (ℕ × ℕ)} {entry : ℕ} {main : Bool} {p : BytecodeLevel.Plumb}
    {pows : Exec.PowTree} {jt : Exec.Trie ℕ} {ents : List (FnId × ℕ)} {halt len : ℕ} {Y : AlignCtx} {n : ℕ}
    {extra : List (ℕ × ℕ)} {C : Check.Cert} {fn : Core.Fn} {code : List OffsetInstruction} {mn : Bool}
    (hY : AlignCtx.ofData locs ex entry main p pows jt ents halt len = Y) (hok : Y.locOk = true)
    (h : (jcRestK p n C extra fn code mn && witPairJcAt Y n extra (locT Y.loc) C fn.body) = true) :
    witChk Y n fn.body = true ∧ pairChk extra locs n fn.body = true ∧ jcDataD p n C extra fn code mn = true := by
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := witPairJcAt_split h.2
  exact ⟨(witPair_of_eq hY hok h1).1, (witPair_of_eq hY hok h1).2, jcDataD_of_K (jcDataK_of_rest h.1 h2)⟩

/-- **A function's checks and its jump cells' check from the fused kernel form.** -/
theorem fnChkJc_of_K {fast : Bool} {c : ℕ} {X : AlignCtx} {n : ℕ} {cf : Core.Fn} {P : BytecodeLevel.Plumb}
    {code : List OffsetInstruction} {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)} {cs : List ℕ}
    {extra : List (ℕ × ℕ)} {locs : List ℕ} {C : Check.Cert} {main : Bool}
    (hc : (getF idxCores c).getD default = cf) (h : fnChkJcK fast c X n cf P code d cs extra locs C main = true) :
    FnChk X n cf P code d cs extra locs ∧ jcDataD P n C extra cf code main = true := by
  simp only [fnChkJcK, fnChkJcW, Bool.and_eq_true] at h
  obtain ⟨hs, hi, hr, hb, hf, hj, hw⟩ := h
  obtain ⟨hw1, hw2⟩ := witPairJcK_split hw
  refine ⟨fnChk_of_K (fast := fast) hc ?_, jcDataD_of_K (jcDataK_of_rest hj hw2)⟩
  simp only [fnChkK, Bool.and_eq_true]
  exact ⟨hs, hi, hr, hb, hf, hw1⟩

end

end LeanVM.Guest.Bridge
