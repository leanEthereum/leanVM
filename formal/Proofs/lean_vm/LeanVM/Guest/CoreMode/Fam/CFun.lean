/-
  LeanVM.Guest.CoreMode.Fam.CFun

  What the residual families read of a function's heap certificate: the function, its certificate,
  the frame cells it knows to hold powers of `g`, and its caller's cells linked to its ghost slots;
  and what those cells say of a memory.
-/

module

public import LeanVM.Guest.CoreMode.HeapCSig
public import LeanVM.Prover.ExecuteComplete

/-!
# A function's certificate, for the families

`CFun`: a function `fn`, its heap certificate `H`, the frame cells `xc` whose words its callers
make powers of `g` (its parameters' cells `2 + i` an entry run bounds), and the links `gl`: each
`(d, b, k)` says its caller's cell `d` holds slot `b`'s word times `g^k` (`d = 0`: the caller's
frame address). `Rd img fp o`: frame `fp`'s cell `o` in a memory; `ExpW`, `GlF`, `GwR`: what `xc`,
`gl` and the certificate's own parameter words (`HSig.gw`) say of a memory at a frame.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Prover.Exec (refMem)

@[expose] public section

/-- **A function's heap certificate, for the families.** -/
structure CFun where
  fn : Fn
  H : HCert
  /-- The frame cells whose words are powers of `g` below `2^62` at every honest frame. -/
  xc : List ℕ
  /-- The caller's cells linked to slots: `(d, b, k)`, cell `d` holding slot `b`'s word times `g^k`. -/
  gl : List (ℕ × ℕ × ℕ)

variable {κ : ℕ}

/-- Frame `fp`'s cell `o` in a memory. -/
noncomputable abbrev Rd (img : MemoryImage κ) (fp o : ℕ) : Option E := img.read (g ^ fp * addressOfIndex o)

/-- **The words of frame `fp`'s cells `os` are powers of `g`** of exponents below `2 ^ 62`. -/
def ExpW (img : MemoryImage κ) (os : List ℕ) (fp : ℕ) : Prop :=
  ∀ o ∈ os, ∃ e, e < 2 ^ 62 ∧ Rd img fp o = some (ofK (g ^ e))

/-- **What a link `(d, b, k)` says of the caller's frame `a`**, slot `b`'s word `w`: cell `d` holds `w·g^k`; for `d = 0`,
`w·g^k` is the frame's address. -/
def LinkW (img : MemoryImage κ) (a d : ℕ) (w : E) (k : ℕ) : Prop :=
  if d = 0 then w * ofK (g ^ k) = ofK (g ^ a) else refMem img (a + d) = w * ofK (g ^ k)

/-- **The caller's linked cells** at frame `fp`, the slots' words `ws`: header cell `1` names the caller's frame `a`,
whose cell `d` holds slot `b`'s word times `g^k` (`LinkW`; `d = 0`, its address). -/
def GlF (img : MemoryImage κ) (gl : List (ℕ × ℕ × ℕ)) (fp : ℕ) (ws : List E) : Prop :=
  ∀ d b k, (d, b, k) ∈ gl → ∃ a, Rd img fp 1 = some (ofK (g ^ a)) ∧ a + d < LeanVM.Prover.Exec.maxCells ∧
    LinkW img a d (slotW ws b) k

/-- **The own parameter words** (`HSig.gw`) at the valuation `σ`: ghost `j` the memory's word at the address of
the cell `c` of each `(c, j)` (`0` past the image). -/
def GwR (img : MemoryImage κ) (G : HSig) (σ : Val) : Prop :=
  ∀ c j, (c, j) ∈ G.gw → vw σ (GB + j) = (img.read (c.addrW (vw σ))).getD 0

theorem GwR.ok {img : MemoryImage κ} {G : HSig} {σ : Val} (h : GwR img G σ) : GwOk G img.read σ :=
  fun c j hc w hw ↦ by rw [h c j hc, hw]; rfl

end

end LeanVM.Guest.CoreMode
