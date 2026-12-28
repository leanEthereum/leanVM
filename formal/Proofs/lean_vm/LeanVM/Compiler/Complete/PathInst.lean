/-
  LeanVM.Compiler.Complete.PathInst

  A function on one path: its valuation, frame, program words and instructions.
-/

module

public import LeanVM.Compiler.Complete.FrameHW
public import LeanVM.Compiler.Complete.Tmps
public import LeanVM.Core.Memory.Retemp

/-!
# A function on one path

`Inst`: the valuation of a path, its frame, the words of the program and the placed instructions; `Inst.Ok`, what is
asked of them. `OpW`: an instruction has its words on a frame. `instOf`: the instance of a placed function. `patchT`: a
frame with the temporaries' cells written over.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core

@[expose] public section

/-- One instance of a function: the valuation, the frame index, the readers the path's events hold
on, the frame size and header, the words of the `SET` immediates of its straight-line
instructions (as the layout resolves them), the temporaries, the final places, the path's events,
the final instructions, the values the function names, whether it is a registered loop helper, and
the callee frames of the path's calls (`kf`, which the walk sets). The walk takes `σ` with the
temporaries zeroed and `Rd` the readers of the events' parts that name no temporary, so the
instance depends on the valuation off the temporaries only. -/
structure Inst where
  σ : Val
  fp : ℕ
  Rd : Reader → Prop
  size : ℕ
  hdr : E × E
  kw : KVal → E
  tmps : List V
  locs : VMap Loc
  es : List Memory.Ev
  ops : List LOp
  named : List V
  loopH : Bool
  kf : List ℕ
  /-- The `SET`s of `main`'s jump tables, past the frame's own cells: each writes the word every memory holds there. -/
  tab : ℕ → KVal → Prop

/-- The frame pointer's word. -/
def Inst.fpw (I : Inst) : E := ofK (addressOfIndex I.fp)

/-- The temporaries of the path. -/
def Inst.ptmps (I : Inst) : List V := I.es.flatMap Memory.Ev.tmps

/-- A cell of a temporary of the body (on the path or not). -/
def Inst.tc (I : Inst) (n : ℕ) : Prop := ∃ t ∈ I.tmps, cellP I.locs t = some n

/-- A valuation that agrees with the instance's off the temporaries. -/
def Inst.Same (I : Inst) (σ' : Val) : Prop := ∀ v, v ∉ I.tmps → σ' v = I.σ v

/-- **A temporary's load**: the `DEREF` through the pointer word `pw` at offset `off` into the
cell `d` of a temporary of the path reads, on every reader of every valuation `Same` as the
instance's, the temporary's word. -/
def Inst.TL (I : Inst) (pw : E) (off d : ℕ) : Prop :=
  ∃ t ∈ I.ptmps, cellP I.locs t = some d ∧ off = 0 ∧ IsInK pw ∧ ∀ (σ' : Val) (rd : Reader),
    I.Same σ' → (∀ e ∈ I.es, e.Holds rd σ') → rd (pw.limb 0 * addressOfIndex 0) = some (σ' t)

/-- The constraint `C'` is `C` or stronger. -/
def Stronger (C' C : (ℕ → E) → Prop) : Prop := ∀ Ψ, C' Ψ → C Ψ

/-- A reader holds the frame words `Ψ`: the header at cells `0`, `1`, `Ψ` from `2` to the frame
size at every cell but the temporaries'. -/
def FrameRd (I : Inst) (Ψ : ℕ → E) (rd : Reader) : Prop :=
  rd (addressOfIndex (I.fp + 0)) = some I.hdr.1 ∧ rd (addressOfIndex (I.fp + 1)) = some I.hdr.2 ∧
    ∀ n, 2 ≤ n → n < I.size → ¬ I.tc n → rd (addressOfIndex (I.fp + n)) = some (Ψ n)

/-- The frame word of a cell: the header at `0`, `1`. -/
def fw (I : Inst) (Ψ : ℕ → E) (n : ℕ) : E :=
  if n = 0 then I.hdr.1 else if n = 1 then I.hdr.2 else Ψ n

/-- **What a straight-line instruction says of the frame words**, on every reader that holds them
and the path's events; an fp-`DEREF` (`selfFp`'s, the only one placement emits) also that its
pointer cell holds the address of the next cell, as its `cellAddress` hint writes it. -/
def OpW (I : Inst) (Ψ : ℕ → E) : LOp → Prop
  | .set o k => o < I.size ∧ fw I Ψ o = I.kw k ∨ I.tab o k
  | .xor a b c => fw I Ψ c = fw I Ψ a + fw I Ψ b
  | .mul a b c => fw I Ψ c = fw I Ψ a * fw I Ψ b
  | .deref p off d .cell => IsInK (fw I Ψ p) ∧ (I.tc d → I.TL (fw I Ψ p) off d) ∧
      (¬ I.tc d → ∀ rd, FrameRd I Ψ rd → I.Rd rd →
        rd ((fw I Ψ p).limb 0 * addressOfIndex off) = some (fw I Ψ d))
  | .deref p off _ .fp => IsInK (fw I Ψ p) ∧ fw I Ψ p = ofK (addressOfIndex (I.fp + (p + 1))) ∧
      ∀ rd, FrameRd I Ψ rd → I.Rd rd → rd ((fw I Ψ p).limb 0 * addressOfIndex off) = some I.fpw
  | .deref _ _ _ .pc => False
  | .jump oc od of => fw I Ψ oc = 0 ∧ IsInK (fw I Ψ od) ∧ IsInK (fw I Ψ of)
  | .keccak m0 m1 m2 m3 tail b8 cap out x0 x1 f =>
      KeccakHolds f ((List.range 17).map fun c => fw I Ψ (keccakInOff m0 m1 m2 m3 tail b8 cap x0 x1 c))
        ((List.range (keccakOutCount f)).map fun k => fw I Ψ (out + k))
  | .slot _ _ _ => False
  | .mulNextFrame _ _ _ => False
  | .setNextFrame _ _ _ _ => False

/-- What the walk takes of an instance: some reader holds the path's events, the layout resolves
a `SET` constant to its word and (in a registered loop helper, the only function that sets it)
the frame size to `g^size`, no value the function names but a temporary has a temporary's cell,
and an instruction of the placement naming a temporary's cell is a `DEREF` into it at offset `0`
through a pointer cell no `DEREF` of the frame pointer writes through (`TmpsApart`), the end
sentinel's word is in `K`, and no place is a shift by `g^0`. -/
structure Inst.Ok (I : Inst) : Prop where
  rd : ∃ rd, I.Rd rd
  kconst : ∀ x y z, I.kw (.const x y z) = Core.word x y z
  ksize : I.loopH = true → I.kw .frameSize = ofK (addressOfIndex I.size)
  tsep : ∀ v n, v ∈ I.named → cellP I.locs v = some n → I.tc n → v ∈ I.tmps
  tops : ∀ c, I.tc c → ∀ o ∈ I.ops, c ∈ opCells o →
    ∃ p, o = .deref p 0 c .cell ∧ ∀ q off d, LOp.deref q off d .fp ∈ I.ops → q ≠ p
  kend : IsInK (I.kw .endSentinel)
  hsh : ∀ (v : V) (n : ℕ), I.locs[v]? ≠ some (Loc.shifted n 0)

/-- An atom's relation with its temporaries' loads left out: what the readers `Rd` of an
instance give. -/
def holdsNT (rd : Reader) (σ : Val) : Atom → Prop
  | .rangeCheck x y _ _ k => IsInK (σ x) ∧ σ k = σ x * σ y ∧ IsInK (σ y)
  | .touch _ p => IsInK (σ p)
  | a => a.Holds rd σ

/-- Every cell of this frame the instructions but `SET`s name is below `n`. -/
def OpsBelow (n : ℕ) (ops : List LOp) : Prop := ∀ o ∈ ops, (∀ c k, o ≠ .set c k) → ∀ c ∈ opCells o, c < n

theorem isInK_of_mul_ofK {x : E} {y : K} (h : IsInK (x * ofK y)) (hy : y ≠ 0) : IsInK x := by
  obtain ⟨z, hz⟩ := (isInK_iff _).mp h
  have hy' : ofK y ≠ 0 := by
    intro h0
    exact hy (ofK_injective (h0.trans ofK_zero.symm))
  refine (isInK_iff _).mpr ⟨z * y⁻¹, mul_right_cancel₀ hy' ?_⟩
  rw [hz, ← ofK_mul, mul_assoc, inv_mul_cancel₀ hy, mul_one]

/-- A load through `x · g^e` at `off` is a load through `x` at `e + off`. -/
theorem load_shift {x : E} {e off : ℕ} {rd : Reader} {d : E}
    (h : LoadHolds rd (x * ofK (addressOfIndex e)) off d) :
    IsInK x ∧ rd (x.limb 0 * addressOfIndex (e + off)) = some d := by
  have hx := isInK_of_mul_ofK h.1 (gpow_ne_zero e)
  refine ⟨hx, ?_⟩
  have := h.2
  rw [limb_mul_ofK hx, mul_assoc, addressOfIndex, addressOfIndex, ← pow_add] at this
  rw [addressOfIndex]
  exact this

section

open LeanVM.Core.Memory hiding Inst

open Classical in
/-- A valuation with the temporaries `ts` zeroed. -/
noncomputable def zeroTmps (ts : List V) (σ : Val) : Val := fun v => if v ∈ ts then 0 else σ v

/-- An event's relation with its temporaries' loads left out. -/
def evNT (rd : Reader) (σ : Val) : Ev → Prop
  | .atom a => holdsNT rd σ a
  | e => e.Holds rd σ

/-- The layout's word of a `SET` immediate. -/
def kwOf {κ₀ : ℕ} (Γ : Site κ₀) (k : KVal) : E :=
  OffsetInstruction.immediateWord (resolveK Γ.l Γ.pc0 Γ.frame k).1 (resolveK Γ.l Γ.pc0 Γ.frame k).2.1
  (resolveK Γ.l Γ.pc0 Γ.frame k).2.2

/-- **The walk's instance of a path** of `tf` placed as `pf` at frame `fp` with header `hdr`, the
path's events `es` of `σ`: it reads `σ` off the temporaries only. -/
noncomputable def instOf {κ₀ : ℕ} (W : World κ₀) (tf : TracedFn) (pf : Placed) (fp : ℕ)
    (hdr : E × E) (σ : Val) (es : List Ev) : Inst where
  σ := zeroTmps (Stmt.tmpsList tf.core.body) σ
  fp := fp
  Rd := fun rd => ∀ e ∈ es, evNT rd (zeroTmps (Stmt.tmpsList tf.core.body) σ) e
  size := pf.fn.frameSize
  hdr := hdr
  kw := kwOf (World.cplSite W tf.core.id)
  tmps := Stmt.tmpsList tf.core.body
  locs := pf.locs
  es := es
  ops := blockOps pf.fn.body 0
  named := Stmt.usesList tf.core.body ++ tf.core.params
  loopH := ((loopTable W.p)[tf.core.id]?).any (·.registered)
  kf := []
  tab := fun c k => tf.core.id = 1 ∧ ∃ s w, c = pf.fn.frameSize + s ∧ W.slots.vals[s]? = some k ∧
    SlotWord W.layout k = some w

open Classical in
/-- The frame words `Ψ` with each temporary's cell holding the temporary's word under `σ`. -/
noncomputable def patchT (I : Inst) (Ψ : ℕ → E) (σ : Val) (n : ℕ) : E :=
  if h : I.tc n then σ (Classical.choose h) else Ψ n

theorem zeroTmps_zeroTmps (ts : List V) (σ : Val) : zeroTmps ts (zeroTmps ts σ) = zeroTmps ts σ := by
  funext v
  unfold zeroTmps
  split <;> rfl

theorem zeroTmps_congr {ts : List V} {σ σ' : Val} (h : ∀ v, v ∉ ts → σ' v = σ v) :
    zeroTmps ts σ' = zeroTmps ts σ := by
  funext v
  unfold zeroTmps
  split
  · rfl
  · next hv => exact h v hv

theorem zeroTmps_off {ts : List V} {σ : Val} {v : V} (hv : v ∉ ts) : zeroTmps ts σ v = σ v := by
  simp [zeroTmps, hv]

/-- An atom with no temporaries holds under a valuation agreeing on the values it names. -/
theorem atom_holds_of {rd : Reader} {σ σ' : Val} {a : Atom} (hT : atomTmps a = [])
    (h : ∀ v ∈ atomUses a, σ' v = σ v) (he : a.Holds rd σ') : a.Holds rd σ :=
  (atom_holds_congr a fun v hv => h v (by simpa [hT] using hv)).mp he

/-- **An event's relation without its temporaries' loads**, from its relation under a valuation
agreeing on the values it names. -/
theorem evNT_of_holds {rd : Reader} {σ σ' : Val} {e : Ev} (h : ∀ v ∈ e.uses, σ' v = σ v)
    (he : e.Holds rd σ') : evNT rd σ e := by
  cases e with
  | atom a =>
      cases a with
      | rangeCheck x y t1 t2 k =>
          obtain ⟨h1, h2, h3⟩ := he
          simp only [Ev.uses, atomUses, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq] at h
          refine ⟨?_, ?_, ?_⟩
          · rw [← h.1]; exact h1.1
          · rw [← h.1, ← h.2.1, ← h.2.2]; exact h2
          · rw [← h.2.1]; exact h3.1
      | touch t p =>
          have hp : σ' p = σ p := h p (by simp [Ev.uses, atomUses])
          show IsInK (σ p)
          rw [← hp]
          exact he.1
      | _ =>
          simp only [Ev.Holds] at he
          simp only [Ev.uses] at h
          simp only [evNT, holdsNT]
          exact atom_holds_of rfl h he
  | inK c =>
      show IsInK (σ c)
      rw [← h c (by simp [Ev.uses])]
      exact he
  | call _ _ _ => trivial
  | skip _ _ => trivial

/-- The frame words patched at the temporaries' cells are `Ψ`'s at every other cell. -/
theorem fwd_patch {I : Inst} {Ψ : ℕ → E} {σ' : Val} {kh : ℕ → E × E} {n : ℕ} (hn : ¬ I.tc n) :
    fwd I.hdr ⟨patchT I Ψ σ', kh⟩ n = fw I Ψ n := by
  simp [fwd, fw, patchT, hn]

section

variable {κ₀ : ℕ} {W : World κ₀} {tf : TracedFn} {pf : Placed} {fp : ℕ} {hdr : E × E}
  {σ : Val} {es : List Ev}

/-- **An instruction of the placement naming a temporary's cell is a `DEREF` into it at offset
`0`, through a cell through which no `DEREF` stores the frame pointer.** -/
theorem instOf_tops (hta : TmpsApart tf pf) :
    ∀ c, (instOf W tf pf fp hdr σ es).tc c → ∀ o ∈ (instOf W tf pf fp hdr σ es).ops,
      c ∈ opCells o → ∃ p, o = .deref p 0 c .cell ∧
        ∀ q off d, LOp.deref q off d .fp ∈ (instOf W tf pf fp hdr σ es).ops → q ≠ p := by
  rintro c ⟨t, ht, hc⟩ o ho hco
  obtain ⟨p, rfl, -, hq⟩ := hta.ops ht hc ho hco
  exact ⟨p, rfl, hq⟩

/-- **A temporary's `DEREF` reads through no temporary's cell.** -/
theorem instOf_tptr (hta : TmpsApart tf pf) :
    ∀ o ∈ blockOps pf.fn.body 0, ∀ p off d, o = .deref p off d .cell →
      (instOf W tf pf fp hdr σ es).tc d → ¬ (instOf W tf pf fp hdr σ es).tc p := by
  rintro o ho p off d rfl ⟨t, ht, hc⟩ ⟨t', ht', hc'⟩
  obtain ⟨p', he, hnt, -⟩ := hta.ops ht hc ho (by simp [opCells])
  simp only [LOp.deref.injEq] at he
  obtain ⟨rfl, -, -, -⟩ := he
  exact hnt t' ht' hc'

/-- **A value the body names or takes, placed at a temporary's cell, is a temporary**: none is. -/
theorem instOf_tsep (hta : TmpsApart tf pf) :
    ∀ v n, v ∈ (instOf W tf pf fp hdr σ es).named → cellP pf.locs v = some n →
      (instOf W tf pf fp hdr σ es).tc n → v ∈ (instOf W tf pf fp hdr σ es).tmps := by
  intro v n hv hn htc
  obtain ⟨t, ht, hc⟩ := htc
  have hl : pf.locs[v]? = some (.cell n) := by
    unfold cellP at hn
    split at hn
    · next m hm => cases hn; exact hm
    · cases hn
  exact absurd hc (hta.apart hv hl ht)

end

section

variable {I : Complete.Inst}

theorem not_tc_of (hI : I.Ok) {o : LOp} (ho : o ∈ I.ops) {c : ℕ} (hc : c ∈ opCells o)
    (hnd : ∀ p, o ≠ .deref p 0 c .cell) : ¬ I.tc c := fun ht =>
  let ⟨p, hp, _⟩ := hI.tops c ht o ho hc
  hnd p hp

theorem fwd_patchT {Ψ : ℕ → E} {σ' : Val} {kh : ℕ → E × E} {n : ℕ} (h2 : 2 ≤ n) (ht : ¬ I.tc n) :
    fwd I.hdr ⟨patchT I Ψ σ', kh⟩ n = Ψ n := by
  simp [fwd, patchT, show n ≠ 0 by omega, show n ≠ 1 by omega, ht]

end

end

end
end LeanVM.Compiler.Complete
