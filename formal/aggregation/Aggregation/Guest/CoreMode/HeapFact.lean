/-
  Aggregation.Guest.CoreMode.HeapFact

  The heap check's facts, one at a time: what each says, and the pass's state as a set of them.
-/

module

public import Aggregation.Guest.CoreMode.HeapCStmt
public import Aggregation.Guest.TrieFacts

/-!
# The heap check's facts, one at a time

The heap pass's state (`CSt`, `HeapC.lean`) is a set of facts about a path at a site: cells and runs written, pointer
facts, words stored, values' monomials, sums, loads' sources, equations, runs at words, guarantees under selectors.
A local certificate names them one by one: a read cites a few, each justified once where it is established, and the
order, residual and path facts its witness uses (pairs of cells, not in the state). `HFact` is one fact,
`HFact.Holds rd W σ` what it says at a valuation `σ`, memory `rd` and written set `W` (its clause of `StOk`,
`HeapCInv.lean`, or of `FOk`, `CRes.Holds`, `CCond.Holds`), `CSt.HasAt n` that a state holds it at the key `n`.

* `HFact.Holds.mono`: a fact holding for `W` holds for any larger written set, so a fact established at a position
  holds at every later position of the path.
* `StOk.fact`: a fact a valid state has holds.
* `viewAt st0 l`: the state `st0` with the facts of `l` put at their keys (`CSt.putAt`), and `StOk.viewAt`: it is
  valid where each fact holds; `hasAt_viewAt`: it has each fact at its key unless a later one takes the same key;
  `viewAt_hasAt`: it has nothing else. So `heapOkC`'s witness checks (`ptOk`, `rnOk`, `runOk`) and their soundness
  (`ptOk_ok`, `rnOk_ok`, `runOk_ok`) apply to the few facts a witness reads, wherever each holds. `viewOf` puts a list
  at keys `0, 1, …`.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Exec (Trie)
open LeanVM.Guest.Check (getF setF)

@[expose] public section

/-- **A fact of the heap pass**: one entry of its state (`CSt`), or an order, residual or path fact. -/
inductive HFact where
  /-- The cell `c` written (a write event or a precondition, `CSt.sc`). -/
  | w (c : CCell)
  /-- The run `R` written (`CSt.rs`). -/
  | run (R : PRun)
  /-- The cells at the offsets `offs` past the word at `c` written (a pointer fact, `CSt.pf`). -/
  | ptr (c : CCell) (offs : List ℕ)
  /-- The cells at the offsets `offs` past the word at each cell of `R` written (a pointer run, `CSt.pr`). -/
  | ptrRun (R : PRun) (offs : List ℕ)
  /-- The word `m` stored at the cell `c` (`CSt.sv`). -/
  | sv (c m : CCell)
  /-- Value `k`'s word is the monomial `c`'s (an environment row, `CSt.env`). -/
  | env (k : ℕ) (c : CCell)
  /-- Value `k`'s word is the sum of `a`'s and `b`'s (`CSt.ad`). -/
  | sum (k : ℕ) (a b : CCell)
  /-- Value `k`'s word is the word at the cell `c` (`CSt.src`). -/
  | src (k : ℕ) (c : CCell)
  /-- `a` and `b` one word (a kept equation, `CSt.eqs`). -/
  | eq (a b : CCell)
  /-- The run `R` at the word stored at `c` written (`CSt.dq`). -/
  | dq (c : CCell) (R : PRun)
  /-- A dispatch's arms' guarantees under its selector (`CSt.cd`). -/
  | cd (e : CdE)
  /-- `a`'s exponent below `b`'s, both existing (an order fact, `LtF`). -/
  | lt (a b : CCell)
  /-- The cell `c` in the run `R` (a residual `sub`). -/
  | sub (c : CCell) (R : PRun)
  /-- The run `Q` inside the run `R` (a residual `subR`). -/
  | subR (Q R : PRun)
  /-- A branch condition (the path's). -/
  | cond (c : CCond)
  /-- The cell `c` written, the word at it value `v - 1`'s if `v ≠ 0` (a written cell with its word). -/
  | wv (c : CCell) (v : ℕ)
  /-- The word of `c` has an exponent (a side of an order fact, or alone). -/
  | ex (c : CCell)
  /-- The fact `f` where the branch condition `c` holds (a fact under a conditional call's guard). -/
  | imp (c : CCond) (f : HFact)

section

variable (rd : Reader) (W : K → Prop) (σ : Val)

/-- **What a fact says** at the valuation `σ`, the memory `rd` and the written addresses `W`. -/
def HFact.Holds : HFact → Prop
  | .w c => W (c.addr σ)
  | .run R => RunF W (vw σ) R.base R.stride R.lo R.hi
  | .ptr c offs => ∀ x, PtrSet rd (c.addr σ) offs x → W x
  | .ptrRun R offs => ∀ a, RunSet (vw σ) R.base R.stride R.lo R.hi a → ∀ x, PtrSet rd a offs x → W x
  | .sv c m => rd (c.addr σ) = some (m.valW (vw σ))
  | .env k c => σ (V.n k) = c.val σ
  | .sum k a b => σ (V.n k) = a.valW (vw σ) + b.valW (vw σ)
  | .src k c => rd (c.addr σ) = some (σ (V.n k))
  | .eq a b => a.valW (vw σ) = b.valW (vw σ)
  | .dq c R => ∀ w, rd (c.addr σ) = some w → ∀ x, RunSetB (vw σ) w R.base R.stride R.lo R.hi x → W x
  | .cd e => ∀ j a, nth e.arms j = some a → e.mx.valW (vw σ) = ofK (addressOfIndex j) → CdAOk rd W σ a
  | .lt a b => LtF (vw σ) a b
  | .sub c R => RunSet (vw σ) R.base R.stride R.lo R.hi (c.addr σ)
  | .subR Q R => ∀ x, RunSet (vw σ) Q.base Q.stride Q.lo Q.hi x → RunSet (vw σ) R.base R.stride R.lo R.hi x
  | .cond c => c.Holds σ
  | .wv c v => W (c.addr σ) ∧ ∀ k, v = k + 1 → rd (c.addr σ) = some (σ (V.n k))
  | .ex c => ∃ y, rep (c.valW (vw σ)) = some y
  | .imp c f => c.Holds σ → f.Holds

end

/-- **The state has the fact at the key `n`**: a write event, run, pointer fact, pointer run or stored word at serial
`n`; a value's monomial, sum or source at its own number (`n` unused); an equation, run at a word or guarantee
under a selector in its list (`n` unused). An order, residual or path fact is not in the state. -/
def CSt.HasAt (st : CSt) (n : ℕ) : HFact → Prop
  | .w c => getF st.sc n = some c
  | .run R => getF st.rs n = some R
  | .ptr c offs => getF st.pf n = some (c, offs)
  | .ptrRun R offs => getF st.pr n = some (R, offs)
  | .sv c m => getF st.sv n = some (c, m)
  | .env k c => getF st.env k = some c
  | .sum k a b => getF st.ad k = some (a, b)
  | .src k c => getF st.src k = some c
  | .eq a b => (a, b) ∈ st.eqs
  | .dq c R => (c, R) ∈ st.dq
  | .cd e => e ∈ st.cd
  | .lt .. | .sub .. | .subR .. | .cond _ | .wv .. | .ex _ | .imp .. => False

/-- **The state has the fact**, at some key. -/
def CSt.Has (st : CSt) (f : HFact) : Prop := ∃ n, st.HasAt n f

/-- The facts that are entries of the state. -/
def HFact.state : HFact → Bool
  | .lt .. | .sub .. | .subR .. | .cond _ | .wv .. | .ex _ | .imp .. => false
  | _ => true

/-- **The trie and key a fact takes** in the state at the key `n`, if one: two facts with the same slot overwrite each
other. -/
def HFact.slot (n : ℕ) : HFact → Option (ℕ × ℕ)
  | .w _ => some (0, n)
  | .run _ => some (1, n)
  | .ptr .. => some (2, n)
  | .ptrRun .. => some (3, n)
  | .sv .. => some (4, n)
  | .env k _ => some (5, k)
  | .sum k .. => some (6, k)
  | .src k _ => some (7, k)
  | _ => none

/-- The key a fact's trie is read at, below the tries' size. -/
def HFact.KeyOk (n : ℕ) : HFact → Prop
  | .env k _ | .sum k .. | .src k _ => k + 1 < 2 ^ Exec.indexDepth
  | _ => n + 1 < 2 ^ Exec.indexDepth

/-- **The state with the fact put at the key `n`.** -/
noncomputable def CSt.putAt (st : CSt) (n : ℕ) : HFact → CSt
  | .w c => { st with sc := setF c Exec.indexDepth st.sc n }
  | .run R => { st with rs := setF R Exec.indexDepth st.rs n }
  | .ptr c offs => { st with pf := setF (c, offs) Exec.indexDepth st.pf n }
  | .ptrRun R offs => { st with pr := setF (R, offs) Exec.indexDepth st.pr n }
  | .sv c m => { st with sv := setF (c, m) Exec.indexDepth st.sv n }
  | .env k c => { st with env := setF c Exec.indexDepth st.env k }
  | .sum k a b => { st with ad := setF (a, b) Exec.indexDepth st.ad k }
  | .src k c => { st with src := setF c Exec.indexDepth st.src k }
  | .eq a b => { st with eqs := (a, b) :: st.eqs }
  | .dq c R => { st with dq := (c, R) :: st.dq }
  | .cd e => { st with cd := e :: st.cd }
  | .lt .. | .sub .. | .subR .. | .cond _ | .wv .. | .ex _ | .imp .. => st

/-- The state with nothing, at the serials `n`, `nr`, `nc`, `nt`. -/
def CSt.blank (n nr nc nt : ℕ) : CSt := ⟨.nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, n, nr, nc, nt, [], [], []⟩

/-- **The state `st0` with the facts `l` put at their keys**, in order. -/
noncomputable def viewAt (st0 : CSt) (l : List (ℕ × HFact)) : CSt := l.foldl (fun st p ↦ st.putAt p.1 p.2) st0

/-- The facts at the keys `k, k + 1, …`. -/
def numFrom : ℕ → List HFact → List (ℕ × HFact)
  | _, [] => []
  | k, f :: fs => (k, f) :: numFrom (k + 1) fs

/-- **The state of a list of facts**, at the keys `0, 1, …`, over `st0`. -/
noncomputable def viewOf (st0 : CSt) (fs : List HFact) : CSt := viewAt st0 (numFrom 0 fs)

theorem viewAt_nil (st0 : CSt) : viewAt st0 [] = st0 := rfl

theorem viewAt_cons (st0 : CSt) (p : ℕ × HFact) (l : List (ℕ × HFact)) :
    viewAt st0 (p :: l) = viewAt (st0.putAt p.1 p.2) l := rfl

section

variable {rd : Reader} {W W' : K → Prop} {σ : Val}

theorem getF_setF_if {α : Type} {a : α} {t : Trie α} {n : ℕ} (h : n + 1 < 2 ^ Exec.indexDepth) (m : ℕ) :
    getF (setF a Exec.indexDepth t n) m = if m = n then some a else getF t m := by
  rw [Check.getF_eq, Check.setF_eq, Check.get_set_eq a _ t n m h, Check.getF_eq]

theorem getF_setF_or {α : Type} {a b : α} {t : Trie α} {n m : ℕ} (h : getF (setF a Exec.indexDepth t n) m = some b) :
    getF t m = some b ∨ b = a :=
  (Check.getF_setF h).elim (fun h ↦ .inr h.2) .inl

/-- **A fact holds in any larger written set.** -/
theorem HFact.Holds.mono (hw : ∀ x, W x → W' x) : ∀ {f : HFact}, f.Holds rd W σ → f.Holds rd W' σ
  | .w _, h => hw _ h
  | .run _, h => fun x hx ↦ hw _ (h x hx)
  | .ptr .., h => fun x hx ↦ hw _ (h x hx)
  | .ptrRun .., h => fun a ha x hx ↦ hw _ (h a ha x hx)
  | .sv .., h | .env .., h | .sum .., h | .src .., h | .eq .., h => h
  | .dq .., h => fun w hr x hx ↦ hw _ (h w hr x hx)
  | .cd e, h => fun j a ha hj ↦
      CdOk.mono hw (cd := [e]) (fun e' he' ↦ by rw [List.mem_singleton.mp he']; exact h) e List.mem_cons_self j a ha hj
  | .lt .., h | .sub .., h | .subR .., h | .cond _, h | .ex _, h => h
  | .wv .., h => ⟨hw _ h.1, h.2⟩
  | .imp .., h => fun hc ↦ HFact.Holds.mono hw (h hc)

/-- **A fact a valid state has holds.** -/
theorem StOk.factAt {st : CSt} (h : StOk rd W σ st) {n : ℕ} : ∀ {f : HFact}, st.HasAt n f → f.Holds rd W σ
  | .w c, hf => h.sc n c hf
  | .run R, hf => h.rs n R hf
  | .ptr c offs, hf => h.pf n (c, offs) hf
  | .ptrRun R offs, hf => h.pr n (R, offs) hf
  | .sv c m, hf => h.sv n (c, m) hf
  | .env k c, hf => h.env k c hf
  | .sum k a b, hf => h.ad k (a, b) hf
  | .src k c, hf => h.src k c hf
  | .eq a b, hf => h.eqs (a, b) hf
  | .dq c R, hf => h.dq (c, R) hf
  | .cd e, hf => h.cd e hf
  | .lt .., hf | .sub .., hf | .subR .., hf | .cond _, hf | .wv .., hf | .ex _, hf | .imp .., hf => hf.elim

theorem StOk.fact {st : CSt} (h : StOk rd W σ st) {f : HFact} (hf : st.Has f) : f.Holds rd W σ :=
  let ⟨_, hn⟩ := hf; h.factAt hn

/-- The order facts a list holds (`FOk`), one at a time. -/
theorem fOk_iff {F : List (CCell × CCell)} : FOk (vw σ) F ↔ ∀ p ∈ F, (HFact.lt p.1 p.2).Holds rd W σ := Iff.rfl

/-- **A valid state's every fact.** -/
theorem StOk.blank (n nr nc nt : ℕ) : StOk rd W σ (CSt.blank n nr nc nt) where
  env _ _ h := by change getF Trie.nil _ = _ at h; rw [getF_nil] at h; cases h
  sc _ _ h := by change getF Trie.nil _ = _ at h; rw [getF_nil] at h; cases h
  rs _ _ h := by change getF Trie.nil _ = _ at h; rw [getF_nil] at h; cases h
  ad _ _ h := by change getF Trie.nil _ = _ at h; rw [getF_nil] at h; cases h
  sv _ _ h := by change getF Trie.nil _ = _ at h; rw [getF_nil] at h; cases h
  src _ _ h := by change getF Trie.nil _ = _ at h; rw [getF_nil] at h; cases h
  pf _ _ h := by change getF Trie.nil _ = _ at h; rw [getF_nil] at h; cases h
  pr _ _ h := by change getF Trie.nil _ = _ at h; rw [getF_nil] at h; cases h
  cd _ h := by cases h
  eqs _ h := by cases h
  dq _ h := by cases h

/-- **Putting a fact that holds keeps the state valid.** -/
theorem StOk.putAt {st : CSt} (h : StOk rd W σ st) (n : ℕ) : ∀ {f : HFact}, f.Holds rd W σ → StOk rd W σ (st.putAt n f)
  | .w c, hf => ⟨h.env, fun n' c' hn ↦ by
      change getF (setF c Exec.indexDepth st.sc n) n' = some c' at hn
      rcases Check.getF_setF hn with ⟨-, rfl⟩ | hn
      exacts [hf, h.sc n' c' hn], h.rs, h.ad, h.sv, h.src, h.pf, h.pr, h.cd, h.eqs, h.dq⟩
  | .run R, hf => ⟨h.env, h.sc, fun n' R' hn ↦ by
      change getF (setF R Exec.indexDepth st.rs n) n' = some R' at hn
      rcases Check.getF_setF hn with ⟨-, rfl⟩ | hn
      exacts [hf, h.rs n' R' hn], h.ad, h.sv, h.src, h.pf, h.pr, h.cd, h.eqs, h.dq⟩
  | .ptr c offs, hf => ⟨h.env, h.sc, h.rs, h.ad, h.sv, h.src, fun n' p hn ↦ by
      change getF (setF (c, offs) Exec.indexDepth st.pf n) n' = some p at hn
      rcases Check.getF_setF hn with ⟨-, rfl⟩ | hn
      exacts [hf, h.pf n' p hn], h.pr, h.cd, h.eqs, h.dq⟩
  | .ptrRun R offs, hf => ⟨h.env, h.sc, h.rs, h.ad, h.sv, h.src, h.pf, fun n' p hn ↦ by
      change getF (setF (R, offs) Exec.indexDepth st.pr n) n' = some p at hn
      rcases Check.getF_setF hn with ⟨-, rfl⟩ | hn
      exacts [hf, h.pr n' p hn], h.cd, h.eqs, h.dq⟩
  | .sv c m, hf => ⟨h.env, h.sc, h.rs, h.ad, fun n' p hn ↦ by
      change getF (setF (c, m) Exec.indexDepth st.sv n) n' = some p at hn
      rcases Check.getF_setF hn with ⟨-, rfl⟩ | hn
      exacts [hf, h.sv n' p hn], h.src, h.pf, h.pr, h.cd, h.eqs, h.dq⟩
  | .env k c, hf => ⟨fun k' c' hk ↦ by
      change getF (setF c Exec.indexDepth st.env k) k' = some c' at hk
      rcases Check.getF_setF hk with ⟨rfl, rfl⟩ | hk
      exacts [hf, h.env k' c' hk], h.sc, h.rs, h.ad, h.sv, h.src, h.pf, h.pr, h.cd, h.eqs, h.dq⟩
  | .sum k a b, hf => ⟨h.env, h.sc, h.rs, fun k' p hk ↦ by
      change getF (setF (a, b) Exec.indexDepth st.ad k) k' = some p at hk
      rcases Check.getF_setF hk with ⟨rfl, rfl⟩ | hk
      exacts [hf, h.ad k' p hk], h.sv, h.src, h.pf, h.pr, h.cd, h.eqs, h.dq⟩
  | .src k c, hf => ⟨h.env, h.sc, h.rs, h.ad, h.sv, fun k' c' hk ↦ by
      change getF (setF c Exec.indexDepth st.src k) k' = some c' at hk
      rcases Check.getF_setF hk with ⟨rfl, rfl⟩ | hk
      exacts [hf, h.src k' c' hk], h.pf, h.pr, h.cd, h.eqs, h.dq⟩
  | .eq a b, hf => ⟨h.env, h.sc, h.rs, h.ad, h.sv, h.src, h.pf, h.pr, h.cd,
      fun p hp ↦ (List.mem_cons.mp hp).elim (fun e ↦ e ▸ hf) (h.eqs p), h.dq⟩
  | .dq c R, hf => ⟨h.env, h.sc, h.rs, h.ad, h.sv, h.src, h.pf, h.pr, h.cd, h.eqs,
      fun p hp ↦ (List.mem_cons.mp hp).elim (fun e ↦ e ▸ hf) (h.dq p)⟩
  | .cd e, hf => ⟨h.env, h.sc, h.rs, h.ad, h.sv, h.src, h.pf, h.pr,
      fun e' he ↦ (List.mem_cons.mp he).elim (fun h' ↦ h' ▸ hf) (h.cd e'), h.eqs, h.dq⟩
  | .lt .., _ | .sub .., _ | .subR .., _ | .cond _, _ | .wv .., _ | .ex _, _ | .imp .., _ => h

/-- **The state of facts that hold is valid.** -/
theorem StOk.viewAt : ∀ {l : List (ℕ × HFact)} {st0 : CSt}, StOk rd W σ st0 → (∀ p ∈ l, p.2.Holds rd W σ) →
    StOk rd W σ (viewAt st0 l)
  | [], _, h, _ => h
  | p :: l, _, h, hl => by
    rw [viewAt_cons]
    exact StOk.viewAt (h.putAt p.1 (hl p List.mem_cons_self)) fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)

theorem mem_numFrom : ∀ {k : ℕ} {fs : List HFact} {p : ℕ × HFact}, p ∈ numFrom k fs → p.2 ∈ fs
  | _, [], _, h => by simp [numFrom] at h
  | k, f :: fs, p, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_numFrom h)

theorem StOk.viewOf {st0 : CSt} (h : StOk rd W σ st0) {fs : List HFact} (hf : ∀ f ∈ fs, f.Holds rd W σ) :
    StOk rd W σ (viewOf st0 fs) :=
  h.viewAt fun p hp ↦ hf p.2 (mem_numFrom hp)

/-- The state has nothing it was not given. -/
theorem putAt_hasAt {st : CSt} {n m : ℕ} {f f' : HFact} (h : (st.putAt n f).HasAt m f') : st.HasAt m f' ∨ f' = f := by
  cases f <;> cases f' <;> dsimp only [CSt.putAt, CSt.HasAt] at h <;> first
    | exact .inl h
    | (rcases Check.getF_setF h with ⟨e1, e2⟩ | h
       · right; cases e2; first | rfl | (cases e1; rfl)
       · exact .inl h)
    | (rcases List.mem_cons.mp h with e | h
       · right; cases e; rfl
       · exact .inl h)

/-- **The view has only its base's facts and those put.** -/
theorem viewAt_hasAt : ∀ {l : List (ℕ × HFact)} {st0 : CSt} {m : ℕ} {f : HFact}, (viewAt st0 l).HasAt m f →
    st0.HasAt m f ∨ ∃ n, (n, f) ∈ l
  | [], _, _, _, h => .inl h
  | p :: l, st0, m, f, h => by
    rw [viewAt_cons] at h
    rcases viewAt_hasAt h with h | ⟨n, hn⟩
    · rcases putAt_hasAt h with h | rfl
      · exact .inl h
      · exact .inr ⟨p.1, List.mem_cons_self⟩
    · exact .inr ⟨n, List.mem_cons_of_mem _ hn⟩

/-- **A fact put is had**, at its key. -/
theorem hasAt_putAt_self {st : CSt} {n : ℕ} {f : HFact} (hs : f.state = true) (hk : f.KeyOk n) :
    (st.putAt n f).HasAt n f := by
  cases f <;> dsimp only [CSt.putAt, CSt.HasAt, HFact.KeyOk] at hk ⊢ <;>
    first
    | exact List.mem_cons_self
    | (rw [getF_setF_if hk]; simp)
    | exact absurd hs (by simp [HFact.state])

/-- **A fact had stays** when another is put, unless the other takes its slot. -/
theorem hasAt_putAt_keep {st : CSt} {m n : ℕ} {f f' : HFact} (h : st.HasAt m f) (hk : f'.KeyOk n)
    (hc : f'.slot n = f.slot m → f' = f) : (st.putAt n f').HasAt m f := by
  cases f' <;> cases f <;> dsimp only [CSt.putAt, CSt.HasAt, HFact.KeyOk] at h hk ⊢ <;> first
    | exact h
    | exact List.mem_cons_of_mem _ h
    | (rw [getF_setF_if hk]
       split_ifs with he
       · subst he; cases hc rfl; rfl
       · exact h)

/-- **A fact had stays in the view**, unless a fact put takes its slot. -/
theorem viewAt_keep : ∀ {l : List (ℕ × HFact)} {st0 : CSt} {n : ℕ} {f : HFact}, st0.HasAt n f →
    (∀ q ∈ l, q.2.KeyOk q.1) → (∀ q ∈ l, q.2.slot q.1 = f.slot n → q.2 = f) → (viewAt st0 l).HasAt n f
  | [], _, _, _, h, _, _ => h
  | p :: l, _, _, _, h, hk, hc => by
    rw [viewAt_cons]
    exact viewAt_keep (hasAt_putAt_keep h (hk p List.mem_cons_self) (hc p List.mem_cons_self))
      (fun q hq ↦ hk q (List.mem_cons_of_mem _ hq)) fun q hq ↦ hc q (List.mem_cons_of_mem _ hq)

/-- **The view has each fact put at its key**, unless another fact takes its slot. -/
theorem hasAt_viewAt : ∀ {l : List (ℕ × HFact)} {st0 : CSt} {n : ℕ} {f : HFact}, (n, f) ∈ l → f.state = true →
    (∀ q ∈ l, q.2.KeyOk q.1) → (∀ q ∈ l, q.2.slot q.1 = f.slot n → q.2 = f) → (viewAt st0 l).HasAt n f
  | [], _, _, _, h, _, _, _ => by cases h
  | p :: l, _, _, _, hm, hs, hk, hc => by
    rw [viewAt_cons]
    have hk' := fun q hq ↦ hk q (List.mem_cons_of_mem _ hq)
    have hc' := fun q hq ↦ hc q (List.mem_cons_of_mem _ hq)
    rcases List.mem_cons.mp hm with rfl | hm
    · exact viewAt_keep (hasAt_putAt_self hs (hk _ List.mem_cons_self)) hk' hc'
    · exact hasAt_viewAt hm hs hk' hc'

end

end

end LeanVM.Guest.CoreMode
