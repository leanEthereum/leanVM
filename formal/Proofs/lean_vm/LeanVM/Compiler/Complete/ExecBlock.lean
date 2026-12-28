/-
  LeanVM.Compiler.Complete.ExecBlock

  One instance's tracked walk along its placed body, by blocks: what a placed statement's and a
  placed block's tracked run gives (`IW.TS`, `IW.TL`), and the empty block and a statement then a
  block.
-/

module

public import LeanVM.Compiler.Complete.ExecBufs
public import LeanVM.Compiler.Complete.ExecInv

/-!
# The tracked walk by blocks

The twin of `Run.lean`'s `SRuns`/`LRuns` with the executor's track: a placed statement (block)
the check accepts (`chkS`, `chkL`) whose instructions have their meaning on the honest memory
(`cplS`, `cplL`) runs tracked (`TOut`) from a track holding the walk's state (`IW.At`: `WInv`, the
bump pointer past the `HeapBuf`s fired and the callees run, a reservation after any callee) to one
holding it after. The `HeapBuf` hints the path fires from here pair with the path's `HeapBuf`
atoms (`PairsL`, from `bufs_pair`) and none fires after a reservation (`Fpost`, the hints after
the piece, empty once a callee frame is reserved).
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec

@[expose] public section

namespace IW

variable (X : IW)

/-- The callees whose subtrees the bump pointer passes: a loop helper's last callee (its closing
call, at the next frame) reserves nothing. -/
def kidsB : List Tree := if X.W.core.loop X.f then X.kids.dropLast else X.kids

/-- The bump pointer past the first `nb` `HeapBuf`s and the subtrees of the first `nc` callees. -/
def nxtOf (nb nc : ℕ) : ℕ :=
  X.I.cur + (X.bufs.take nb).sum + ((X.kidsB.take nc).map (Tree.total X.W.fsB)).sum

/-- The path from the core block `cs` on, the events entered before it `en`, the events after the
block `K`. -/
def PathK (en : List Ev) (cs : List Stmt) (K : List Ev) : Prop :=
  match walk X.σ cs with
  | .fall E => en ++ E ++ K = X.es
  | .ret E vs => en ++ E = X.es ∧ vs = X.vs
  | .stuck => False

/-- The `HeapBuf` hints `F` the path fires from the `nb`-th on pair with its `HeapBuf` atoms
(`bufForB`, a folded size one the body makes `g^k`, `constPow`). -/
def PairsL (nb : ℕ) (F : List RHint) : Prop :=
  ∀ k rh, F[k]? = some rh → ∃ ch, (bufHints X.es)[nb + k]? = some ch ∧
    bufForB X.pf.locs (constPow X.tf.core.body) ch rh = true

/-- **The walk's state**: `WInv` at the bump pointer past `nb` `HeapBuf`s and `nc` callees, the
calls done `nc`, a callee frame reserved once the bump pointer passed a callee (a loop helper's
closing call reserves nothing); a loop helper past all its calls went on only from an untaken
closing call. -/
structure At (en : List Ev) (nb nc : ℕ) (st : MSt) (a : Track) : Prop where
  inv : X.WInv en nb (X.nxtOf nb nc) st a
  calls : (calls en).length = nc
  res : 0 < (X.kidsB.take nc).length → st.res = true
  lastU : X.W.core.loop X.f = true → nc = (Core.Memory.calls X.es).length →
    ∀ c ∈ (Core.Memory.calls X.es).getLast?, c.taken = false

/-- **The atoms up to a control statement passed** (`drain`), no core hint queued after them: the
walk's invariant carries to them, on the same track. -/
def DrainStmt : Prop :=
  ∀ (X : IW), X.Ok → ∀ (cs cs1 : List Stmt) (st st1 : MSt), drain X.cx st cs = some (st1, cs1) →
    st1.hq = [] → ∀ (en : List Ev) (nb nxt : ℕ) (a : Track), X.WInv en nb nxt st a →
      en ++ (IW.leadAtoms cs).map .atom <+: X.es →
      ∃ as : List Atom, cs = as.map .atom ++ cs1 ∧ X.WInv (en ++ as.map .atom) nb nxt st1 a

/-- The kids the path's calls from the `nc`-th on take, of the callees' counts `ck`. -/
def ksOf (ck : List (Opcode → ℕ)) (nc : ℕ) : List Kid := (X.I.kidFps.zip ck).drop nc

/-- **The walk after a piece**: the state at the check's state `st'`, the core block after it
`cs'`, `nb1` `HeapBuf` hints fired, the track grown from the instance's entry, `Q` of the calls
done. -/
def Mid (st' : MSt) (cs' : List Stmt) (K : List Ev) (nb1 : ℕ) (Q : ℕ → Prop) (a' : Track) :
    Prop :=
  ∃ en' nc', X.At en' nb1 nc' st' a' ∧ X.PathK en' cs' K ∧ Q nc'

/-- A piece's taken jumps land within the program and the cells. -/
def KJOk (kj : List Kid → E → E → Prop) : Prop :=
  ∀ ks d f, kj ks d f → ∃ pc' fp', g ^ pc' = d.limb 0 ∧ g ^ fp' = f.limb 0 ∧ pc' < X.C.ops.size ∧
    fp' < maxCells

/-- The jump-table reads among a block's last `ex` statements (an arm's exit) read a selector in
the table. -/
def SelExit (ps : List PStmt) (ex : ℕ) : Prop :=
  ∀ h x first dst (ps' : List PStmt) k, ps.drop k = .op h (.slot x first dst) :: ps' → ps'.length < ex →
    X.SelIn x first

/-- The selectors on the path through the core block `cs` are among the values the path reads. -/
def SelsK (cs : List Stmt) : Prop := ∀ v ∈ pathSels X.σ cs, v ∈ X.reads

/-- **A placed statement runs tracked**: from a track holding the walk's state, its instructions
having their meaning on the honest memory, a tracked segment leaving it with the state after it
(`mid`) held (past its last instruction, or by an arm's exit), or (by the frame's return or
`main`'s end) the instance's run done (`fin`). -/
def TSTo (mid : MSt → List Stmt → List Ev → ℕ → (ℕ → Prop) → Track → Prop) (ck : List (Opcode → ℕ))
    (fin : Track → Prop) (kret khalt : Prop) (s : PStmt) : Prop :=
  ∀ (pos : ℕ) (exit : Bool) (cs csk csk' : List Stmt) (st st' : MSt)
    (next : List Stmt → List Kid → Prop) (kj : List Kid → E → E → Prop)
    (en : List Ev) (nb nc : ℕ) (a : Track) (K : List Ev) (Fpost : List RHint),
    CodeAt (blockOps X.pf.fn.body 0) pos (stmtOps s pos) →
    chkS X.cx s pos exit csk st = some (st', csk') →
    cplS X.prog X.Γ (addressOfIndex X.fp) X.σ s cs pos (X.ksOf ck nc) next kj kret khalt →
    X.KJOk kj →
    (∃ as : List Atom, cs = as.map .atom ++ csk) →
    X.At en nb nc st a → X.PathK en csk K →
    X.PairsL nb (pbS X.cx X.σ s csk pos ++ Fpost) →
    nb + (pbS X.cx X.σ s csk pos).length + Fpost.length = X.bufs.length →
    ((opsS X.σ s csk).2.2 = true → st'.res = true → Fpost = []) →
    ((opsS X.σ s csk).2.2 = false → Fpost = []) →
    (exit = true → (∃ h o, s = .op h o) → st'.hq = []) →
    (exit = true → ∀ h x first dst, s = .op h (.slot x first dst) → X.SelIn x first) → X.SelsK csk →
    X.TOut (X.pc0 + pos) a (pos + stmtSize s)
      (fun a' => (opsS X.σ s csk).2.2 = true ∧ (∃ as : List Atom, (opsS X.σ s cs).2.1 = as.map .atom ++ csk') ∧
        mid st' csk' K (nb + (pbS X.cx X.σ s csk pos).length)
          (fun nc' => next (opsS X.σ s cs).2.1 (X.ksOf ck nc')) a')
      (fun d f a' => (opsS X.σ s csk).2.2 = true ∧ mid st' csk' K (nb + (pbS X.cx X.σ s csk pos).length)
          (fun nc' => kj (X.ksOf ck nc') d f) a')
      (fun a' => kret ∧ fin a') (fun a' => khalt ∧ fin a')

/-- **A placed statement runs tracked**, the walk's state held after it. -/
def TS (ck : List (Opcode → ℕ)) (fin : Track → Prop) (kret khalt : Prop) (s : PStmt) : Prop :=
  X.TSTo X.Mid ck fin kret khalt s

/-- A placed block runs tracked, `mid` held after it. -/
def TLTo (mid : MSt → List Stmt → List Ev → ℕ → (ℕ → Prop) → Track → Prop) (ck : List (Opcode → ℕ))
    (fin : Track → Prop) (kret khalt : Prop) (ps : List PStmt) : Prop :=
  ∀ (pos ex : ℕ) (cs csk : List Stmt) (st st' : MSt)
    (next : List Kid → Prop) (kj : List Kid → E → E → Prop)
    (en : List Ev) (nb nc : ℕ) (a : Track) (K : List Ev) (Fpost : List RHint),
    CodeAt (blockOps X.pf.fn.body 0) pos (blockOps ps pos) →
    chkL X.cx ps pos ex csk st = some st' →
    cplL X.prog X.Γ (addressOfIndex X.fp) X.σ ps cs pos (X.ksOf ck nc) next kj kret khalt →
    X.KJOk kj →
    (∃ as : List Atom, cs = as.map .atom ++ csk) →
    X.At en nb nc st a → X.PathK en csk K →
    X.PairsL nb (pbL X.cx X.σ ps csk pos ++ Fpost) →
    nb + (pbL X.cx X.σ ps csk pos).length + Fpost.length = X.bufs.length →
    ((opsL X.σ ps csk).2 = true → st'.res = true → Fpost = []) →
    ((opsL X.σ ps csk).2 = false → Fpost = []) →
    ((opsL X.σ ps csk).2 = true → X.SelExit ps ex) → X.SelsK csk →
    X.TOut (X.pc0 + pos) a (pos + blockSize ps)
      (fun a' => (opsL X.σ ps csk).2 = true ∧ mid st' [] K (nb + (pbL X.cx X.σ ps csk pos).length)
          (fun nc' => next (X.ksOf ck nc')) a')
      (fun d f a' => (opsL X.σ ps csk).2 = true ∧ mid st' [] K (nb + (pbL X.cx X.σ ps csk pos).length)
          (fun nc' => kj (X.ksOf ck nc') d f) a')
      (fun a' => kret ∧ fin a') (fun a' => khalt ∧ fin a')

/-- **A placed block runs tracked**, the walk's state held after it. -/
def TL (ck : List (Opcode → ℕ)) (fin : Track → Prop) (kret khalt : Prop) (ps : List PStmt) : Prop :=
  X.TLTo X.Mid ck fin kret khalt ps

/-! ## Pieces after one another -/

variable {X}

/-- No callee frame reserved: the bump pointer passed no callee. -/
theorem At.take_nil {en : List Ev} {nb nc : ℕ} {st : MSt} {a : Track} (hA : X.At en nb nc st a)
    (hr : st.res = true → False) : X.kidsB.take nc = [] := by
  by_contra hn
  exact hr (hA.res (List.length_pos_of_ne_nil hn))

theorem nxtOf_nil {nc : ℕ} (h : X.kidsB.take nc = []) (nb : ℕ) :
    X.nxtOf nb nc = X.I.cur + (X.bufs.take nb).sum := by
  simp [nxtOf, h]

theorem grows_trans {a b c : Track} (h : LeanVM.Compiler.Grows a b) (h' : LeanVM.Compiler.Grows b c) :
    LeanVM.Compiler.Grows a c := fun x hx => h' x (h x hx)

theorem grows_refl (a : Track) : LeanVM.Compiler.Grows a a := fun _ h => h

/-- No instruction: the end. -/
theorem TOut.refl {e : ℕ} {a : Track} {next : Track → Prop} {kj : E → E → Track → Prop}
    {kret khalt : Track → Prop} (h : next a) : X.TOut (X.pc0 + e) a e next kj kret khalt :=
  ⟨0, X.pc0 + e, X.fp, a, .refl, grows_refl a, Or.inl ⟨rfl, rfl, h⟩⟩

/-- **One piece, then another from where it ends**; a jump out of the first is one of both. -/
theorem TOut.bind {pc e1 e2 : ℕ} {a : Track} {N1 N : Track → Prop} {kj1 kj : E → E → Track → Prop}
    {kr kh : Track → Prop} (h1 : X.TOut pc a e1 N1 kj1 kr kh)
    (h2 : ∀ a1, N1 a1 → X.TOut (X.pc0 + e1) a1 e2 N kj kr kh) (hj : ∀ d f a1, kj1 d f a1 → kj d f a1) :
    X.TOut pc a e2 N kj kr kh := by
  obtain ⟨n, pc', fp', a', hs, hg, hx⟩ := h1
  rcases hx with ⟨rfl, rfl, hn⟩ | ⟨d, f, e1', e2', hk⟩ | ⟨hr, hk⟩ | ⟨hf, hk⟩
  · obtain ⟨m, pc'', fp'', a'', hs2, hg2, hx2⟩ := h2 a' hn
    exact ⟨n + m, pc'', fp'', a'', hs.trans hs2, grows_trans hg hg2, hx2⟩
  · exact ⟨n, pc', fp', a', hs, hg, Or.inr (Or.inl ⟨d, f, e1', e2', hj d f a' hk⟩)⟩
  · exact ⟨n, pc', fp', a', hs, hg, Or.inr (Or.inr (Or.inl ⟨hr, hk⟩))⟩
  · exact ⟨n, pc', fp', a', hs, hg, Or.inr (Or.inr (Or.inr ⟨hf, hk⟩))⟩

/-- Weaker exits. -/
theorem TOut.mono {pc e : ℕ} {a : Track} {N N' : Track → Prop} {kj kj' : E → E → Track → Prop}
    {kr kr' kh kh' : Track → Prop} (h : X.TOut pc a e N kj kr kh) (hN : ∀ a, N a → N' a)
    (hj : ∀ d f a, kj d f a → kj' d f a) (hr : ∀ a, kr a → kr' a) (hh : ∀ a, kh a → kh' a) :
    X.TOut pc a e N' kj' kr' kh' := by
  obtain ⟨n, pc', fp', a', hs, hg, hx⟩ := h
  refine ⟨n, pc', fp', a', hs, hg, ?_⟩
  rcases hx with ⟨h1, h2, hk⟩ | ⟨d, f, e1', e2', hk⟩ | ⟨h1, hk⟩ | ⟨h1, hk⟩
  · exact Or.inl ⟨h1, h2, hN _ hk⟩
  · exact Or.inr (Or.inl ⟨d, f, e1', e2', hj _ _ _ hk⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, hr _ hk⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, hh _ hk⟩))

/-- A piece that never falls through leaves wherever its end is. -/
theorem TOut.noFall {pc e e' : ℕ} {a : Track} {N N' : Track → Prop} {kj : E → E → Track → Prop}
    {kr kh : Track → Prop} (h : X.TOut pc a e N kj kr kh) (hn : ∀ a, N a → False) :
    X.TOut pc a e' N' kj kr kh := by
  obtain ⟨n, pc', fp', a', hs, hg, hx⟩ := h
  refine ⟨n, pc', fp', a', hs, hg, ?_⟩
  rcases hx with ⟨-, -, hk⟩ | hx
  · exact (hn _ hk).elim
  · exact Or.inr hx

theorem TOut.cast_e {pc e e' : ℕ} {a : Track} {N : Track → Prop} {kj : E → E → Track → Prop}
    {kr kh : Track → Prop} (h : X.TOut pc a e N kj kr kh) (he : e = e') : X.TOut pc a e' N kj kr kh :=
  he ▸ h

theorem PairsL.drop {nb : ℕ} {A B : List RHint} (h : X.PairsL nb (A ++ B)) : X.PairsL (nb + A.length) B := by
  intro k rh hk
  obtain ⟨ch, h1, h2⟩ := h (A.length + k) rh (by rw [List.getElem?_append_right (by omega)]; simpa using hk)
  exact ⟨ch, by rw [← h1]; congr 1; omega, h2⟩

theorem PairsL.take {nb : ℕ} {A B : List RHint} (h : X.PairsL nb (A ++ B)) : X.PairsL nb A := by
  intro k rh hk
  exact h k rh (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]; exact hk)

/-- The function's entry state has empty `HeapBuf` queues. -/
theorem entryS_queues (tf : TracedFn) : (entryS tf).bq = [] ∧ (entryS tf).cq = [] := by
  have h1 := qeq_addRun ({} : MSt) 0 2
  unfold entryS
  split
  · exact ⟨h1.1, h1.2.1⟩
  · have h2 := h1.trans (qeq_addRun _ 2 tf.core.params.length)
    split
    · have h3 := h2.trans (qeq_add _ (2 + tf.core.params.length))
      exact ⟨h3.1, h3.2.1⟩
    · exact ⟨h2.1, h2.2.1⟩

/-- **The `HeapBuf` hints of the body pair with the path's `HeapBuf` atoms** (`bufs_pair` from the
entry state), the start of the body's tracked walk. -/
theorem pairsL_body (hX : X.Ok) {st' : MSt}
    (h : chkL X.cx X.pf.fn.body 0 0 X.tf.core.body (entryS X.tf) = some st') :
    X.PairsL 0 (pbL X.cx X.σ X.pf.fn.body X.tf.core.body 0) := by
  obtain ⟨-, hf⟩ := bufs_pair h hX.walk (entryS_queues X.tf).1 (entryS_queues X.tf).2
  intro k rh hk
  obtain ⟨hk1, hk2⟩ := List.getElem?_eq_some_iff.mp hk
  have hk1' : k < (bufHints X.es).length := hf.length_eq ▸ hk1
  refine ⟨(bufHints X.es)[k], by simp [hk1'], ?_⟩
  have := (List.forall₂_iff_get.mp hf).2 k hk1 hk1'
  rw [List.get_eq_getElem, List.get_eq_getElem, hk2] at this
  exact this

theorem PathK.ns {en : List Ev} {cs : List Stmt} {K : List Ev} (h : X.PathK en cs K) : NS (walk X.σ cs) := by
  unfold PathK at h
  split at h
  · next hw => rw [hw]; trivial
  · next hw => rw [hw]; trivial
  · exact h.elim

theorem calls_atomsEv (en : List Ev) (as : List Atom) : calls (en ++ as.map .atom) = calls en := by
  simp [calls, List.filterMap_append, Ev.call?]

variable (X)

theorem tl_nil (hX : X.Ok) (hD : DrainStmt) (ck : List (Opcode → ℕ)) (fin : Track → Prop) (kret khalt : Prop) :
    X.TL ck fin kret khalt [] := by
  intro pos ex cs csk st st' next kj en nb nc a K Fpost hat hc hcpl hkb hcur hA hp hpr hlen hF1 hF2 hsl _
  simp only [chkL] at hc
  split at hc
  · next st1 h1 =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hc
    obtain ⟨hq1, hst⟩ := hc
    subst hst
    obtain ⟨as, rfl, hb⟩ := drain_bq h1
    have hw : walk X.σ (as.map Stmt.atom ++ []) = .fall (atomsEv as) := by
      rw [walk_atoms, walk]; simp [Out.pre]
    have hP : en ++ atomsEv as ++ K = X.es := by
      have := hp; unfold PathK at this; rw [hw] at this; exact this
    obtain ⟨as', he, hI⟩ := hD X hX _ [] st st1 h1 (List.isEmpty_iff.mp hq1) en nb _ a hA.inv
      (by rw [leadAtoms_append]; simp only [leadAtoms, List.append_nil]; exact ⟨K, hP⟩)
    have eas : as' = as := List.map_injective_iff.mpr (fun _ _ h => Stmt.atom.inj h) (by simpa using he.symm)
    subst eas
    simp only [cplL] at hcpl
    refine (TOut.refl (X := X) (e := pos) ⟨rfl, en ++ as'.map .atom, nc, ⟨hI, ?_, ?_, hA.lastU⟩, ?_, hcpl⟩).cast_e
      (by simp [blockSize])
    · rw [calls_atomsEv]; exact hA.calls
    · exact fun h => hb.2 (hA.res h) |>.2
    · unfold PathK; rw [walk]; simpa using hP
  · cases hc

theorem finish_hq {cx : MCx} {st st' : MSt} (h : finish cx st = some st') : st'.hq = st.hq := by
  unfold finish at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · obtain ⟨-, rfl⟩ := need_some h; rfl
  · obtain ⟨-, rfl⟩ := need_some h; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl

theorem opIn_hq {cx : MCx} {cur : Option Atom} {st st' : MSt} : ∀ {o : LOp}, opIn cx cur st o = some st' →
    st'.hq = st.hq
  | .mulNextFrame .., h => by obtain ⟨-, rfl⟩ := need_some h; rfl
  | .setNextFrame .., h => by simp only [opIn, Option.some.injEq] at h; subst h; rfl
  | .set o k, h => by
      simp only [opIn] at h
      split at h <;> (simp only [Option.some.injEq] at h; subst h; rfl)
  | .xor .., h => by obtain ⟨-, rfl⟩ := need_some h; rfl
  | .mul .., h => by obtain ⟨-, rfl⟩ := need_some h; rfl
  | .deref o1 o2 o3 mode, h => by
      simp only [opIn] at h
      split at h
      · cases h
      · split at h
        · split at h
          · simp only [Option.some.injEq] at h; subst h; rfl
          · split at h
            · simp only [Option.some.injEq] at h; subst h; rfl
            · split at h
              · simp only [Option.some.injEq] at h; subst h; rfl
              · simp only [Option.some.injEq] at h; subst h; rfl
        · simp only [Option.some.injEq] at h; subst h; rfl
  | .jump .., h => by obtain ⟨-, rfl⟩ := need_some h; rfl
  | .slot .., h => by obtain ⟨-, rfl⟩ := need_some h; rfl
  | .keccak .., h => by
      obtain ⟨-, rfl⟩ := need_some h
      exact (qeq_foldl_hq _ _ _)
  where
    qeq_foldl_hq (b : ℕ) : ∀ (l : List ℕ) (st : MSt), (l.foldl (fun st k => st.add (b + k)) st).hq = st.hq
      | [], _ => rfl
      | _ :: l, st => qeq_foldl_hq b l _

theorem shorter_iff {α : Type} : ∀ (l : List α) (n : ℕ), shorter l n = true ↔ l.length < n
  | _, 0 => by simp [shorter]
  | [], _ + 1 => by simp [shorter]
  | _ :: l, n + 1 => by simp [shorter, shorter_iff l n]

/-- The arm's exit instructions at a block's end leave no core hint queued before them. -/
theorem chkL_exits_hq {cx : MCx} : ∀ (ss : List PStmt) (pos ex : ℕ) (st st' : MSt), ss.length < ex →
    chkL cx ss pos ex [] st = some st' → st.hq = []
  | [], pos, ex, st, st', _, h => by
      simp only [chkL, drain] at h
      cases hf : finish cx st with
      | none => simp [hf] at h
      | some st1 =>
          simp only [hf, Option.map_some, Option.ite_none_right_eq_some, Option.some.injEq] at h
          rw [← finish_hq hf]
          simpa using h.1
  | s :: ss, pos, ex, st, st', hl, h => by
      simp only [chkL] at h
      have hsh : shorter ss ex = true := (shorter_iff ss ex).mpr (by simp at hl; omega)
      split at h
      · next st1 cs1 h1 =>
        cases s with
        | op hh o =>
            simp only [chkS, hsh, ↓reduceIte] at h1
            obtain ⟨-, h1⟩ := ite_none h1
            simp only [drain] at h1
            cases hf : finish cx st with
            | none => simp [hf] at h1
            | some st2 =>
                simp only [hf, Option.map_some, Option.map_eq_some_iff, Prod.mk.injEq] at h1
                obtain ⟨st3, h3, rfl, rfl⟩ := h1
                have := chkL_exits_hq ss _ ex _ st' (by simp at hl; omega) h
                rw [← finish_hq hf, ← opIn_hq h3, this]
        | call hh c =>
            simp only [chkS] at h1
            obtain ⟨-, h1⟩ := ite_none h1
            split at h1
            · cases h1
            · cases hf : finish cx st <;> simp [drain, hf] at h1
        | _ =>
            simp only [chkS] at h1
            cases hf : finish cx st <;> simp [drain, hf] at h1
      · cases h

/-- The statements among an arm's exit instructions checked against no core statement are
instructions. -/
theorem chkL_exit_ops {cx : MCx} : ∀ (ss : List PStmt) (pos ex : ℕ) (st st' : MSt), ss.length < ex →
    chkL cx ss pos ex [] st = some st' → ∀ s ∈ ss, ∃ h o, s = .op h o
  | [], _, _, _, _, _, _ => fun _ h => nomatch h
  | s :: ss, pos, ex, st, st', hl, h => by
      simp only [chkL] at h
      have hsh : shorter ss ex = true := (shorter_iff ss ex).mpr (by simp at hl; omega)
      split at h
      · next st1 cs1 h1 =>
        cases s with
        | op hh o =>
            simp only [chkS, hsh, ↓reduceIte] at h1
            obtain ⟨-, h1⟩ := ite_none h1
            split at h1
            · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h1
              obtain ⟨-, -, -, rfl⟩ := h1
              intro s' hs'
              rcases List.mem_cons.mp hs' with rfl | hs'
              · exact ⟨hh, o, rfl⟩
              · exact chkL_exit_ops ss _ ex _ st' (by simp at hl; omega) h s' hs'
            · cases h1
        | call hh c =>
            simp only [chkS] at h1
            obtain ⟨-, h1⟩ := ite_none h1
            split at h1
            · cases h1
            · cases hf : finish cx st <;> simp [drain, hf] at h1
        | _ =>
            simp only [chkS] at h1
            cases hf : finish cx st <;> simp [drain, hf] at h1
      · cases h

/-- A block of instructions falls through. -/
theorem opsL_ops (σ : Val) : ∀ (ss : List PStmt) (cs : List Stmt), (∀ s ∈ ss, ∃ h o, s = .op h o) →
    (opsL σ ss cs).2 = true
  | [], _, _ => by simp [opsL]
  | s :: ss, cs, h => by
      obtain ⟨hh, o, rfl⟩ := h s (by simp)
      simp only [opsL, opsS, ↓reduceIte]
      exact opsL_ops σ ss cs (fun s hs => h s (by simp [hs]))

/-- The instance with the slots `t` written. -/
abbrev withTab (t : ℕ → Prop) : IW := { X with tab := t }

variable {X} in
/-- The walk's state with fewer slots known written. -/
theorem Mid.weaken {t : ℕ → Prop} (ht : ∀ s, t s → X.tab s) {st : MSt} {cs : List Stmt} {K : List Ev} {nb1 : ℕ}
    {Q : ℕ → Prop} {a : Track} (h : X.Mid st cs K nb1 Q a) : (X.withTab t).Mid st cs K nb1 Q a := by
  obtain ⟨en, nc, ⟨hI, h2, h3, h4⟩, hp, hq⟩ := h
  exact ⟨en, nc, ⟨⟨hI.minv, hI.names, hI.written, hI.next, hI.cur, hI.bufs, hI.hq,
    fun s hs h => hI.tables s hs (ht s h), hI.pfx, hI.last⟩, h2, h3, h4⟩, hp, hq⟩

/-- **A statement, then a block**: past the statement the slots `t` are written, past the block at least `u`. -/
theorem tl_consTo (hD : DrainStmt) {ck : List (Opcode → ℕ)} {fin : Track → Prop} {kret khalt : Prop}
    {s : PStmt} {ss : List PStmt} {t u : ℕ → Prop} (hX' : (X.withTab t).Ok) (ht : ∀ s, X.tab s → t s)
    (hu : ∀ s, u s → t s)
    (hs : X.TSTo (X.withTab t).Mid ck fin kret khalt s)
    (hss : (X.withTab t).TLTo (X.withTab u).Mid ck fin kret khalt ss) :
    X.TLTo (X.withTab u).Mid ck fin kret khalt (s :: ss) := by
  intro pos ex cs csk st st' next kj en nb nc a K Fpost hat hc hcpl hkb hcur hA hp hpr hlen hF1 hF2 hsl hsk
  simp only [chkL] at hc
  split at hc
  swap
  · cases hc
  next st1 csk1 h1 =>
  simp only [blockOps, codeAt_append, stmtOps_length] at hat
  simp only [cplL] at hcpl
  have hsl1 : shorter ss ex = true → ∀ h x first dst, s = .op h (.slot x first dst) → X.SelIn x first := by
    intro hsh h x first dst hs
    subst hs
    have hc1 : csk1 = [] := by
      simp only [chkS, hsh, ↓reduceIte] at h1
      obtain ⟨-, h1⟩ := ite_none h1
      split at h1
      · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h1
        obtain ⟨-, -, -, e⟩ := h1
        exact e.symm
      · cases h1
    subst hc1
    have hf : (opsL X.σ (.op h (.slot x first dst) :: ss) csk).2 = true := by
      simp only [opsL, opsS, ↓reduceIte]
      exact opsL_ops X.σ ss _ (chkL_exit_ops ss _ ex st1 st' ((shorter_iff ss ex).mp hsh) hc)
    exact hsl hf h x first dst ss 0 rfl ((shorter_iff ss ex).mp hsh)
  have hkb1 : X.KJOk (if ss.isEmpty then kj else fun _ _ _ => False) := by
    split
    · exact hkb
    · intro _ _ _ h; exact h.elim
  obtain ⟨hlf, hlr⟩ := look_stmt s pos _ csk st st1 csk1 h1 hp.ns
  -- the arm's exit: the block ends at the state the check reaches from `st1`
  have hkj : ∀ nb1 d f a1, (X.withTab t).Mid st1 csk1 K nb1
      (fun nc' => (if ss.isEmpty then kj else fun _ _ _ => False) (X.ksOf ck nc') d f) a1 →
      (X.withTab u).Mid st' [] K nb1 (fun nc' => kj (X.ksOf ck nc') d f) a1 := by
    intro nb1 d f a1 hm
    refine Mid.weaken (X := X.withTab t) hu ?_
    obtain ⟨en1, nc1, hA1, hp1, hk⟩ := hm
    cases ss with
    | cons _ _ => simp at hk
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte] at hk
      simp only [chkL] at hc
      split at hc
      · next st2 h2 =>
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hc
        obtain ⟨hq2, rfl⟩ := hc
        obtain ⟨as, rfl, hb⟩ := drain_bq h2
        have hw : walk X.σ (as.map Stmt.atom ++ []) = .fall (atomsEv as) := by
          rw [walk_atoms, walk]; simp [Out.pre]
        have hP : en1 ++ atomsEv as ++ K = X.es := by
          have := hp1; unfold PathK at this; rw [hw] at this; exact this
        obtain ⟨as', he, hI⟩ := hD (X.withTab t) hX' _ [] st1 _ h2 (List.isEmpty_iff.mp hq2) en1 nb1 _ a1 hA1.inv
          (by rw [leadAtoms_append]; simp only [leadAtoms, List.append_nil]; exact ⟨K, hP⟩)
        have eas : as' = as :=
          List.map_injective_iff.mpr (fun _ _ h => Stmt.atom.inj h) (by simpa using he.symm)
        subst eas
        refine ⟨en1 ++ as'.map .atom, nc1, ⟨hI, ?_, ?_, hA1.lastU⟩, ?_, hk⟩
        · rw [calls_atomsEv]; exact hA1.calls
        · exact fun h => hb.2 (hA1.res h) |>.2
        · unfold PathK; rw [walk]; simpa using hP
      · cases hc
  have hexit : shorter ss ex = true → (∃ h o, s = .op h o) → st1.hq = [] := by
    rintro hsh ⟨hh, o, rfl⟩
    simp only [chkS, hsh, ↓reduceIte] at h1
    obtain ⟨-, h1⟩ := ite_none h1
    split at h1
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h1
      obtain ⟨-, -, -, rfl⟩ := h1
      exact chkL_exits_hq ss _ ex st1 st' ((shorter_iff ss ex).mp hsh) hc
    · cases h1
  by_cases hfo : (opsS X.σ s csk).2.2 = true
  · obtain ⟨hcs, hsel1, E1, hw1, hb1⟩ := hlf hfo
    have ho := opsL_ctrl X.σ X.cx ss hcs
    have epb : pbL X.cx X.σ (s :: ss) csk pos =
        pbS X.cx X.σ s csk pos ++ pbL X.cx X.σ ss csk1 (pos + stmtSize s) := by
      simp [pbL, hfo, ho.2]
    have eol : opsL X.σ (s :: ss) csk = ((opsS X.σ s csk).1 + (opsL X.σ ss csk1).1, (opsL X.σ ss csk1).2) := by
      simp [opsL, hfo, ho.1]
    have hns1 : NS (walk X.σ csk1) := by have := hp.ns; rw [hw1, ns_pre] at this; exact this
    obtain ⟨hlf2, hlr2⟩ := look_block ss (pos + stmtSize s) ex csk1 st1 st' hc hns1
    have hres1 : st1.res = true → pbL X.cx X.σ ss csk1 (pos + stmtSize s) ++ Fpost = [] := by
      intro hr
      cases hf2 : (opsL X.σ ss csk1).2
      · obtain ⟨E2, vs2, hE2, hc2⟩ := hlr2 hf2
        rw [hc2.2 hr, hF2 (by rw [eol]; exact hf2)]; rfl
      · obtain ⟨E2, hE2, hb2⟩ := hlf2 hf2
        obtain ⟨e1, r2⟩ := hb2.2 hr
        rw [e1, hF1 (by rw [eol]; exact hf2) r2]; rfl
    have T1 := hs pos (shorter ss ex) cs csk csk1 st st1
      (fun cs' ks' => cplL X.prog X.Γ (addressOfIndex X.fp) X.σ ss cs' (pos + stmtSize s) ks' next kj kret khalt)
      (if ss.isEmpty then kj else fun _ _ _ => False) en nb nc a K
      (pbL X.cx X.σ ss csk1 (pos + stmtSize s) ++ Fpost) hat.1 h1 hcpl hkb1 hcur hA hp
      (by rw [← List.append_assoc, ← epb]; exact hpr)
      (by rw [epb, List.length_append] at hlen; rw [List.length_append]; omega)
      (fun _ hr => hres1 hr) (fun h => absurd h (by simp [hfo])) hexit hsl1 hsk
    refine (T1.bind (e2 := pos + blockSize (s :: ss)) (fun a1 hn => ?_) (fun d f a1 hk => ?_)).mono
      (fun _ h => h) (fun _ _ _ h => h) (fun _ h => h) (fun _ h => h)
    · obtain ⟨-, ⟨as1, has1⟩, en1, nc1, hA1, hp1, hk1⟩ := hn
      have T2 := hss (pos + stmtSize s) ex _ csk1 st1 st' next kj en1
        (nb + (pbS X.cx X.σ s csk pos).length) nc1 a1 K Fpost hat.2 hc hk1 hkb ⟨as1, has1⟩ hA1 hp1
        (by have := hpr; rw [epb, List.append_assoc] at this; exact this.drop)
        (by
          rw [epb, List.length_append] at hlen
          show nb + (pbS X.cx X.σ s csk pos).length + (pbL X.cx X.σ ss csk1 (pos + stmtSize s)).length +
            Fpost.length = X.bufs.length
          omega)
        (fun h r => hF1 (by rw [eol]; exact h) r) (fun h => hF2 (by rw [eol]; exact h))
        (fun hf h x first dst ps' k hk hl =>
          let ⟨j, h1, h2, h3⟩ := hsl (by rw [eol]; exact hf) h x first dst ps' (k + 1) (by simpa using hk) hl
          ⟨j, h1, h2, ht _ h3⟩)
        (fun v hv => hsk v (hsel1 v hv))
      change X.TOut (X.pc0 + (pos + stmtSize s)) a1 (pos + stmtSize s + blockSize ss)
        (fun a' => (opsL X.σ ss csk1).2 = true ∧ (X.withTab u).Mid st' [] K
          (nb + (pbS X.cx X.σ s csk pos).length + (pbL X.cx X.σ ss csk1 (pos + stmtSize s)).length)
          (fun nc' => next (X.ksOf ck nc')) a')
        (fun d f a' => (opsL X.σ ss csk1).2 = true ∧ (X.withTab u).Mid st' [] K
          (nb + (pbS X.cx X.σ s csk pos).length + (pbL X.cx X.σ ss csk1 (pos + stmtSize s)).length)
          (fun nc' => kj (X.ksOf ck nc') d f) a') _ _ at T2
      have e : nb + (pbS X.cx X.σ s csk pos).length + (pbL X.cx X.σ ss csk1 (pos + stmtSize s)).length =
          nb + (pbL X.cx X.σ (s :: ss) csk pos).length := by
        rw [epb, List.length_append]; omega
      refine (T2.cast_e (by simp [blockSize]; omega)).mono (fun a2 h2 => ?_) (fun d f a2 h2 => ?_)
        (fun _ h => h) (fun _ h => h)
      · rw [e] at h2; rw [eol]; exact h2
      · rw [e] at h2; rw [eol]; exact h2
    · have hk2 := hkj _ d f a1 hk.2
      cases ss with
      | nil => exact ⟨by simp [opsL, hfo], by simpa [pbL, hfo] using hk2⟩
      | cons _ _ => obtain ⟨-, _, _, _, _, h⟩ := hk; simp at h
  · have hfo' : (opsS X.σ s csk).2.2 = false := by simpa using hfo
    have epb : pbL X.cx X.σ (s :: ss) csk pos = pbS X.cx X.σ s csk pos := by simp [pbL, hfo']
    have eol : (opsL X.σ (s :: ss) csk).2 = false := by simp [opsL, hfo']
    have hFp : Fpost = [] := hF2 eol
    have T1 := hs pos (shorter ss ex) cs csk csk1 st st1
      (fun cs' ks' => cplL X.prog X.Γ (addressOfIndex X.fp) X.σ ss cs' (pos + stmtSize s) ks' next kj kret khalt)
      (if ss.isEmpty then kj else fun _ _ _ => False) en nb nc a K Fpost hat.1 h1 hcpl hkb1 hcur hA hp
      (by rw [← epb]; exact hpr) (by rw [epb] at hlen; exact hlen)
      (fun h => absurd h (by simp [hfo'])) (fun _ => hFp) hexit hsl1 hsk
    refine ((T1.noFall (e' := pos + blockSize (s :: ss))
      (N' := fun a' => (opsL X.σ (s :: ss) csk).2 = true ∧ (X.withTab u).Mid st' [] K
        (nb + (pbL X.cx X.σ (s :: ss) csk pos).length) (fun nc' => next (X.ksOf ck nc')) a')
      (fun a1 hn => absurd hn.1 (by simp [hfo'])))).mono (fun _ h => h) (fun d f a1 hk => ?_)
      (fun _ h => h) (fun _ h => h)
    exact absurd hk.1 (by simp [hfo'])

theorem tl_cons (hX : X.Ok) (hD : DrainStmt) {ck : List (Opcode → ℕ)} {fin : Track → Prop} {kret khalt : Prop}
    {s : PStmt} {ss : List PStmt} (hs : X.TS ck fin kret khalt s) (hss : X.TL ck fin kret khalt ss) :
    X.TL ck fin kret khalt (s :: ss) :=
  tl_consTo X hD (t := X.tab) (u := X.tab) hX (fun _ h => h) (fun _ h => h) hs hss

end IW

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.IW.pairsL_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.IW.pairsL_body
