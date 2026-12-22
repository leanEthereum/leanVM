/-
  LeanVM.Guest.CoreMode.HeapModed

  A moded evaluation from the heap certificates: each function's heap check at the program's
  heap signatures, composed over a valid tree (`Core.Memory.ModedCompose`).
-/

module

public import LeanVM.Guest.CoreMode.HeapCSound
public import LeanVM.Guest.CoreMode.WalkS
public import LeanVM.Core.Memory.ModedCompose
public import LeanVM.Core.Memory.Retemp
public import LeanVM.Compiler.StoresNamed
public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.CoreMode.HeapView
public import LeanVM.Guest.CoreMode.FaOrd
public import LeanVM.Guest.CoreMode.StmtWalk
public import LeanVM.Compiler.Kernel.Seq

/-!
# Modedness from the heap certificates

Each function `f` has a heap certificate `hc f` (`HCert`), checked (`HeapCSpec`, which `heapOkC` and
the lean items of `HeapLoc.lean` prove) against its view of the program's heap signatures (`sigL cs`: its own signature for itself, a callee's view `viewOf` for
another function), with no word at a cell (`ders = []`), no frame run cell at a read or a call, its
loads not named reads storing named values (`Compiler.storesNamedB`), its heap hints' destinations
within their counts (`hintsLenB`): `CertOk`.

The semantic contracts (`SemD`, `CoreMode/Core.lean`'s `SemC`): a function's contract `sm` names an
entry set and a return set no static signature states. A caller's view of a callee (`viewOf`) leaves
out the runs of its preconditions its contract writes at its entry (`xpre`) and adds the runs its
contract writes at its return (`xpost`). The heap specification of the certificates (`certSpec`): a
node needs its view's preconditions at its parameters' words and its ghost words, and its contract's
entry set; it guarantees its view's guarantees and its contract's return set at its parameters' and
returned words. A callee's ghost words (`kidG`) are its caller's monomials for them, or, for ghost
words that are values of its own body (`vg`), those values: its view then names no ghost slot
(`PreFree`).

`moded_of_certs`: a valid tree whose every node has its certificate's facts (`NodeFacts`: its
residuals and its own parameter words at the valuation with its ghost words, its termination facts,
each back-solved product's other factor nonzero, its semantic contracts' obligations `SemF`), its
root needing nothing but `main`'s header, is moded. Per node, `HeapCSpec.sound` (its callees'
returned words from their own soundness, bottom-up) gives every read written before it among the
preconditions, the path's writes and the callees' guarantees, and `SemF` what the contracts need
among those and the contracts' own sets: the node's `InstOk`.
-/

namespace LeanVM.Guest.HeapModed

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.CoreMode
open LeanVM.Guest.Exec (PowTree)
open LeanVM.Guest.Bridge (stmtsOf walk_atomS walk_callS evsC)

@[expose] public section

/-! ## Ghost words -/

/-- **A valuation with ghost words**: the values `V.n (GB + j)` hold `gw[j]`. -/
def withGhosts (σ : Val) (gw : List E) : Val := fun v ↦
  if v.path = [] ∧ v.tag = 0 ∧ GB ≤ v.idx then (gw[v.idx - GB]?).getD (σ v) else σ v

theorem withGhosts_eq {σ : Val} {gw : List E} {v : V} (h : v.idx < GB) : withGhosts σ gw v = σ v := by
  unfold withGhosts
  split_ifs with h'
  · omega
  · rfl

theorem ownG_withGhosts {σ : Val} {gw : List E} {G : HSig} (h : gw.length = G.ghosts) :
    ownG G (withGhosts σ gw) = gw := by
  refine List.ext_getElem (by simp [ownG, h]) fun j h1 h2 ↦ ?_
  simp only [ownG, List.getElem_map, List.getElem_range, vw, withGhosts, V.n]
  simp [h2]

/-- An event's check depends only on the values it names. -/
theorem evHolds_congr {rd : Reader} {σ σ' : Val} {e : Ev} (h : ∀ v ∈ e.uses ++ e.tmps, σ' v = σ v) :
    e.Holds rd σ' ↔ e.Holds rd σ := by
  cases e with
  | atom a => exact Memory.atom_holds_congr a h
  | inK c => simp only [Ev.Holds, h c (by simp [Ev.uses])]
  | call _ _ _ => exact Iff.rfl
  | skip _ _ => exact Iff.rfl

/-- A heap hint's pointer is a value it names. -/
theorem hintHeap_uses {h : Hint} {p : V} {off len : ℕ} (hh : hintHeap h = some (p, off, len)) :
    p ∈ hintUses h := by
  cases h <;> simp only [hintHeap] at hh <;> (try split at hh) <;> simp_all [hintUses, destUses]

/-! ## The certificates' data checks -/

/-- **A heap hint writes within its count**: a destination run no longer than the words the hint
writes, a `log2Ceil`'s bits within their run. -/
def hintLenOk : Hint → Bool
  | .bits _ _ nbits (.heap _ _ len) => Nat.ble len nbits
  | .bitsExp _ nbits (.heap _ _ len) => Nat.ble len nbits
  | .digitsExp _ _ ndigits _ _ _ (.heap _ _ len) => Nat.ble len ndigits
  | .windowsExp _ _ _ count (.heap _ _ len) => Nat.ble len count
  | .log2Ceil (.heap _ _ len) nbits _ _ => Nat.ble nbits len
  | _ => true

/-- Every heap hint of the body writes within its count. -/
def hintsLenB (fn : Fn) : Bool :=
  (stmtsOf fn.body).all fun s ↦ match s with
    | .atom (.hint h) => hintLenOk h
    | _ => true

theorem heapDest_of {h : Hint} (hl : hintLenOk h = true) {p : V} {off len : ℕ}
    (hh : hintHeap h = some (p, off, len)) : ∃ n, Memory.Hint.heapDest h = some (p, off, n) ∧ len ≤ n := by
  cases h <;> simp only [hintHeap] at hh <;> (try split at hh) <;>
    simp_all [Memory.Hint.heapDest, hintLenOk]

/-- **The frame run cells a certificate guarantees are within their runs**: each `(kp, i)` of
`HCert.fas` has `i` below the length of every `frameAddr (V.n kp) run` of the body. -/
def fasInRunB (H : HCert) (fn : Fn) : Bool :=
  H.fas.all fun q ↦ (stmtsOf fn.body).all fun s ↦ match s with
    | .atom (.frameAddr p run) => !(decide (p = V.n q.1)) || Nat.blt q.2 run.length
    | _ => true

/-- A value a hint or an atom defines in its frame is a value it names. -/
theorem atomDst_names {a : Atom} {v : V} (h : v ∈ atomDst a) : v ∈ atomNames a := by
  have hd : ∀ d : Dest, v ∈ destStack d → v ∈ destUses d := fun d hd ↦ by
    cases d <;> simp_all [destStack, destUses]
  cases a
  case hint hh =>
    cases hh
    case witness s d => exact hd d h
    case bits x a n d => exact List.mem_cons_of_mem _ (hd d h)
    case bitsExp x n d => exact List.mem_cons_of_mem _ (hd d h)
    case digitsExp x a b c e sc d => exact List.mem_cons_of_mem _ (List.mem_append_right _ (hd d h))
    case windowsExp x a b c d => exact List.mem_cons_of_mem _ (hd d h)
    all_goals simp [atomDst] at h
  all_goals simp_all [atomDst, atomNames, atomUses]

/-- **A caller's view of its callees' signatures**, by name (`CFun.sigOf`'s shape): the first entry
of `cs` for `g`, or none. -/
def sigL (cs : List (FnId × HSig)) (g : FnId) : HSig := (cs.find? (·.1 == g)).elim .empty (·.2)

theorem sigL_eq_lookup : ∀ (cs : List (FnId × HSig)) (g : FnId), sigL cs g = (cs.lookup g).getD {}
  | [], _ => rfl
  | (n, s) :: cs, g => by
    by_cases h : g = n
    · subst h
      simp [sigL, List.lookup]
    · have ih := sigL_eq_lookup cs g
      have h1 : (n == g) = false := by simpa [beq_iff_eq] using Ne.symm h
      have h2 : (g == n) = false := by simpa [beq_iff_eq] using h
      simp only [sigL, List.find?_cons, h1, List.lookup, h2] at ih ⊢
      exact ih

theorem sigLookup_eq : ∀ (cs : List (FnId × HSig)) (g : FnId), sigLookup cs g = (cs.lookup g).getD {}
  | [], _ => rfl
  | (n, s) :: cs, g => by
    by_cases h : n = g
    · subst h
      simp [sigLookup, List.lookup]
    · have h1 : Nat.beq n g = false := by rw [Bool.eq_false_iff]; exact fun h' ↦ h (Nat.eq_of_beq_eq_true h')
      have h2 : (g == n) = false := by simpa [beq_iff_eq] using Ne.symm h
      have ih := sigLookup_eq cs g
      simp only [sigLookup, h1, List.lookup, h2] at ih ⊢
      exact ih

/-- **The signatures as `CFun.sigOf` reads them are the view's**, its own signature its own entry. -/
theorem sigOfL_eq {cs : List (FnId × HSig)} {n : FnId} {s : HSig} (h : sigL cs n = s) : sigOfL n s cs = sigL cs := by
  funext g
  by_cases hg : g = n
  · subst hg
    simp [sigOfL, h]
  · have h1 : Nat.beq g n = false := by rw [Bool.eq_false_iff]; exact fun h' ↦ hg (Nat.eq_of_beq_eq_true h')
    simp only [sigOfL, h1, sigLookup_eq, sigL_eq_lookup]

/-- `g` is the callee of a call, a conditional call or a dispatch of the body, nested ones included. -/
def CalledIn (g : FnId) (body : List Stmt) : Prop := ∃ t ∈ stmtsOf body, ∃ a r, Bridge.CallS g a r t

/-- Every callee of a call, a conditional call or a dispatch of the body (nested ones included) has
an entry in `cs`. -/
def calledInB (cs : List (FnId × HSig)) (body : List Stmt) : Bool :=
  (stmtsOf body).all fun s ↦ match s with
    | .call g _ _ => cs.any (·.1 == g)
    | .callIf _ g _ => cs.any (·.1 == g)
    | .dispatch _ fs _ _ => fs.all fun g ↦ cs.any (·.1 == g)
    | _ => true

/-- `calledInB`, `hintsLenB` and `fasInRunB` (`fas`: `HCert.fas`) at one statement. -/
def walkS (cs : List (FnId × HSig)) (fas : List (ℕ × ℕ)) (s : Stmt) : Bool :=
  match s with
  | .atom (.hint h) => hintLenOk h
  | .atom (.frameAddr p run) => bif fas.isEmpty then true else Compiler.natSeqK run.length fun n ↦
      fas.all fun q ↦ bif Nat.beq p.idx q.1 then Nat.blt q.2 n else true
  | .call g _ _ => cs.any (·.1 == g)
  | .callIf _ g _ => cs.any (·.1 == g)
  | .dispatch _ fs _ _ => fs.all fun g ↦ cs.any (·.1 == g)
  | _ => true

/-- **The callees', the hints' and the frame runs' checks of a body**, in one walk by the recursor (`walkB_sound`). -/
noncomputable def walkB (cs : List (FnId × HSig)) (H : HCert) (fn : Fn) : Bool :=
  CoreMode.stmtsAll (walkS cs H.fas) fn.body

theorem walkB_sound {cs : List (FnId × HSig)} {H : HCert} {fn : Fn} (h : walkB cs H fn = true) :
    calledInB cs fn.body = true ∧ hintsLenB fn = true ∧ fasInRunB H fn = true := by
  rw [walkB, CoreMode.stmtsAll_eq, List.all_eq_true] at h
  refine ⟨List.all_eq_true.mpr fun s hs ↦ ?_, List.all_eq_true.mpr fun s hs ↦ ?_,
    List.all_eq_true.mpr fun q hq ↦ List.all_eq_true.mpr fun s hs ↦ ?_⟩
  · have := h s hs
    unfold walkS at this
    split <;> simp_all
  · have := h s hs
    unfold walkS at this
    split <;> simp_all
  · have h1 := h s hs
    unfold walkS at h1
    split
    · rename_i p run
      have hne : H.fas.isEmpty = false := by
        cases e : H.fas with
        | nil => rw [e] at hq; cases hq
        | cons => rfl
      simp only [hne, Bool.cond_false, Compiler.natSeqK_eq, List.all_eq_true] at h1
      have h2 := h1 q hq
      by_cases hp : p = V.n q.1
      · subst hp
        have h3 : Nat.beq (V.n q.1).idx q.1 = true := Nat.beq_refl q.1
        rw [h3, Bool.cond_true] at h2
        simp [h2]
      · simp [hp]
    · rfl

/-! ## The semantic contracts -/

/-- **The semantic data** (`CoreMode/Core.lean`'s `SemC`, `CFun.xpre`, `CFun.xpost`): each function's semantic
contract (`sm`), the runs of its heap signature's preconditions its callers' view leaves out (`xpre`, written at its
entry by its contract), the runs its callers' view adds to its guarantees (`xpost`, written at its return by its
contract), and the body values its ghost words are (`vg`, `CoreMode.vgK`). -/
structure SemD where
  sm : FnId → Option SemC
  xpre : FnId → List CRun
  xpost : FnId → List CRun
  vg : FnId → Option (List ℕ)

/-- **A caller's view of function `g`**: its signature at its exempt runs (`viewS`). -/
def viewOf (hc : FnId → HCert) (D : SemD) (g : FnId) : HSig := viewS (hc g).sig (D.xpre g) (D.xpost g)

/-- A view of `g` with no exempt run is its signature. -/
theorem viewOf_nil {hc : FnId → HCert} {D : SemD} {g : FnId} {H : HCert} (h1 : hc g = H) (h2 : D.xpre g = [])
    (h3 : D.xpost g = []) : viewOf hc D g = H.sig := by
  rw [viewOf, h1, h2, h3, viewS_nil]

/-- A view of `g` at its exempt runs. -/
theorem viewOf_eq {hc : FnId → HCert} {D : SemD} {g : FnId} {H : HCert} {a b : List CRun} (h1 : hc g = H)
    (h2 : D.xpre g = a) (h3 : D.xpost g = b) : viewOf hc D g = viewS H.sig a b := by
  rw [viewOf, h1, h2, h3]

/-- **A precondition is the view's or an exempt run's.** -/
theorem preSet_viewS {rd : Reader} {s : HSig} {a b : List CRun} {ws : List E} {x : K} (h : PreSet rd s ws x) :
    PreSet rd (viewS s a b) ws x ∨ ∃ q ∈ a, q.Set (slotW ws) x := by
  rcases h with (h | ⟨r, hr, hx⟩) | h
  · exact .inl (.inl (.inl h))
  · by_cases hra : a.contains r = true
    · exact .inr ⟨r, List.contains_iff_mem.mp hra, hx⟩
    · exact .inl (.inl (.inr ⟨r, List.mem_filter.mpr ⟨hr, by simpa using hra⟩, hx⟩))
  · exact .inl (.inr h)

/-- **The view's preconditions are the signature's.** -/
theorem preSet_viewS_sub {rd : Reader} {s : HSig} {a b : List CRun} {ws : List E} {x : K}
    (h : PreSet rd (viewS s a b) ws x) : PreSet rd s ws x := by
  rcases h with (h | ⟨r, hr, hx⟩) | h
  · exact .inl (.inl h)
  · exact .inl (.inr ⟨r, (List.mem_filter.mp hr).1, hx⟩)
  · exact .inr h

/-- **A guarantee of the view is the signature's or an exempt run's.** -/
theorem postSet_viewS {rd : Reader} {s : HSig} {a b : List CRun} {ws : List E} {x : K}
    (h : PostSet rd (viewS s a b) ws x) : PostSet rd s ws x ∨ ∃ q ∈ b, q.Set (slotW ws) x := by
  rcases h with (h | ⟨r, hr, hx⟩) | h
  · exact .inl (.inl (.inl h))
  · rcases List.mem_append.mp hr with hr | hr
    · exact .inl (.inl (.inr ⟨r, hr, hx⟩))
    · exact .inr ⟨r, hr, hx⟩
  · exact .inl (.inr h)

/-- **The signature's guarantees are the view's.** -/
theorem postSet_toViewS {rd : Reader} {s : HSig} {a b : List CRun} {ws : List E} {x : K} (h : PostSet rd s ws x) :
    PostSet rd (viewS s a b) ws x := by
  rcases h with (h | ⟨r, hr, hx⟩) | h
  · exact .inl (.inl h)
  · exact .inl (.inr ⟨r, List.mem_append_left _ hr, hx⟩)
  · exact .inr h

/-- **Preconditions naming no ghost slot**: the same past the `np` parameter words, whatever the ghost words. -/
def PreFree (rd : Reader) (G : HSig) (np : ℕ) : Prop :=
  ∀ (A G1 G2 : List E), A.length = np → ∀ x, PreSet rd G (A ++ G1) x → PreSet rd G (A ++ G2) x

/-- **No precondition names a slot past `np`**: its cells', runs' and pointer facts' values. -/
def preFreeB (np : ℕ) (G : HSig) : Bool :=
  G.pre.all (fun c ↦ c.vals.all (Nat.blt · np)) && G.preR.all (fun r ↦ r.vals.all (Nat.blt · np)) &&
    G.preP.all (fun p ↦ p.1.vals.all (Nat.blt · np)) && G.prePR.all (fun p ↦ p.1.vals.all (Nat.blt · np))

theorem slotW_append {A G1 G2 : List E} {b : ℕ} (h : b < A.length) : slotW (A ++ G1) b = slotW (A ++ G2) b := by
  simp only [slotW, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem addrW_free {A G1 G2 : List E} {c : CCell} (h : c.vals.all (Nat.blt · A.length) = true) :
    c.addrW (slotW (A ++ G1)) = c.addrW (slotW (A ++ G2)) := by
  unfold CCell.addrW
  rw [valW_congr fun b hb ↦ slotW_append (Nat.blt_eq.mp (List.all_eq_true.mp h b.1
    (by simpa [CCell.vals] using ⟨b.2, hb⟩)))]

theorem runSet_free {A G1 G2 : List E} {r : CRun} (h : r.vals.all (Nat.blt · A.length) = true) {x : K} :
    r.Set (slotW (A ++ G1)) x ↔ r.Set (slotW (A ++ G2)) x := by
  simp only [CRun.vals, List.all_append, Bool.and_eq_true] at h
  obtain ⟨⟨hb, hl⟩, hh⟩ := h
  have hc : ∀ c : CCell, c.vals.all (Nat.blt · A.length) = true →
      c.valW (slotW (A ++ G1)) = c.valW (slotW (A ++ G2)) := fun c hc ↦
    valW_congr fun b hb ↦ slotW_append (Nat.blt_eq.mp (List.all_eq_true.mp hc b.1
      (by simpa [CCell.vals] using ⟨b.2, hb⟩)))
  exact runSet_congr (hc _ hb) (hc _ (by rw [idxC_vals]; exact hl)) (hc _ (by rw [idxC_vals]; exact hh))

/-- **Preconditions naming no slot past the parameters are the same at any ghost words** (`preFreeB`). -/
theorem preFree_of {rd : Reader} {np : ℕ} {G : HSig} (h : preFreeB np G = true) : PreFree rd G np := by
  intro A G1 G2 hA x hx
  subst hA
  simp only [preFreeB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rcases hx with (⟨c, hc, rfl⟩ | ⟨r, hr, hx⟩) | (⟨p, hp, hx⟩ | ⟨p, hp, a, ha, hx⟩)
  · exact .inl (.inl ⟨c, hc, (addrW_free (List.all_eq_true.mp h1 c hc)).symm⟩)
  · exact .inl (.inr ⟨r, hr, (runSet_free (List.all_eq_true.mp h2 r hr)).mp hx⟩)
  · exact .inr (.inl ⟨p, hp, by rwa [← addrW_free (List.all_eq_true.mp h3 p hp)]⟩)
  · exact .inr (.inr ⟨p, hp, a, (runSet_free (List.all_eq_true.mp h4 p hp)).mp ha, hx⟩)

/-- The frame walk's data, which no semantic obligation reads. -/
def ffun0 : FFun :=
  ⟨{}, 0, 0, ⟨0, [], none, [], [], [], [], [], [], [], [], [], [], [], [], []⟩, .nil, 0, [], .nil, .nil, .nil, .nil,
    .nil, [], .nil, 1, .nil, 0⟩

/-- **The core data the semantic obligations read** (`SemF`): the function, its certificate, its view of its
callees, the semantic data, and callees of its body by any key (`ents`, which `SemF.call` speaks of). -/
def semCf (fn : Fn) (H : HCert) (cs : List (FnId × HSig)) (D : SemD) (ents : Exec.Trie FnId) : CFun where
  frame := ffun0
  X := ⟨.nil, true, [], 0, false, .nil, .nil, .nil, .leaf, .nil, ents, 0, 0, 0, []⟩
  H := H
  fn := fn
  d := (0, 0, [])
  pows := .leaf
  post := []
  cs := cs
  dsp := []
  hc := true
  hcs := []
  gl := []
  sm := D.sm
  xpost := D.xpost fn.id
  xpre := D.xpre fn.id

@[simp] theorem semCf_fn (fn : Fn) (H : HCert) (cs : List (FnId × HSig)) (D : SemD) (ents : Exec.Trie FnId) :
    (semCf fn H cs D ents).fn = fn := rfl

@[simp] theorem semCf_sm (fn : Fn) (H : HCert) (cs : List (FnId × HSig)) (D : SemD) (ents : Exec.Trie FnId) :
    (semCf fn H cs D ents).sm = D.sm := rfl

theorem getF_nil {t : ℕ} {g : FnId} (h : Check.getF (Exec.Trie.nil : Exec.Trie FnId) t = some g) : False := by
  cases h

/-- The table of one callee names it only. -/
theorem getF_single {g g' : FnId} {t : ℕ} (h : Check.getF (Exec.Trie.node (some g) .nil .nil) t = some g') :
    g' = g := by
  cases t with
  | zero => exact (Option.some.inj h).symm
  | succ m =>
    have hn : ∀ b : Bool, (Bool.rec none none b : Option FnId) = none := fun b ↦ by cases b <;> rfl
    exact absurd ((hn _).symm.trans h) (by simp)

theorem sigL_of_any {hc : FnId → HCert} {D : SemD} {f : FnId} {cs : List (FnId × HSig)}
    (hL : ∀ p ∈ cs, p.1 ≠ f → viewOf hc D p.1 = p.2) {g : FnId} (h : cs.any (·.1 == g) = true) (hne : g ≠ f) :
    sigL cs g = viewOf hc D g := by
  obtain ⟨p, hp⟩ : ∃ p, cs.find? (·.1 == g) = some p := Option.isSome_iff_exists.mp (by
    rw [List.find?_isSome]; simpa using h)
  have h1 : p.1 = g := by simpa using List.find?_some hp
  rw [sigL, hp, Option.elim_some, ← hL p (List.mem_of_find?_eq_some hp) (h1 ▸ hne), h1]

/-- **A caller's view of another function is its view** (`viewOf`): each entry but its own the callee's
view, every callee listed. -/
theorem agree_of {hc : FnId → HCert} {D : SemD} {f : FnId} {cs : List (FnId × HSig)} {body : List Stmt}
    (hL : ∀ p ∈ cs, p.1 ≠ f → viewOf hc D p.1 = p.2) (hb : calledInB cs body = true) :
    ∀ g, CalledIn g body → g ≠ f → sigL cs g = viewOf hc D g := by
  rintro g ⟨t, ht, a, r, hcs⟩ hne
  have := List.all_eq_true.mp hb t ht
  cases t with
  | call g' a' r' =>
    obtain ⟨rfl, -, -⟩ := hcs
    exact sigL_of_any hL this hne
  | callIf c g' a' =>
    obtain ⟨rfl, -, -⟩ := hcs
    exact sigL_of_any hL this hne
  | dispatch x fs a' r' =>
    obtain ⟨hg, -, -⟩ := hcs
    exact sigL_of_any hL (List.all_eq_true.mp this g hg) hne
  | _ => exact hcs.elim

/-- **A function's certificate checks**: its heap check (`HeapCSpec`) at its view of its callees' signatures `cs`,
its own signature and every other entry the callee's view (`viewOf`), no ghost word named, its powers' table,
its frame run cells within their runs, no word at a cell, its stores of named values, its heap hints
within their counts. -/
structure CertOk (pows : PowTree) (hc : FnId → HCert) (D : SemD) (cs : List (FnId × HSig)) (f : FnId) (fn : Fn) :
    Prop where
  heap : HeapCSpec pows (sigL cs) fn (hc f)
  /-- The body names no value past `DB`, so no ghost word. -/
  ghost : noGhost fn = true
  self : sigL cs f = (hc f).sig
  /-- Each entry of the view but its own is the callee's view. -/
  agreeL : ∀ p ∈ cs, p.1 ≠ f → viewOf hc D p.1 = p.2
  /-- Every callee has an entry. -/
  called : calledInB cs fn.body = true
  powsOk : pows.Ok
  stores : Compiler.storesNamedB (fun d p off ↦ ((hc f).readWit d p off).isSome) fn = true
  hints : hintsLenB fn = true
  fasIn : fasInRunB (hc f) fn = true
  ders : (hc f).ders = []
  /-- Each frame run cell at a read or a call is of a `frameAddr` before it, its run named (`faOrd_ret`). -/
  faOrd : faOrdB (hc f) fn = true

/-- **A body naming no ghost walks the same with ghost words.** -/
theorem ghosts_walk {fn : Fn} (hng : noGhost fn = true) (σ : Val) (g : List E) :
    walk (withGhosts σ g) fn.body = walk σ fn.body := by
  simp only [noGhost, List.all_eq_true, Nat.blt_eq, List.mem_append] at hng
  have hDG : DB < GB := by decide
  exact walk_congr _ fun v hv ↦ withGhosts_eq (by have := hng v (Or.inl (Or.inl hv)); omega)

/-- **A body naming no ghost has its events' checks the same with ghost words.** -/
theorem ghosts_holds {fn : Fn} (hng : noGhost fn = true) {σ : Val} {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs)
    (g : List E) {rd : Reader} : ∀ e ∈ es, (e.Holds rd (withGhosts σ g) ↔ e.Holds rd σ) := by
  simp only [noGhost, List.all_eq_true, Nat.blt_eq, List.mem_append] at hng
  have hDG : DB < GB := by decide
  have hwin := walk_within (σ := σ) fn.body
  rw [hw] at hwin
  obtain ⟨hin1, hin2, -⟩ := hwin
  intro e he
  refine evHolds_congr fun v hv ↦ withGhosts_eq ?_
  rcases List.mem_append.mp hv with hv | hv
  · have := hng v (Or.inl (Or.inl (hin1 e he v hv))); omega
  · have := hng v (Or.inl (Or.inr (hin2.subset (List.mem_flatMap.mpr ⟨e, he, hv⟩)))); omega

/-! ## The specification -/

/-- **The ghost words of callee `i`** of a node with ghost words `g`: for a callee whose ghost words are values of
its own body (`vg`), those values at its own valuation; else the caller's monomials for the callee of its `i`-th
frame set up (`gargsW`), at its valuation with its ghost words. -/
noncomputable def kidG (P : Core.Program) (hc : FnId → HCert) (vg : FnId → Option (List ℕ)) :
    List E → Tree → ℕ → List E
  | g, .node f σ _ kids, i => match P.find? f with
    | some fn => match (calls (pathEvs σ fn.body))[i]? with
      | some c => match vg c.f, kids[i]? with
        | some vs, some (.node _ σk _ _) => vs.map fun v ↦ σk (V.n v)
        | _, _ => gargsW (hc f) (withGhosts σ g) c.f c.args
      | none => []
    | none => []
  | _, .phantom .., _ => []

/-- **The certificates' heap specification**, a node's context its ghost words (the root's none,
a callee's `kidG`): a node needs its view's preconditions at its parameters' and ghost words and its semantic
contract's entry set at its parameters' words; it guarantees its view's guarantees and its semantic contract's
return set at its parameters' and returned words. -/
noncomputable def certSpec (P : Core.Program) (rd : Reader) (hc : FnId → HCert) (D : SemD) : HeapSpec (List E) where
  Pre g t x := match t with
    | .node f σ _ _ => ∃ fn, P.find? f = some fn ∧ (PreSet rd (viewOf hc D f) (fn.params.map σ ++ g) x ∨
        ∃ S, D.sm f = some S ∧ S.pre rd (fn.params.map σ) x)
    | .phantom .. => False
  Post t x := match t with
    | .node f σ _ _ => ∃ fn es vs, P.find? f = some fn ∧ walk σ fn.body = .ret es vs ∧
        (PostSet rd (viewOf hc D f) ((fn.params ++ vs).map σ) x ∨
          ∃ S, D.sm f = some S ∧ S.post rd ((fn.params ++ vs).map σ) x)
    | .phantom .. => False
  kid := kidG P hc D.vg

/-- **A node's certificate facts** (function `fn`, view of its callees `cs`, ghost words `g`): its residuals and
its own parameter words at the valuation with its ghost words, its termination facts, each back-solved product's
other factor nonzero, its semantic contracts' obligations, a call of itself where it has a contract a loop's tail
call, and, for ghost words that are values of its body, its view's preconditions naming no ghost slot. -/
structure InstFacts (rd : Reader) (hc : FnId → HCert) (D : SemD) (cs : List (FnId × HSig)) (g : List E) (f : FnId)
    (σ : Val) (fn : Fn) : Prop where
  len : g.length = (hc f).sig.ghosts
  res : ResF (hc f) (withGhosts σ g)
  gwOk : GwOk (hc f).sig rd (withGhosts σ g)
  entry : EntryF (hc f) (fn.params.map σ)
  mulL : ∀ pre d a b rest, pathEvs σ fn.body = pre ++ .atom (.mul d a b) :: rest → ¬ NamedBy fn.params pre a →
    σ b ≠ 0
  mulR : ∀ pre d a b rest, pathEvs σ fn.body = pre ++ .atom (.mul d a b) :: rest → ¬ NamedBy fn.params pre b →
    σ a ≠ 0
  /-- Its semantic contracts' obligations (`SemF`), its callees named by any table of callees of its body. -/
  sem : ∀ ents : Exec.Trie FnId, (∀ t g', Check.getF ents t = some g' → CalledIn g' fn.body) →
    SemF (semCf fn (hc f) cs D ents) rd (withGhosts σ g)
  /-- Where it has a contract, a call of itself returns nothing, the values of its frame runs named before it. -/
  self : ∀ S, D.sm f = some S → ∀ pre args rets rest vs, walk σ fn.body = .ret (pre ++ .call f args rets :: rest) vs →
    rets = [] ∧ ∀ p run, Ev.atom (.frameAddr p run) ∈ pre → ∀ v ∈ run, NamedBy fn.params pre v
  /-- Ghost words that are values of its body: its view's preconditions name no ghost slot. -/
  vgFree : ∀ vs, D.vg f = some vs → PreFree rd (viewOf hc D f) fn.params.length

/-- A node's certificate facts at its ghost words, at its function. -/
def NodeFacts (P : Core.Program) (rd : Reader) (hc : FnId → HCert) (D : SemD) (csigs : FnId → List (FnId × HSig)) :
    List E → Tree → Prop
  | g, .node f σ _ _ => ∀ fn, P.find? f = some fn → InstFacts rd hc D (csigs f) g f σ fn
  | _, .phantom .. => True

/-- A node's returned words' facts at its signature, and, for ghost words that are values of its body, its view's
preconditions naming no ghost slot. -/
def RetOk (P : Core.Program) (rd : Reader) (hc : FnId → HCert) (D : SemD) : Tree → Prop
  | .node f σ _ _ => (∀ fn es vs, P.find? f = some fn → walk σ fn.body = .ret es vs →
      RetMOk (hc f).sig (fn.params.map σ) (vs.map σ) ∧ RetVOk rd (hc f).sig ((fn.params ++ vs).map σ) ∧
        RetEqOk (hc f).sig ((fn.params ++ vs).map σ)) ∧
      ∀ fn, P.find? f = some fn → ∀ vs, D.vg f = some vs → PreFree rd (viewOf hc D f) fn.params.length
  | .phantom .. => True

/-! ## Signatures as sets -/

theorem preSet_sub {rd : Reader} {W : K → Prop} {G : HSig} {ws : List E}
    (h1 : SigOk W G.pre G.preR ws) (h2 : PtrOk W rd G.preP G.prePR ws) : ∀ x, PreSet rd G ws x → W x := by
  simp only [SigOk, CRun.F, RunF, PtrOk] at h1 h2
  rintro x ((⟨c, hc, rfl⟩ | ⟨r, hr, hx⟩) | hx)
  · exact h1.1 c hc
  · exact h1.2 r hr x hx
  · exact h2 x hx

theorem postSet_sub {rd : Reader} {W : K → Prop} {G : HSig} {ws : List E}
    (h1 : SigOk W G.post G.postR ws) (h2 : PtrOk W rd G.postP G.postPR ws) (h3 : ∀ x, QSet rd G.postQ ws x → W x) :
    ∀ x, PostSet rd G ws x → W x := by
  simp only [SigOk, CRun.F, RunF, PtrOk] at h1 h2
  rintro x ((⟨c, hc, rfl⟩ | ⟨r, hr, hx⟩) | hx | hx)
  · exact h1.1 c hc
  · exact h1.2 r hr x hx
  · exact h2 x hx
  · exact h3 x hx

/-! ## Kids of a valid node -/

theorem kidsValid_get {P : Core.Program} {rd : Reader} {σ : Val} :
    ∀ {cs : List Call} {ks : List Tree}, Tree.KidsValid P rd σ cs ks → ∀ {i : ℕ} {c : Call}, cs[i]? = some c →
      ∃ k, ks[i]? = some k ∧ k.name = c.f ∧
        (c.taken = true → k.Valid P rd (c.args.map σ) (c.rets.map σ)) ∧
        (c.taken = false → ∃ f σ', k = .phantom f σ')
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], h, _, _, _ => by simp [Tree.KidsValid] at h
  | c :: cs, k :: ks, h, i, c', hc => by
    simp only [Tree.KidsValid] at h
    obtain ⟨hn, hv, hr⟩ := h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      refine ⟨k, rfl, hn, fun ht ↦ ?_, fun ht ↦ ?_⟩
      · rw [ite_eq_left ht] at hv; exact hv
      · rw [ite_eq_right (by simp [ht])] at hv; exact hv.1
    | succ i =>
      simp only [List.getElem?_cons_succ] at hc ⊢
      exact kidsValid_get hr hc

theorem calls_at {pre rest : List Ev} {e : Ev} {c : Call} (h : e.call? = some c) :
    (calls (pre ++ e :: rest))[(calls pre).length]? = some c := by
  simp [calls, List.filterMap_append, h]

/-! ## One node -/

section Node

variable {P : Core.Program} {rd : Reader} {hc : FnId → HCert} {D : SemD} {pows : FnId → PowTree}
  {csigs : FnId → List (FnId × HSig)}

/-- **A node's heap facts from its certificate**, its callees' returned words given. -/
theorem node_ok (hcert : ∀ f fn, P.find? f = some fn → CertOk (pows f) hc D (csigs f) f fn)
    {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {fn : Fn} (hf : P.find? f = some fn)
    {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs) (hh : ∀ e ∈ es, e.Holds rd σ)
    {g : List E} (hI : InstFacts rd hc D (csigs f) g f σ fn)
    (hkid : ∀ {i : ℕ} {c : Call}, (calls es)[i]? = some c → ∃ k, kids[i]? = some k ∧ k.name = c.f ∧
      (c.taken = true → k.Valid P rd (c.args.map σ) (c.rets.map σ) ∧ RetOk P rd hc D k) ∧
      (c.taken = false → ∃ f σ', k = .phantom f σ')) :
    InstOk (certSpec P rd hc D) ((certSpec P rd hc D).Pre g (.node f σ bufs kids))
        ((certSpec P rd hc D).Post (.node f σ bufs kids))
        (fun i t' ↦ (certSpec P rd hc D).Pre (kidG P hc D.vg g (.node f σ bufs kids) i) t') fn.params σ kids es ∧
      RetOk P rd hc D (.node f σ bufs kids) := by
  set S := certSpec P rd hc D
  set A := S.Pre g (.node f σ bufs kids)
  have hC := hcert f fn hf
  have hfid : fn.id = f := Program.id_of_find? hf
  set sg := sigL (csigs f) with hsg
  have hag : ∀ gn a r, Ev.call gn a r ∈ es → gn ≠ f → sg gn = viewOf hc D gn := fun gn a r h hne ↦ by
    obtain ⟨t, ht, hcs⟩ := walk_callS (σ := σ) fn.body (by rw [hw]; exact h)
    exact agree_of hC.agreeL hC.called gn ⟨t, ht, a, r, hcs⟩ hne
  set σ' := withGhosts σ g with hσ'
  have hng := hC.ghost
  simp only [noGhost, List.all_eq_true, Nat.blt_eq, List.mem_append] at hng
  have hDG : DB < GB := by decide
  have hU : ∀ v ∈ Stmt.usesList fn.body, σ' v = σ v := fun v hv ↦
    withGhosts_eq (by have := hng v (Or.inl (Or.inl hv)); omega)
  have hTm : ∀ v ∈ Stmt.tmpsList fn.body, σ' v = σ v := fun v hv ↦
    withGhosts_eq (by have := hng v (Or.inl (Or.inr hv)); omega)
  have hP : ∀ v ∈ fn.params, σ' v = σ v := fun v hv ↦
    withGhosts_eq (by have := hng v (Or.inr hv); omega)
  have hW : walk σ' fn.body = walk σ fn.body := walk_congr _ hU
  have hwin := walk_within (σ := σ) fn.body
  rw [hw] at hwin
  obtain ⟨hin1, hin2, hin3⟩ := hwin
  have hev : ∀ e ∈ es, ∀ v ∈ e.uses ++ e.tmps, σ' v = σ v := by
    intro e he v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hU v (hin1 e he v hv)
    · exact hTm v (hin2.subset (List.mem_flatMap.mpr ⟨e, he, hv⟩))
  have hevu : ∀ e ∈ es, ∀ v ∈ e.uses, σ' v = σ v := fun e he v hv ↦ hev e he v (List.mem_append_left _ hv)
  have hw' : walk σ' fn.body = .ret es vs := by rw [hW]; exact hw
  have hh' : ∀ e ∈ es, e.Holds rd σ' := fun e he ↦ (evHolds_congr (hev e he)).mpr (hh e he)
  have hpar : fn.params.map σ' = fn.params.map σ := List.map_congr_left hP
  have hvs : vs.map σ' = vs.map σ := List.map_congr_left fun v hv ↦ hU v (hin3 v hv)
  have hself : sg fn.id = (hc f).sig := by rw [hfid]; exact hC.self
  have hargs : ∀ gn args rets, Ev.call gn args rets ∈ es → args.map σ' = args.map σ ∧ rets.map σ' = rets.map σ :=
    fun gn args rets he ↦ ⟨List.map_congr_left fun v hv ↦ hevu _ he v (by simp [Ev.uses, hv]),
      List.map_congr_left fun v hv ↦ hevu _ he v (by simp [Ev.uses, hv])⟩
  -- the kid of an entered call is a node of the callee, valid at the call's words
  have hcallKid : ∀ pre g args rets rest, es = pre ++ .call g args rets :: rest →
      ∃ σk bk kk fnk esk vsk, kids[(calls pre).length]? = some (.node g σk bk kk) ∧
        P.find? g = some fnk ∧ fnk.params.map σk = args.map σ ∧ walk σk fnk.body = .ret esk vsk ∧
        vsk.map σk = rets.map σ ∧ RetOk P rd hc D (.node g σk bk kk) := by
    intro pre g args rets rest he
    obtain ⟨k, hk, hkn, hkt, -⟩ := hkid (by rw [he]; exact calls_at rfl)
    obtain ⟨hkv, hkr⟩ := hkt rfl
    cases k with
    | phantom => exact absurd hkv (by simp [Tree.Valid])
    | node g' σk bk kk =>
      simp only [Tree.name] at hkn
      subst hkn
      obtain ⟨fnk, hfk, hpk, esk, vsk, hwk, hvk, -, -⟩ := hkv
      exact ⟨σk, bk, kk, fnk, esk, vsk, hk, hfk, hpk, hwk, hvk, hkr⟩
  -- the heap check reads a callee's returned words' facts at its view: its signature's
  have hsgR : ∀ gn a r, Ev.call gn a r ∈ es → RetMOk (sg gn) = RetMOk (hc gn).sig ∧
      RetVOk rd (sg gn) = RetVOk rd (hc gn).sig ∧ RetEqOk (sg gn) = RetEqOk (hc gn).sig := by
    intro gn a r he
    by_cases hgf : gn = f
    · subst hgf
      rw [hsg, hC.self]
      exact ⟨rfl, rfl, rfl⟩
    · rw [hag gn a r he hgf]
      exact ⟨rfl, rfl, rfl⟩
  have hM : ∀ e ∈ es, EvM (sg) rd σ' e := by
    intro e he
    cases e with
    | call g args rets =>
      obtain ⟨pre, rest, hes⟩ := List.append_of_mem he
      obtain ⟨σk, bk, kk, fnk, esk, vsk, -, hfk, hpk, hwk, hvk, hkr⟩ := hcallKid pre g args rets rest hes
      obtain ⟨h1, h2, h3⟩ := hkr.1 fnk esk vsk hfk hwk
      obtain ⟨ha, hr⟩ := hargs g args rets he
      obtain ⟨e1, e2, e3⟩ := hsgR g args rets he
      simp only [EvM, e1, e2, e3, List.map_append, ha, hr, ← hpk, ← hvk]
      simp only [List.map_append] at h2 h3
      exact ⟨h1, h2, h3⟩
    | _ => trivial
  have hP := hC.heap.sound hC.powsOk hself hw' hh'
    (by rw [hpar]; exact hI.entry) hI.res (derOk_nil hC.ders rd σ') hI.gwOk
  obtain ⟨⟨hpost, -⟩, hretm, hretv, hreteq⟩ := hP.2 hM
  have hreads := readsOkC_of_P hP.1 hM
  -- the semantic obligations, at a table of no callee
  have hsem0 := hI.sem .nil fun _ _ h ↦ (getF_nil h).elim
  -- a frame run cell an event names: its `frameAddr` before it, its run named (`faOrd_ret`)
  have hord : ∀ pre e rest, es = pre ++ e :: rest → GoodFa (hc f).fac (hc f).far fn.params pre e :=
    fun pre e rest he ↦ faOrd_ret hC.faOrd hw he
  have hfaG : ∀ pre e x, (∃ rest, es = pre ++ rest) → GoodFa (hc f).fac (hc f).far fn.params pre e →
      ∀ kp k, EvFaK (hc f).fac (hc f).far kp k e → x = CoreMode.cellAt σ' (V.n kp) k →
        Avail S A fn.params σ kids pre x := by
    rintro pre e x ⟨rest, hes⟩ hg kp k hk rfl
    obtain ⟨run, v, hm, hv, hn⟩ := hg kp k hk
    have hfe : Ev.atom (.frameAddr (V.n kp) run) ∈ es := by rw [hes]; exact List.mem_append_left _ hm
    refine Or.inr (Or.inr (Or.inl ⟨V.n kp, run, k, v, hm, hv, hn, ?_⟩))
    rw [CoreMode.cellAt, Memory.cellAt, hevu _ hfe (V.n kp) (by simp [Ev.uses, atomUses])]
  -- what the certificate's written cells are in the specification
  have hconv : ∀ pre x, (∃ rest, es = pre ++ rest) →
      WrittenC (sg) (hc f) rd σ' (fn.params.map σ') pre x → Avail S A fn.params σ kids pre x := by
    rintro pre x ⟨rest, hes⟩ (hx | ⟨e, he, hx⟩)
    · rw [ownG_withGhosts hI.len, hpar] at hx
      rcases preSet_viewS (a := D.xpre f) (b := D.xpost f) hx with hx | ⟨q, hq, hx⟩
      · exact Or.inl ⟨fn, hf, Or.inl hx⟩
      · -- an exempt precondition: its semantic contract's entry set
        have hx' := hsem0.xpre q (show q ∈ D.xpre fn.id by rw [hfid]; exact hq) x
          (by show q.Set (slotW (fn.params.map σ' ++ ownG (hc f).sig σ')) x
              rw [ownG_withGhosts hI.len, hpar]; exact hx)
        rcases hx' with ⟨S', hS', hy⟩ | ⟨_, _, _, _, hm, -⟩
        · refine Or.inl ⟨fn, hf, Or.inr ⟨S', ?_, ?_⟩⟩
          · rw [← hfid]; exact hS'
          · rw [← hpar]; exact hy
        · cases hm
    · have hees : e ∈ es := by rw [hes]; exact List.mem_append_left _ he
      cases e with
      | atom a =>
        rcases (show CoreMode.Writes σ' a x ∨ FaR σ' (hc f).far a x from hx) with hx | hx
        swap
        · -- a frame run cell at an earlier read
          cases a with
          | load d p off =>
            obtain ⟨kp, k, hq, rfl⟩ := hx
            obtain ⟨pre1, pre2, rfl⟩ := List.append_of_mem he
            have hg : GoodFa (hc f).fac (hc f).far fn.params (pre1 ++ Ev.atom (.load d p off) :: pre2)
                (.atom (.load d p off)) :=
              (hord pre1 _ (pre2 ++ rest) (by rw [hes]; simp)).mono fun y hy ↦ List.mem_append_left _ hy
            exact hfaG _ _ _ ⟨rest, hes⟩ hg kp k hq rfl
          | _ => simp [FaR] at hx
        cases a with
        | load d p off =>
          simp only [CoreMode.Writes] at hx
          refine Or.inr (Or.inl ⟨_, he, ?_⟩)
          simp only [Ev.heapW, Memory.cellAt]
          rw [hx, CoreMode.cellAt, hevu _ hees p (by simp [Ev.uses, atomUses])]
        | hint h =>
          simp only [CoreMode.Writes] at hx
          obtain ⟨p, off, len, hhp, k, hk, rfl⟩ := hx
          have hst := walk_atomS (σ := σ) fn.body (by rw [hw]; exact hees)
          have hl : hintLenOk h = true := by
            have := List.all_eq_true.mp hC.hints _ hst
            simpa using this
          obtain ⟨n, hn, hle⟩ := heapDest_of hl hhp
          refine Or.inr (Or.inl ⟨_, he, p, off, n, hn, k, by omega, ?_⟩)
          rw [CoreMode.cellAt, Memory.cellAt,
            hevu _ hees p (by simpa [Ev.uses, atomUses] using hintHeap_uses hhp)]
        | _ => simp [CoreMode.Writes] at hx
      | call g args rets =>
        simp only [EvW] at hx
        obtain ⟨pre1, pre2, rfl⟩ := List.append_of_mem he
        obtain ⟨σk, bk, kk, fnk, esk, vsk, hk, hfk, hpk, hwk, hvk, -⟩ :=
          hcallKid pre1 g args rets (pre2 ++ rest) (by rw [hes]; simp)
        refine Or.inr (Or.inr (Or.inr ⟨pre1, _, _, pre2, _, rfl, rfl, hk, fnk, esk, vsk, hfk, hwk, Or.inl ?_⟩))
        obtain ⟨ha, hr⟩ := hargs g args rets hees
        rw [List.map_append, ha, hr] at hx
        rw [List.map_append, hpk, hvk]
        by_cases hgf : g = f
        · subst hgf
          rw [hsg, hC.self] at hx
          exact postSet_toViewS hx
        · rw [hag g args rets hees hgf] at hx
          exact hx
      | inK _ => simp [EvW] at hx
      | skip _ _ => simp [EvW] at hx
  -- what the semantic contracts give, in the specification
  have hsemW : ∀ ents pre y, (∃ rest, es = pre ++ rest) →
      SemW (semCf fn (hc f) (csigs f) D ents) rd σ' pre y → Avail S A fn.params σ kids pre y := by
    rintro ents pre y ⟨rest, hes⟩ (⟨S', hS', hy⟩ | ⟨gn, args, rets, S', he, hS', hy⟩)
    · refine Or.inl ⟨fn, hf, Or.inr ⟨S', ?_, ?_⟩⟩
      · rw [← hfid]; exact hS'
      · rw [← hpar]; exact hy
    · obtain ⟨pre1, pre2, rfl⟩ := List.append_of_mem he
      have hees : Ev.call gn args rets ∈ es := by rw [hes]; simp
      obtain ⟨σk, bk, kk, fnk, esk, vsk, hk, hfk, hpk, hwk, hvk, -⟩ :=
        hcallKid pre1 gn args rets (pre2 ++ rest) (by rw [hes]; simp)
      refine Or.inr (Or.inr (Or.inr ⟨pre1, _, _, pre2, _, rfl, rfl, hk, fnk, esk, vsk, hfk, hwk,
        Or.inr ⟨S', hS', ?_⟩⟩))
      obtain ⟨ha, hr⟩ := hargs gn args rets hees
      rw [List.map_append, ha, hr] at hy
      rw [List.map_append, hpk, hvk]
      exact hy
  have hsemS : ∀ ents pre y, (∃ rest, es = pre ++ rest) →
      WrittenS (semCf fn (hc f) (csigs f) D ents).sigOf (hc f) σ' (fn.params.map σ') pre y →
        Avail S A fn.params σ kids pre y := by
    intro ents pre y hpre hy
    have hy' := hy.writtenC (rd := rd)
    rw [show (semCf fn (hc f) (csigs f) D ents).sigOf = sg from sigOfL_eq hself] at hy'
    exact hconv pre y hpre hy'
  have hreads' : ∀ pre e rest, es = pre ++ e :: rest →
      ReqOk (sg) (hc f) rd σ' (WrittenC (sg) (hc f) rd σ' (fn.params.map σ') pre) e :=
    fun pre e rest he ↦ hreads pre e rest he
  have hpe : pathEvs σ fn.body = es := by simp [pathEvs, hw]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- load
    intro pre d p off rest hes hn
    have hsome : ((hc f).readWit d p off).isSome = true := by
      by_contra h0
      exact hn (Compiler.storesNamedB_sound hC.stores hw pre d p off rest hes (by simpa using h0))
    have hr := hreads' pre _ rest hes
    simp only [ReqOk] at hr
    have : Avail S A fn.params σ kids pre (CoreMode.cellAt σ' p off) := by
      rcases hr _ (by simp only [Reads]; exact ⟨hsome, rfl⟩) with hx | ⟨kp, k, hq, hx⟩
      · exact hconv pre _ ⟨_, hes⟩ hx
      · exact hfaG pre _ _ ⟨_, hes⟩ (hord pre _ rest hes) kp k hq hx
    have hees : Ev.atom (.load d p off) ∈ es := by rw [hes]; simp
    rwa [CoreMode.cellAt, hevu _ hees p (by simp [Ev.uses, atomUses])] at this
  · -- bits
    intro pre p off len nbits floor dst rest hes i hi
    have hees : Ev.atom (.hint (.log2Ceil (.heap p off len) nbits floor dst)) ∈ es := by rw [hes]; simp
    have hst := walk_atomS (σ := σ) fn.body (by rw [hw]; exact hees)
    have hl : nbits ≤ len := by
      have := List.all_eq_true.mp hC.hints _ hst
      simpa [hintLenOk] using this
    have hr := hreads' pre _ rest hes
    simp only [ReqOk] at hr
    have := hconv pre _ ⟨_, hes⟩ ((hr _ (by simp only [Reads]; exact ⟨i, by omega, rfl⟩)).resolve_right (by simp [FaR]))
    rwa [CoreMode.cellAt, hevu _ hees p (by simp [Ev.uses, atomUses, hintUses, destUses])] at this
  · intro pre d a b rest hes hn; exact hI.mulL pre d a b rest (by rw [hpe]; exact hes) hn
  · intro pre d a b rest hes hn; exact hI.mulR pre d a b rest (by rw [hpe]; exact hes) hn
  · -- call
    intro pre e c rest t' hes hc' hk' x hx
    obtain ⟨k, hk, -, hkt, hkf⟩ := hkid (by rw [hes]; exact calls_at hc')
    rw [hk'] at hk
    cases hk
    cases htk : c.taken
    · obtain ⟨f', σ'', rfl⟩ := hkf htk
      exact hx.elim
    · cases e with
      | call gn args rets =>
        obtain ⟨σk, bk, kk, fnk, esk, vsk, hk2, hfk, hpk, -, -, hkr⟩ := hcallKid pre gn args rets rest hes
        rw [hk'] at hk2
        cases hk2
        obtain ⟨fnk', hfk', hx⟩ := hx
        rw [hfk] at hfk'
        cases hfk'
        have hees : Ev.call gn args rets ∈ es := by rw [hes]; simp
        obtain ⟨ha, -⟩ := hargs gn args rets hees
        rcases hx with hx | ⟨S', hS', hx⟩
        · -- the view's preconditions: the heap check's, at the caller's ghost monomials
          have hr := hreads' pre _ rest hes
          simp only [ReqOk, CallReq] at hr
          have hdd : DerDef (hc f) rd σ' gn args := fun k _ c hc ↦ by simp [hC.ders] at hc
          obtain ⟨-, h1, h2⟩ := hr.2 hdd
          rw [ha] at h1 h2
          have hgv : PreSet rd (viewOf hc D gn) (args.map σ ++ gargsW (hc f) σ' gn args) x := by
            rw [hpk] at hx
            cases hvg : D.vg gn with
            | none =>
              have hkg : kidG P hc D.vg g (.node f σ bufs kids) (calls pre).length = gargsW (hc f) σ' gn args := by
                rw [hσ']
                simp only [kidG, hf, hpe, hes, hvg,
                  calls_at (show (Ev.call gn args rets).call? = some ⟨gn, args, rets, true⟩ from rfl)]
              rwa [hkg] at hx
            | some vsg =>
              exact hkr.2 fnk hfk vsg hvg _ _ _ (by rw [← List.length_map σk, hpk]) x hx
          have hgs : PreSet rd (sg gn) (args.map σ ++ gargsW (hc f) σ' gn args) x := by
            by_cases hgf : gn = f
            · subst hgf
              rw [hsg, hC.self]
              exact preSet_viewS_sub hgv
            · rw [hag gn args rets hees hgf]
              exact hgv
          rcases preSet_sub h1 h2 x hgs with hx | ⟨kp, k, hq, hx⟩
          · exact hconv pre x ⟨_, hes⟩ hx
          · exact hfaG pre _ x ⟨_, hes⟩ (hord pre _ rest hes) kp k hq hx
        · -- the callee's semantic contract's entry set
          rw [hpk, ← ha] at hx
          by_cases hgf : gn = f
          · -- a call of itself: a loop's tail call
            have hS'' : D.sm f = some S' := by rw [← hgf]; exact hS'
            obtain ⟨hr0, hnm⟩ := hI.self S' hS'' pre args rets rest vs (by rw [hw, hes, hgf])
            have ht := hsem0.tail pre args rest vs S' (by simp only [semCf_fn]; rw [hfid, hw', hes, hgf, hr0])
              (by simp only [semCf_fn, semCf_sm]; rw [hfid]; exact hS'')
            rcases ht.2.2 x hx with hy | hy | ⟨p, run, i, hfa, hi, hxe⟩
            · exact hsemS _ pre x ⟨_, hes⟩ hy
            · exact hsemW _ pre x ⟨_, hes⟩ hy
            · have hfe : Ev.atom (.frameAddr p run) ∈ es := by rw [hes]; exact List.mem_append_left _ hfa
              refine Or.inr (Or.inr (Or.inl ⟨p, run, i, run[i], hfa, List.getElem?_eq_getElem hi,
                hnm p run hfa _ (List.getElem_mem hi), ?_⟩))
              have hpv : withGhosts σ g p = σ p := hevu _ hfe p (by simp [Ev.uses, atomUses])
              rw [hxe, CoreMode.cellAt, Memory.cellAt, hpv]
          · have hcl : CalledIn gn fn.body := by
              obtain ⟨t, ht, hcs⟩ := walk_callS (σ := σ) fn.body (by rw [hw]; exact hees)
              exact ⟨t, ht, args, rets, hcs⟩
            have hs1 := hI.sem (.node (some gn) .nil .nil) fun _ _ h ↦ by
              obtain rfl := getF_single h
              exact hcl
            obtain ⟨-, -, hc3⟩ := hs1.call 0 gn rfl (by simp only [semCf_fn]; rw [hfid]; exact hgf) pre args
              rets rest vs S' (by simp only [semCf_fn]; rw [hw', hes]) hS'
            rcases hc3 x hx with hy | hy
            · exact hsemS _ pre x ⟨_, hes⟩ hy
            · exact hsemW _ pre x ⟨_, hes⟩ hy
      | skip g args => simp [Ev.call?] at hc'; subst hc'; simp at htk
      | atom _ => simp [Ev.call?] at hc'
      | inK _ => simp [Ev.call?] at hc'
  · -- post
    rintro x ⟨fn', es', vs', hf', hw'', hx⟩
    rw [hf] at hf'
    cases hf'
    rw [hw] at hw''
    cases hw''
    obtain ⟨h1, h2, h3, -⟩ := hpost
    -- a frame run's cell written at return
    have hfaw : ∀ y, FAW σ' (hc f).fas es y → Avail S A fn.params σ kids es y := by
      rintro y (⟨p, run, i, v, hfa, hv, ⟨a, ha, hd⟩, rfl⟩ | ⟨kp, i, run, hq, hfa, -, hle, -⟩)
      · refine Or.inr (Or.inr (Or.inl ⟨p, run, i, v, hfa, hv, Or.inr ⟨_, ha, atomDst_names hd⟩, ?_⟩))
        rw [CoreMode.cellAt, Memory.cellAt, hevu _ hfa p (by simp [Ev.uses, atomUses])]
      · have hst := walk_atomS (σ := σ) fn.body (by rw [hw]; exact hfa)
        have h1 := List.all_eq_true.mp hC.fasIn _ hq
        have h2 := List.all_eq_true.mp h1 _ hst
        simp only [decide_true, Bool.not_true, Bool.false_or, Nat.blt_eq] at h2
        omega
    have hws : (fn.params ++ vs).map σ = fn.params.map σ' ++ vs.map σ' := by rw [hpar, hvs, List.map_append]
    rw [hws] at hx
    rcases hx with hx | ⟨S', hS', hx⟩
    · rcases postSet_viewS hx with hx | ⟨q, hq, hx⟩
      · rcases postSet_sub h1 h2 h3 x hx with hx | hx
        · exact hconv es x ⟨[], by simp⟩ hx
        · exact hfaw x hx
      · -- an exempt guarantee: its semantic contract's return set
        rcases hsem0.xpost es vs hw' q (show q ∈ D.xpost fn.id by rw [hfid]; exact hq) x hx with hy | hy
        · exact hsemS _ es x ⟨[], by simp⟩ hy
        · exact hsemW _ es x ⟨[], by simp⟩ hy
    · rcases hsem0.ret es vs S' hw' (by simp only [semCf_fn, semCf_sm]; rw [hfid]; exact hS') x hx with
        hy | hy | ⟨-, hy⟩
      · exact hsemS _ es x ⟨[], by simp⟩ hy
      · exact hsemW _ es x ⟨[], by simp⟩ hy
      · exact hfaw x hy
  · -- returned words
    refine ⟨fun fn' es' vs' hf' hw'' ↦ ?_, fun fn' hf' vs' hv ↦ ?_⟩
    · rw [hf] at hf'
      cases hf'
      rw [hw] at hw''
      cases hw''
      rw [hpar, hvs] at hretm hretv hreteq
      rw [List.map_append]
      exact ⟨hretm, hretv, hreteq⟩
    · rw [hf] at hf'
      cases hf'
      exact hI.vgFree vs' hv

end Node

/-! ## The tree -/

section Tree

variable {P : Core.Program} {rd : Reader} {hc : FnId → HCert} {D : SemD} {pows : FnId → PowTree}
  {csigs : FnId → List (FnId × HSig)}

mutual
theorem tree_ok (hcert : ∀ f fn, P.find? f = some fn → CertOk (pows f) hc D (csigs f) f fn) :
    ∀ (g : List E) (t : Tree) {args rets : List E}, t.Valid P rd args rets →
      t.AllAt (kidG P hc D.vg) (NodeFacts P rd hc D csigs) g →
      t.AllAt (certSpec P rd hc D).kid (NodeOk P (certSpec P rd hc D)) g ∧ RetOk P rd hc D t
  | g, .node f σ bufs kids, args, rets, hv, hT => by
    obtain ⟨fn, hf, -, es, vs, hw, -, hh, hkv⟩ := hv
    simp only [Tree.AllAt, NodeFacts] at hT
    obtain ⟨hI, hks⟩ := hT
    obtain ⟨hko, hkid⟩ := kids_ok hcert (kidG P hc D.vg g (.node f σ bufs kids)) (calls es) kids 0 hkv hks
    obtain ⟨hio, hr⟩ := node_ok hcert hf hw hh (hI fn hf) fun hc' ↦ by simpa using hkid hc'
    refine ⟨?_, hr⟩
    simp only [Tree.AllAt, NodeOk]
    refine ⟨⟨fn, hf, ?_⟩, hko⟩
    have hpe : pathEvs σ fn.body = es := by simp [pathEvs, hw]
    rw [hpe]
    exact hio
  | _, .phantom f σ, _, _, hv, _ => by simp [Tree.Valid] at hv

theorem kids_ok (hcert : ∀ f fn, P.find? f = some fn → CertOk (pows f) hc D (csigs f) f fn) {σ : Val}
    (k : ℕ → List E) :
    ∀ (cs : List Call) (ks : List Tree) (i : ℕ), Tree.KidsValid P rd σ cs ks →
      Tree.AllKidsAt (kidG P hc D.vg) (NodeFacts P rd hc D csigs) k i ks →
      Tree.AllKidsAt (certSpec P rd hc D).kid (NodeOk P (certSpec P rd hc D)) k i ks ∧
      ∀ {j : ℕ} {c : Call}, cs[j]? = some c → ∃ kt, ks[j]? = some kt ∧ kt.name = c.f ∧
        (c.taken = true → kt.Valid P rd (c.args.map σ) (c.rets.map σ) ∧ RetOk P rd hc D kt) ∧
        (c.taken = false → ∃ f σ', kt = .phantom f σ')
  | [], [], _, _, _ => ⟨by simp [Tree.AllKidsAt], fun hc ↦ by simp at hc⟩
  | [], _ :: _, _, h, _ => by simp [Tree.KidsValid] at h
  | _ :: _, [], _, h, _ => by simp [Tree.KidsValid] at h
  | c :: cs, kt :: ks, i, h, hT => by
    simp only [Tree.KidsValid] at h
    obtain ⟨hn, hv, hr⟩ := h
    simp only [Tree.AllKidsAt] at hT
    obtain ⟨hk1, hk2⟩ := hT
    obtain ⟨hrest, hget⟩ := kids_ok hcert k cs ks (i + 1) hr hk2
    have hkc : kt.AllAt (certSpec P rd hc D).kid (NodeOk P (certSpec P rd hc D)) (k i) ∧
        (c.taken = true → kt.Valid P rd (c.args.map σ) (c.rets.map σ) ∧ RetOk P rd hc D kt) ∧
        (c.taken = false → ∃ f σ', kt = .phantom f σ') := by
      cases ht : c.taken
      · rw [ht] at hv
        simp only [Bool.false_eq_true, ↓reduceIte] at hv
        obtain ⟨⟨f', σ', rfl⟩, -⟩ := hv
        refine ⟨?_, fun h ↦ absurd h (by simp), fun _ ↦ ⟨f', σ', rfl⟩⟩
        simp only [Tree.AllAt, NodeOk, certSpec]
        exact fun _ h ↦ h
      · rw [ht] at hv
        simp only [↓reduceIte] at hv
        have := tree_ok hcert (k i) kt hv hk1
        exact ⟨this.1, fun _ ↦ ⟨hv, this.2⟩, fun h ↦ absurd h (by simp)⟩
    refine ⟨by simp only [Tree.AllKidsAt]; exact ⟨hkc.1, hrest⟩, fun {j c'} hc ↦ ?_⟩
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      exact ⟨kt, rfl, hn, hkc.2.1, hkc.2.2⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hc ⊢
      exact hget hc
end

/-- **A valid tree whose nodes have their certificates' facts is moded**, the ghost words threaded
from the root (none) down (`kidG`), the root needing nothing but `main`'s header. -/
theorem moded_of_certs (hcert : ∀ f fn, P.find? f = some fn → CertOk (pows f) hc D (csigs f) f fn)
    {T : Tree} {args rets : List E} (hv : T.Valid P rd args rets)
    (hT : T.AllAt (kidG P hc D.vg) (NodeFacts P rd hc D csigs) [])
    (hroot : ∀ x, (certSpec P rd hc D).Pre [] T x → Memory.Written [] x) : T.Moded P :=
  Tree.moded_of_nodeOk (tree_ok hcert [] T hv hT).1 hroot

/-- **A root without preconditions needs nothing**: its signature names no precondition cell, run,
pointer fact or pointer run, and it has no semantic contract. -/
theorem root_of_noPre {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree}
    (h1 : (hc f).sig.pre = []) (h2 : (hc f).sig.preR = []) (h3 : (hc f).sig.preP = [])
    (h4 : (hc f).sig.prePR = []) (h5 : D.sm f = none) :
    ∀ x, (certSpec P rd hc D).Pre [] (.node f σ bufs kids) x → Memory.Written [] x := by
  rintro x ⟨fn, -, hx | ⟨S, hS, -⟩⟩
  · simp [PreSet, SigSet, PtrSigSet, viewOf, viewS, h1, h2, h3, h4] at hx
  · rw [h5] at hS
    cases hS

end Tree

end

end LeanVM.Guest.HeapModed

/-- info: 'LeanVM.Guest.HeapModed.moded_of_certs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.HeapModed.moded_of_certs
