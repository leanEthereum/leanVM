/-
  LeanVM.Guest.CoreMode.HeapModed

  A moded evaluation from the heap certificates: each function's `heapOkC` at the program's
  heap signatures, composed over a valid tree (`Core.Memory.ModedCompose`).
-/

module

public import LeanVM.Guest.CoreMode.HeapCSound
public import LeanVM.Guest.CoreMode.WalkS
public import LeanVM.Core.Memory.ModedCompose
public import LeanVM.Core.Memory.Retemp
public import LeanVM.Compiler.StoresNamed

/-!
# Modedness from the heap certificates

Each function `f` has a heap certificate `hc f` (`HCert`), checked by `heapOkC` against the
program's heap signatures `sigG hc` (each function's own: a caller's view of a callee is the
callee's signature), with no frame run cell guaranteed (`fas = []`) and no word at a cell
(`ders = []`), its loads not named reads storing named values (`Compiler.storesNamedB`), its heap
hints' destinations within their counts (`hintsLenB`): `CertOk`.

The heap specification of the certificates (`certSpec`): a node needs its signature's
preconditions at its parameters' words and its ghost words (threaded from the root: a callee's are
its caller's monomials for them, `kidG`); it guarantees its signature's
guarantees at its parameters' and returned words.

`moded_of_certs`: a valid tree whose every node has its certificate's facts (`NodeFacts`: its
residuals and its own parameter words at the valuation with its ghost words, its termination facts,
each back-solved product's other factor nonzero), its root
needing nothing but `main`'s header, is moded. Per node, `heapOkC_soundP` (its callees' returned
words from their own soundness, bottom-up) gives every read written before it among the
preconditions, the path's writes and the callees' guarantees: the node's `InstOk`.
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

theorem sigL_of_any {hc : FnId → HCert} {cs : List (FnId × HSig)} (hL : ∀ p ∈ cs, (hc p.1).sig = p.2)
    {g : FnId} (h : cs.any (·.1 == g) = true) : sigL cs g = (hc g).sig := by
  obtain ⟨p, hp⟩ : ∃ p, cs.find? (·.1 == g) = some p := Option.isSome_iff_exists.mp (by
    rw [List.find?_isSome]; simpa using h)
  have h1 : p.1 = g := by simpa using List.find?_some hp
  rw [sigL, hp, Option.elim_some, ← hL p (List.mem_of_find?_eq_some hp), h1]

/-- **A caller's view is its callees' own signatures**: each entry the callee's own, every callee
listed. -/
theorem agree_of {hc : FnId → HCert} {cs : List (FnId × HSig)} {body : List Stmt}
    (hL : ∀ p ∈ cs, (hc p.1).sig = p.2) (hb : calledInB cs body = true) :
    ∀ g, CalledIn g body → sigL cs g = (hc g).sig := by
  rintro g ⟨t, ht, a, r, hcs⟩
  have := List.all_eq_true.mp hb t ht
  cases t with
  | call g' a' r' =>
    obtain ⟨rfl, -, -⟩ := hcs
    exact sigL_of_any hL this
  | callIf c g' a' =>
    obtain ⟨rfl, -, -⟩ := hcs
    exact sigL_of_any hL this
  | dispatch x fs a' r' =>
    obtain ⟨hg, -, -⟩ := hcs
    exact sigL_of_any hL (List.all_eq_true.mp this g hg)
  | _ => exact hcs.elim

/-- **A function's certificate checks**: `heapOkC` at its view of its callees' signatures `cs`, which
are their own (and its own its own), its powers' table,
its frame run cells within their runs, no word at a cell, its stores of named values, its heap hints
within their counts. -/
structure CertOk (pows : PowTree) (hc : FnId → HCert) (cs : List (FnId × HSig)) (f : FnId) (fn : Fn) :
    Prop where
  heap : heapOkC pows (sigL cs) fn (hc f) = true
  self : sigL cs f = (hc f).sig
  /-- Each entry of the view is the callee's own signature. -/
  agreeL : ∀ p ∈ cs, (hc p.1).sig = p.2
  /-- Every callee has an entry. -/
  called : calledInB cs fn.body = true
  powsOk : pows.Ok
  stores : Compiler.storesNamedB (fun d p off ↦ ((hc f).readWit d p off).isSome) fn = true
  hints : hintsLenB fn = true
  fasIn : fasInRunB (hc f) fn = true
  ders : (hc f).ders = []
  /-- No frame run cell at a read. -/
  far : (hc f).far = []
  /-- No frame run cell at a call. -/
  fac : (hc f).fac = []

theorem noGhost_of {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert}
    (h : heapOkC pows sigOf f H = true) : noGhost f = true := by
  rcases heapOkC_cases h with ⟨-, h1⟩ | ⟨hs, -⟩
  · simp only [heapOkC1, Bool.and_eq_true] at h1
    exact h1.1.1.2
  · simp only [splitOk, Bool.and_eq_true] at hs
    exact hs.1.1.1.1.1.1.2

/-! ## The specification -/

/-- **The ghost words of callee `i`** of a node with ghost words `g`: the caller's monomials for the
callee of its `i`-th frame set up (`gargsW`), at its valuation with its ghost words. -/
noncomputable def kidG (P : Core.Program) (hc : FnId → HCert) : List E → Tree → ℕ → List E
  | g, .node f σ _ _, i => match P.find? f with
    | some fn => match (calls (pathEvs σ fn.body))[i]? with
      | some c => gargsW (hc f) (withGhosts σ g) c.f c.args
      | none => []
    | none => []
  | _, .phantom .., _ => []

/-- **The certificates' heap specification**, a node's context its ghost words (the root's none,
a callee's its caller's `gargsW`, `kidG`): a node needs its preconditions at its parameters' and
ghost words, and guarantees its guarantees at its parameters' and returned words. -/
noncomputable def certSpec (P : Core.Program) (rd : Reader) (hc : FnId → HCert) : HeapSpec (List E) where
  Pre g t x := match t with
    | .node f σ _ _ => ∃ fn, P.find? f = some fn ∧ PreSet rd (hc f).sig (fn.params.map σ ++ g) x
    | .phantom .. => False
  Post t x := match t with
    | .node f σ _ _ => ∃ fn es vs, P.find? f = some fn ∧ walk σ fn.body = .ret es vs ∧
        PostSet rd (hc f).sig ((fn.params ++ vs).map σ) x
    | .phantom .. => False
  kid := kidG P hc

/-- **A node's certificate facts** (function `fn`, ghost words `g`): its residuals and its own
parameter words at the valuation with its ghost words, its termination facts, each back-solved
product's other factor nonzero. -/
structure InstFacts (rd : Reader) (hc : FnId → HCert) (g : List E) (f : FnId) (σ : Val) (fn : Fn) : Prop where
  len : g.length = (hc f).sig.ghosts
  res : ResF (hc f) (withGhosts σ g)
  gwOk : GwOk (hc f).sig rd (withGhosts σ g)
  entry : EntryF (hc f) (fn.params.map σ)
  mulL : ∀ pre d a b rest, pathEvs σ fn.body = pre ++ .atom (.mul d a b) :: rest → ¬ NamedBy fn.params pre a →
    σ b ≠ 0
  mulR : ∀ pre d a b rest, pathEvs σ fn.body = pre ++ .atom (.mul d a b) :: rest → ¬ NamedBy fn.params pre b →
    σ a ≠ 0

/-- A node's certificate facts at its ghost words, at its function. -/
def NodeFacts (P : Core.Program) (rd : Reader) (hc : FnId → HCert) : List E → Tree → Prop
  | g, .node f σ _ _ => ∀ fn, P.find? f = some fn → InstFacts rd hc g f σ fn
  | _, .phantom .. => True

/-- A node's returned words' facts at its signature. -/
def RetOk (P : Core.Program) (rd : Reader) (hc : FnId → HCert) : Tree → Prop
  | .node f σ _ _ => ∀ fn es vs, P.find? f = some fn → walk σ fn.body = .ret es vs →
      RetMOk (hc f).sig (fn.params.map σ) (vs.map σ) ∧ RetVOk rd (hc f).sig ((fn.params ++ vs).map σ) ∧
        RetEqOk (hc f).sig ((fn.params ++ vs).map σ)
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

variable {P : Core.Program} {rd : Reader} {hc : FnId → HCert} {pows : FnId → PowTree}
  {csigs : FnId → List (FnId × HSig)}

/-- **A node's heap facts from its certificate**, its callees' returned words given. -/
theorem node_ok (hcert : ∀ f fn, P.find? f = some fn → CertOk (pows f) hc (csigs f) f fn)
    {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {fn : Fn} (hf : P.find? f = some fn)
    {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs) (hh : ∀ e ∈ es, e.Holds rd σ)
    {g : List E} (hI : InstFacts rd hc g f σ fn)
    (hkid : ∀ {i : ℕ} {c : Call}, (calls es)[i]? = some c → ∃ k, kids[i]? = some k ∧ k.name = c.f ∧
      (c.taken = true → k.Valid P rd (c.args.map σ) (c.rets.map σ) ∧ RetOk P rd hc k) ∧
      (c.taken = false → ∃ f σ', k = .phantom f σ')) :
    InstOk (certSpec P rd hc) ((certSpec P rd hc).Pre g (.node f σ bufs kids))
        ((certSpec P rd hc).Post (.node f σ bufs kids))
        (fun i t' ↦ (certSpec P rd hc).Pre (kidG P hc g (.node f σ bufs kids) i) t') fn.params σ kids es ∧
      RetOk P rd hc (.node f σ bufs kids) := by
  set S := certSpec P rd hc
  set A := S.Pre g (.node f σ bufs kids)
  have hC := hcert f fn hf
  set sg := sigL (csigs f) with hsg
  have hag : ∀ gn a r, Ev.call gn a r ∈ es → sg gn = (hc gn).sig := fun gn a r h ↦ by
    obtain ⟨t, ht, hcs⟩ := walk_callS (σ := σ) fn.body (by rw [hw]; exact h)
    exact agree_of hC.agreeL hC.called gn ⟨t, ht, a, r, hcs⟩
  set σ' := withGhosts σ g with hσ'
  have hng := noGhost_of hC.heap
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
  have hself : sg fn.id = (hc f).sig := by rw [Program.id_of_find? hf]; exact hC.self
  -- the kid of an entered call is a node of the callee, valid at the call's words
  have hcallKid : ∀ pre g args rets rest, es = pre ++ .call g args rets :: rest →
      ∃ σk bk kk fnk esk vsk, kids[(calls pre).length]? = some (.node g σk bk kk) ∧
        P.find? g = some fnk ∧ fnk.params.map σk = args.map σ ∧ walk σk fnk.body = .ret esk vsk ∧
        vsk.map σk = rets.map σ ∧ RetOk P rd hc (.node g σk bk kk) := by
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
  have hM : ∀ e ∈ es, EvM (sg) rd σ' e := by
    intro e he
    cases e with
    | call g args rets =>
      obtain ⟨pre, rest, hes⟩ := List.append_of_mem he
      obtain ⟨σk, bk, kk, fnk, esk, vsk, -, hfk, hpk, hwk, hvk, hkr⟩ := hcallKid pre g args rets rest hes
      obtain ⟨h1, h2, h3⟩ := hkr fnk esk vsk hfk hwk
      have ha : args.map σ' = args.map σ :=
        List.map_congr_left fun v hv ↦ hevu _ he v (by simp [Ev.uses, hv])
      have hr : rets.map σ' = rets.map σ :=
        List.map_congr_left fun v hv ↦ hevu _ he v (by simp [Ev.uses, hv])
      simp only [EvM, hag g args rets he, List.map_append, ha, hr, ← hpk, ← hvk]
      simp only [List.map_append] at h2 h3
      exact ⟨h1, h2, h3⟩
    | _ => trivial
  have hP := heapOkC_soundP hC.powsOk hC.heap hself hw' hh'
    (by rw [hpar]; exact hI.entry) hI.res (derOk_nil hC.ders rd σ') hI.gwOk
  obtain ⟨⟨hpost, -⟩, hretm, hretv, hreteq⟩ := hP.2 hM
  have hreads := readsOkC_of_P hP.1 hM
  -- what the certificate's written cells are in the specification
  have hconv : ∀ pre x, (∃ rest, es = pre ++ rest) →
      WrittenC (sg) (hc f) rd σ' (fn.params.map σ') pre x → Avail S A fn.params σ kids pre x := by
    rintro pre x ⟨rest, hes⟩ (hx | ⟨e, he, hx⟩)
    · rw [ownG_withGhosts hI.len, hpar] at hx
      exact Or.inl ⟨fn, hf, hx⟩
    · have hees : e ∈ es := by rw [hes]; exact List.mem_append_left _ he
      cases e with
      | atom a =>
        replace hx : CoreMode.Writes σ' a x := hx.resolve_right (by cases a <;> simp [FaR, hC.far])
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
        refine Or.inr (Or.inr (Or.inr ⟨pre1, _, _, pre2, _, rfl, rfl, hk, fnk, esk, vsk, hfk, hwk, ?_⟩))
        have ha : args.map σ' = args.map σ :=
          List.map_congr_left fun v hv ↦ hevu _ hees v (by simp [Ev.uses, hv])
        have hr : rets.map σ' = rets.map σ :=
          List.map_congr_left fun v hv ↦ hevu _ hees v (by simp [Ev.uses, hv])
        simp only [hag g args rets hees, List.map_append, ha, hr] at hx
        simpa only [List.map_append, hpk, hvk] using hx
      | inK _ => simp [EvW] at hx
      | skip _ _ => simp [EvW] at hx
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
    have := hconv pre _ ⟨_, hes⟩ ((hr _ (by simp only [Reads]; exact ⟨hsome, rfl⟩)).resolve_right (by simp [FaR, hC.far]))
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
        obtain ⟨σk, bk, kk, fnk, esk, vsk, hk2, hfk, hpk, -, -, -⟩ := hcallKid pre gn args rets rest hes
        rw [hk'] at hk2
        cases hk2
        obtain ⟨fnk', hfk', hx⟩ := hx
        rw [hfk] at hfk'
        cases hfk'
        have hr := hreads' pre _ rest hes
        simp only [ReqOk, CallReq] at hr
        have hdd : DerDef (hc f) rd σ' gn args := fun k _ c hc ↦ by simp [hC.ders] at hc
        obtain ⟨-, h1, h2⟩ := hr.2 hdd
        have hees : Ev.call gn args rets ∈ es := by rw [hes]; simp
        have ha : args.map σ' = args.map σ :=
          List.map_congr_left fun v hv ↦ hevu _ hees v (by simp [Ev.uses, hv])
        have hkg : kidG P hc g (.node f σ bufs kids) (calls pre).length = gargsW (hc f) σ' gn args := by
          rw [hσ']
          simp only [kidG, hf, hpe, hes,
            calls_at (show (Ev.call gn args rets).call? = some ⟨gn, args, rets, true⟩ from rfl)]
        rw [ha, ← hkg, ← hpk, hag gn args rets hees] at h1 h2
        exact hconv pre x ⟨_, hes⟩ ((preSet_sub h1 h2 x hx).resolve_right (by simp [FaC, hC.fac]))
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
    rcases postSet_sub h1 h2 h3 x (by rw [hpar, hvs, ← List.map_append]; exact hx) with hx | hx
    · exact hconv es x ⟨[], by simp⟩ hx
    rcases hx with ⟨p, run, i, v, hfa, hv, ⟨a, ha, hd⟩, rfl⟩ | ⟨kp, i, run, hq, hfa, -, hle, -⟩
    · refine Or.inr (Or.inr (Or.inl ⟨p, run, i, v, hfa, hv, Or.inr ⟨_, ha, atomDst_names hd⟩, ?_⟩))
      rw [CoreMode.cellAt, Memory.cellAt, hevu _ hfa p (by simp [Ev.uses, atomUses])]
    · have hst := walk_atomS (σ := σ) fn.body (by rw [hw]; exact hfa)
      have h1 := List.all_eq_true.mp hC.fasIn _ hq
      have h2 := List.all_eq_true.mp h1 _ hst
      simp only [decide_true, Bool.not_true, Bool.false_or, Nat.blt_eq] at h2
      omega
  · -- returned words
    intro fn' es' vs' hf' hw''
    rw [hf] at hf'
    cases hf'
    rw [hw] at hw''
    cases hw''
    rw [hpar, hvs] at hretm hretv hreteq
    rw [List.map_append]
    exact ⟨hretm, hretv, hreteq⟩

end Node

/-! ## The tree -/

section Tree

variable {P : Core.Program} {rd : Reader} {hc : FnId → HCert} {pows : FnId → PowTree}
  {csigs : FnId → List (FnId × HSig)}

mutual
theorem tree_ok (hcert : ∀ f fn, P.find? f = some fn → CertOk (pows f) hc (csigs f) f fn) :
    ∀ (g : List E) (t : Tree) {args rets : List E}, t.Valid P rd args rets →
      t.AllAt (kidG P hc) (NodeFacts P rd hc) g →
      t.AllAt (certSpec P rd hc).kid (NodeOk P (certSpec P rd hc)) g ∧ RetOk P rd hc t
  | g, .node f σ bufs kids, args, rets, hv, hT => by
    obtain ⟨fn, hf, -, es, vs, hw, -, hh, hkv⟩ := hv
    simp only [Tree.AllAt, NodeFacts] at hT
    obtain ⟨hI, hks⟩ := hT
    obtain ⟨hko, hkid⟩ := kids_ok hcert (kidG P hc g (.node f σ bufs kids)) (calls es) kids 0 hkv hks
    obtain ⟨hio, hr⟩ := node_ok hcert hf hw hh (hI fn hf) fun hc' ↦ by simpa using hkid hc'
    refine ⟨?_, hr⟩
    simp only [Tree.AllAt, NodeOk]
    refine ⟨⟨fn, hf, ?_⟩, hko⟩
    have hpe : pathEvs σ fn.body = es := by simp [pathEvs, hw]
    rw [hpe]
    exact hio
  | _, .phantom f σ, _, _, hv, _ => by simp [Tree.Valid] at hv

theorem kids_ok (hcert : ∀ f fn, P.find? f = some fn → CertOk (pows f) hc (csigs f) f fn) {σ : Val} (k : ℕ → List E) :
    ∀ (cs : List Call) (ks : List Tree) (i : ℕ), Tree.KidsValid P rd σ cs ks →
      Tree.AllKidsAt (kidG P hc) (NodeFacts P rd hc) k i ks →
      Tree.AllKidsAt (certSpec P rd hc).kid (NodeOk P (certSpec P rd hc)) k i ks ∧
      ∀ {j : ℕ} {c : Call}, cs[j]? = some c → ∃ kt, ks[j]? = some kt ∧ kt.name = c.f ∧
        (c.taken = true → kt.Valid P rd (c.args.map σ) (c.rets.map σ) ∧ RetOk P rd hc kt) ∧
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
    have hkc : kt.AllAt (certSpec P rd hc).kid (NodeOk P (certSpec P rd hc)) (k i) ∧
        (c.taken = true → kt.Valid P rd (c.args.map σ) (c.rets.map σ) ∧ RetOk P rd hc kt) ∧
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
theorem moded_of_certs (hcert : ∀ f fn, P.find? f = some fn → CertOk (pows f) hc (csigs f) f fn)
    {T : Tree} {args rets : List E} (hv : T.Valid P rd args rets)
    (hT : T.AllAt (kidG P hc) (NodeFacts P rd hc) [])
    (hroot : ∀ x, (certSpec P rd hc).Pre [] T x → Memory.Written [] x) : T.Moded P :=
  Tree.moded_of_nodeOk (tree_ok hcert [] T hv hT).1 hroot

/-- **A root without preconditions needs nothing**: its signature names no precondition cell, run,
pointer fact or pointer run. -/
theorem root_of_noPre {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree}
    (h1 : (hc f).sig.pre = []) (h2 : (hc f).sig.preR = []) (h3 : (hc f).sig.preP = [])
    (h4 : (hc f).sig.prePR = []) :
    ∀ x, (certSpec P rd hc).Pre [] (.node f σ bufs kids) x → Memory.Written [] x := by
  rintro x ⟨fn, -, hx⟩
  simp [PreSet, SigSet, PtrSigSet, h1, h2, h3, h4] at hx

end Tree

end

end LeanVM.Guest.HeapModed

/-- info: 'LeanVM.Guest.HeapModed.moded_of_certs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.HeapModed.moded_of_certs
