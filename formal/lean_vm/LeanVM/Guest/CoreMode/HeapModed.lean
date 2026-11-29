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
preconditions at its parameters' words and its ghost words `gw t`; it guarantees its signature's
guarantees at its parameters' and returned words.

`moded_of_certs`: a valid tree whose every node has its certificate's facts (`NodeFacts`: its
residuals and its own parameter words at the valuation with its ghost words, its termination facts,
each call's ghost words its callee's, each back-solved product's other factor nonzero), its root
needing nothing but `main`'s header, is moded. Per node, `heapOkC_soundW` (its callees' returned
words from their own soundness, bottom-up) gives every read written before it among the
preconditions, the path's writes and the callees' guarantees: the node's `InstOk`.
-/

namespace LeanVM.Guest.HeapModed

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.CoreMode
open LeanVM.Guest.Exec (PowTree)
open LeanVM.Guest.Bridge (stmtsOf walk_atomS evsC)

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

/-- The program's heap signatures: each function's own. -/
def sigG (hc : String → HCert) (f : String) : HSig := (hc f).sig

/-- **A function's certificate checks**: `heapOkC` at the program's signatures, its powers' table,
no frame run cell guaranteed, no word at a cell, its stores of named values, its heap hints within
their counts. -/
structure CertOk (pows : PowTree) (hc : String → HCert) (f : String) (fn : Fn) : Prop where
  heap : heapOkC pows (sigG hc) fn (hc f) = true
  powsOk : pows.Ok
  stores : Compiler.storesNamedB (fun d p off ↦ ((hc f).readWit d p off).isSome) fn = true
  hints : hintsLenB fn = true
  fas : (hc f).fas = []
  ders : (hc f).ders = []

theorem noGhost_of {pows : PowTree} {sigOf : String → HSig} {f : Fn} {H : HCert}
    (h : heapOkC pows sigOf f H = true) : noGhost f = true := by
  rcases heapOkC_cases h with ⟨-, h1⟩ | ⟨hs, -⟩
  · simp only [heapOkC1, Bool.and_eq_true] at h1
    exact h1.1.1.2
  · simp only [splitOk, Bool.and_eq_true] at hs
    exact hs.1.1.1.1.1.1.2

theorem find_name {P : Core.Program} {f : String} {fn : Fn} (h : P.find? f = some fn) : fn.name = f := by
  have := List.find?_some h
  simpa using this

/-! ## The specification -/

/-- **The certificates' heap specification**, at the ghost words `gw`: a node needs its
preconditions at its parameters' and ghost words, and guarantees its guarantees at its parameters'
and returned words. -/
def certSpec (P : Core.Program) (rd : Reader) (hc : String → HCert) (gw : Tree → List E) : HeapSpec where
  Pre t x := match t with
    | .node f σ _ _ => ∃ fn, P.find? f = some fn ∧ PreSet rd (hc f).sig (fn.params.map σ ++ gw t) x
    | .phantom .. => False
  Post t x := match t with
    | .node f σ _ _ => ∃ fn es vs, P.find? f = some fn ∧ walk σ fn.body = .ret es vs ∧
        PostSet rd (hc f).sig ((fn.params ++ vs).map σ) x
    | .phantom .. => False

/-- **A node's certificate facts** (function `fn`, ghost words `gw t`): its residuals and its own
parameter words at the valuation with its ghost words, its termination facts, each entered call's
ghost words its callee's, each back-solved product's other factor nonzero. -/
structure InstFacts (rd : Reader) (hc : String → HCert) (gw : Tree → List E) (t : Tree) (f : String) (σ : Val)
    (kids : List Tree) (fn : Fn) : Prop where
  len : (gw t).length = (hc f).sig.ghosts
  res : ResF (hc f) (withGhosts σ (gw t))
  gwOk : GwOk (hc f).sig rd (withGhosts σ (gw t))
  entry : EntryF (hc f) (fn.params.map σ)
  link : ∀ pre g args rets rest t', pathEvs σ fn.body = pre ++ .call g args rets :: rest →
    kids[(calls pre).length]? = some t' → gargsW (hc f) (withGhosts σ (gw t)) g args = gw t'
  mulL : ∀ pre d a b rest, pathEvs σ fn.body = pre ++ .atom (.mul d a b) :: rest → ¬ NamedBy fn.params pre a →
    σ b ≠ 0
  mulR : ∀ pre d a b rest, pathEvs σ fn.body = pre ++ .atom (.mul d a b) :: rest → ¬ NamedBy fn.params pre b →
    σ a ≠ 0

/-- A node's certificate facts, at its function. -/
def NodeFacts (P : Core.Program) (rd : Reader) (hc : String → HCert) (gw : Tree → List E) : Tree → Prop
  | .node f σ bufs kids => ∀ fn, P.find? f = some fn → InstFacts rd hc gw (.node f σ bufs kids) f σ kids fn
  | .phantom .. => True

/-- A node's returned words' facts at its signature. -/
def RetOk (P : Core.Program) (rd : Reader) (hc : String → HCert) : Tree → Prop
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

theorem postSet_sub {sigOf : String → HSig} {H : HCert} {rd : Reader} {σ : Val} {ws0 : List E}
    {es : List Ev} {vs : List V} (h : PostOkW sigOf H rd σ ws0 es vs) :
    ∀ x, PostSet rd H.sig (ws0 ++ vs.map σ) x → WrittenC sigOf H rd σ ws0 es x := by
  obtain ⟨h1, h2, h3, -⟩ := h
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

variable {P : Core.Program} {rd : Reader} {hc : String → HCert} {pows : String → PowTree}
  {gw : Tree → List E}

/-- **A node's heap facts from its certificate**, its callees' returned words given. -/
theorem node_ok (hcert : ∀ f fn, P.find? f = some fn → CertOk (pows f) hc f fn)
    {f : String} {σ : Val} {bufs : List ℕ} {kids : List Tree} {fn : Fn} (hf : P.find? f = some fn)
    {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs) (hh : ∀ e ∈ es, e.Holds rd σ)
    (hI : InstFacts rd hc gw (.node f σ bufs kids) f σ kids fn)
    (hkid : ∀ {i : ℕ} {c : Call}, (calls es)[i]? = some c → ∃ k, kids[i]? = some k ∧ k.name = c.f ∧
      (c.taken = true → k.Valid P rd (c.args.map σ) (c.rets.map σ) ∧ RetOk P rd hc k) ∧
      (c.taken = false → ∃ f σ', k = .phantom f σ')) :
    InstOk (certSpec P rd hc gw) (.node f σ bufs kids) fn.params σ kids es ∧
      RetOk P rd hc (.node f σ bufs kids) := by
  set t : Tree := .node f σ bufs kids with ht
  set S := certSpec P rd hc gw
  have hC := hcert f fn hf
  set σ' := withGhosts σ (gw t) with hσ'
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
  have hself : sigG hc fn.name = (hc f).sig := by rw [find_name hf]; rfl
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
  have hM : ∀ e ∈ es, EvM (sigG hc) rd σ' e := by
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
      simp only [EvM, sigG, List.map_append, ha, hr, ← hpk, ← hvk]
      simp only [List.map_append] at h2 h3
      exact ⟨h1, h2, h3⟩
    | _ => trivial
  obtain ⟨hreads, -, hretm, hretv, hreteq⟩ := heapOkC_sound hC.powsOk hC.heap hself hw' hh' hM
    (by rw [hpar]; exact hI.entry) hI.res (derOk_nil hC.ders rd σ') hI.gwOk
  have hpost := heapOkC_soundW hC.powsOk hC.heap hself hw' hh' hM (by rw [hpar]; exact hI.entry) hI.res
    (derOk_nil hC.ders rd σ') hI.gwOk hC.fas
  -- what the certificate's written cells are in the specification
  have hconv : ∀ pre x, (∃ rest, es = pre ++ rest) →
      WrittenC (sigG hc) (hc f) rd σ' (fn.params.map σ') pre x → Avail S t fn.params σ kids pre x := by
    rintro pre x ⟨rest, hes⟩ (hx | ⟨e, he, hx⟩)
    · rw [ownG_withGhosts hI.len, hpar] at hx
      exact Or.inl ⟨fn, hf, hx⟩
    · have hees : e ∈ es := by rw [hes]; exact List.mem_append_left _ he
      cases e with
      | atom a =>
        cases a with
        | load d p off =>
          simp only [EvW, CoreMode.Writes] at hx
          refine Or.inr (Or.inl ⟨_, he, ?_⟩)
          simp only [Ev.heapW, Memory.cellAt]
          rw [hx, CoreMode.cellAt, hevu _ hees p (by simp [Ev.uses, atomUses])]
        | hint h =>
          simp only [EvW, CoreMode.Writes] at hx
          obtain ⟨p, off, len, hhp, k, hk, rfl⟩ := hx
          have hst := walk_atomS (σ := σ) fn.body (by rw [hw]; exact hees)
          have hl : hintLenOk h = true := by
            have := List.all_eq_true.mp hC.hints _ hst
            simpa using this
          obtain ⟨n, hn, hle⟩ := heapDest_of hl hhp
          refine Or.inr (Or.inl ⟨_, he, p, off, n, hn, k, by omega, ?_⟩)
          rw [CoreMode.cellAt, Memory.cellAt,
            hevu _ hees p (by simpa [Ev.uses, atomUses] using hintHeap_uses hhp)]
        | _ => simp [EvW, CoreMode.Writes] at hx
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
        simp only [sigG, List.map_append, ha, hr] at hx
        simpa only [List.map_append, hpk, hvk] using hx
      | inK _ => simp [EvW] at hx
      | skip _ _ => simp [EvW] at hx
  have hreads' : ∀ pre e rest, es = pre ++ e :: rest →
      ReqOk (sigG hc) (hc f) rd σ' (WrittenC (sigG hc) (hc f) rd σ' (fn.params.map σ') pre) e :=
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
    have := hconv pre _ ⟨_, hes⟩ (hr _ (by simp only [Reads]; exact ⟨hsome, rfl⟩))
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
    have := hconv pre _ ⟨_, hes⟩ (hr _ (by simp only [Reads]; exact ⟨i, by omega, rfl⟩))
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
      | call g args rets =>
        obtain ⟨σk, bk, kk, fnk, esk, vsk, hk2, hfk, hpk, -, -, -⟩ := hcallKid pre g args rets rest hes
        rw [hk'] at hk2
        cases hk2
        obtain ⟨fnk', hfk', hx⟩ := hx
        rw [hfk] at hfk'
        cases hfk'
        have hr := hreads' pre _ rest hes
        simp only [ReqOk, CallReq] at hr
        have hdd : DerDef (hc f) rd σ' g args := fun k _ c hc ↦ by simp [hC.ders] at hc
        obtain ⟨-, h1, h2⟩ := hr.2 hdd
        have hees : Ev.call g args rets ∈ es := by rw [hes]; simp
        have ha : args.map σ' = args.map σ :=
          List.map_congr_left fun v hv ↦ hevu _ hees v (by simp [Ev.uses, hv])
        rw [ha, hI.link pre g args rets rest _ (by rw [hpe]; exact hes) hk', ← hpk] at h1 h2
        exact hconv pre x ⟨_, hes⟩ (preSet_sub h1 h2 x hx)
      | skip g args => simp [Ev.call?] at hc'; subst hc'; simp at htk
      | atom _ => simp [Ev.call?] at hc'
      | inK _ => simp [Ev.call?] at hc'
  · -- post
    rintro x ⟨fn', es', vs', hf', hw'', hx⟩
    rw [hf] at hf'
    cases hf'
    rw [hw] at hw''
    cases hw''
    have := postSet_sub hpost x (by rw [hpar, hvs, ← List.map_append]; exact hx)
    exact hconv es x ⟨[], by simp⟩ this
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

variable {P : Core.Program} {rd : Reader} {hc : String → HCert} {pows : String → PowTree}
  {gw : Tree → List E}

mutual
theorem tree_ok (hcert : ∀ f fn, P.find? f = some fn → CertOk (pows f) hc f fn) :
    ∀ (t : Tree) {args rets : List E}, t.Valid P rd args rets → t.AllNodes (NodeFacts P rd hc gw) →
      t.AllNodes (NodeOk P (certSpec P rd hc gw)) ∧ RetOk P rd hc t
  | .node f σ bufs kids, args, rets, hv, hT => by
    obtain ⟨fn, hf, -, es, vs, hw, -, hh, hkv⟩ := hv
    simp only [Tree.AllNodes, NodeFacts] at hT
    obtain ⟨hI, hks⟩ := hT
    obtain ⟨hko, hkid⟩ := kids_ok hcert (calls es) kids hkv hks
    obtain ⟨hio, hr⟩ := node_ok hcert hf hw hh (hI fn hf) hkid
    refine ⟨?_, hr⟩
    simp only [Tree.AllNodes, NodeOk]
    refine ⟨⟨fn, hf, ?_⟩, hko⟩
    have hpe : pathEvs σ fn.body = es := by simp [pathEvs, hw]
    rw [hpe]
    exact hio
  | .phantom f σ, _, _, hv, _ => by simp [Tree.Valid] at hv

theorem kids_ok (hcert : ∀ f fn, P.find? f = some fn → CertOk (pows f) hc f fn) {σ : Val} :
    ∀ (cs : List Call) (ks : List Tree), Tree.KidsValid P rd σ cs ks → Tree.AllKids (NodeFacts P rd hc gw) ks →
      Tree.AllKids (NodeOk P (certSpec P rd hc gw)) ks ∧
      ∀ {i : ℕ} {c : Call}, cs[i]? = some c → ∃ k, ks[i]? = some k ∧ k.name = c.f ∧
        (c.taken = true → k.Valid P rd (c.args.map σ) (c.rets.map σ) ∧ RetOk P rd hc k) ∧
        (c.taken = false → ∃ f σ', k = .phantom f σ')
  | [], [], _, _ => ⟨by simp [Tree.AllKids], fun hc ↦ by simp at hc⟩
  | [], _ :: _, h, _ => by simp [Tree.KidsValid] at h
  | _ :: _, [], h, _ => by simp [Tree.KidsValid] at h
  | c :: cs, k :: ks, h, hT => by
    simp only [Tree.KidsValid] at h
    obtain ⟨hn, hv, hr⟩ := h
    simp only [Tree.AllKids] at hT
    obtain ⟨hk1, hk2⟩ := hT
    obtain ⟨hrest, hget⟩ := kids_ok hcert cs ks hr hk2
    have hkc : k.AllNodes (NodeOk P (certSpec P rd hc gw)) ∧
        (c.taken = true → k.Valid P rd (c.args.map σ) (c.rets.map σ) ∧ RetOk P rd hc k) ∧
        (c.taken = false → ∃ f σ', k = .phantom f σ') := by
      cases ht : c.taken
      · rw [ht] at hv
        simp only [Bool.false_eq_true, ↓reduceIte] at hv
        obtain ⟨⟨f', σ', rfl⟩, -⟩ := hv
        refine ⟨?_, fun h ↦ absurd h (by simp), fun _ ↦ ⟨f', σ', rfl⟩⟩
        simp only [Tree.AllNodes, NodeOk, certSpec]
        exact fun _ h ↦ h
      · rw [ht] at hv
        simp only [↓reduceIte] at hv
        have := tree_ok hcert k hv hk1
        exact ⟨this.1, fun _ ↦ ⟨hv, this.2⟩, fun h ↦ absurd h (by simp)⟩
    refine ⟨by simp only [Tree.AllKids]; exact ⟨hkc.1, hrest⟩, fun {i c'} hc ↦ ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      exact ⟨k, rfl, hn, hkc.2.1, hkc.2.2⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hc ⊢
      exact hget hc
end

/-- **A valid tree whose nodes have their certificates' facts is moded**, its root needing
nothing but `main`'s header. -/
theorem moded_of_certs (hcert : ∀ f fn, P.find? f = some fn → CertOk (pows f) hc f fn)
    {T : Tree} {args rets : List E} (hv : T.Valid P rd args rets) (hT : T.AllNodes (NodeFacts P rd hc gw))
    (hroot : ∀ x, (certSpec P rd hc gw).Pre T x → Memory.Written [] x) : T.Moded P :=
  Tree.moded_of_nodeOk (tree_ok hcert T hv hT).1 hroot

/-- **A root without preconditions needs nothing**: its signature names no precondition cell, run,
pointer fact or pointer run. -/
theorem root_of_noPre {f : String} {σ : Val} {bufs : List ℕ} {kids : List Tree}
    (h1 : (hc f).sig.pre = []) (h2 : (hc f).sig.preR = []) (h3 : (hc f).sig.preP = [])
    (h4 : (hc f).sig.prePR = []) :
    ∀ x, (certSpec P rd hc gw).Pre (.node f σ bufs kids) x → Memory.Written [] x := by
  rintro x ⟨fn, -, hx⟩
  simp [PreSet, SigSet, PtrSigSet, h1, h2, h3, h4] at hx

end Tree

end

end LeanVM.Guest.HeapModed

/-- info: 'LeanVM.Guest.HeapModed.moded_of_certs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.HeapModed.moded_of_certs
