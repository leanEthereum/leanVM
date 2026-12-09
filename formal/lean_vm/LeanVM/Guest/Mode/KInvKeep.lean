module

public import LeanVM.Guest.Mode.KInvMem
import LeanVM.Parameters.Generator
import LeanVM.Parameters.Field
import LeanVM.Semantics.Lemmas
import LeanVM.Prover.ExecuteSound

/-!
# The run keeps its tokens below the reference's

Each hint, its written cells holding no token in `τ` (`KInvLive.runHint`, `KInvLive.foldHints`), and each
instruction typed by `τ` (`KInvLive.runOp_data`; a `KECCAK` agreeing with the reference, `KInvLive.keccak`) keep
`KInvLive`; the empty run has it (`KInvLive.init`). `KAlign` is kept the same way (`KAlign.step`).
-/

namespace LeanVM.Guest.Mode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover.Exec

@[expose] public section

/-- A token of the run's `KECCAK` steps `ks`: a step that wrote one. -/
def KTok (ks : Array KStep) (w : ℕ) : Prop := w < ks.size ∧ (ks.getD w default).wrote = true

theorem TMem.weaken {P Q : ℕ → Prop} {τ : ℕ → Option ℕ} {m : Mem} (h : TMem P τ m) (hPQ : ∀ w, P w → Q w) :
    TMem Q τ m :=
  ⟨fun c w hc ↦ ⟨hPQ w (h.tok c w hc).1, (h.tok c w hc).2⟩, h.data, h.cls⟩

theorem KTok.push {ks : Array KStep} (x : KStep) {w : ℕ} (h : KTok ks w) : KTok (ks.push x) w := by
  refine ⟨by simp only [Array.size_push]; have := h.1; omega, ?_⟩
  have h2 := h.2
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt h.1, ↓reduceIte] at h2 ⊢
  exact h2

namespace KInvLive

variable {C : Ctx} {τ : ℕ → Option ℕ} {S : ℕ → KeccakState} {s s' : St}

theorem tmem (h : KInvLive C τ S s) : TMem (KTok s.keccak) τ s.mem :=
  ⟨fun c w hc ↦ ⟨⟨(h.tok c w hc).1, (h.tok c w hc).2.1⟩, (h.tok c w hc).2.2⟩, h.data, h.cls⟩

/-- **A step that changes only the memory**, monotonically, keeping its tokens below `τ`. -/
theorem ofMem (h : KInvLive C τ S s) (hle : s.mem ≤ s'.mem) (hk : s'.keccak = s.keccak) (hl : s'.live = s.live)
    (hT : TMem (KTok s.keccak) τ s'.mem) : KInvLive C τ S s' where
  kinv := h.kinv.mono hle hk hl
  alive w hw hwr hc := by
    rw [hk] at hw hwr hc; rw [hl]; exact h.alive w hw hwr hc
  tok c w hc := by rw [hk]; exact ⟨(hT.tok c w hc).1.1, (hT.tok c w hc).1.2, (hT.tok c w hc).2⟩
  data := hT.data
  cls := hT.cls

end KInvLive

/-! ## Hints -/

theorem heapBase_ptr {s s1 : St} {c b : ℕ} {what : String} (hs : s.Good) (h : heapBase s c what = .ok (b, s1)) :
    PtrAt s c b ∧ s1.mem = s.mem ∧ s1.fp = s.fp := by
  have hw : s.mem.written c = true := by
    have h' := h
    unfold heapBase at h'
    rw [bind_ok] at h'
    obtain ⟨x, hx, h'⟩ := h'
    obtain ⟨-, hg, -⟩ := St.logOr_ok hs h'
    obtain ⟨-, rfl⟩ := inK_ok hx
    cases hget : s.mem.get c with
    | some v => simp only [Mem.written, hget, Option.isSome_some]
    | none =>
      simp only [Mem.peek, hget, Option.getD_none] at hg
      have h0 : (0 : E) = ofK 0 := by simp
      rw [h0, limb_ofK] at hg
      exact absurd (by simpa using hg) (pow_ne_zero b g_ne_zero)
  obtain ⟨f, hm, p, hp, rfl, hlt⟩ := heapBase_val hs h hw
  exact ⟨⟨by simp [Mem.peek, hp], hlt⟩, hm, f.fp⟩

theorem bitsBase_dest {s s1 : St} {d : BitsDest} {len : ℕ} {what : String} {b : ℕ} (hs : s.Good)
    (h : bitsBase s d len what = .ok (b, s1)) : DestOk s (· = b) d ∧ s1.mem = s.mem ∧ s1.fp = s.fp := by
  cases d with
  | stack base =>
    simp only [bitsBase, bind_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨c, hc, rfl, rfl⟩ := h
    exact ⟨(runAt_ok hc).1.symm, rfl, rfl⟩
  | heap ptr =>
    simp only [bitsBase, bind_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨c, hc, ⟨b', s2⟩, h1, c2, hc2, hb, hs2⟩ := h
    subst hb hs2
    obtain ⟨rfl, -⟩ := cellAt_ok hc
    obtain ⟨rfl, -⟩ := runAt_ok hc2
    obtain ⟨hp, hm, hf⟩ := heapBase_ptr hs h1
    exact ⟨⟨_, hp, by simp⟩, hm, hf⟩

namespace TMem

variable {P : ℕ → Prop} {τ : ℕ → Option ℕ}

theorem withPut {s s' : St} {c : ℕ} {v : E} (hT : TMem P τ s.mem) (e : s.withMem (·.put c v) = .ok s')
    (hc : τ c = none) : TMem P τ s'.mem := by
  obtain ⟨m, hm, rfl⟩ := St.withMem_ok e
  exact hT.put hm hc

theorem withRun {s s' : St} {b : ℕ} {vs : List E} (hT : TMem P τ s.mem) (e : s.withMem (LeanVM.Prover.Exec.putRun b vs) = .ok s')
    (hc : ∀ k < vs.length, τ (b + k) = none) : TMem P τ s'.mem := by
  obtain ⟨m, hm, rfl⟩ := St.withMem_ok e
  exact hT.putRun hm hc

theorem allocate {s s' : St} {ptr size : ℕ} (hT : TMem P τ s.mem) (e : LeanVM.Prover.Exec.allocate s ptr size = .ok s')
    (hc : τ (s.fp + ptr) = none) : TMem P τ s'.mem := by
  unfold LeanVM.Prover.Exec.allocate at e
  rw [bind_ok] at e
  obtain ⟨cell, hcell, e⟩ := e
  dsimp only at e
  split at e
  · cases e
  · rw [bind_ok] at e
    obtain ⟨s1, h1, e⟩ := e
    simp only [pure_ok] at e
    subst e
    obtain ⟨m, hm, rfl⟩ := St.withMem_ok h1
    obtain ⟨rfl, -⟩ := cellAt_ok hcell
    split_ifs at hm
    · exact (hT.ensure _).put hm hc
    · exact hT.put hm hc

theorem destCell {s : St} {d : BitsDest} {off n b : ℕ} (hb : DestOk s (· = b) d)
    (hd : ∀ c, HintDests.DestCell s d off n c → τ c = none) : ∀ k < n, τ (b + off + k) = none :=
  fun k hk ↦ hd _ ⟨b, hb, k, hk, rfl⟩

theorem destCell0 {s : St} {d : BitsDest} {n b : ℕ} (hb : DestOk s (· = b) d)
    (hd : ∀ c, HintDests.DestCell s d 0 n c → τ c = none) : ∀ k < n, τ (b + k) = none :=
  fun k hk ↦ hd _ ⟨b, hb, k, hk, by simp⟩

/-- **A hint keeps the tokens below `τ`**, the cells it writes holding none in `τ`. -/
theorem runHint {C : Ctx} {s s' : St} {h : Hint} (hT : TMem P τ s.mem) (hs : s.Good)
    (e : LeanVM.Prover.Exec.runHint C s h = .ok s') (hd : ∀ c, HintDests s h c → τ c = none) : TMem P τ s'.mem := by
  have len : ∀ {n : ℕ} {f : ℕ → E}, ((List.range n).map f).length = n := by simp
  cases h with
  | frameAddress offset =>
    simp only [LeanVM.Prover.Exec.runHint, bind_ok, pure_ok] at e
    obtain ⟨c, -, rfl⟩ := e
    exact hT
  | alloc ptr size => exact hT.allocate e (hd _ rfl)
  | allocDyn ptr size =>
    simp only [LeanVM.Prover.Exec.runHint, bind_ok] at e
    obtain ⟨c, -, sz, -, ⟨n, s1⟩, h1, e⟩ := e
    obtain ⟨D, rfl⟩ := St.logOr_dl h1
    dsimp only at e
    exact TMem.allocate (s := { s with dl := D }) hT e (hd _ rfl)
  | allocArm ptr sel sizes =>
    simp only [LeanVM.Prover.Exec.runHint, bind_ok] at e
    obtain ⟨c, -, x, -, ⟨k, s1⟩, h1, e⟩ := e
    obtain ⟨D, rfl⟩ := St.logOr_dl h1
    dsimp only at e
    split at e
    · exact TMem.allocate (s := { s with dl := D }) hT e (hd _ rfl)
    · simp at e
  | cellAddress ptr cell =>
    simp only [LeanVM.Prover.Exec.runHint, bind_ok] at e
    obtain ⟨c, -, p, hp, e⟩ := e
    obtain ⟨rfl, -⟩ := cellAt_ok hp
    exact hT.withPut e (hd _ rfl)
  | allocFrames ptr size stop startInverse tail =>
    simp only [LeanVM.Prover.Exec.runHint, bind_ok] at e
    obtain ⟨c, -, sp, -, e⟩ := e
    split_ifs at e
    · simp [bind_ok] at e
    · rw [bind_ok] at e
      obtain ⟨⟨n, s1⟩, h1, e⟩ := e
      obtain ⟨D, rfl⟩ := St.logOr_dl h1
      dsimp only at e
      exact TMem.allocate (s := { s with dl := D }) hT e (hd _ rfl)
  | witnessStack name base len' =>
    simp only [LeanVM.Prover.Exec.runHint, bind_ok] at e
    obtain ⟨b, hb, ⟨v, s1⟩, h1, e⟩ := e
    obtain ⟨hm1, hv⟩ := pop_memEq h1
    obtain ⟨rfl, -⟩ := runAt_ok hb
    dsimp only at e
    exact TMem.withRun (by rw [hm1]; exact hT) e fun k hk ↦
      destCell0 (d := .stack base) (b := s.fp + base) (show s.fp + base = s.fp + base from rfl) hd k (by omega)
  | witnessHeap name ptr lo len' =>
    simp only [LeanVM.Prover.Exec.runHint, bind_ok] at e
    obtain ⟨c, hc, ⟨hb, s1⟩, h1, b, hb', ⟨v, s2⟩, h2, e⟩ := e
    obtain ⟨hm2, hv⟩ := pop_memEq h2
    obtain ⟨rfl, -⟩ := cellAt_ok hc
    obtain ⟨hp, hm1, -⟩ := heapBase_ptr hs h1
    obtain ⟨rfl, -⟩ := runAt_ok hb'
    dsimp only at e
    exact TMem.withRun (by rw [hm2, hm1]; exact hT) e fun k hk ↦
      destCell (d := .heap ptr) ⟨hb, hp, rfl⟩ hd k (by omega)
  | log2Ceil bits dst nbits floor =>
    simp only [LeanVM.Prover.Exec.runHint, bind_ok] at e
    obtain ⟨⟨b, s1⟩, h1, d, hd', e⟩ := e
    obtain ⟨-, hm, hf⟩ := bitsBase_dest hs h1
    obtain ⟨rfl, -⟩ := cellAt_ok hd'
    dsimp only at e
    exact TMem.withPut (by rw [hm]; exact hT) e (by rw [hf]; exact hd _ rfl)
  | bitDecompose value bits nbits =>
    simp only [LeanVM.Prover.Exec.runHint, bind_ok] at e
    obtain ⟨c, -, ⟨b, s1⟩, h1, e⟩ := e
    obtain ⟨hb, hm, -⟩ := bitsBase_dest hs h1
    dsimp only at e
    exact TMem.withRun (by rw [hm]; exact hT) e fun k hk ↦ by
      exact destCell0 hb hd k (by simpa using hk)
  | bitDecomposeExp value bits nbits =>
    simp only [LeanVM.Prover.Exec.runHint, bind_ok] at e
    obtain ⟨c, -, n, -, ⟨b, s1⟩, h1, e⟩ := e
    obtain ⟨hb, hm, -⟩ := bitsBase_dest hs h1
    dsimp only at e
    exact TMem.withRun (by rw [hm]; exact hT) e fun k hk ↦ by
      exact destCell0 hb hd k (by simpa using hk)
  | windowsExp value dest pos start width count =>
    simp only [LeanVM.Prover.Exec.runHint, bind_ok] at e
    obtain ⟨c, -, ⟨b, s1⟩, h1, e⟩ := e
    obtain ⟨hb, hm, -⟩ := bitsBase_dest hs h1
    dsimp only at e
    exact TMem.withRun (by rw [hm]; exact hT) e fun k hk ↦
      destCell hb hd k (by simpa using hk)
  | digitDecomposeExp value dst nbits ndigits digitBits start startCell =>
    simp only [LeanVM.Prover.Exec.runHint, bind_ok] at e
    obtain ⟨c, -, n, -, e⟩ := e
    split at e
    · simp only [bind_ok] at e
      obtain ⟨st, -, ⟨b, s1⟩, h1, e⟩ := e
      obtain ⟨hb, hm, -⟩ := bitsBase_dest hs h1
      dsimp only at e
      exact TMem.withRun (by rw [hm]; exact hT) e fun k hk ↦ by
        exact destCell0 hb hd k (by simpa using hk)
    · simp only [bind_ok] at e
      obtain ⟨c', -, st, -, ⟨b, s1⟩, h1, e⟩ := e
      obtain ⟨hb, hm, -⟩ := bitsBase_dest hs h1
      dsimp only at e
      exact TMem.withRun (by rw [hm]; exact hT) e fun k hk ↦ by
        exact destCell0 hb hd k (by simpa using hk)
  | fieldLimbs value base len' =>
    simp only [LeanVM.Prover.Exec.runHint, bind_ok] at e
    obtain ⟨c, -, b, hb, e⟩ := e
    obtain ⟨rfl, -⟩ := runAt_ok hb
    exact TMem.withRun hT e fun k hk ↦
      destCell0 (d := .stack base) (b := s.fp + base) (show s.fp + base = s.fp + base from rfl) hd k
        (by simpa using hk)
  | inverse value dst =>
    simp only [LeanVM.Prover.Exec.runHint, bind_ok] at e
    obtain ⟨c, -, d, hd', e⟩ := e
    obtain ⟨rfl, -⟩ := cellAt_ok hd'
    exact hT.withPut e (hd _ rfl)
  | keccakFree name =>
    simp only [LeanVM.Prover.Exec.runHint, bind_ok, pure_ok] at e
    obtain ⟨⟨v, s1⟩, h1, rfl⟩ := e
    show TMem P τ s1.mem
    rw [(pop_memEq h1).1]; exact hT

end TMem

/-- **A hint keeps the tokens below `τ`**, the cells it writes holding none in `τ`. -/
theorem KInvLive.runHint {C : Ctx} {τ : ℕ → Option ℕ} {S : ℕ → KeccakState} {s s' : St} {h : Hint}
    (hL : KInvLive C τ S s) (hs : s.Good) (e : LeanVM.Prover.Exec.runHint C s h = .ok s')
    (hd : ∀ c, HintDests s h c → τ c = none) : KInvLive C τ S s' :=
  have f := runHint_follows hs e
  hL.ofMem f.le f.keccak f.live (hL.tmem.runHint hs e hd)

/-- **A run of hints keeps the tokens below `τ`**, at a `pc` and frame whose hints write, on every state agreeing
with `M`, cells holding no token in `τ`, the run ending at a state agreeing with `M`. -/
theorem KInvLive.foldHints {C : Ctx} {M : ℕ → E} {τ : ℕ → Option ℕ} {S : ℕ → KeccakState} {pc fp : ℕ}
    {l : List Hint}
    (hd : ∀ s, s.pc = pc → s.fp = fp → (∀ c v, s.mem.get c = some v → M c = v) → ∀ h ∈ l, ∀ c,
      HintDests s h c → τ c = none) :
    ∀ (s s1 : St), s.pc = pc → s.fp = fp → s.Good → KInvLive C τ S s → l.foldlM (LeanVM.Prover.Exec.runHint C) s = .ok s1 →
      (∀ c v, s1.mem.get c = some v → M c = v) → KInvLive C τ S s1 := by
  induction l with
  | nil => intro s s1 _ _ _ hL e _; simp only [List.foldlM_nil, pure_ok] at e; subst e; exact hL
  | cons h l ih =>
    intro s s1 hpc hfp hs hL e hM
    rw [List.foldlM_cons, bind_ok] at e
    obtain ⟨s2, e2, e⟩ := e
    have f2 := runHint_follows hs e2
    have f1 := hints_follows l s2 s1 f2.good e
    have hM2 : ∀ c v, s2.mem.get c = some v → M c = v := fun c v hc ↦ hM c v (f1.le.get _ _ hc)
    have hM0 : ∀ c v, s.mem.get c = some v → M c = v := fun c v hc ↦ hM2 c v (f2.le.get _ _ hc)
    exact ih (fun s' h1 h2 h3 h' hh ↦ hd s' h1 h2 h3 h' (List.mem_cons_of_mem _ hh)) s2 s1
      (f2.pc.trans hpc) (f2.fp.trans hfp) f2.good (hL.runHint hs e2 (hd s hpc hfp hM0 h List.mem_cons_self)) e hM

/-! ## Instructions other than `KECCAK` -/

theorem mulTy_of {τ : ℕ → Option ℕ} {M : ℕ → E} {fp j a b c : ℕ} (h : OpTyped τ M fp j (.mul a b c)) :
    TMem.MulTy τ (fp + a) (fp + b) (fp + c) := by
  rcases h with h | ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h1, h3⟩)
  · exact Or.inr (Or.inr ⟨h1, h3⟩)

theorem TMem.MulTy.args {P : ℕ → Prop} {τ : ℕ → Option ℕ} {m : Mem} {ca cb cc : ℕ} (h : TMem P τ m)
    (hT : MulTy τ ca cb cc) :
    (m.written ca = true → m.written cb = true → τ cc = none) ∧
      ((m.tokenOf ca).isSome = true → τ cc = τ ca) ∧ ((m.tokenOf cb).isSome = true → τ cc = τ cb) := by
  have tk : ∀ x, (m.tokenOf x).isSome = true → τ x ≠ none := fun x hx ↦ by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hx
    rw [(h.tok x w hw).2]; simp
  rcases hT with ⟨h1, h2, h3⟩ | ⟨h2, h3⟩ | ⟨h1, h3⟩
  · exact ⟨fun _ _ ↦ h3, fun hx ↦ absurd h1 (tk _ hx), fun hx ↦ absurd h2 (tk _ hx)⟩
  · exact ⟨fun ha _ ↦ h3.trans (h.data _ ha), fun _ ↦ h3, fun hx ↦ absurd h2 (tk _ hx)⟩
  · exact ⟨fun _ hb ↦ h3.trans (h.data _ hb), fun hx ↦ absurd h1 (tk _ hx), fun _ ↦ h3⟩

/-- **An instruction other than `KECCAK` typed by `τ` keeps the memory's tokens below `τ`**, at a state agreeing
with `M`. -/
theorem TMem.runOp {P : ℕ → Prop} {τ : ℕ → Option ℕ} {C : Ctx} {M : ℕ → E} {s s' : St} {op : Op} {j : ℕ}
    (hT : TMem P τ s.mem) (hF : Fine M s) (hty : OpTyped τ M s.fp j op)
    (hk : ∀ i t o m f, op ≠ .keccak i t o m f) (e : LeanVM.Prover.Exec.runOp C s op = .ok s') : TMem P τ s'.mem := by
  have hS : s.mem.Sound := hF.agree.self
  have hs : s.Good := ⟨hF.agree.wf, hF.dl⟩
  cases op with
  | xor a b c =>
    simp only [LeanVM.Prover.Exec.runOp, bind_ok] at e
    obtain ⟨ca, hca, cb, hcb, cc, hcc, s1, hs1, e⟩ := e
    simp only [pure_ok] at e; subst e
    obtain ⟨m, hm, rfl⟩ := St.withMem_ok hs1
    obtain ⟨rfl, -⟩ := cellAt_ok hca
    obtain ⟨rfl, -⟩ := cellAt_ok hcb
    obtain ⟨rfl, -⟩ := cellAt_ok hcc
    simp only [bind_ok, pure_ok] at hm
    obtain ⟨m1, hm1, rfl⟩ := hm
    obtain ⟨h1, h2, h3⟩ := hty
    exact ((hT.combine hS hm1 (fun _ _ ↦ h3) (fun _ ↦ h3.trans h1.symm) (fun _ ↦ h3.trans h2.symm)).ensure _).ensure _
  | mul a b c =>
    simp only [LeanVM.Prover.Exec.runOp, bind_ok] at e
    obtain ⟨ca, hca, cb, hcb, cc, hcc, s1, hs1, e⟩ := e
    simp only [pure_ok] at e; subst e
    obtain ⟨m, hm, rfl⟩ := St.withMem_ok hs1
    obtain ⟨rfl, hA⟩ := cellAt_ok hca
    obtain ⟨rfl, hB⟩ := cellAt_ok hcb
    obtain ⟨rfl, hC⟩ := cellAt_ok hcc
    simp only [bind_ok, pure_ok] at hm
    obtain ⟨m0, hm0, m1, hm1, rfl⟩ := hm
    have hmt := mulTy_of hty
    have T0 := hT.backSolve hS hm0 hmt
    have S0 : m0.Sound := (backSolve_sound hS hA hB hC hm0).2
    obtain ⟨a1, a2, a3⟩ := MulTy.args T0 hmt
    exact ((T0.combine S0 hm1 a1 a2 a3).ensure _).ensure _
  | set o k =>
    simp only [LeanVM.Prover.Exec.runOp, bind_ok] at e
    obtain ⟨c, hc, s1, hs1, e⟩ := e
    simp only [pure_ok] at e; subst e
    obtain ⟨m, hm, rfl⟩ := St.withMem_ok hs1
    obtain ⟨rfl, -⟩ := cellAt_ok hc
    exact hT.put hm hty
  | deref a o o3 mode =>
    simp only [LeanVM.Prover.Exec.runOp, bind_ok] at e
    obtain ⟨a1, ha1, p, hp, e⟩ := e
    split_ifs at e with hl1
    · simp [bind_ok] at e
    simp only [bind_ok] at e
    obtain ⟨⟨x, s2⟩, hlog, a3, ha3, s3, hs3, e⟩ := e
    simp only [pure_ok] at e; subst e
    obtain ⟨-, hgx, -⟩ := St.derefCell_ok hs hlog
    obtain ⟨D, rfl⟩ := St.derefCell_dl hlog
    obtain ⟨m', hm', rfl⟩ := St.withMem_ok hs3
    obtain ⟨rfl, -⟩ := cellAt_ok ha1
    obtain ⟨rfl, -⟩ := cellAt_ok ha3
    have hpM : M (s.fp + a) = p := hF.agree.get _ _ (Mem.read_ok hp)
    have hx := hty.2 x (by rw [hpM]; exact hgx.symm)
    cases mode <;> simp only [bind_ok, pure_ok] at hm' <;> obtain ⟨m0, hm0, rfl⟩ := hm' <;>
      refine TMem.ensure (TMem.ensure (TMem.ensure ?_ _) _) _ <;>
      first | exact hT.store hS hm0 hx | exact hT.put hm0 hx
  | jump c d f =>
    simp only [LeanVM.Prover.Exec.runOp, bind_ok] at e
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s1, hs1, e⟩ := e
    obtain ⟨m, hm, rfl⟩ := St.withMem_ok hs1
    cases hm
    split_ifs at e
    · simp only [pure_ok] at e; subst e; exact ((hT.ensure _).ensure _).ensure _
    · simp only [bind_ok, pure_ok] at e
      obtain ⟨⟨pc', s2⟩, e2, ⟨fp', s3⟩, e3, rfl⟩ := e
      obtain ⟨D2, rfl⟩ := St.logOr_dl e2
      obtain ⟨D3, rfl⟩ := St.logOr_dl e3
      exact ((hT.ensure _).ensure _).ensure _
  | keccak i t o m f => exact absurd rfl (hk i t o m f)

/-- **An instruction other than `KECCAK` typed by `τ` keeps the tokens below `τ`**, at a state agreeing with `M`. -/
theorem KInvLive.runOp_data {C : Ctx} {M : ℕ → E} {τ : ℕ → Option ℕ} {S : ℕ → KeccakState} {s s' : St}
    {op : Op} {j : ℕ} (hL : KInvLive C τ S s) (hF : Fine M s) (hpc : s.pc < C.ops.size)
    (hty : OpTyped τ M s.fp j op) (hk : ∀ i t o m f, op ≠ .keccak i t o m f)
    (e : LeanVM.Prover.Exec.runOp C s op = .ok s') : KInvLive C τ S s' := by
  obtain ⟨hk1, hl1⟩ := runOp_keep hk e
  refine hL.ofMem ?_ hk1 hl1 (hL.tmem.runOp hF hty hk e)
  have hs : s.Good := ⟨hF.agree.wf, hF.dl⟩
  have hS : s.mem.Sound := hF.agree.self
  cases op with
  | xor a b c => exact (xor_spec hs hS hF.fp hpc e).le
  | mul a b c => exact (mul_spec hs hS hF.fp hpc e).le
  | set o k => exact (set_spec hs hF.fp hpc e).le
  | deref a o c mode => exact (deref_spec hs hS hF.fp hpc e).le
  | jump c d f => exact (jump_spec hs hF.fp hpc e).le
  | keccak i t o m f => exact absurd rfl (hk i t o m f)

/-! ## `KECCAK` -/

theorem forall₂_func {α β : Type} {R : α → β → Prop} (hR : ∀ a b b', R a b → R a b' → b = b') :
    ∀ {l : List α} {x y : List β}, List.Forall₂ R l x → List.Forall₂ R l y → x = y
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h1 t1, .cons h2 t2 => by rw [hR _ _ _ h1 h2, forall₂_func hR t1 t2]

theorem forall₂_map_eq {α β : Type} {f : α → β} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ (fun a b ↦ f a = b) l l' → l' = l.map f
  | _, _, .nil => rfl
  | _, _, .cons h t => by rw [List.map_cons, h, ← forall₂_map_eq t]

theorem KInv.congr' {C : Ctx} {s : St} {outs outs' : ℕ → KeccakState} (h : KInv C s outs)
    (ho : ∀ i < s.keccak.size, outs' i = outs i) : KInv C s outs' :=
  ⟨fun j hj ↦ (h.steps j hj).congr fun i hi ↦ ho i (by omega), h.chain, fun w st hw ↦ by
    obtain ⟨h1, h2, h3⟩ := h.live w st hw
    exact ⟨by rw [ho w h2]; exact h1, h2, h3⟩⟩

theorem kPred_lt {ks : Array KStep} {i w : ℕ} (h : kPred ks i = some w) : i < ks.size := by
  by_contra hi
  rw [kPred, List.getElem?_eq_none (by simp; omega)] at h
  cases h

/-- **A `KECCAK` agreeing with the reference keeps the tokens below `τ`**: typed by `τ`, its output `S` of its
index, from the hinted value `V` of its index. -/
theorem KInvLive.keccak {C : Ctx} {M : ℕ → E} {τ : ℕ → Option ℕ} {S : ℕ → KeccakState}
    {V : ℕ → Vector UInt8 18} {s s' : St} {ins : Array ℕ} {tok out : ℕ} {imm : K} {flags : KeccakFlags}
    (hL : KInvLive C τ S s) (hF : Fine M s) (hop : C.ops[s.pc]? = some (.keccak ins tok out imm flags))
    (hty : OpTyped τ M s.fp s.keccak.size (.keccak ins tok out imm flags))
    (hx : KRef τ M S s.fp s.keccak.size ins tok out imm flags (V s.keccak.size)) (hfree : FreeAt C V s)
    (e : LeanVM.Prover.Exec.runOp C s (.keccak ins tok out imm flags) = .ok s') : KInvLive C τ S s' := by
  have hS : s.mem.Sound := hF.agree.self
  obtain ⟨outs', hK', hag⟩ := keccak_kinv hL.kinv hS hF.fp hop e
  obtain ⟨cells, prev, continues, tokCells, output, m1, m2, -, hget, hskip, -, hprev, hout, -, hcap, -, hm1,
    hm2, rfl⟩ := keccak_ok e
  -- the message words, the hinted value and the state continued are the reference's
  have hcM : cells = kCells M s.fp ins flags := funext fun c ↦ by
    unfold kCells
    cases hs : flags.skips c
    · exact (hF.agree.get _ _ (hget c hs)).symm
    · exact hskip c hs
  have hprevR : prev = refPrev τ S s.fp tok flags.linked := by
    rcases hprev with ⟨hl, -, w, htw, hlive, -, -⟩ | ⟨hl, rfl, -, -⟩
    · obtain ⟨rfl, -⟩ := hL.kinv.live w prev hlive
      simp only [refPrev, hl, ↓reduceIte, (hL.tok _ _ htw).2.2, Option.elim_some]
    · simp [refPrev, hl]
  have hv := (hfree ins tok out imm flags hop).2
  have hO : output = S s.keccak.size := by
    have h := hx.2.2.2.1
    rw [← hcM, ← hprevR, ← hv, hout] at h
    exact Option.some.inj h
  subst hO
  -- the memory
  set ks' := s.keccak.push ⟨s.pc, s.fp, continues, flags.more, kFree flags s.free⟩ with hks'
  have T0 : TMem (KTok ks') τ s.mem := hL.tmem.weaken fun w h ↦ h.push _
  have le1 : s.mem ≤ m1 := (Mem.foldlM_ok (fun m (x : ℕ × E) ↦ m.put x.1 x.2) (fun x m ↦ m.get x.1 = some x.2)
    (fun _ _ _ h hle ↦ hle.get _ _ h) (fun _ _ _ hm e ↦ Mem.put_ok hm e) _ _ _ hS.wf hm1).1
  have hS1 : m1.Sound := Mem.Sound.foldlM _ (fun x : ℕ × E ↦ x.1 < maxCells) (fun m x m' hm hx e ↦ hm.put hx e)
    _ s.mem m1 hS (fun x hx ↦ hcap _ (List.mem_append_left _ (List.mem_map_of_mem hx))) hm1
  have T1 : TMem (KTok ks') τ m1 := TMem.foldlM_inv (fun m (x : ℕ × E) ↦ m.put x.1 x.2) (TMem (KTok ks') τ)
    (fun x : ℕ × E ↦ τ x.1 = none) (fun _ x _ hm hx e ↦ hm.put e hx) _ _ _ T0
    (kWrites_tau hty.2.1 hty.2.2.1) hm1
  have hM2 : m1 ≤ m2 ∧ m2.Sound ∧ TMem (KTok ks') τ m2 := by
    unfold kMore at hm2
    cases hmore : flags.more
    · simp only [hmore, Bool.false_eq_true, ↓reduceIte, List.foldlM_nil, pure_ok] at hm2
      subst hm2; exact ⟨Mem.le_refl _, hS1, T1⟩
    · simp only [hmore, ↓reduceIte, List.foldlM_cons, List.foldlM_nil, bind_ok, pure_ok] at hm2
      obtain ⟨m3, e3, rfl⟩ := hm2
      obtain ⟨hle, hS3, -⟩ := hS1.putToken_ok (hcap _ (List.mem_append_right _ (by simp [kMore, hmore]))) e3
      refine ⟨hle, hS3, T1.putToken hS1 e3 (hty.2.2.2.1 hmore) ⟨by simp [ks'], ?_⟩⟩
      simp [ks', Array.getD_eq_getD_getElem?, hmore]
  set L := kReads s.fp ins flags ++ tokCells ++ (kWrites s.mem s.fp out flags (S s.keccak.size)).map (·.1) ++
    kMore s.fp out flags with hLdef
  have le3 := (Mem.foldl_ensure L m2 hM2.2.1.wf).1
  have hle : s.mem ≤ L.foldl Mem.ensure m2 := Mem.le_trans le1 (Mem.le_trans hM2.1 le3)
  have T3 := hM2.2.2.foldl_ensure L
  -- the new step's output
  have hj' : outs' s.keccak.size = S s.keccak.size := by
    obtain ⟨k, ins', tok', out', imm', flags', cells', hk, hop', -, -, hget', hskip', hcase, -, -⟩ :=
      hK'.steps s.keccak.size (by simp [hks'])
    simp only [hks', Array.getElem?_push_size, Option.some.injEq] at hk
    subst hk
    rw [hop] at hop'
    simp only [Option.some.injEq, Op.keccak.injEq] at hop'
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hop'
    have hcc : cells' = cells := funext fun c ↦ by
      cases hs : flags.skips c
      · exact Option.some.inj ((hget' c hs).symm.trans (hle.get _ _ (hget c hs)))
      · rw [hskip' c hs, hskip c hs]
    subst hcc
    rcases hcase with ⟨hl, -, ho⟩ | ⟨hl, w, -, hw, htw, ho⟩
    · rcases hprev with ⟨hl', -⟩ | ⟨-, hp0, -, -⟩
      · rw [hl] at hl'; cases hl'
      · rw [hp0] at hout
        exact Option.some.inj (ho.symm.trans hout)
    · rcases hprev with ⟨-, -, w0, htw0, hlive, -, -⟩ | ⟨hl', -⟩
      · have := hle.tok _ _ htw0
        rw [htw] at this
        cases this
        rw [hag w hw, ← (hL.kinv.live w prev hlive).1] at ho
        exact Option.some.inj (ho.symm.trans hout)
      · rw [hl] at hl'; cases hl'
  refine ⟨KInv.congr' hK' fun i hi ↦ ?_, fun w hw hwr hc ↦ ?_, fun c w hc ↦ ?_, T3.data, T3.cls⟩
  · by_cases hij : i = s.keccak.size
    · rw [hij]; exact hj'.symm
    · exact (hag i (by simp [hks'] at hi; omega)).symm
  · dsimp only at hw hwr hc ⊢
    have hcw : continues ≠ some w := fun h ↦ hc s.keccak.size (by rw [kPred_push]; simp [h])
    by_cases hwj : w = s.keccak.size
    · subst hwj
      have hm : flags.more = true := by simpa [ks', Array.getD_eq_getD_getElem?] using hwr
      simp [hm]
    · have hwl : w < s.keccak.size := by simp [hks'] at hw; omega
      have hwr0 : (s.keccak.getD w default).wrote = true := by
        simpa [ks', Array.getD_eq_getD_getElem?, Array.getElem?_push, hwj] using hwr
      have hc0 : ∀ i, kPred s.keccak i ≠ some w := fun i hi ↦ by
        have hil := kPred_lt hi
        exact hc i (by rw [kPred_push]; simp [Nat.ne_of_lt hil, hi])
      have hold := hL.alive w hwl hwr0 hc0
      have hne : s.keccak.size ≠ w := fun h ↦ hwj h.symm
      cases continues with
      | none => cases flags.more <;> simp [Std.HashMap.getElem?_insert, hne, hold]
      | some w0 =>
        have hw0 : w0 ≠ w := fun h ↦ hcw (by rw [h])
        cases flags.more <;> simp [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_erase, hne, hw0, hold]
  · exact ⟨(T3.tok c w hc).1.1, (T3.tok c w hc).1.2, (T3.tok c w hc).2⟩

/-! ## The start -/

/-- **The executor's initial state has its tokens below `τ`**, `τ` giving the public input's cells none. -/
theorem KInvLive.init {C : Ctx} {τ : ℕ → Option ℕ} {S : ℕ → KeccakState} {adv : Advice} {input : PublicInput}
    {m : Mem} (h0 : τ 0 = none) (h1 : τ 1 = none) (hm : initMem adv input = .ok m) :
    KInvLive C τ S (initSt C adv m) := by
  have T0 : TMem (KTok #[]) τ (⟨#[], #[], #[], #[], max adv.mainFrame 2, #[]⟩ : Mem) :=
    ⟨fun c w h ↦ by simp [Mem.tokenOf] at h, fun c h ↦ by simp [Mem.written, Mem.get] at h,
      fun x y ⟨k, hx, _⟩ ↦ by simp [Mem.cellOf] at hx⟩
  unfold initMem at hm
  cases e0 : (⟨#[], #[], #[], #[], max adv.mainFrame 2, #[]⟩ : Mem).put 0 input.word0 with
  | error f => rw [e0] at hm; cases hm
  | ok m0 =>
    rw [e0] at hm
    have T2 := (T0.put e0 h0).put hm h1
    exact ⟨KInv.empty C _ rfl rfl S, fun w hw ↦ by simp [initSt] at hw,
      fun c w hc ↦ absurd (T2.tok c w hc).1.1 (by simp), T2.data, T2.cls⟩

/-! ## The alignment with the reference -/

/-- Whether an instruction is a `KECCAK`. -/
def Op.isKeccak : Op → Bool
  | .keccak .. => true
  | _ => false

/-- **The reference run's `KECCAK` count** grows by one at a `KECCAK`. -/
theorem kIdx_succ {κ n : ℕ} {prog : LeanIsaProgram} {adv : Advice} {C : Ctx} {img : MemoryImage κ} {s : St}
    {op : Op} (hC : Ctx.of prog adv = .ok C) (hon : OnRef prog img n s) (hop : C.ops[s.pc]? = some op) :
    kIdx prog img (s.steps + 1) = kIdx prog img s.steps + if Op.isKeccak op then 1 else 0 := by
  unfold kIdx
  rw [keccakStepsInRun_add hon.fromInitial, List.length_append]
  congr 1
  obtain ⟨r1, hstep⟩ : ∃ r1, LeanVM.Semantics.step prog img ⟨g ^ s.pc, g ^ s.fp⟩ = some r1 := by
    have h := hon.toFinal
    obtain ⟨k, hk⟩ : ∃ k, n - s.steps = k + 1 := ⟨n - s.steps - 1, by have := hon.lt; omega⟩
    rw [hk, run_succ] at h
    split_ifs at h
    rw [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨r1, hs, -⟩ := h
    exact ⟨r1, hs⟩
  obtain ⟨hsize, hdec⟩ := ctx_of_spec hC
  obtain ⟨hpc, hop'⟩ := Array.getElem?_eq_some_iff.mp hop
  have hpc2 : s.pc < 2 ^ prog.logSize := hsize ▸ hpc
  have hof := hdec s.pc hpc2 hpc
  rw [hop'] at hof
  simp only [keccakStepsInRun, prog.fetch_gpow ⟨s.pc, hpc2⟩, hstep, List.append_nil]
  generalize prog.instructions ⟨s.pc, hpc2⟩ = ins at hof
  cases op <;> cases ins <;> simp only [OpOf] at hof <;> simp [LeanIsaInstruction.opcode, Op.isKeccak]

/-- **The hints keep the alignment.** -/
theorem KAlign.follows {prog : LeanIsaProgram} {C : Ctx} {κ : ℕ} {img : MemoryImage κ} {τ : ℕ → Option ℕ}
    {s s1 : St} (ha : KAlign prog C img τ s) (f : St.Follows s s1) : KAlign prog C img τ s1 :=
  ⟨by rw [f.keccak, f.steps]; exact ha.size, fun i w h ↦ by
    rw [f.keccak] at h; rw [f.steps]; exact ha.cont i w h⟩

theorem KAlign.init {prog : LeanIsaProgram} {C : Ctx} {κ : ℕ} {img : MemoryImage κ} {τ : ℕ → Option ℕ}
    {adv : Advice} {m : Mem} : KAlign prog C img τ (initSt C adv m) :=
  ⟨by simp [initSt, kIdx, keccakStepsInRun], fun i w h ↦ by simp [initSt, kPred] at h⟩

/-- **An instruction keeps the alignment**, on the reference run. -/
theorem KAlign.step {κ n : ℕ} {prog : LeanIsaProgram} {adv : Advice} {C : Ctx} {img : MemoryImage κ}
    {τ : ℕ → Option ℕ} {S : ℕ → KeccakState} {s s' : St} {op : Op} (hC : Ctx.of prog adv = .ok C)
    (hon : OnRef prog img n s) (hop : C.ops[s.pc]? = some op) (hL : KInvLive C τ S s)
    (ha : KAlign prog C img τ s) (e : LeanVM.Prover.Exec.runOp C s op = .ok s') (hst : s'.steps = s.steps)
    (hfp : s.fp < maxCells) : KAlign prog C img τ { s' with steps := s'.steps + 1 } := by
  have hk := kIdx_succ hC hon hop
  cases op with
  | keccak ins tok out imm flags =>
    obtain ⟨-, prev, continues, tokCells, -, -, -, -, -, -, -, hprev, -, -, -, -, -, -, rfl⟩ := keccak_ok e
    refine ⟨by simp [hk, ha.size, Op.isKeccak], fun i w h ↦ ?_⟩
    dsimp only at h ⊢
    rw [kPred_push] at h
    split_ifs at h with hi
    · rcases hprev with ⟨hl, -, w0, htw, -, hc, -⟩ | ⟨-, -, hc, -⟩
      · rw [hc] at h; cases h
        exact ⟨s.steps, by omega, s.pc, s.fp, ins, tok, out, imm, flags, hfp, hon.fromInitial, hop, hl,
          (hL.tok _ _ htw).2.2⟩
      · rw [hc] at h; cases h
    · obtain ⟨k, hk', hc⟩ := ha.cont i w h
      exact ⟨k, by omega, hc⟩
  | _ =>
    obtain ⟨hk1, -⟩ := runOp_keep (by intros; simp) e
    refine ⟨by simp [hst, hk1, hk, ha.size, Op.isKeccak], fun i w h ↦ ?_⟩
    dsimp only at h ⊢
    rw [hk1] at h
    obtain ⟨k, hk', hc⟩ := ha.cont i w h
    exact ⟨k, by omega, hc⟩

/-! ## On the reference run -/

/-- **Hints at a state of the reference run keep the tokens below the reference's token map**: any of its
hints, in order, ending at a state agreeing with the reference. -/
theorem KInvLive.hints_ref {κ n : ℕ} {prog : LeanIsaProgram} {C : Ctx} {img : MemoryImage κ}
    {τ : ℕ → Option ℕ} {S : ℕ → KeccakState} {V : ℕ → Vector UInt8 18} {s s1 : St} {l : List Hint}
    (hR : RefTok prog C img τ n S V)
    (hon : OnRef prog img n s) (hl : ∀ h ∈ l, h ∈ (C.hints[s.pc]?).getD []) (hL : KInvLive C τ S s)
    (hs : s.Good) (e : l.foldlM (LeanVM.Prover.Exec.runHint C) s = .ok s1)
    (hM : ∀ c v, s1.mem.get c = some v → refMem img c = v) : KInvLive C τ S s1 :=
  KInvLive.foldHints (fun s' hp hf hM' h hh c hc ↦ hR.hints s' hM'
    ⟨s.steps, hon.lt, by rw [hp, hf]; exact hon.fromInitial⟩ h (by rw [hp]; exact hl h hh) c hc)
    s s1 rfl rfl hs hL e hM

end

end LeanVM.Guest.Mode
