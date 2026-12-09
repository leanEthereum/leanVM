module

public import LeanVM.Guest.Mode.Sem
public import LeanVM.Guest.Mode.Frame
import LeanVM.Prover.ExecuteKeccak
import LeanVM.Prover.ExecuteRows

/-!
# What an executor step writes, and the walk's state updated

The words an instruction leaves (`mul_vals`, `set_vals`, `deref_vals`,
`keccak_writes`), and each way the walk adds a fact, sound when the fact holds (`Holds.addW`, …).
-/

namespace LeanVM.Guest.Mode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest
open LeanVM.Prover.Exec

@[expose] public section

/-! ## Adding facts -/

section add

variable {s : St} {A : Abs}

theorem Holds.addW (h : Holds s A) {o : ℕ} (hw : s.mem.written (s.fp + o) = true) :
    Holds s (A.addW o) :=
  { h with
    w := fun o' ho ↦ by
      rcases Exec.Trie.get_set (show (Exec.Trie.set () Exec.envDepth A.w o).get o' = some () from ho)
        with ⟨rfl, -⟩ | ho
      · exact hw
      · exact h.w o' ho }

theorem Holds.addNz (h : Holds s A) {o : ℕ} (hn : NzAt s o) : Holds s (A.addNz o) :=
  { h with
    nz := fun o' ho ↦ by
      rcases Exec.Trie.get_set (show (Exec.Trie.set () Exec.envDepth A.nz o).get o' = some () from ho)
        with ⟨rfl, -⟩ | ho
      · exact hn
      · exact h.nz o' ho }

theorem Holds.addV (h : Holds s A) {o : ℕ} {x : Val}
    (hv : ∃ u, s.mem.get (s.fp + o) = some u ∧ ValOk s x u) : Holds s (A.addV o x) := by
  unfold Abs.addV
  split
  · exact h
  · exact { h with
      v := fun o' x' ho ↦ by
        rcases Exec.Trie.get_set (show (Exec.Trie.set x Exec.envDepth A.v o).get o' = some x' from ho)
          with ⟨rfl, rfl⟩ | ho
        · exact hv
        · exact h.v o' x' ho }

theorem Holds.addLt (h : Holds s A) {a b : Idx} (hl : LTF s a b) : Holds s (A.addLt a b) :=
  { h with
    lt := fun p hp ↦ by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hl
      · exact h.lt p hp }

end add

/-! ## Reading the state -/

theorem Abs.hasW_get {A : Abs} {o : ℕ} (h : A.hasW o = true) : A.w.get o = some () := by
  unfold Abs.hasW at h
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
  cases u; exact hu

theorem Abs.hasNz_get {A : Abs} {o : ℕ} (h : A.hasNz o = true) : A.nz.get o = some () := by
  unfold Abs.hasNz at h
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
  cases u; exact hu

theorem Holds.written {s : St} {A : Abs} (h : Holds s A) {o : ℕ} (ho : A.hasW o = true) :
    s.mem.written (s.fp + o) = true :=
  h.w o (Abs.hasW_get ho)

theorem Holds.nzAt {s : St} {A : Abs} (h : Holds s A) {o : ℕ} (ho : A.hasNz o = true) : NzAt s o :=
  h.nz o (Abs.hasNz_get ho)

/-- A written frame cell's word, as the product the walk knows it as. -/
theorem Holds.mono_val {s : St} {A : Abs} (h : Holds s A) {o : ℕ} {m : Mono}
    (hm : A.mono o = some m) (hw : s.mem.written (s.fp + o) = true) :
    ∃ u, s.mem.get (s.fp + o) = some u ∧ MonoVal s m u := by
  unfold Abs.mono at hm
  split at hm
  · rename_i x hx
    cases hm
    exact h.v o _ hx
  · cases hm
  · cases hm
    obtain ⟨u, hu⟩ := Mem.get_of_written hw
    exact ⟨u, hu, MonoVal.root hu⟩

/-! ## What instructions write -/

/-- An operand step's operand, of a token-free cell, is its word. -/
theorem operand_some {m : Mem} {c : ℕ} {x : Option E} (e : m.operand c = .ok x)
    (ht : m.tokenOf c = none) : ∃ v, x = some v ∧ m.get c = some v := by
  obtain ⟨hg, hh⟩ := Mem.operand_ok e
  cases x with
  | some v => exact ⟨v, rfl, hg⟩
  | none => simp [Mem.held, Mem.written, hg, ht] at hh

/-- A back-solve whose result cell holds no token writes at most a value: no cell becomes a token
cell. -/
theorem backSolve_tokenFree {m m1 : Mem} {ca cb cc : ℕ} (hwf : m.WF) (htc : m.tokenOf cc = none)
    (e : m.backSolve ca cb cc = .ok m1) :
    m ≤ m1 ∧ m1.WF ∧ ∀ d, m.tokenOf d = none → m1.tokenOf d = none := by
  unfold Mem.backSolve at e
  by_cases hcond : (m.held cc && m.held ca != m.held cb) = true
  · simp only [hcond, ↓reduceIte] at e
    have hhc : m.held cc = true := by simp only [Bool.and_eq_true] at hcond; exact hcond.1
    obtain ⟨vc, hvc⟩ : ∃ vc, m.get cc = some vc := by
      cases h0 : m.get cc with
      | some v => exact ⟨v, rfl⟩
      | none => simp [Mem.held, Mem.written, h0, htc] at hhc
    generalize (if m.held ca = true then (ca, cb) else (cb, ca)) = ku at e
    obtain ⟨known, unknown⟩ := ku
    dsimp only at e
    rw [hvc] at e
    split at e
    · split_ifs at e
      exact ⟨(put_le hwf e).1, (put_le hwf e).2, fun d hd ↦ Mem.put_tokenOf e hd⟩
    · cases e
    all_goals exfalso; simp_all
  · simp only [Bool.not_eq_true] at hcond
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, pure_ok] at e; subst e
    exact ⟨Mem.le_refl _, hwf, fun _ h ↦ h⟩

/-- A `MUL` over token-free cells leaves its operands and their product. -/
theorem mul_vals {C : Ctx} {s s' : St} {a b c : ℕ} (hs : s.Good)
    (hta : s.mem.tokenOf (s.fp + a) = none) (htb : s.mem.tokenOf (s.fp + b) = none)
    (htc : s.mem.tokenOf (s.fp + c) = none) (e : runOp C s (.mul a b c) = .ok s') :
    ∃ va vb, s'.mem.get (s.fp + a) = some va ∧ s'.mem.get (s.fp + b) = some vb ∧
      s'.mem.get (s.fp + c) = some (va * vb) := by
  simp only [runOp, bind_ok] at e
  obtain ⟨ca, hca, cb, hcb, cc, hcc, s1, hs1, e⟩ := e
  simp only [pure_ok] at e; subst e
  obtain ⟨m, hm, rfl⟩ := St.withMem_ok hs1
  obtain ⟨rfl, -⟩ := cellAt_ok hca
  obtain ⟨rfl, -⟩ := cellAt_ok hcb
  obtain ⟨rfl, -⟩ := cellAt_ok hcc
  simp only [bind_ok, pure_ok] at hm
  obtain ⟨m1, hm1, m2, hm2, rfl⟩ := hm
  have hbs := backSolve_tokenFree hs.wf htc hm1
  obtain ⟨hle1, hwf1, htk⟩ := hbs
  unfold Mem.combine at hm2
  simp only [bind_ok] at hm2
  obtain ⟨x, hx, y, hy, hm2⟩ := hm2
  obtain ⟨va, rfl, hva⟩ := operand_some hx (htk _ hta)
  obtain ⟨vb, rfl, hvb⟩ := operand_some hy (htk _ htb)
  dsimp only at hm2
  obtain ⟨hle2, -, hput⟩ := Mem.put_ok hwf1 hm2
  have hle3 : m2 ≤ (m2.ensure (s.fp + a)).ensure (s.fp + b) :=
    Mem.le_trans (Mem.le_ensure _ _) (Mem.le_ensure _ _)
  exact ⟨va, vb, (Mem.le_trans hle2 hle3).get _ _ hva, (Mem.le_trans hle2 hle3).get _ _ hvb,
    hle3.get _ _ hput⟩

theorem set_vals {C : Ctx} {s s' : St} {o : ℕ} {k : E} (hs : s.Good)
    (e : runOp C s (.set o k) = .ok s') : s'.mem.get (s.fp + o) = some k := by
  simp only [runOp, bind_ok] at e
  obtain ⟨ca, hca, s1, hs1, e⟩ := e
  simp only [pure_ok] at e; subst e
  obtain ⟨m, hm, rfl⟩ := St.withMem_ok hs1
  obtain ⟨-, -, hput⟩ := Mem.put_ok hs.wf hm
  obtain ⟨rfl, -⟩ := cellAt_ok hca
  exact hput

/-- What a `DEREF` through frame cell `a` leaves: the pointer `p`, a word of `K` whose product with
`g^o` names cell `x`, and the heap side `x` and the frame side `fp + c` per its mode. -/
theorem deref_vals {C : Ctx} {s s' : St} {a o c : ℕ} {mode : DerefMode} (hs : s.Good)
    (e : runOp C s (.deref a o c mode) = .ok s') :
    ∃ p x, s.mem.get (s.fp + a) = some p ∧ p.limb 1 = 0 ∧ Names (p * ofK (g ^ o)) x ∧
      (mode = .pc → s'.mem.get x = some (ofK (g ^ (s.pc + 2)))) ∧
      (mode = .fp → s'.mem.get x = some (ofK (g ^ s.fp))) ∧
      (mode = .cell → (∀ v, s.mem.get x = some v → s'.mem.get (s.fp + c) = some v) ∧
        (∀ v, s.mem.get (s.fp + c) = some v → s'.mem.get x = some v)) := by
  simp only [runOp, bind_ok] at e
  obtain ⟨a1, ha1, p, hp, e⟩ := e
  split_ifs at e with hl1
  · simp [bind_ok] at e
  simp only [bind_ok] at e
  obtain ⟨⟨x, s2⟩, hlog, a3, ha3, s3, hs3, e⟩ := e
  simp only [pure_ok] at e; subst e
  obtain ⟨-, hgx, hxl⟩ := St.derefCell_ok hs hlog
  obtain ⟨D, rfl⟩ := St.derefCell_dl hlog
  obtain ⟨m', hm', rfl⟩ := St.withMem_ok hs3
  obtain ⟨rfl, -⟩ := cellAt_ok ha1
  obtain ⟨rfl, -⟩ := cellAt_ok ha3
  have hwf : s.mem.WF := hs.wf
  refine ⟨p, x, Mem.read_ok hp, not_not.mp hl1, ⟨by rw [limb_mul_ofK]; exact hgx.symm, hxl⟩, ?_⟩
  have hens : ∀ m : Mem, m ≤ ((m.ensure (s.fp + a)).ensure x).ensure (s.fp + c) :=
    fun m ↦ Mem.le_trans (Mem.le_trans (Mem.le_ensure _ _) (Mem.le_ensure _ _)) (Mem.le_ensure _ _)
  dsimp only at hm' ⊢
  cases mode with
  | cell =>
    refine ⟨nofun, nofun, fun _ ↦ ?_⟩
    simp only [bind_ok, pure_ok] at hm'
    obtain ⟨m0, hm0, rfl⟩ := hm'
    cases hx : s.mem.get x with
    | some v2 =>
      rw [store_held2 hx] at hm0
      obtain ⟨hle0, -, hput⟩ := Mem.put_ok hwf hm0
      refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · cases hv
        exact (hens _).get _ _ hput
      · rw [hle0.get _ _ hv] at hput
        cases hput
        exact (Mem.le_trans hle0 (hens _)).get _ _ hx
    | none =>
      constructor
      · intro v hv; cases hv
      intro v hv
      by_cases ht : (s.mem.tokenOf x).isSome = true
      · -- A token copied onto a written cell fails.
        unfold Mem.store Mem.copy at hm0
        simp only [Mem.held, Mem.written, hx, ht, Option.isSome_none, Bool.false_or, ↓reduceIte,
          hv, Option.isSome_some, Bool.true_or, throw_ok] at hm0
      · have h2 : s.mem.held x = false := by
          simp only [Bool.not_eq_true] at ht
          simp [Mem.held, Mem.written, hx, ht]
        rw [store_held3 h2 hv] at hm0
        exact (hens _).get _ _ (Mem.put_ok hwf hm0).2.2
  | pc =>
    refine ⟨fun _ ↦ ?_, nofun, nofun⟩
    simp only [bind_ok, pure_ok] at hm'
    obtain ⟨m0, hm0, rfl⟩ := hm'
    exact (hens _).get _ _ (Mem.put_ok hwf hm0).2.2
  | fp =>
    refine ⟨nofun, fun _ ↦ ?_, nofun⟩
    simp only [bind_ok, pure_ok] at hm'
    obtain ⟨m0, hm0, rfl⟩ := hm'
    exact (hens _).get _ _ (Mem.put_ok hwf hm0).2.2

theorem keccak_writes {C : Ctx} {s s' : St} {ins : Array ℕ} {tok out : ℕ} {imm : K}
    {flags : KeccakFlags} (hS : s.mem.Sound) (e : runOp C s (.keccak ins tok out imm flags) = .ok s') :
    s.mem ≤ s'.mem ∧ s'.fp = s.fp ∧ s'.pc = s.pc + 1 ∧
      ((flags.sw.isSome || flags.w0) = true → s'.mem.written (s.fp + out) = true) ∧
      ((flags.sw.isSome || flags.w1) = true → s'.mem.written (s.fp + (out + 1)) = true) ∧
      (flags.more = true → (s'.mem.tokenOf (s.fp + (out + 2))).isSome = true) := by
  obtain ⟨hle, -, hpc, hfp, -⟩ := keccak_mem hS e
  obtain ⟨cells, prev, continues, tokCells, output, m1, m2, -, -, -, -, -, -, -, hcap, -, hm1, hm2, rfl⟩ :=
    keccak_ok e
  have hW := Mem.foldlM_ok (fun m (x : ℕ × E) ↦ m.put x.1 x.2)
    (fun (x : ℕ × E) (m : Mem) ↦ m.written x.1 = true)
    (fun _ _ _ h hle ↦ written_mono hle h)
    (fun m x m' hm e ↦ by
      obtain ⟨h1, h2, h3⟩ := Mem.put_ok hm e
      exact ⟨h1, h2, written_of_get h3⟩) _ _ _ hS.wf hm1
  have hS1 : m1.Sound :=
    Mem.Sound.foldlM _ (fun x : ℕ × E ↦ x.1 < maxCells) (fun m x m' hm hx e ↦ hm.put hx e)
      _ s.mem m1 hS (fun x hx ↦ hcap _ (List.mem_append_left _ (List.mem_map_of_mem hx))) hm1
  have hM2 : m1 ≤ m2 ∧ m2.WF ∧ (flags.more = true → (m2.tokenOf (s.fp + (out + 2))).isSome = true) := by
    unfold kMore at hm2
    cases hmore : flags.more
    · simp only [hmore, Bool.false_eq_true, ↓reduceIte, List.foldlM_nil, pure_ok] at hm2
      subst hm2; exact ⟨Mem.le_refl _, hS1.wf, nofun⟩
    · simp only [hmore, ↓reduceIte, List.foldlM_cons, List.foldlM_nil, bind_ok, pure_ok] at hm2
      obtain ⟨m3, e3, rfl⟩ := hm2
      obtain ⟨hle3, hS3, ht3⟩ := hS1.putToken_ok
        (hcap _ (List.mem_append_right _ (by simp [kMore, hmore]))) e3
      exact ⟨hle3, hS3.wf, fun _ ↦ by rw [ht3]; rfl⟩
  have hle2 := (Mem.foldl_ensure (kReads s.fp ins flags ++ tokCells ++
    (kWrites s.mem s.fp out flags output).map (·.1) ++ kMore s.fp out flags) m2 hM2.2.1).1
  have hwr : ∀ x ∈ kWrites s.mem s.fp out flags output, ((kReads s.fp ins flags ++ tokCells ++
      (kWrites s.mem s.fp out flags output).map (·.1) ++ kMore s.fp out flags).foldl Mem.ensure m2).written
        x.1 = true :=
    fun x hx ↦ written_mono (Mem.le_trans hM2.1 hle2) (hW.2.2 x hx)
  refine ⟨hle, rfl, rfl, fun hw0 ↦ ?_, fun hw1 ↦ ?_, fun hm ↦ ?_⟩
  · obtain ⟨v, hv⟩ : ∃ v, (s.fp + out, v) ∈ kWrites s.mem s.fp out flags output := by
      unfold kWrites
      cases hs : flags.sw with
      | some c => exact ⟨_, List.mem_cons_self⟩
      | none =>
        rw [hs] at hw0
        simp only [Option.isSome_none, Bool.false_or] at hw0
        exact ⟨firstOutputCell output, by simp [hw0]⟩
    exact hwr _ hv
  · obtain ⟨v, hv⟩ : ∃ v, (s.fp + (out + 1), v) ∈ kWrites s.mem s.fp out flags output := by
      unfold kWrites
      cases hs : flags.sw with
      | some c => exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self⟩
      | none =>
        rw [hs] at hw1
        simp only [Option.isSome_none, Bool.false_or] at hw1
        exact ⟨secondOutputCell flags.trunc output, by simp [hw1]⟩
    exact hwr _ hv
  · obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (hM2.2.2 hm)
    rw [hle2.tok _ _ hj]; rfl

/-! ## Tokens carried -/

theorem tok_sameCls {m : Mem} {a b : ℕ} (h : SameCls m a b) : m.tokenOf a = m.tokenOf b := by
  obtain ⟨k, ha, hb⟩ := h
  rw [Mem.tokenOf_eq, Mem.tokenOf_eq, ha, hb]

/-- A link of two unwritten cells that succeeds puts them in one class: the same token. -/
theorem link_tok {m : Mem} {a b : ℕ} (h : m.Sound) (ha : m.get a = none) (hb : m.get b = none)
    (hok : m.linkOk a b = true) (hau : a < maxCells) (hbu : b < maxCells) :
    m ≤ m.link a b ∧ (m.link a b).tokenOf a = (m.link a b).tokenOf b := by
  obtain ⟨h1, -, h3, -, -⟩ := Mem.link_ok h.wf ha hb hok ⟨h.mem, h.tsize⟩
  exact ⟨h1, tok_sameCls ((h.link ha hb hau hbu).links _ h3).2⟩

/-- A `DEREF`'s store between two cells one of which holds a token, if it succeeds, gives both the same
token. -/
theorem store_tok {m m' : Mem} {a2 a3 : ℕ} (h : m.Sound) (h2 : a2 < maxCells) (h3 : a3 < maxCells)
    (e : m.store a2 a3 = .ok m') (ht : (m.tokenOf a2).isSome = true ∨ (m.tokenOf a3).isSome = true) :
    m'.tokenOf a2 = m'.tokenOf a3 := by
  have nt : ∀ c v, m.get c = some v → m.tokenOf c = none := fun c v hv ↦ by
    cases htc : m.tokenOf c with
    | none => rfl
    | some _ => have := h.get_tok (c := c) (by rw [htc]; rfl); rw [this] at hv; cases hv
  unfold Mem.store at e
  split_ifs at e with hw2 hw3
  · unfold Mem.copy at e
    cases hg : m.get a2 with
    | some v =>
      rw [hg] at e
      have hg3 : m.get a3 = none := h.get_tok (ht.resolve_left (by rw [nt _ _ hg]; decide))
      have := Mem.put_tokenOf_of_ok e hg3
      rw [nt _ _ hg, this] at ht; simp at ht
    | none =>
      rw [hg] at e
      dsimp only at e
      split_ifs at e with hc
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
      simp only [pure_ok] at e; subst e
      exact (link_tok h hg (Mem.get_of_not_written hc.1) hc.2 h2 h3).2
  · unfold Mem.copy at e
    have t2 : m.tokenOf a2 = none := (by simpa [Mem.held] using hw2 : _ ∧ _).2
    cases hg : m.get a3 with
    | some v =>
      rw [t2, nt _ _ hg] at ht; simp at ht
    | none =>
      rw [hg] at e
      dsimp only at e
      split_ifs at e with hc
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
      simp only [pure_ok] at e; subst e
      exact (link_tok h hg (Mem.get_of_not_written hc.1) hc.2 h3 h2).2.symm
  · simp only [Mem.held, Bool.or_eq_true, not_or] at hw2 hw3
    exact absurd ht (by rw [not_or]; exact ⟨hw2.2, hw3.2⟩)

/-- **A `DEREF` of mode `cell` carries a token** between its heap side `x` and its frame side `fp + c`. -/
theorem deref_tok {C : Ctx} {s s' : St} {a o c : ℕ} (hs : s.Good) (hS : s.mem.Sound)
    (e : runOp C s (.deref a o c .cell) = .ok s') :
    ∃ p x, s.mem.get (s.fp + a) = some p ∧ Names (p * ofK (g ^ o)) x ∧
      ((s.mem.tokenOf x).isSome = true → (s'.mem.tokenOf (s.fp + c)).isSome = true) ∧
      ((s.mem.tokenOf (s.fp + c)).isSome = true → (s'.mem.tokenOf x).isSome = true) := by
  simp only [runOp, bind_ok] at e
  obtain ⟨a1, ha1, p, hp, e⟩ := e
  split_ifs at e with hl1
  · simp [bind_ok] at e
  simp only [bind_ok] at e
  obtain ⟨⟨x, s2⟩, hlog, a3, ha3, s3, hs3, e⟩ := e
  simp only [pure_ok] at e; subst e
  obtain ⟨-, hgx, hxl⟩ := St.derefCell_ok hs hlog
  obtain ⟨D, rfl⟩ := St.derefCell_dl hlog
  obtain ⟨m', hm', rfl⟩ := St.withMem_ok hs3
  obtain ⟨rfl, -⟩ := cellAt_ok ha1
  obtain ⟨rfl, hc3⟩ := cellAt_ok ha3
  refine ⟨p, x, Mem.read_ok hp, ⟨by rw [limb_mul_ofK]; exact hgx.symm, hxl⟩, ?_⟩
  dsimp only at hm' ⊢
  simp only [bind_ok, pure_ok] at hm'
  obtain ⟨m0, hm0, rfl⟩ := hm'
  have hens : m0 ≤ ((m0.ensure (s.fp + a)).ensure x).ensure (s.fp + c) :=
    Mem.le_trans (Mem.le_trans (Mem.le_ensure _ _) (Mem.le_ensure _ _)) (Mem.le_ensure _ _)
  have hle0 := (store_spec hS hxl hc3 hm0).1
  have carry : ∀ d d', (s.mem.tokenOf d).isSome = true → m0.tokenOf d = m0.tokenOf d' →
      ((((m0.ensure (s.fp + a)).ensure x).ensure (s.fp + c)).tokenOf d').isSome = true := by
    intro d d' ht he
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp ht
    rw [hens.tok _ j (by rw [← he]; exact hle0.tok _ _ hj)]; rfl
  exact ⟨fun ht ↦ carry _ _ ht (store_tok hS hxl hc3 hm0 (Or.inl ht)),
    fun ht ↦ carry _ _ ht (store_tok hS hxl hc3 hm0 (Or.inr ht)).symm⟩

/-- **A `MUL` copying a token**: the token in `a`, `b` written, the target `c` gets `a`'s token. -/
theorem mul_tok {C : Ctx} {s s' : St} {a b c : ℕ} (hS : s.mem.Sound)
    (ht : (s.mem.tokenOf (s.fp + a)).isSome = true) (hb : s.mem.written (s.fp + b) = true)
    (e : runOp C s (.mul a b c) = .ok s') : (s'.mem.tokenOf (s.fp + c)).isSome = true := by
  simp only [runOp, bind_ok] at e
  obtain ⟨ca, hca, cb, hcb, cc, hcc, s1, hs1, e⟩ := e
  simp only [pure_ok] at e; subst e
  obtain ⟨m, hm, rfl⟩ := St.withMem_ok hs1
  obtain ⟨rfl, hau⟩ := cellAt_ok hca
  obtain ⟨rfl, -⟩ := cellAt_ok hcb
  obtain ⟨rfl, hcu⟩ := cellAt_ok hcc
  simp only [bind_ok, pure_ok] at hm
  obtain ⟨m1, hm1, m2, hm2, rfl⟩ := hm
  have hga := hS.get_tok ht
  have hha : s.mem.held (s.fp + a) = true := by simp [Mem.held, ht]
  rw [backSolve_none (by simp [hha, Mem.held_of_written hb])] at hm1
  simp only [pure_ok] at hm1; subst hm1
  obtain ⟨v, hv⟩ := Mem.get_of_written hb
  unfold Mem.combine at hm2
  rw [operand_tok hga ht, ok_bind, show s.mem.operand (s.fp + b) = .ok (some v) by
    unfold Mem.operand; rw [hv]; rfl, ok_bind] at hm2
  dsimp only at hm2
  split_ifs at hm2
  unfold Mem.copy at hm2
  rw [hga] at hm2
  dsimp only at hm2
  split_ifs at hm2 with hc
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
  simp only [pure_ok] at hm2; subst hm2
  obtain ⟨hle, he⟩ := link_tok hS hga (Mem.get_of_not_written hc.1) hc.2 hau hcu
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp ht
  rw [(Mem.le_trans (Mem.le_ensure _ _) (Mem.le_ensure _ _)).tok _ j (by rw [← he]; exact hle.tok _ _ hj)]
  rfl

/-- `mul_tok`, the token in `b`. -/
theorem mul_tok' {C : Ctx} {s s' : St} {a b c : ℕ} (hS : s.mem.Sound)
    (ha : s.mem.written (s.fp + a) = true) (ht : (s.mem.tokenOf (s.fp + b)).isSome = true)
    (e : runOp C s (.mul a b c) = .ok s') : (s'.mem.tokenOf (s.fp + c)).isSome = true := by
  simp only [runOp, bind_ok] at e
  obtain ⟨ca, hca, cb, hcb, cc, hcc, s1, hs1, e⟩ := e
  simp only [pure_ok] at e; subst e
  obtain ⟨m, hm, rfl⟩ := St.withMem_ok hs1
  obtain ⟨rfl, -⟩ := cellAt_ok hca
  obtain ⟨rfl, hbu⟩ := cellAt_ok hcb
  obtain ⟨rfl, hcu⟩ := cellAt_ok hcc
  simp only [bind_ok, pure_ok] at hm
  obtain ⟨m1, hm1, m2, hm2, rfl⟩ := hm
  have hgb := hS.get_tok ht
  have hhb : s.mem.held (s.fp + b) = true := by simp [Mem.held, ht]
  rw [backSolve_none (by simp [hhb, Mem.held_of_written ha])] at hm1
  simp only [pure_ok] at hm1; subst hm1
  obtain ⟨v, hv⟩ := Mem.get_of_written ha
  unfold Mem.combine at hm2
  rw [show s.mem.operand (s.fp + a) = .ok (some v) by unfold Mem.operand; rw [hv]; rfl, ok_bind,
    operand_tok hgb ht, ok_bind] at hm2
  dsimp only at hm2
  split_ifs at hm2
  unfold Mem.copy at hm2
  rw [hgb] at hm2
  dsimp only at hm2
  split_ifs at hm2 with hc
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
  simp only [pure_ok] at hm2; subst hm2
  obtain ⟨hle, he⟩ := link_tok hS hgb (Mem.get_of_not_written hc.1) hc.2 hbu hcu
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp ht
  rw [(Mem.le_trans (Mem.le_ensure _ _) (Mem.le_ensure _ _)).tok _ j (by rw [← he]; exact hle.tok _ _ hj)]
  rfl

end

end LeanVM.Guest.Mode
