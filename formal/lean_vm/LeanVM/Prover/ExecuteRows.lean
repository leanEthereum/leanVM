module

public import LeanVM.Prover.ExecuteKeccak
public import LeanVM.Prover.ExecuteOrder
public import LeanVM.Prover.ExecuteCompleteMem
public import LeanVM.Prover.ExecuteLinked
public import LeanVM.Prover.ExecuteOp
import LeanVM.Semantics.Lemmas
import LeanVM.Prover.ExecuteStream

/-!
# The executor's `KECCAK` table

After the run the executor gives each token class its value (`Mem.fillTokens`): the filled memory
extends the run's (`fill_le`), keeps its token cells, and reads the token's value at each
(`fill_get_tok`).
-/

namespace LeanVM.Prover.Exec

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-! ## Filling the tokens -/

/-- The fill's step over the class indices. -/
def fillStep (tags : Array (Option ℕ)) (value : ℕ → E) (vals : Array (Option E)) (k : ℕ) :
    Array (Option E) :=
  match (tags[k]?).join with
  | some w => vals.set! k (some (value w))
  | none => vals

theorem fillTokens_eq (m : Mem) (value : ℕ → E) : m.fillTokens value =
    ⟨m.cells, (List.range m.tags.size).foldl (fillStep m.tags value) m.vals, m.members, m.links,
      m.used, m.tags⟩ := by
  cases m; rfl

theorem fillStep_size (tags : Array (Option ℕ)) (value : ℕ → E) (vals : Array (Option E))
    (x : ℕ) : (fillStep tags value vals x).size = vals.size := by
  unfold fillStep; split <;> simp

theorem fillStep_ne (tags : Array (Option ℕ)) (value : ℕ → E) (vals : Array (Option E))
    {x k : ℕ} (h : x ≠ k) : (fillStep tags value vals x)[k]? = vals[k]? := by
  unfold fillStep; split
  · rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne h]
  · rfl

theorem fillStep_self (tags : Array (Option ℕ)) (value : ℕ → E) (vals : Array (Option E))
    {k w : ℕ} (hw : (tags[k]?).join = some w) (hk : k < vals.size) :
    (fillStep tags value vals k)[k]? = some (some (value w)) := by
  unfold fillStep; simp only [hw]
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt hk]

theorem fillStep_none (tags : Array (Option ℕ)) (value : ℕ → E) (vals : Array (Option E))
    {k : ℕ} (hw : (tags[k]?).join = none) : (fillStep tags value vals k)[k]? = vals[k]? := by
  unfold fillStep; rw [hw]

theorem foldl_fill_notMem (tags : Array (Option ℕ)) (value : ℕ → E) {k : ℕ} :
    ∀ (l : List ℕ) (vals : Array (Option E)), k ∉ l →
      ((l.foldl (fillStep tags value) vals)[k]? = vals[k]? ∧
        (l.foldl (fillStep tags value) vals).size = vals.size)
  | [], _, _ => ⟨rfl, rfl⟩
  | x :: l, vals, h => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := foldl_fill_notMem tags value l _ (fun hk ↦ h (List.mem_cons_of_mem _ hk))
    exact ⟨h1.trans (fillStep_ne tags value vals fun hx ↦ h (hx ▸ List.mem_cons_self ..)),
      h2.trans (fillStep_size ..)⟩

theorem foldl_fill_size (tags : Array (Option ℕ)) (value : ℕ → E) :
    ∀ (l : List ℕ) (vals : Array (Option E)), (l.foldl (fillStep tags value) vals).size = vals.size
  | [], _ => rfl
  | x :: l, vals => by
    rw [List.foldl_cons, foldl_fill_size tags value l, fillStep_size]

theorem foldl_fill_mem (tags : Array (Option ℕ)) (value : ℕ → E) {k : ℕ} :
    ∀ (l : List ℕ) (vals : Array (Option E)), l.Nodup → k ∈ l →
      (l.foldl (fillStep tags value) vals)[k]? = (fillStep tags value vals k)[k]?
  | [], _, _, h => by cases h
  | x :: l, vals, hnd, h => by
    rw [List.foldl_cons]
    by_cases hx : x = k
    · subst hx
      exact (foldl_fill_notMem tags value l _ (List.nodup_cons.mp hnd).1).1
    · rw [foldl_fill_mem tags value l _ (List.nodup_cons.mp hnd).2
        (by rcases List.mem_cons.mp h with h | h; exact absurd h.symm hx; exact h)]
      cases hw : (tags[k]?).join with
      | none => rw [fillStep_none _ _ _ hw, fillStep_none _ _ _ hw, fillStep_ne _ _ _ hx]
      | some w =>
        by_cases hk : k < vals.size
        · rw [fillStep_self _ _ _ hw (by rw [fillStep_size]; exact hk), fillStep_self _ _ _ hw hk]
        · have h1 := fillStep_size tags value vals x
          have h2 := fillStep_size tags value (fillStep tags value vals x) k
          have h3 := fillStep_size tags value vals k
          rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

/-- The filled memory reads its values through the run's cells. -/
theorem fill_get (m : Mem) (value : ℕ → E) (c : ℕ) :
    (m.fillTokens value).get c = cval ((List.range m.tags.size).foldl (fillStep m.tags value) m.vals)
      (m.cellOf c) := by
  rw [Mem.get_eq, fillTokens_eq]; rfl

theorem fill_cellOf (m : Mem) (value : ℕ → E) (c : ℕ) :
    (m.fillTokens value).cellOf c = m.cellOf c := by
  rw [fillTokens_eq]; rfl

theorem fill_tokenOf (m : Mem) (value : ℕ → E) (c : ℕ) :
    (m.fillTokens value).tokenOf c = m.tokenOf c := by
  rw [Mem.tokenOf_eq, Mem.tokenOf_eq, fill_cellOf, fillTokens_eq]

/-- A written cell keeps its value. -/
theorem fill_get_written {m : Mem} {M : ℕ → E} (h : Core m M) (value : ℕ → E) {c : ℕ} {v : E}
    (hv : m.get c = some v) : (m.fillTokens value).get c = some v := by
  rw [fill_get]
  rw [Mem.get_eq] at hv
  generalize hx : m.cellOf c = x at hv
  cases x with
  | free => cases hv
  | lit w => exact hv
  | cls k =>
    simp only [cval] at hv ⊢
    have ht : (m.tags[k]?).join = none := by
      cases ht : (m.tags[k]?).join with
      | none => rfl
      | some t => rw [h.tagged k t ht] at hv; cases hv
    by_cases hk : k ∈ List.range m.tags.size
    · rw [foldl_fill_mem _ _ _ _ List.nodup_range hk, fillStep_none _ _ _ ht]; exact hv
    · rw [(foldl_fill_notMem _ _ _ _ hk).1]; exact hv

/-- A token cell reads its token's value. -/
theorem fill_get_tok {m : Mem} {M : ℕ → E} (h : Core m M) (value : ℕ → E) {c w : ℕ}
    (hw : m.tokenOf c = some w) : (m.fillTokens value).get c = some (value w) := by
  rw [fill_get]
  rw [Mem.tokenOf_eq] at hw
  generalize hx : m.cellOf c = x at hw
  cases x with
  | cls k =>
    simp only [ctok] at hw
    simp only [cval]
    have hk := h.wf.cls c k hx
    rw [foldl_fill_mem _ _ _ _ List.nodup_range (List.mem_range.mpr (by rw [h.tsize]; exact hk)),
      fillStep_self _ _ _ hw hk]
    rfl
  | _ => simp [ctok] at hw

/-- The filled memory extends the run's. -/
theorem fill_le {m : Mem} {M : ℕ → E} (h : Core m M) (value : ℕ → E) : m ≤ m.fillTokens value :=
  ⟨fun _ _ hv ↦ fill_get_written h value hv, by rw [fillTokens_eq],
    fun _ hp ↦ by rw [fillTokens_eq]; exact hp, fun c _ hc ↦ by rw [fill_tokenOf]; exact hc⟩

theorem fill_wf {m : Mem} (hm : m.WF) (value : ℕ → E) : (m.fillTokens value).WF := by
  refine ⟨fun c k hc ↦ ?_, fun c hc ↦ ?_⟩
  · rw [fill_cellOf] at hc
    rw [fillTokens_eq]; dsimp only
    rw [foldl_fill_size]; exact hm.cls c k hc
  · rw [fill_cellOf] at hc
    rw [fillTokens_eq]; exact hm.used c hc

/-- Cells of one class read alike in the filled memory. -/
theorem fill_get_cls {m : Mem} (value : ℕ → E) {c d k : ℕ} (hc : m.cellOf c = .cls k)
    (hd : m.cellOf d = .cls k) : (m.fillTokens value).get c = (m.fillTokens value).get d := by
  rw [fill_get, fill_get, hc, hd]

/-! ## The steps' invariant -/

theorem Mem.Sound.putToken_ok {m m' : Mem} {c j : ℕ} (h : m.Sound) (hc : c < maxCells)
    (e : m.putToken c j = .ok m') : m ≤ m' ∧ m'.Sound ∧ m'.tokenOf c = some j := by
  obtain ⟨hg, ht⟩ := Mem.putToken_pre e
  obtain ⟨m'', e', h', hle, htok⟩ := Agree.putToken h hc hg ht (j := j)
  obtain rfl : m' = m'' := Except.ok.inj (e.symm.trans e')
  exact ⟨hle, h'.self, htok⟩

/-- What a `KECCAK` at `fp`, its message cells' words `cells`, leaves in the memory `m` for its
output: under a stream write, cell `0`'s low limb zero and the output's value in the window of the
two cells; otherwise its first and second output cells as its flags ask. -/
def KOutOk (m : Mem) (fp out : ℕ) (f : KeccakFlags) (cells : Fin 9 → E) (output : KeccakState) :
    Prop :=
  match f.sw with
  | some c => (cells 0).limb 0 = 0 ∧ ∃ a b, m.get (fp + out) = some a ∧
      m.get (fp + (out + 1)) = some b ∧ streamWindow c a b = outputValue output
  | none => (f.w0 = true → m.get (fp + out) = some (firstOutputCell output)) ∧
      (f.w1 = true → m.get (fp + (out + 1)) = some (secondOutputCell f.trunc output))

theorem KOutOk.mono {m m' : Mem} {fp out : ℕ} {f : KeccakFlags} {cells : Fin 9 → E}
    {output : KeccakState} (h : KOutOk m fp out f cells output) (hle : m ≤ m') :
    KOutOk m' fp out f cells output := by
  unfold KOutOk at h ⊢
  split at h
  · obtain ⟨h0, a, b, ha, hb, hw⟩ := h
    exact ⟨h0, a, b, hle.get _ _ ha, hle.get _ _ hb, hw⟩
  · exact ⟨fun h1 ↦ hle.get _ _ (h.1 h1), fun h1 ↦ hle.get _ _ (h.2 h1)⟩

theorem outputValue_length (output : KeccakState) : (outputValue output).length = 18 := by
  simp [outputValue, Protocol.KeccakHash.wordBytes]

/-- A memory holding a `KECCAK`'s writes holds its output. -/
theorem kOutOk_of_writes {m0 m : Mem} {fp out : ℕ} {f : KeccakFlags} {cells : Fin 9 → E}
    {output : KeccakState} (hw : ∀ x ∈ kWrites m0 fp out f output, m.get x.1 = some x.2)
    (h0 : f.sw.isSome = true → (cells 0).limb 0 = 0) : KOutOk m fp out f cells output := by
  unfold KOutOk
  unfold kWrites at hw
  split
  · rename_i c hc
    simp only [hc] at hw
    refine ⟨h0 (by rw [hc]; rfl), _, _, hw _ (List.mem_cons_self ..),
      hw _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)), ?_⟩
    exact streamWindow_streamCells c _ _ (outputValue_length output)
  · rename_i hc
    simp only [hc] at hw
    exact ⟨fun h ↦ hw (fp + out, firstOutputCell output) (List.mem_append_left _ (by simp [h])),
      fun h ↦ hw (fp + (out + 1), secondOutputCell f.trunc output)
        (List.mem_append_right _ (by simp [h]))⟩

/-- **What the run's `KECCAK` step `j` gives**, on the memory `m`, its output being `outs j`: its
instruction, its message cells' words `cells` (a skipped one `0`), the state it continues (none,
or the output of the step `w < j` whose token its token cell holds), its output, and its token. -/
def KStepOk (C : Ctx) (m : Mem) (ks : Array KStep) (outs : ℕ → KeccakState) (j : ℕ) : Prop :=
  ∃ (k : KStep) (ins : Array ℕ) (tok out : ℕ) (imm : K) (f : KeccakFlags) (cells : Fin 9 → E),
    ks[j]? = some k ∧ C.ops[k.pc]? = some (.keccak ins tok out imm f) ∧
    k.wrote = f.more ∧ k.fp < maxCells ∧
    (∀ c, f.skips c = false → m.get (kCell k.fp ins c) = some (cells c)) ∧
    (∀ c, f.skips c = true → cells c = 0) ∧
    ((f.linked = false ∧ k.continues = none ∧ kOutput cells imm f zeroState k.free = some (outs j)) ∨
      (f.linked = true ∧ ∃ w, k.continues = some w ∧ w < j ∧
        m.tokenOf (k.fp + tok) = some w ∧ kOutput cells imm f (outs w) k.free = some (outs j))) ∧
    KOutOk m k.fp out f cells (outs j) ∧
    (f.more = true → m.tokenOf (k.fp + (out + 2)) = some j)

theorem KStepOk.mono {C : Ctx} {m m' : Mem} {ks : Array KStep} {outs : ℕ → KeccakState} {j : ℕ}
    (h : KStepOk C m ks outs j) (hle : m ≤ m') : KStepOk C m' ks outs j := by
  obtain ⟨k, ins, tok, out, imm, f, cells, h1, h2, h3, h4, h5, h5', h6, h7, h8⟩ := h
  refine ⟨k, ins, tok, out, imm, f, cells, h1, h2, h3, h4, fun c hc ↦ hle.get _ _ (h5 c hc), h5',
    ?_, h7.mono hle, fun hm ↦ hle.tok _ _ (h8 hm)⟩
  rcases h6 with h6 | ⟨hl, w, hw, hwj, ht, ho⟩
  · exact Or.inl h6
  · exact Or.inr ⟨hl, w, hw, hwj, hle.tok _ _ ht, ho⟩

theorem KStepOk.congr {C : Ctx} {m : Mem} {ks : Array KStep} {outs outs' : ℕ → KeccakState}
    {j : ℕ} (h : KStepOk C m ks outs j) (ho : ∀ i ≤ j, outs' i = outs i) :
    KStepOk C m ks outs' j := by
  obtain ⟨k, ins, tok, out, imm, f, cells, h1, h2, h3, h4, h5, h5', h6, h7, h8⟩ := h
  refine ⟨k, ins, tok, out, imm, f, cells, h1, h2, h3, h4, h5, h5', ?_,
    by rw [ho j le_rfl]; exact h7, h8⟩
  rcases h6 with ⟨hl, hc, he⟩ | ⟨hl, w, hw, hwj, ht, he⟩
  · exact Or.inl ⟨hl, hc, by rw [ho j le_rfl]; exact he⟩
  · exact Or.inr ⟨hl, w, hw, hwj, ht, by rw [ho j le_rfl, ho w (by omega)]; exact he⟩

/-- **The invariant of the run's `KECCAK` steps**: each recorded step holds (`KStepOk`), each
continues an earlier one, at most once (`ChainOk`), and a live state is the output of a step that
wrote a token nothing continues yet. -/
structure KInv (C : Ctx) (s : St) (outs : ℕ → KeccakState) : Prop where
  steps : ∀ j < s.keccak.size, KStepOk C s.mem s.keccak outs j
  chain : ChainOk s.keccak
  live : ∀ w st, s.live[w]? = some st → st = outs w ∧ w < s.keccak.size ∧
    ∀ j, kPred s.keccak j ≠ some w

theorem KInv.mono {C : Ctx} {s s' : St} {outs : ℕ → KeccakState} (h : KInv C s outs)
    (hle : s.mem ≤ s'.mem) (hk : s'.keccak = s.keccak) (hl : s'.live = s.live) :
    KInv C s' outs :=
  ⟨fun j hj ↦ by rw [hk] at hj ⊢; exact (h.steps j hj).mono hle, by rw [hk]; exact h.chain,
    fun w st hw ↦ by rw [hk]; rw [hl] at hw; exact h.live w st hw⟩

theorem KInv.empty (C : Ctx) (s : St) (hk : s.keccak = #[]) (hl : s.live = ∅) (outs : ℕ → KeccakState) :
    KInv C s outs :=
  ⟨fun j hj ↦ by rw [hk] at hj; simp at hj,
    ⟨fun j w h ↦ by rw [hk] at h; simp [kPred] at h, fun j j' w h ↦ by rw [hk] at h; simp [kPred] at h⟩,
    fun w st hw ↦ by rw [hl] at hw; simp at hw⟩

theorem forall₂_comp {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} :
    ∀ {l₁ : List α} {l₂ : List β} {l₃ : List γ}, List.Forall₂ R l₁ l₂ → List.Forall₂ S l₂ l₃ →
      List.Forall₂ (fun a c ↦ ∃ b, R a b ∧ S b c) l₁ l₃
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h1 t1, .cons h2 t2 => .cons ⟨_, h1, h2⟩ (forall₂_comp t1 t2)

theorem kPred_push (ks : Array KStep) (x : KStep) (i : ℕ) :
    kPred (ks.push x) i = if i = ks.size then x.continues else kPred ks i := by
  unfold kPred
  have hl : ks.toList.length = ks.size := Array.length_toList
  rw [Array.toList_push, List.getElem?_append]
  split_ifs with h1 h2 h2
  · omega
  · rfl
  · subst h2; simp [hl]
  · rw [List.getElem?_eq_none (by simp; omega)]
    rw [List.getElem?_eq_none (by omega)]

theorem KStepOk.push {C : Ctx} {m : Mem} {ks : Array KStep} {outs : ℕ → KeccakState} {j : ℕ}
    (h : KStepOk C m ks outs j) (hj : j < ks.size) (x : KStep) : KStepOk C m (ks.push x) outs j := by
  obtain ⟨k, ins, tok, out, imm, f, cells, h1, h2⟩ := h
  refine ⟨k, ins, tok, out, imm, f, cells, ?_, h2⟩
  rw [Array.getElem?_push, ite_eq_right (by omega)]; exact h1

/-- **A `KECCAK` step keeps the invariant**, with its output added at its index. -/
theorem keccak_kinv {C : Ctx} {s s' : St} {ins : Array ℕ} {tok out : ℕ} {imm : K}
    {f : KeccakFlags} {outs : ℕ → KeccakState} (hinv : KInv C s outs) (hS : s.mem.Sound)
    (hfp : s.fp < maxCells) (hop : C.ops[s.pc]? = some (.keccak ins tok out imm f))
    (e : runOp C s (.keccak ins tok out imm f) = .ok s') :
    ∃ outs', KInv C s' outs' ∧ ∀ i < s.keccak.size, outs' i = outs i := by
  obtain ⟨cells, prev, continues, tokCells, O, m1, m2, -, hget, hskip, -, hprev, hout, hsw0, hcap,
    hbase, hm1, hm2, rfl⟩ := keccak_ok e
  set j := s.keccak.size with hjdef
  set newK : KStep := ⟨s.pc, s.fp, continues, f.more, kFree f s.free⟩
  -- the memory
  have hW := Mem.foldlM_ok (fun m (x : ℕ × E) ↦ m.put x.1 x.2) (fun x m ↦ m.get x.1 = some x.2)
    (fun _ _ _ h hle ↦ hle.get _ _ h) (fun _ _ _ hm e ↦ Mem.put_ok hm e) _ _ _ hS.wf hm1
  obtain ⟨le1, -, hw1⟩ := hW
  have hS1 : m1.Sound := by
    refine Mem.Sound.foldlM _ (fun x : ℕ × E ↦ x.1 < maxCells) (fun m x m' hm hx e ↦ hm.put hx e)
      _ s.mem m1 hS (fun x hx ↦ hcap _ (List.mem_append_left _ (List.mem_map_of_mem hx))) hm1
  have hM2 : m1 ≤ m2 ∧ m2.Sound ∧
      (f.more = true → m2.tokenOf (s.fp + (out + 2)) = some j) := by
    unfold kMore at hm2
    cases hmore : f.more
    · simp only [hmore, Bool.false_eq_true, ↓reduceIte, List.foldlM_nil, pure_ok] at hm2
      subst hm2; exact ⟨Mem.le_refl _, hS1, fun h ↦ by cases h⟩
    · simp only [hmore, ↓reduceIte, List.foldlM_cons, List.foldlM_nil, bind_ok, pure_ok] at hm2
      obtain ⟨m3, e3, rfl⟩ := hm2
      obtain ⟨hle, hS3, htk⟩ := hS1.putToken_ok
        (hcap _ (List.mem_append_right _ (by simp [kMore, hmore]))) e3
      exact ⟨hle, hS3, fun _ ↦ htk⟩
  set M' := (kReads s.fp ins f ++ tokCells ++ (kWrites s.mem s.fp out f O).map (·.1) ++ kMore s.fp out f).foldl
    Mem.ensure m2
  have le3 : m2 ≤ M' := (Mem.foldl_ensure _ m2 hM2.2.1.wf).1
  have le12 : m1 ≤ M' := Mem.le_trans hM2.1 le3
  have le0 : s.mem ≤ M' := Mem.le_trans le1 le12
  -- the state continued
  have hcont : (continues = none ∧ f.linked = false ∧ prev = zeroState) ∨
      (∃ w, continues = some w ∧ f.linked = true ∧ w < j ∧ prev = outs w ∧
        s.mem.tokenOf (s.fp + tok) = some w ∧ (∀ i, kPred s.keccak i ≠ some w)) := by
    rcases hprev with ⟨hl, -, w, htw, hlive, rfl, -⟩ | ⟨hl, rfl, rfl, -⟩
    · obtain ⟨h1, h2, h3⟩ := hinv.live w prev hlive
      exact Or.inr ⟨w, rfl, hl, h2, h1, htw, h3⟩
    · exact Or.inl ⟨rfl, hl, rfl⟩
  have hupd : ∀ i, i ≠ j → Function.update outs j O i = outs i := fun i hi ↦
    Function.update_of_ne hi _ _
  refine ⟨Function.update outs j O, ⟨fun j' hj' ↦ ?_, ⟨fun i w hp ↦ ?_, fun i i' w hp hp' ↦ ?_⟩,
    fun w st hw ↦ ?_⟩, fun i hi ↦ hupd i (by omega)⟩
  · -- the steps
    simp only [Array.size_push] at hj'
    by_cases hjj : j' = j
    · subst hjj
      refine ⟨newK, ins, tok, out, imm, f, cells, by simp [j], hop, rfl,
        hfp, fun c hc ↦ le0.get _ _ (hget c hc), hskip, ?_, ?_, ?_⟩
      · rw [Function.update_self]
        rcases hcont with ⟨hc, hl, rfl⟩ | ⟨w, hc, hl, hwj, rfl, htw, -⟩
        · exact Or.inl ⟨hl, hc, hout⟩
        · exact Or.inr ⟨hl, w, hc, hwj, le0.tok _ _ htw, by rw [hupd w (by omega)]; exact hout⟩
      · rw [Function.update_self]
        exact (kOutOk_of_writes hw1 hsw0).mono le12
      · exact fun hm ↦ le3.tok _ _ (hM2.2.2 hm)
    · have hlt : j' < j := by omega
      exact (((hinv.steps j' hlt).mono le0).congr fun i hi ↦ hupd i (by omega)).push hlt newK
  · -- each continues an earlier one
    rw [kPred_push] at hp
    split_ifs at hp with hi
    · subst hi
      rcases hcont with ⟨hc, -, -⟩ | ⟨w', hc, -, hwj, -⟩
      · simp [newK, hc] at hp
      · simp only [newK, hc, Option.some.injEq] at hp; subst hp; exact hwj
    · exact hinv.chain.lt i w hp
  · -- at most once
    rw [kPred_push] at hp hp'
    split_ifs at hp hp' with hi hi'
    · omega
    · rcases hcont with ⟨hc, -, -⟩ | ⟨w', hc, -, -, -, -, hno⟩
      · simp [newK, hc] at hp
      · simp only [newK, hc, Option.some.injEq] at hp; subst hp; exact absurd hp' (hno i')
    · rcases hcont with ⟨hc, -, -⟩ | ⟨w', hc, -, -, -, -, hno⟩
      · simp [newK, hc] at hp'
      · simp only [newK, hc, Option.some.injEq] at hp'; subst hp'; exact absurd hp (hno i)
    · exact hinv.chain.uniq i i' w hp hp'
  · -- the live states
    have hnoj : ∀ i, kPred (s.keccak.push newK) i ≠ some j := by
      intro i hi
      rw [kPred_push] at hi
      split_ifs at hi with h
      · rcases hcont with ⟨hc, -, -⟩ | ⟨w', hc, -, hwj, -⟩
        · simp [newK, hc] at hi
        · simp only [newK, hc, Option.some.injEq] at hi; omega
      · have := kPred_some hi; have := hinv.chain.lt i j hi; omega
    have hw' : (f.more = true ∧ j = w ∧ st = O) ∨ (match continues with
        | some w => s.live.erase w
        | none => s.live)[w]? = some st := by
      by_cases hm : f.more = true
      · simp only [hm, ↓reduceIte] at hw
        rw [Std.HashMap.getElem?_insert] at hw
        by_cases hjw : j = w
        · subst hjw
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hw
          exact Or.inl ⟨hm, rfl, hw.symm⟩
        · rw [ite_eq_right (by simpa using hjw)] at hw
          exact Or.inr hw
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hw
        exact Or.inr hw
    rcases hw' with ⟨-, rfl, hst⟩ | hw'
    · refine ⟨?_, by simp; omega, hnoj⟩
      rw [hst, Function.update_self]
    · have key : s.live[w]? = some st ∧ continues ≠ some w := by
        cases hc : continues with
        | none => rw [hc] at hw'; exact ⟨hw', by simp⟩
        | some w0 =>
          rw [hc] at hw'
          dsimp only at hw'
          rw [Std.HashMap.getElem?_erase] at hw'
          by_cases h0 : w0 = w
          · rw [ite_eq_left (by simpa using h0)] at hw'; cases hw'
          · rw [ite_eq_right (by simpa using h0)] at hw'
            exact ⟨hw', fun h ↦ h0 (Option.some.inj h)⟩
      obtain ⟨h1, h2, h3⟩ := hinv.live w st key.1
      refine ⟨by rw [hupd w (by omega)]; exact h1, by simp; omega, fun i hi ↦ ?_⟩
      rw [kPred_push] at hi
      split_ifs at hi
      · exact key.2 hi
      · exact h3 i hi

/-! ## The rows hold -/

theorem readMessage_eq {read : K → Option E} {fp : K} {offset : Fin 9 → K} {skip : Fin 9 → Bool}
    {f : Fin 9 → E} (h : ∀ c, skip c = false → read (fp * offset c) = some (f c))
    (h0 : ∀ c, skip c = true → f c = 0) : readMessage read fp offset skip = some f := by
  have key : ∀ l : List (Fin 9), l.foldr (fun (c : Fin 9) (acc : Option (Fin 9 → E)) ↦ do
      let v ← if skip c then pure 0 else read (fp * offset c)
      let rest ← acc
      pure fun c' ↦ if c' = c then v else rest c') (some fun _ ↦ (0 : E)) =
        some fun c' ↦ if c' ∈ l then f c' else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      rw [List.foldr_cons, ih]
      cases hs : skip c
      · simp only [Bool.false_eq_true, ↓reduceIte, h c hs, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq]
        funext c'
        by_cases hc : c' = c
        · subst hc; simp
        · simp [hc]
      · simp only [↓reduceIte, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq]
        funext c'
        by_cases hc : c' = c
        · subst hc; simp [h0 c' hs]
        · simp [hc]
  unfold readMessage
  rw [key]
  congr 1; funext c; simp

theorem nodup_idx {l : List ℕ} (hl : l.Nodup) {a b x : ℕ} (ha : l[a]? = some x)
    (hb : l[b]? = some x) : a = b := by
  obtain ⟨ha', rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hb', hbx⟩ := List.getElem?_eq_some_iff.mp hb
  exact (hl.getElem_inj_iff).mp hbx.symm

/-- The registers of the recorded step `j`. -/
def kRegs (ks : Array KStep) (j : ℕ) : Registers K :=
  ⟨g ^ (ks.getD j default).pc, g ^ (ks.getD j default).fp⟩

/-- The table row of the recorded step `j`: its registers and its hinted value. -/
def kRow (ks : Array KStep) (j : ℕ) : Registers K × Vector UInt8 18 :=
  (kRegs ks j, (ks.getD j default).free)

/-- The state before position `p` of the order `L`: none before the first, else the output of
the step before. -/
def prevAt (outs : ℕ → KeccakState) (L : List ℕ) : ℕ → KeccakState
  | 0 => zeroState
  | p + 1 => outs (L.getD p 0)

/-- **The executor's `KECCAK` table holds**, on the filled memory. -/
theorem keccakRows_hold {prog : LeanIsaProgram} {C : Ctx} {sf : St} {outs : ℕ → KeccakState}
    (hsize : C.ops.size = 2 ^ prog.logSize)
    (hdec : ∀ (i : ℕ) (hi : i < 2 ^ prog.logSize) (hi' : i < C.ops.size),
      OpOf (prog.instructions ⟨i, hi⟩) C.ops[i])
    (hinv : KInv C sf outs) (hS : sf.mem.Sound) {rd : K → Option E}
    (hF : Final (sf.mem.fillTokens fun w ↦
      ofK (g ^ ((positionsOf sf.keccak.size (keccakOrder sf.keccak)).getD w 0 + 1))) rd) :
    KeccakRowsHold prog rd 0 zeroState ((keccakOrder sf.keccak).map (kRow sf.keccak)) := by
  set ks := sf.keccak
  set L := keccakOrder ks with hL
  set pos := positionsOf ks.size L
  set value : ℕ → E := fun w ↦ ofK (g ^ (pos.getD w 0 + 1))
  have hnd : L.Nodup := keccakOrder_nodup hinv.chain
  have hlt : ∀ y ∈ L, y < ks.size := fun y hy ↦ (keccakOrder_mem hinv.chain).mp hy
  have hpos : ∀ {p j}, L[p]? = some j → pos.getD j 0 = p := fun h ↦ positionsOf_getD hnd hlt h
  have hrd : ∀ c v, sf.mem.get c = some v → rd (g ^ c) = some v :=
    fun c v h ↦ hF.get (fill_le hS.toCore value) h
  have hrdt : ∀ c w, sf.mem.tokenOf c = some w → rd (g ^ c) = some (value w) :=
    fun c w h ↦ hF.get (Mem.le_refl _) (fill_get_tok hS.toCore value h)
  suffices key : ∀ q p, p + q = L.length →
      KeccakRowsHold prog rd p (prevAt outs L p) ((L.drop p).map (kRow ks)) by
    have := key L.length 0 (by omega)
    rwa [List.drop_zero] at this
  intro q
  induction q with
  | zero =>
    intro p hp
    rw [List.drop_of_length_le (by omega)]
    trivial
  | succ q ih =>
    intro p hp
    have hpl : p < L.length := by omega
    set j := L[p] with hjdef
    have hLp : L[p]? = some j := List.getElem?_eq_getElem hpl
    rw [List.drop_eq_getElem_cons hpl, List.map_cons]
    have hjn : j < ks.size := hlt j (List.getElem_mem hpl)
    have hrow : keccakRow? prog rd p (prevAt outs L p) (kRow ks j).2 (kRow ks j).1 =
        some (outs j) := by
      show keccakRow? prog rd p (prevAt outs L p) (ks.getD j default).free (kRegs ks j) = _
      obtain ⟨k, ins, tok, out, imm, f, cells, hk, hop, -, hfp, hget, hskip, hprev, hout, hmore⟩ :=
        hinv.steps j hjn
      have hkj : ks.getD j default = k := by
        rw [Array.getD_eq_getD_getElem?, hk]; rfl
      have hpc : k.pc < C.ops.size := by
        by_contra hn; rw [Array.getElem?_eq_none (by omega)] at hop; cases hop
      have hpc2 : k.pc < 2 ^ prog.logSize := hsize ▸ hpc
      have hopd := hdec k.pc hpc2 hpc
      rw [show C.ops[k.pc] = .keccak ins tok out imm f from
        (Array.getElem?_eq_some_iff.mp hop).2] at hopd
      have hfetch : prog.fetch (g ^ k.pc) = some (prog.instructions ⟨k.pc, hpc2⟩) :=
        prog.fetch_gpow ⟨k.pc, hpc2⟩
      generalize prog.instructions ⟨k.pc, hpc2⟩ = instr at hfetch hopd
      cases instr with
      | keccak om orun ob8 otok oout imm' f' =>
        obtain ⟨rfl, rfl, htok, hout', l, rfl, hfwd⟩ := hopd
        unfold kRegs
        rw [hkj]
        unfold keccakRow?
        rw [hfetch]
        dsimp only
        have hl9 : l.length = 9 := by rw [← hfwd.length_eq, List.length_finRange]
        have hmsg : readMessage rd (g ^ k.fp) (keccakMessageOffset om orun ob8) f.skips =
            some cells := by
          refine readMessage_eq (fun c hc ↦ ?_) hskip
          have h1 := forall₂_getElem hfwd (i := c.val) (by simp) (by rw [hl9]; exact c.isLt)
          simp only [List.getElem_finRange, Fin.cast_mk] at h1
          have hkc : kCell k.fp l.toArray c = k.fp + l[c.val]'(by rw [hl9]; exact c.isLt) := by
            simp [kCell, Array.getD, hl9, c.isLt]
          rw [← h1, ← pow_add, ← hkc]
          exact hrd _ _ (hget c hc)
        rw [hmsg]
        simp only [Option.bind_eq_bind, Option.bind_some]
        -- the previous state, and the token read
        have hlink : kOutput cells imm f (prevAt outs L p) k.free = some (outs j) ∧
            (f.linked = true → rd (g ^ k.fp * otok) = some (ofK (addressOfIndex p))) := by
          rcases hprev with ⟨hl, -, ho⟩ | ⟨hl, w, hw, -, htw, ho⟩
          · refine ⟨?_, fun h ↦ by rw [hl] at h; cases h⟩
            unfold kOutput at ho ⊢
            rw [keccakInput_fresh hl]; exact ho
          · have hpw : kPred ks j = some w := by
              unfold kPred; rw [← Array.getElem?_toList] at hk; rw [hk]; exact hw
            obtain ⟨i, hi, hi1⟩ := infix_getElem? (keccakOrder_adj hinv.chain hpw)
            rw [← hL] at hi hi1
            have hip : i + 1 = p := nodup_idx hnd hi1 hLp
            subst hip
            have hprevw : prevAt outs L (i + 1) = outs w := by
              simp only [prevAt, List.getD_eq_getElem?_getD, hi, Option.getD_some]
            refine ⟨by rw [hprevw]; exact ho, fun _ ↦ ?_⟩
            rw [← htok, ← pow_add, hrdt _ _ htw]
            show some (ofK (g ^ (pos.getD w 0 + 1))) = some (ofK (g ^ (i + 1)))
            rw [hpos hi]
        obtain ⟨hko, hlr⟩ := hlink
        obtain ⟨inp, hinp, hF⟩ : ∃ inp, keccakInput f cells imm (prevAt outs L p) k.free.toList =
            some inp ∧ keccakF1600 inp = outs j := by
          simpa [kOutput] using hko
        rw [hinp]
        simp only [Option.bind_some, hF]
        have hmr : f.more = true →
            rd (g ^ k.fp * (g ^ 2 * oout)) = some (ofK (addressOfIndex (p + 1))) := fun h ↦ by
          rw [← hout', ← pow_add, ← pow_add, Nat.add_comm 2 out, hrdt _ _ (hmore h)]
          show some (ofK (g ^ (pos.getD j 0 + 1))) = some (ofK (g ^ (p + 1)))
          rw [hpos hLp]
        have hro : rd (g ^ k.fp * oout) = sf.mem.get (k.fp + out) ∨ sf.mem.get (k.fp + out) = none :=
          by
          cases hg : sf.mem.get (k.fp + out)
          · exact Or.inr rfl
          · left; rw [← hout', ← pow_add]; exact hrd _ _ hg
        have hr1 : ∀ v, sf.mem.get (k.fp + (out + 1)) = some v → rd (g ^ k.fp * (g * oout)) = some v :=
          fun v h ↦ by rw [← hout', ← pow_succ', ← pow_add]; exact hrd _ _ h
        have hr0 : ∀ v, sf.mem.get (k.fp + out) = some v → rd (g ^ k.fp * oout) = some v :=
          fun v h ↦ by rw [← hout', ← pow_add]; exact hrd _ _ h
        clear hro
        unfold KOutOk at hout
        cases hl : f.linked <;> cases hm : f.more <;> simp only [hl, hm, Bool.false_eq_true,
          ↓reduceIte, true_implies, false_implies] at hlr hmr ⊢
        all_goals
          rcases hsw : f.sw with _ | c <;> simp only [hsw] at hout ⊢
          · obtain ⟨hw0, hw1⟩ := hout
            cases h0 : f.w0 <;> cases h1 : f.w1 <;>
              simp_all [guard_some]
          · obtain ⟨h0, a, b, ha, hb, hw⟩ := hout
            simp_all [guard_some]
      | _ => simp [OpOf] at hopd
    unfold KeccakRowsHold
    rw [← hjdef, hrow]
    have hprev : prevAt outs L (p + 1) = outs j := by
      simp only [prevAt, List.getD_eq_getElem?_getD, hLp, Option.getD_some]
    rw [← hprev]
    exact ih (p + 1) (by omega)

/-! ## The steps' specs -/

/-- A successful `KECCAK` keeps the memory sound and extends it. -/
theorem keccak_mem {C : Ctx} {s s' : St} {ins : Array ℕ} {tok out : ℕ} {imm : K}
    {f : KeccakFlags} (hS : s.mem.Sound) (e : runOp C s (.keccak ins tok out imm f) = .ok s') :
    s.mem ≤ s'.mem ∧ s'.mem.Sound ∧ s'.pc = s.pc + 1 ∧ s'.fp = s.fp ∧ s'.steps = s.steps ∧
      s'.keccak = s.keccak.push ⟨s.pc, s.fp, (s'.keccak.getD s.keccak.size default).continues,
        f.more, kFree f s.free⟩ := by
  obtain ⟨cells, prev, continues, tokCells, O, m1, m2, hcu, -, -, -, hprev, -, -, hcap, hbase,
    hm1, hm2, rfl⟩ := keccak_ok e
  have hW := Mem.foldlM_ok (fun m (x : ℕ × E) ↦ m.put x.1 x.2) (fun _ _ ↦ True)
    (fun _ _ _ h _ ↦ h) (fun _ _ _ hm e ↦ ⟨(Mem.put_ok hm e).1, (Mem.put_ok hm e).2.1, trivial⟩)
    _ _ _ hS.wf hm1
  have hS1 : m1.Sound := by
    refine Mem.Sound.foldlM _ (fun x : ℕ × E ↦ x.1 < maxCells) (fun m x m' hm hx e ↦ hm.put hx e)
      _ s.mem m1 hS (fun x hx ↦ hcap _ (List.mem_append_left _ (List.mem_map_of_mem hx))) hm1
  have hM2 : m1 ≤ m2 ∧ m2.Sound := by
    unfold kMore at hm2
    cases hmore : f.more
    · simp only [hmore, Bool.false_eq_true, ↓reduceIte, List.foldlM_nil, pure_ok] at hm2
      subst hm2; exact ⟨Mem.le_refl _, hS1⟩
    · simp only [hmore, ↓reduceIte, List.foldlM_cons, List.foldlM_nil, bind_ok, pure_ok] at hm2
      obtain ⟨m3, e3, rfl⟩ := hm2
      obtain ⟨hle, hS3, -⟩ := hS1.putToken_ok
        (hcap _ (List.mem_append_right _ (by simp [kMore, hmore]))) e3
      exact ⟨hle, hS3⟩
  refine ⟨Mem.le_trans hW.1 (Mem.le_trans hM2.1 (Mem.foldl_ensure _ _ hM2.2.wf).1),
    hM2.2.foldl_ensure _ fun c hc' ↦ ?_, rfl, rfl, rfl, by simp⟩
  simp only [List.mem_append] at hc'
  rcases hc' with ((hc' | hc') | hc') | hc'
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc'
    exact hcu d (by simpa using (List.mem_filter.mp hd).2)
  · rcases hprev with ⟨-, ht, -, -, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
    · simp at hc'; omega
    · simp at hc'
  · exact hcap _ (List.mem_append_left _ hc')
  · exact hcap _ (List.mem_append_right _ hc')

/-- A successful `KECCAK` is a step of the ISA: it moves on. -/
theorem keccak_spec {C : Ctx} {s s' : St} {ins : Array ℕ} {tok out : ℕ} {imm : K}
    {f : KeccakFlags} {instr : LeanIsaInstruction} (hinstr : instr.opcode = .keccak)
    (hs : s.Good) (hS : s.mem.Sound) (hfp : s.fp < maxCells) (hpc : s.pc < C.ops.size)
    (e : runOp C s (.keccak ins tok out imm f) = .ok s') : OpSpec instr C.ops.size s s' := by
  obtain ⟨hle, hS', hpc', hfp', hst, -⟩ := keccak_mem hS e
  refine ⟨⟨hS'.wf, ?_⟩, hle, hst, by omega, by omega, fun M rd _ _ ↦ ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := keccak_ok e
    exact hs.dl
  · cases instr <;> simp [LeanIsaInstruction.opcode] at hinstr
    rw [hpc', hfp']
    simp [executeWith, next_gpow]

end

end LeanVM.Prover.Exec
