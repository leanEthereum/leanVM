/-
  LeanVM.Guest.EndExecXOp

  An executor instruction along the reference: every cell it touches is one the reference step
  reads.
-/

module

public import LeanVM.Guest.Mode.Frame
public import LeanVM.Prover.ExecuteComplete
import LeanVM.Prover.ExecuteCompleteKeccak
import LeanVM.Prover.ExecuteLinked
import LeanVM.Prover.ExecuteKeccak
import LeanVM.Semantics.KeccakCells
import LeanVM.Semantics.Lemmas
import Mathlib.Tactic.NormNum

/-!
# An executor instruction along the reference

`runOp_used`: on a state agreeing with the reference memory of a memory image of at most `2^28`
words, an instruction the reference step executes from the state's registers touches only cells it reads, so it keeps the cells used within
the image (`put_used`, `link_used`: what a write or a link adds to `used`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Mode
open LeanVM.Prover.Exec

@[expose] public section

/-! ## The cells used -/

theorem put_used {m m' : Mem} {c : ℕ} {v : E} (e : m.put c v = .ok m') : m'.used = max m.used (c + 1) := by
  have hu : (m.ensure c).used = max m.used (c + 1) := rfl
  simp only [Mem.put] at e
  generalize m.ensure c = m1 at e hu
  obtain ⟨cells, vals, members, links, used, tags⟩ := m1
  simp only at e hu
  rw [← hu]
  split at e
  · split_ifs at e
    simp only [pure_ok] at e; subst e; rfl
  · split at e
    · split_ifs at e
      simp only [pure_ok] at e; subst e; rfl
    · split_ifs at e
      simp only [pure_ok] at e; subst e; rfl
  · simp only [pure_ok] at e; subst e; exact Mem.setCell_used _ _ _

theorem newClass_used (m : Mem) (cs : List ℕ) (tag : Option ℕ) : (m.newClass cs tag).used = m.used := by
  obtain ⟨cells, vals, members, links, used, tags⟩ := m
  unfold Mem.newClass
  dsimp only
  suffices h : ∀ (l : List ℕ) (m0 : Mem) (k : ℕ), (l.foldl (fun m c ↦ m.join c k) m0).used = m0.used from
    (h _ _ _).trans rfl
  intro l
  induction l with
  | nil => intro m0 k; rfl
  | cons c l ih => intro m0 k; rw [List.foldl_cons, ih, Mem.join_used]

theorem link_used (m : Mem) (a b : ℕ) : (m.link a b).used = max m.used (max a b + 1) := by
  obtain ⟨cells, vals, members, links, used, tags⟩ := m
  unfold Mem.link
  dsimp only
  split
  · split_ifs
    · rfl
    · exact Mem.merge_used _ _ _
    · exact Mem.merge_used _ _ _
  · exact Mem.join_used _ _ _
  · exact Mem.join_used _ _ _
  · exact newClass_used _ _ _

theorem putToken_used {m m' : Mem} {c j : ℕ} (e : m.putToken c j = .ok m') :
    m'.used = max m.used (c + 1) := by
  have hu : (m.ensure c).used = max m.used (c + 1) := rfl
  simp only [Mem.putToken] at e
  generalize m.ensure c = m1 at e hu
  obtain ⟨cells, vals, members, links, used, tags⟩ := m1
  simp only at e hu
  rw [← hu]
  split at e
  · cases e
  · split_ifs at e
    simp only [pure_ok] at e; subst e; rfl
  · simp only [pure_ok] at e; subst e; exact newClass_used _ _ _

theorem copy_le {m m' : Mem} {src dst B : ℕ} (e : m.copy src dst = .ok m') (hu : m.used ≤ B)
    (hs : src < B) (hd : dst < B) : m'.used ≤ B := by
  unfold Mem.copy at e
  split at e
  · rw [put_used e]; omega
  · split_ifs at e
    simp only [pure_ok] at e; subst e; rw [link_used]; omega

theorem combine_le {m m' : Mem} {op : E → E → E} {one : E} {ca cb cc B : ℕ}
    (e : m.combine op one ca cb cc = .ok m') (hu : m.used ≤ B) (ha : ca < B) (hb : cb < B)
    (hc : cc < B) : m'.used ≤ B := by
  unfold Mem.combine at e
  simp only [bind_ok] at e
  obtain ⟨x, -, y, -, e⟩ := e
  rcases x with _ | va <;> rcases y with _ | vb <;> dsimp only at e
  · cases e
  · split_ifs at e
    exact copy_le e hu ha hc
  · split_ifs at e
    exact copy_le e hu hb hc
  · rw [put_used e]; omega

theorem backSolve_le {m m' : Mem} {ca cb cc B : ℕ} (e : m.backSolve ca cb cc = .ok m') (hu : m.used ≤ B)
    (ha : ca < B) (hb : cb < B) (hc : cc < B) : m'.used ≤ B := by
  unfold Mem.backSolve at e
  by_cases h : (m.held cc && m.held ca != m.held cb) = true
  · simp only [h, ↓reduceIte] at e
    have hU : (if m.held ca = true then (ca, cb) else (cb, ca)).2 < B := by split_ifs <;> assumption
    generalize (if m.held ca = true then (ca, cb) else (cb, ca)) = ku at e hU
    obtain ⟨known, unknown⟩ := ku
    dsimp only at e hU
    split at e
    · split_ifs at e
      rw [put_used e]; omega
    · cases e
    · split_ifs at e
      exact copy_le e hu hc hU
    · split_ifs at e
      rw [put_used e]; omega
  · simp only [h, Bool.false_eq_true, ↓reduceIte, pure_ok] at e; subst e; exact hu

theorem store_le {m m' : Mem} {a2 a3 B : ℕ} (e : m.store a2 a3 = .ok m') (hu : m.used ≤ B) (h2 : a2 < B)
    (h3 : a3 < B) : m'.used ≤ B := by
  unfold Mem.store at e
  split_ifs at e
  · exact copy_le e hu h2 h3
  · exact copy_le e hu h3 h2
  · simp only [pure_ok] at e; subst e; rw [link_used]; omega

theorem foldl_ensure_used {B : ℕ} : ∀ (l : List ℕ) (m : Mem), m.used ≤ B → (∀ c ∈ l, c < B) →
    (l.foldl Mem.ensure m).used ≤ B
  | [], _, h, _ => h
  | c :: l, m, h, hl => foldl_ensure_used l _ (by
      have := hl c List.mem_cons_self
      simp only [Mem.ensure_used]; omega) fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)

/-! ## The cells an instruction touches -/

theorem foldlM_used {α : Type} {B : ℕ} (f : Mem → α → Except Fault Mem) (P : α → Prop)
    (hf : ∀ m x m', P x → f m x = .ok m' → m.used ≤ B → m'.used ≤ B) :
    ∀ (l : List α) (m m' : Mem), l.foldlM f m = .ok m' → m.used ≤ B → (∀ x ∈ l, P x) → m'.used ≤ B
  | [], m, m', e, h, _ => by simp only [List.foldlM_nil, pure_ok] at e; subst e; exact h
  | x :: l, m, m', e, h, hl => by
    rw [List.foldlM_cons, bind_ok] at e
    obtain ⟨m1, e1, e⟩ := e
    exact foldlM_used f P hf l m1 m' e (hf m x m1 (hl x List.mem_cons_self) e1 h)
      fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)

/-- A cell the reference reads, below `2^62`, is a word of its image. -/
theorem lt_of_read {κ : ℕ} (hκ : κ ≤ 28) {img : MemoryImage κ} {c : ℕ} {v : E} (hc : c < 2 ^ 62)
    (h : img.read (g ^ c) = some v) : c < 2 ^ κ := by
  obtain ⟨i, hi, -⟩ := (MemoryImage.read_eq_some_iff (by omega) img).mp h
  have hi' : (i : ℕ) < 2 ^ 28 := lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) hκ)
  have := gpow_inj (by omega) (by omega) hi
  have := i.isLt
  omega

/-- The cells a reference `KECCAK` reads, at frame `fp`, each a word of the image: its message
cells, its token cell if it continues a state, and the cells it writes (`kWrites`, `kMore`), as its
row of the `KECCAK` table reads them (`keccakRow?`). `True` for every other instruction, whose reads
`executeWith` makes. -/
def KeccakImg {κ : ℕ} (img : MemoryImage κ) (fp : ℕ) : Op → Prop
  | .keccak ins tok out _ flags =>
    (∀ c, flags.skips c = false → ∃ v, img.read (g ^ kCell fp ins c) = some v) ∧
      (flags.linked = true → ∃ v, img.read (g ^ (fp + tok)) = some v) ∧
      (∀ m o, ∀ x ∈ kWrites m fp out flags o, ∃ v, img.read (g ^ x.1) = some v) ∧
      (∀ d ∈ kMore fp out flags, ∃ v, img.read (g ^ d) = some v)
  | _ => True

theorem optMapM_some {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (l' : List β), l.mapM f = some l' → ∀ x ∈ l, ∃ y, f x = some y
  | [], _, _, x, hx => by simp at hx
  | a :: l, l', h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, -⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨y, hy⟩
    · exact optMapM_some f l ys hys x hx

/-- **An instruction touches only cells the reference step reads**: on a state agreeing with the
reference memory, one the reference step executes keeps the cells used within its image. -/
theorem runOp_used {C : Ctx} {s s' : St} {op : Op} {ins : LeanIsaInstruction} {κ : ℕ}
    {img : MemoryImage κ} {r' : Registers K} (hκ : κ ≤ 28) (hs : Fine (refMem img) s) (hop : OpOf ins op)
    (e : runOp C s op = .ok s') (hex : executeWith img.read ⟨g ^ s.pc, g ^ s.fp⟩ ins = some r')
    (hk : KeccakImg img s.fp op) (hu : s.mem.used ≤ 2 ^ κ) : s'.mem.used ≤ 2 ^ κ := by
  have hr : ∀ c v, c < maxCells → img.read (g ^ c) = some v → c < 2 ^ κ := fun c v hc h ↦
    lt_of_read hκ (by unfold maxCells at hc; omega) h
  have hgood : s.Good := ⟨hs.agree.wf, hs.dl⟩
  cases op with
  | xor =>
    cases ins <;> simp only [OpOf] at hop
    obtain ⟨rfl, rfl, rfl⟩ := hop
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff, ← pow_add] at hex
    obtain ⟨_, ha, _, hb, _, hc, -⟩ := hex
    simp only [runOp, bind_ok] at e
    obtain ⟨ca, hca, cb, hcb, cc, hcc, s1, hs1, e⟩ := e
    simp only [pure_ok] at e; subst e
    obtain ⟨m, hm, rfl⟩ := St.withMem_ok hs1
    rw [bind_ok] at hm
    obtain ⟨m1, hm1, hm⟩ := hm
    simp only [pure_ok] at hm; subst hm
    obtain ⟨rfl, ha'⟩ := cellAt_ok hca
    obtain ⟨rfl, hb'⟩ := cellAt_ok hcb
    obtain ⟨rfl, hc'⟩ := cellAt_ok hcc
    have h1 := hr _ _ ha' ha
    have h2 := hr _ _ hb' hb
    have h3 := hr _ _ hc' hc
    have := combine_le hm1 hu h1 h2 h3
    simp only [Mem.ensure_used]
    omega
  | mul =>
    cases ins <;> simp only [OpOf] at hop
    obtain ⟨rfl, rfl, rfl⟩ := hop
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff, ← pow_add] at hex
    obtain ⟨_, ha, _, hb, _, hc, -⟩ := hex
    simp only [runOp, bind_ok] at e
    obtain ⟨ca, hca, cb, hcb, cc, hcc, s1, hs1, e⟩ := e
    simp only [pure_ok] at e; subst e
    obtain ⟨m, hm, rfl⟩ := St.withMem_ok hs1
    simp only [bind_ok, pure_ok] at hm
    obtain ⟨m0, hm0, m1, hm1, rfl⟩ := hm
    obtain ⟨rfl, ha'⟩ := cellAt_ok hca
    obtain ⟨rfl, hb'⟩ := cellAt_ok hcb
    obtain ⟨rfl, hc'⟩ := cellAt_ok hcc
    have h1 := hr _ _ ha' ha
    have h2 := hr _ _ hb' hb
    have h3 := hr _ _ hc' hc
    have := combine_le hm1 (backSolve_le hm0 hu h1 h2 h3) h1 h2 h3
    simp only [Mem.ensure_used]
    omega
  | set =>
    cases ins <;> simp only [OpOf] at hop
    obtain ⟨rfl, rfl⟩ := hop
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff, ← pow_add] at hex
    obtain ⟨_, ha, -⟩ := hex
    simp only [runOp, bind_ok] at e
    obtain ⟨ca, hca, s1, hs1, e⟩ := e
    simp only [pure_ok] at e; subst e
    obtain ⟨m, hm, rfl⟩ := St.withMem_ok hs1
    obtain ⟨rfl, ha'⟩ := cellAt_ok hca
    have := hr _ _ ha' ha
    simp only [put_used hm]
    omega
  | deref o1 o2 o3 mode =>
    cases ins <;> simp only [OpOf] at hop
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hop
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
    obtain ⟨p, hp, -, -, v3, h3, v2, h2, -⟩ := hex
    simp only [runOp, bind_ok] at e
    obtain ⟨a1, ha1, p', hp', e⟩ := e
    split_ifs at e with hl1
    · simp [bind_ok] at e
    simp only [bind_ok] at e
    obtain ⟨⟨a2, s2⟩, hlog, a3, ha3, s3, hs3, e⟩ := e
    simp only [pure_ok] at e; subst e
    obtain ⟨-, hgb, ha2'⟩ := St.derefCell_ok hgood hlog
    obtain ⟨D, rfl⟩ := St.derefCell_dl hlog
    dsimp only at ha3 hs3
    obtain ⟨m', hm', rfl⟩ := St.withMem_ok hs3
    obtain ⟨rfl, ha1'⟩ := cellAt_ok ha1
    obtain ⟨rfl, ha3'⟩ := cellAt_ok ha3
    rw [← pow_add] at hp h3
    have hpp : p' = p := by
      rw [← hs.agree.get _ _ (Mem.read_ok hp')]
      exact ((refRd_img hκ img) _ _ (by unfold maxCells at ha1'; omega) hp).2
    rw [hpp] at hgb
    rw [← hgb] at h2
    have h1 := hr _ _ ha1' hp
    have h2' := hr _ _ ha2' h2
    have h3' := hr _ _ ha3' h3
    have hfin : ∀ m0 : Mem, m0.used ≤ max s.mem.used (max (a2 + 1) (s.fp + o3 + 1)) →
        (((m0.ensure (s.fp + o1)).ensure a2).ensure (s.fp + o3)).used ≤ 2 ^ κ := fun m0 h0 ↦ by
      simp only [Mem.ensure_used]; omega
    simp only at hm'
    cases mode with
    | cell =>
      simp only [bind_ok, pure_ok] at hm'
      obtain ⟨m0, hm0, rfl⟩ := hm'
      exact hfin m0 (store_le hm0 (by omega) (by omega) (by omega))
    | pc =>
      simp only [bind_ok, pure_ok] at hm'
      obtain ⟨m0, hm0, rfl⟩ := hm'
      exact hfin m0 (by rw [put_used hm0]; omega)
    | fp =>
      simp only [bind_ok, pure_ok] at hm'
      obtain ⟨m0, hm0, rfl⟩ := hm'
      exact hfin m0 (by rw [put_used hm0]; omega)
  | jump c d f =>
    cases ins <;> simp only [OpOf] at hop
    obtain ⟨rfl, rfl, rfl⟩ := hop
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff, ← pow_add] at hex
    obtain ⟨_, hc, _, hd, _, hf, -⟩ := hex
    simp only [runOp, bind_ok] at e
    obtain ⟨ca, hca, cb, hcb, cc, hcc, wc, -, vc, -, wd, -, vd, -, wf, -, vf, -, s1, hs1, e⟩ := e
    obtain ⟨m, hm, rfl⟩ := St.withMem_ok hs1
    simp only [pure_ok] at hm; subst hm
    obtain ⟨rfl, hc'⟩ := cellAt_ok hca
    obtain ⟨rfl, hd'⟩ := cellAt_ok hcb
    obtain ⟨rfl, hf'⟩ := cellAt_ok hcc
    have := hr _ _ hc' hc
    have := hr _ _ hd' hd
    have := hr _ _ hf' hf
    have hu1 : (((s.mem.ensure (s.fp + c)).ensure (s.fp + d)).ensure (s.fp + f)).used ≤ 2 ^ κ := by
      simp only [Mem.ensure_used]; omega
    split_ifs at e
    · simp only [pure_ok] at e; subst e; exact hu1
    · simp only [bind_ok, pure_ok] at e
      obtain ⟨⟨pc', s2⟩, h2, ⟨fp', s3⟩, h3, rfl⟩ := e
      show s3.mem.used ≤ _
      rw [LeanVM.Prover.Exec.St.logOr_mem h3, LeanVM.Prover.Exec.St.logOr_mem h2]
      exact hu1
  | keccak ins0 tok out imm flags =>
    cases ins with
    | keccak om orun ob8 otok oout imm' flags' =>
      obtain ⟨-, -, -, -, -⟩ := hop
      obtain ⟨hki, hkt, hkw, hkm⟩ := hk
      obtain ⟨cells, prev, continues, tokCells, O, m1, m2, hcu, -, -, -, hprev, -, -, hlt0, -, hm1, hm2, rfl⟩ :=
        keccak_ok e
      have hlt : ∀ c, c < maxCells → (∃ v, img.read (g ^ c) = some v) → c < 2 ^ κ := fun c hc ⟨v, hv⟩ ↦
        hr c v hc hv
      have hcl : ∀ x ∈ kReads s.fp ins0 flags, x < 2 ^ κ := fun x hx ↦ by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        have hs : flags.skips c = false := by simpa using (List.mem_filter.mp hc).2
        exact hlt _ (hcu c hs) (hki c hs)
      have htl : ∀ x ∈ tokCells, x < 2 ^ κ := fun x hx ↦ by
        rcases hprev with ⟨hl, hlt', -, -, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
        · rw [List.mem_singleton] at hx; subst hx
          exact hlt _ hlt' (hkt hl)
        · simp at hx
      have hwl : ∀ x ∈ kWrites s.mem s.fp out flags O, x.1 < 2 ^ κ := fun x hx ↦
        hlt _ (hlt0 _ (List.mem_append_left _ (List.mem_map_of_mem hx))) (hkw _ _ x hx)
      have hml : ∀ x ∈ kMore s.fp out flags, x < 2 ^ κ := fun x hx ↦
        hlt _ (hlt0 _ (List.mem_append_right _ hx)) (hkm x hx)
      refine foldl_ensure_used _ _ ?_ fun x hx ↦ ?_
      · refine foldlM_used _ (fun x : ℕ ↦ x < 2 ^ κ) (fun m x m' hx e hu ↦ ?_) _ _ _ hm2
          (foldlM_used _ (fun x : ℕ × E ↦ x.1 < 2 ^ κ) (fun m x m' hx e hu ↦ ?_) _ _ _ hm1 hu hwl) hml
        · rw [putToken_used e]; omega
        · rw [put_used e]; omega
      · simp only [List.mem_append, List.mem_map] at hx
        rcases hx with ((hx | hx) | ⟨y, hy, rfl⟩) | hx
        · exact hcl x hx
        · exact htl x hx
        · exact hwl y hy
        · exact hml x hx
    | _ => simp only [OpOf] at hop

end

end LeanVM.Guest.EndExec
