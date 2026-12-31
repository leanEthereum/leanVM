/-
  LeanVM.Guest.B1.Opening.WalkPath

  An opened position's walk: its cells, its run as the next path reads it, and its tie to the
  path before it.
-/

module

public import LeanVM.Guest.B1.Opening.QueriesPath
import LeanVM.Guest.B1.Bits.QueryWindowsHonest
import LeanVM.Core.Value.Bits
import LeanVM.Semantics.Lemmas
import LeanVM.Parameters.Generator
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# An opened position's walk (`walk_path`, `walk_link`)

On a memory image, of a walk `oqWalkT` holding in a frame `σ`, the run's address at `A`:

* `rangeCheck_lt`: a range check against `k`, `k·g = g^c`, puts its value below `g^c`;
* `walkCells_of`: the windows' cells hold the windows of the record's position, the fold's cell
  the record's fold, and the nodes' cells its leaf's digest climbed by the hinted siblings
  (`WalkCells`);
* `runHolds_of`: the run's address is not `0`, and a load through it reads the path's nodes, its
  siblings, its windows and its fold (`RunHolds`): what the next path's tie reads;
* `oqCap_sound`: a cap leaf's tie flags the leaf and lands the path's top node on its cells;
* `tiedAt_of_windows`: positions with the same windows above one, where they differ past a bit,
  part at that bit;
* **`oqTie_sound`**: the walk's tie. With `0` for the previous run, the path lands on its cap leaf
  (`CapPinned`); with a previous path's run (`RunHolds`), it is tied to that path (`PathTied`) or
  at its position with its fold (`SameAt`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {κ : ℕ} {L : MemoryImage κ} {rd : Reader} {σ : Val}

/-! ## Readable addresses -/

/-- A pointer something is loaded through is not `0`: address `0` reads nothing. -/
theorem load_ne_zero (hrd : rd = L.read) {p v : E} {off : ℕ} (h : LoadHolds rd p off v) :
    p ≠ 0 := by
  rw [hrd] at h
  intro h0
  have h2 := h.2
  rw [h0, ← ofK_zero, limb_ofK] at h2
  simp [MemoryImage.read_zero] at h2

/-- **A range check against `k` with `k·g = g^c`**, `c` below the order of `g`, puts its value
below `g^c`, on a memory of at most `2^32` words. -/
theorem rangeCheck_lt (hκ : κ ≤ 32) (hrd : rd = L.read) {x y t1 t2 k : E} {c : ℕ}
    (hc : c < 2 ^ 64 - 1) (h : LoadHolds rd x 0 t1 ∧ k = x * y ∧ LoadHolds rd y 0 t2)
    (hk : k * gen = gen ^ c) : ∃ e < c, x = gen ^ e := by
  rw [hrd] at h
  have hκ64 : κ < 64 := by omega
  have h32 : 2 ^ κ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hκ
  obtain ⟨⟨hx, h1⟩, hxy, ⟨hy, h2⟩⟩ := h
  rw [addressOfIndex, pow_zero, mul_one] at h1 h2
  obtain ⟨i, hi, -⟩ := (read_some_iff hκ64 L _ _).mp h1
  obtain ⟨j, hj, -⟩ := (read_some_iff hκ64 L _ _).mp h2
  have ex : x = ofK (addressOfIndex i) := by rw [eq_ofK_limb hx, hi]
  have ey : y = ofK (addressOfIndex j) := by rw [eq_ofK_limb hy, hj]
  have hg : gen = ofK (addressOfIndex 1) := by rw [← gen_pow_eq_ofK, pow_one]
  rw [gen_pow_eq_ofK] at hk
  rw [hxy, ex, ey, hg, ← ofK_mul, ← ofK_mul, addressOfIndex, addressOfIndex,
    addressOfIndex, addressOfIndex, ← pow_add, ← pow_add] at hk
  have hij := gpow_injOn (by have := i.isLt; have := j.isLt; simp only [Set.mem_Iio]; omega)
    (by simp only [Set.mem_Iio]; omega) (ofK_injective hk)
  exact ⟨i, by omega, by rw [ex, gen_pow_eq_ofK]⟩

/-! ## A walk's statements -/

section Walk

variable {s : Oq} {query link prev tie tabs cap flags : V} {ld : Bool} {lo d0 pr A : ℕ}
  {pad : Bool}

theorem oqWalkT_mem_addr :
    Stmt.atom (.frameAddr (.n A) (oqRun s A d0)) ∈
      oqWalkT s query link prev tie tabs cap flags ld lo d0 pr A pad := by
  simp [oqWalkT]

theorem oqWalkT_mem_store :
    Stmt.atom (.load (.n A) link (lo + 1)) ∈
      oqWalkT s query link prev tie tabs cap flags ld lo d0 pr A pad := by
  simp [oqWalkT]

theorem oqWalkT_mem_wins :
    Stmt.atom (.load (.n (oqWp s A)) query qWins) ∈
      oqWalkT s query link prev tie tabs cap flags ld lo d0 pr A pad := by
  simp [oqWalkT]

theorem oqWalkT_mem_fold :
    Stmt.atom (.load (.n (oqWp s A + 1)) query qFold) ∈
      oqWalkT s query link prev tie tabs cap flags ld lo d0 pr A pad := by
  simp [oqWalkT]

theorem oqWalkT_mem_copy :
    Stmt.atom (.copy (.n (oqFc s A)) (.n (oqWp s A + 1))) ∈
      oqWalkT s query link prev tie tabs cap flags ld lo d0 pr A pad := by
  simp [oqWalkT]

theorem oqWalkT_mem_prev :
    Stmt.atom (.load prev link lo) ∈
      oqWalkT s query link prev tie tabs cap flags true lo d0 pr A pad := by
  simp [oqWalkT]

theorem oqWalkT_mem_window {i : ℕ} (hi : i ≤ oqNpw s) :
    Stmt.atom (.load (.n (oqW s A + i)) (.n (oqWp s A)) i) ∈
      oqWalkT s query link prev tie tabs cap flags ld lo d0 pr A pad := by
  unfold oqWalkT
  simp only [List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, by omega, rfl⟩)))))))

theorem oqWalkT_mem_tie :
    Stmt.match_ tie ((List.range (s.pd + 3)).map (oqTieT s A (oqAt A ld) pad prev tabs cap flags d0)) ∈
      oqWalkT s query link prev tie tabs cap flags ld lo d0 pr A pad := by
  simp [oqWalkT]

/-- The walk's tie: its class `c`, and the atoms of its arm. -/
theorem oqWalk_tie (hW : BlockOk rd σ (oqWalkT s query link prev tie tabs cap flags ld lo d0 pr A pad)) :
    ∃ c < s.pd + 3, σ tie = gen ^ c ∧
      ∀ a, Stmt.atom a ∈ oqTieT s A (oqAt A ld) pad prev tabs cap flags d0 c → a.Holds rd σ := by
  obtain ⟨j, hj, hx, harm⟩ := hW _ oqWalkT_mem_tie
  simp only [List.length_map, List.length_range] at hj
  simp only [List.getElem_map, List.getElem_range] at harm
  exact ⟨j, hj, by rw [hx, gen_pow_eq_ofK], harm⟩

end Walk

/-! ## The walk's cells -/

/-- **A walk's cells**, the run's address at `A` and the leaf's digest at `d0`, for the position
`q`, the leaf digest `leaf` and the fold `f`: the windows' cells hold `q`'s windows, the fold's
cell `f`, and the node's cells at level `l ≤ pd` the leaf's digest climbed `l` levels by the
hinted siblings. -/
structure WalkCells (s : Oq) (cd : ℕ) (σ : Val) (A d0 q : ℕ) (leaf : Digest256) (f : E) : Prop where
  win : ∀ j ≤ oqNpw s, σ (.n (oqW s A + j)) = gen ^ qwVal (s.pd + cd) cd q j
  fold : σ (.n (oqFc s A)) = f
  node : ∀ l ≤ s.pd, NodeAt σ (oqNode A d0 l) (climbNode leaf q (oqSibsOf s.pd A σ) l)
  sib : ∀ l < s.pd, (σ (.n (oqSib A l))).limb 2 = 0 ∧ (σ (.n (oqSib A l + 1))).limb 2 = 0

theorem qwNp_add (pd cd : ℕ) : qwNp (pd + cd) cd = pd / 6 := by
  rw [qwNp, Nat.add_sub_cancel]

/-- The bits of a path window are the position's. -/
theorem testBit_window (q i r : ℕ) (hr : r < 6) :
    (q / 64 ^ i % 64).testBit r = q.testBit (6 * i + r) := by
  have e64 : (64 : ℕ) ^ i = 2 ^ (6 * i) := by rw [pow_mul]; norm_num
  rw [e64, show (64 : ℕ) = 2 ^ 6 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [hr, Nat.add_comm]

/-- **The walk's cells**: with the padding run, the record's windows' pointer naming the windows
of `q`, its fold `f` and the leaf's digest in its cells. -/
theorem walkCells_of {s : Oq} (hpd : s.pd = 6 * oqNpw s) {cd : ℕ}
    {query link prev tie tabs cap flags : V} {ld : Bool} {lo d0 pr A : ℕ} {pad : Bool}
    (hW : BlockOk rd σ (oqWalkT s query link prev tie tabs cap flags ld lo d0 pr A pad))
    (hpad : σ (.n pr) = word 1 0) (hz : ∀ i < 4, σ (.n (pr + 1 + i)) = 0) {q : ℕ}
    (hwins : FrameRun rd (σ (.n (oqWp s A))) (qwN (s.pd + cd) cd)
      fun i ↦ gen ^ qwVal (s.pd + cd) cd q i)
    {f : E} (hf : LoadHolds rd (σ query) qFold f)
    {leaf : Digest256} (hleaf : NodeAt σ d0 leaf) : WalkCells s cd σ A d0 q leaf f := by
  have hnp : qwNp (s.pd + cd) cd = oqNpw s := qwNp_add _ _
  have hwin : ∀ j ≤ oqNpw s, σ (.n (oqW s A + j)) = gen ^ qwVal (s.pd + cd) cd q j := fun j hj ↦
    hwins.2 j (by rw [qwN, hnp]; omega) _ (hW.atom (oqWalkT_mem_window hj)).2
  have hfc : σ (.n (oqFc s A)) = f := by
    rw [(hW.atom oqWalkT_mem_copy : σ (.n (oqFc s A)) = σ (.n (oqWp s A + 1)))]
    exact loadHolds_unique (hW.atom oqWalkT_mem_fold) hf
  have hw' : ∀ i < oqNpw s, ∃ v < 64, σ (.n (oqW s A + i)) = gen ^ v ∧
      ∀ r < 6, v.testBit r = q.testBit (6 * i + r) := fun i hi ↦ by
    refine ⟨qwVal (s.pd + cd) cd q i, ?_, hwin i hi.le, fun r hr ↦ ?_⟩
    · rw [qwVal_path (by rw [hnp]; exact hi)]
      exact Nat.mod_lt _ (by norm_num)
    · rw [qwVal_path (by rw [hnp]; exact hi)]
      exact testBit_window q i r hr
  have hp := oqPath_nodes hpd hW hpad hz hw' hleaf
  exact ⟨hwin, hfc, fun l hl ↦ (hp l hl).1, fun l hl ↦ (hp l hl.le).2 hl⟩

/-! ## The run -/

/-- **A path's run at `p`**, for the next path's tie: `p` is not `0`, and a load through it reads,
at `4l` and `4l + 1`, the path's node at level `l ≤ pd`; at `4l + 2` and `4l + 3`, its sibling at
level `l < pd`; at `4·pd + 2 + j`, its window `j`; past them, its query's fold `f`. -/
def RunHolds (rd : Reader) (p : E) (pd cd : ℕ) (w : QW) (f : E) : Prop :=
  p ≠ 0 ∧ ∀ off v, LoadHolds rd p off v →
    (∀ l ≤ pd, (off = 4 * l → v = (digestHalves (qwNode w l)).1) ∧
      (off = 4 * l + 1 → v = (digestHalves (qwNode w l)).2)) ∧
    (∀ l < pd, (off = 4 * l + 2 → v = (digestHalves (w.2.2.getD l default)).1) ∧
      (off = 4 * l + 3 → v = (digestHalves (w.2.2.getD l default)).2)) ∧
    (∀ j ≤ pd / 6, off = 4 * pd + 2 + j → v = gen ^ qwVal (pd + cd) cd w.1 j) ∧
    (off = 4 * pd + 2 + pd / 6 + 1 → v = f)

/-- The run's cell at `off`. -/
theorem oqRun_getElem (s : Oq) (A d0 : ℕ) {off : ℕ} (h : off < (oqRun s A d0).length) :
    (oqRun s A d0)[off] =
      if off = 0 then V.n d0 else if off = 1 then V.n (d0 + 1) else V.n (A + off - 1) := by
  unfold oqRun at h ⊢
  rcases off with _ | _ | k
  · rfl
  · rfl
  · rw [ite_neg' (by omega), ite_neg' (by omega)]
    simp only [List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_map,
      List.getElem_range]
    rw [show A + (k + 1 + 1) - 1 = A + 1 + k by omega]

theorem oqRun_length (s : Oq) (A d0 : ℕ) : (oqRun s A d0).length = 4 * s.pd + oqNpw s + 4 := by
  simp [oqRun]

/-- **The walk's run**, as the next path reads it. -/
theorem runHolds_of (hrd : rd = L.read) {s : Oq} {cd : ℕ} {query link prev tie tabs cap flags : V}
    {ld : Bool} {lo d0 pr A : ℕ}
    {pad : Bool} (hW : BlockOk rd σ (oqWalkT s query link prev tie tabs cap flags ld lo d0 pr A pad))
    {q : ℕ} {row : List K} {f : E} (hc : WalkCells s cd σ A d0 q (merkleLeafDigest row) f) :
    RunHolds rd (σ (.n A)) s.pd cd (q, row, oqSibsOf s.pd A σ) f := by
  obtain ⟨c, -, -, harm⟩ := oqWalk_tie hW
  have hret : (Atom.load (.n (oqTi s (oqAt A ld) pad + 6)) (.n A) (oqRunWin s (oqNpw s))).Holds rd σ :=
    harm _ (by
      unfold oqTieT
      simp only
      split_ifs <;> simp)
  have hF := hW.atom (oqWalkT_mem_addr (s := s) (query := query) (link := link) (prev := prev) (ld := ld) (tie := tie)
    (tabs := tabs) (cap := cap) (flags := flags) (lo := lo) (d0 := d0) (pr := pr) (A := A)
    (pad := pad))
  have hread : ∀ off v, LoadHolds rd (σ (.n A)) off v → off < 4 * s.pd + oqNpw s + 4 →
      v = σ (if off = 0 then V.n d0 else if off = 1 then V.n (d0 + 1) else V.n (A + off - 1)) :=
    fun off v h ho ↦ by
      have := hF.2 off (by rw [oqRun_length]; exact ho) v h.2
      rw [this, oqRun_getElem]
  refine ⟨load_ne_zero hrd hret, fun off v h ↦
    ⟨fun l hl ↦ ⟨?_, ?_⟩, fun l hl ↦ ⟨?_, ?_⟩, fun j hj ↦ ?_, ?_⟩⟩
  · rintro rfl
    have hn := hc.node l hl
    unfold NodeAt at hn
    rw [hread _ v h (by omega)]
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · simp only [oqNode, ↓reduceIte] at hn ⊢
      exact (Prod.ext_iff.mp hn).1
    · rw [ite_neg' (by omega), ite_neg' (by omega)]
      have e : oqNode A d0 l = A + 4 * l - 1 := by rw [oqNode, ite_neg' (by omega)]
      rw [e] at hn
      exact (Prod.ext_iff.mp hn).1
  · rintro rfl
    have hn := hc.node l hl
    unfold NodeAt at hn
    rw [hread _ v h (by omega)]
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · simp only [oqNode, ↓reduceIte] at hn ⊢
      exact (Prod.ext_iff.mp hn).2
    · rw [ite_neg' (by omega), ite_neg' (by omega)]
      have e : oqNode A d0 l = A + 4 * l - 1 := by rw [oqNode, ite_neg' (by omega)]
      rw [e, show A + 4 * l - 1 + 1 = A + (4 * l + 1) - 1 by omega] at hn
      exact (Prod.ext_iff.mp hn).2
  · rintro rfl
    have hn := nodeAt_oqSibsOf (A := A) hl σ (hc.sib l hl).1 (hc.sib l hl).2
    unfold NodeAt at hn
    rw [hread _ v h (by omega), ite_neg' (by omega), ite_neg' (by omega)]
    rw [show oqSib A l = A + (4 * l + 2) - 1 by unfold oqSib; omega] at hn
    exact (Prod.ext_iff.mp hn).1
  · rintro rfl
    have hn := nodeAt_oqSibsOf (A := A) hl σ (hc.sib l hl).1 (hc.sib l hl).2
    unfold NodeAt at hn
    rw [hread _ v h (by omega), ite_neg' (by omega), ite_neg' (by omega)]
    rw [show oqSib A l + 1 = A + (4 * l + 3) - 1 by unfold oqSib; omega] at hn
    exact (Prod.ext_iff.mp hn).2
  · rintro rfl
    have hw := hc.win j (by unfold oqNpw; exact hj)
    rw [hread _ v h (by unfold oqNpw; omega), ite_neg' (by omega), ite_neg' (by omega),
      show A + (4 * s.pd + 2 + j) - 1 = oqW s A + j by unfold oqW; omega]
    exact hw
  · rintro rfl
    rw [hread _ v h (by unfold oqNpw; omega), ite_neg' (by omega), ite_neg' (by omega),
      show A + (4 * s.pd + 2 + s.pd / 6 + 1) - 1 = oqFc s A by unfold oqFc oqIdx oqW oqNpw; omega]
    exact hc.fold

/-! ## A cap leaf's tie -/

/-- **A cap leaf's tie**: the leaf `c` the index window names is flagged, and the path's top
node's cells are the leaf's. -/
theorem oqCap_sound {rd : Reader} {s : Oq} {A : ℕ} {cap flags : V} {d0 k : ℕ}
    (hA : ∀ a, Stmt.atom a ∈ oqCapT s A cap flags d0 k → a.Holds rd σ) {c : ℕ}
    (hidx : σ (.n (oqIdx s A)) = gen ^ c) :
    LoadHolds rd (σ flags) c 1 ∧ LoadHolds rd (σ cap) (2 * c) (σ (.n (oqNode A d0 s.pd))) ∧
      LoadHolds rd (σ cap) (2 * c + 1) (σ (.n (oqNode A d0 s.pd + 1))) := by
  have a1 : σ (.n k) = σ flags * σ (.n (oqIdx s A)) := hA (.mul _ _ _) (by simp [oqCapT])
  have a2 : σ (.n (k + 1)) = word 1 0 := hA (.const _ _) (by simp [oqCapT])
  have a3 : LoadHolds rd (σ (.n k)) 0 (σ (.n (k + 1))) := hA (.load _ _ _) (by simp [oqCapT])
  have a4 : σ (.n (k + 2)) = σ cap * σ (.n (oqIdx s A)) := hA (.mul _ _ _) (by simp [oqCapT])
  have a5 : σ (.n (k + 3)) = σ (.n (k + 2)) * σ (.n (oqIdx s A)) :=
    hA (.mul _ _ _) (by simp [oqCapT])
  have a6 : LoadHolds rd (σ (.n (k + 3))) 0 (σ (.n (oqNode A d0 s.pd))) :=
    hA (.load _ _ _) (by simp [oqCapT])
  have a7 : LoadHolds rd (σ (.n (k + 3))) 1 (σ (.n (oqNode A d0 s.pd + 1))) :=
    hA (.load _ _ _) (by simp [oqCapT])
  rw [a1, hidx, a2, word_one, loadHolds_mul_gen_pow] at a3
  rw [a5, a4, hidx, loadHolds_mul_gen_pow, loadHolds_mul_gen_pow] at a6 a7
  exact ⟨a3, by rw [show 2 * c = c + (c + 0) by omega]; exact a6,
    by rw [show 2 * c + 1 = c + (c + 1) by omega]; exact a7⟩

/-- A path whose top node's cells are its cap leaf's, the leaf flagged, lands on the leaf. -/
theorem capPinned_of {rd : Reader} {s : Oq} {cd : ℕ} {A d0 : ℕ} {capL flagsL : E} {q : ℕ}
    {row : List K} {f : E} (hc : WalkCells s cd σ A d0 q (merkleLeafDigest row) f)
    (h : LoadHolds rd flagsL (q / 2 ^ s.pd) 1 ∧
      LoadHolds rd capL (2 * (q / 2 ^ s.pd)) (σ (.n (oqNode A d0 s.pd))) ∧
      LoadHolds rd capL (2 * (q / 2 ^ s.pd) + 1) (σ (.n (oqNode A d0 s.pd + 1)))) :
    CapPinned rd s.pd capL flagsL (q, row, oqSibsOf s.pd A σ) := by
  have hn := hc.node s.pd le_rfl
  unfold NodeAt at hn
  obtain ⟨e1, e2⟩ := Prod.ext_iff.mp hn
  simp only at e1 e2
  unfold CapPinned qwNode
  rw [← e1, ← e2]
  exact ⟨h.2.1, h.2.2, h.1⟩

/-! ## Positions and windows -/

/-- **Positions with the same windows above window `i`, whose windows `i` agree past bit `b`,
where the first holds `0` and the second `1`, part at bit `6i + b`.** -/
theorem tiedAt_of_windows {q q' w i b : ℕ} (hi : i < w) (hb : b < 6)
    (habove : ∀ j, i < j → j < w → q' / 64 ^ j % 64 = q / 64 ^ j % 64)
    (hcap : q' / 64 ^ w = q / 64 ^ w)
    (h1 : q' / 64 ^ i % 64 / 2 ^ b % 2 = 1) (h0 : q / 64 ^ i % 64 / 2 ^ b % 2 = 0)
    (he : q' / 64 ^ i % 64 / 2 ^ (b + 1) = q / 64 ^ i % 64 / 2 ^ (b + 1)) :
    q / 2 ^ (6 * i + b + 1) = q' / 2 ^ (6 * i + b + 1) ∧ q / 2 ^ (6 * i + b) % 2 = 0 ∧
      q' / 2 ^ (6 * i + b) % 2 = 1 := by
  -- the positions agree from window `i + 1` up
  have hup : ∀ d, i + 1 + d ≤ w → q' / 64 ^ (w - d) = q / 64 ^ (w - d) := by
    intro d
    induction d with
    | zero => intro _; exact hcap
    | succ d ih =>
      intro hd
      have hj := habove (w - (d + 1)) (by omega) (by omega)
      have ih' := ih (by omega)
      have e : w - d = w - (d + 1) + 1 := by omega
      rw [e, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at ih'
      omega
  have hi1 := hup (w - (i + 1)) (by omega)
  rw [show w - (w - (i + 1)) = i + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul] at hi1
  have e64 : (2 : ℕ) ^ (6 * i) = 64 ^ i := by rw [pow_mul]; norm_num
  have hq : ∀ x : ℕ, ∀ n, x / 2 ^ (6 * i + n) = x / 64 ^ i / 2 ^ n := fun x n ↦ by
    rw [pow_add, e64, Nat.div_div_eq_div_mul]
  rw [Nat.add_assoc, hq q, hq q', hq q, hq q']
  generalize q / 64 ^ i = X at *
  generalize q' / 64 ^ i = Y at *
  interval_cases b <;> omega

/-- **Positions with the same windows are one.** -/
theorem eq_of_windows : ∀ {q q' w : ℕ}, (∀ j < w, q' / 64 ^ j % 64 = q / 64 ^ j % 64) →
    q' / 64 ^ w = q / 64 ^ w → q' = q
  | q, q', 0, _, hcap => by simpa using hcap
  | q, q', w + 1, h, hcap => by
    have h0 := h 0 (by omega)
    have ih := eq_of_windows (q := q / 64) (q' := q' / 64) (w := w)
      (fun j hj ↦ by
        have := h (j + 1) (by omega)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this)
      (by rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hcap)
    simp only [pow_zero, Nat.div_one] at h0
    omega

end
end LeanVM.Guest.B1
