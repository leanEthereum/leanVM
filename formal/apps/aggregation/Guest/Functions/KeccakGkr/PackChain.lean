/-
  Guest.Functions.KeccakGkr.PackChain

  The pack rounds of a layer as the guest runs them: the eight-round loop's iterations, then the
  remainder loop's, one round each, are `packRunF` on the carried sponge.
-/

module

public import Guest.Functions.KeccakGkr.PackLoop
public import Guest.Functions.KeccakGkr.LayerSpec
import Guest.Value.Bits
import Guest.Value.FieldBits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# The pack rounds (`keccak_layer`)

`keccak_layer` writes the record `rounds` (the address of the squeeze's run, the cursor past the
product and the product's value at `s`), runs
`keccak_layer__L1_loop0`/`keccak_layer__L0_loop0` for `xs = g^j`, `j < ⌊y/8⌋` (`Pack8Step`: eight
rounds on the coordinates `8j ..`), then `keccak_layer__L1_loop1`/`keccak_layer__L0_loop1` for `x1 =
g^k`, `k < y % 8`, on `rounds·g^⌊y/8⌋` (`PackRemStep`: one round on the coordinate `8⌊y/8⌋ + k`),
and reads the record `rounds·g^⌊y/8⌋·g^(y % 8)`.

* `PackInv j n`: after `j` records and `n` coordinates, the messages and challenges so far, the
  record `j`, and `packRunF` of the first `n` coordinates, ending at the state record `j`'s pointer
  names; `packInv_extend`: a loop's iteration (`PackStep`) from record `j` to record `j + 1`
  extends it;
* `pack_chain`: the records chain into `packRunF` of the claim's point, the messages read from the
  cursor and the challenges stored at `point`.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters
open Common

@[expose] public section

variable {rd : Reader}

/-- `packRunF` past its last round. -/
theorem packRunF_nil (v : E) (s : Fs) : packRunF [] [] v s = ((v, []), s) := rfl

theorem loadHolds_rec_succ {rec : E} {j off : ℕ} {w : E} :
    LoadHolds rd (rec * gen ^ j) (1 + off) w ↔ LoadHolds rd (rec * gen ^ (j + 1)) off w := by
  rw [loadHolds_mul_gen_pow, loadHolds_mul_gen_pow, show j + (1 + off) = j + 1 + off by omega]

/-- `packRunF` over a prefix of rounds, then the rest. -/
theorem packRunF_append :
    ∀ (A rest : List E) (MA restM : List (E × E)) (v : E) (s : Fs), MA.length = A.length →
      packRunF (A ++ rest) (MA ++ restM) v s =
        (((packRunF rest restM (packRunF A MA v s).1.1 (packRunF A MA v s).2).1.1,
          (packRunF A MA v s).1.2 ++
            (packRunF rest restM (packRunF A MA v s).1.1 (packRunF A MA v s).2).1.2),
          (packRunF rest restM (packRunF A MA v s).1.1 (packRunF A MA v s).2).2)
  | [], rest, [], restM, v, s, _ => by simp [packRunF_nil]
  | r :: A, rest, (g1, g2) :: MA, restM, v, s, h => by
    have h' : MA.length = A.length := by simpa using h
    rw [List.cons_append, List.cons_append, packRunF_cons, packRunF_cons,
      packRunF_append A rest MA restM _ _ h']
    simp only [List.cons_append]
  | [], _, _ :: _, _, _, _, h | _ :: _, _, [], _, _, _, h => by simp at h

theorem roundRec_unique {rec : E} {k : ℕ} {t t' cur cur' cl cl' : E}
    (h : RoundRec rd rec k t cur cl) (h' : RoundRec rd rec k t' cur' cl') :
    t = t' ∧ cur = cur' ∧ cl = cl' :=
  ⟨loadHolds_unique h.1 h'.1, loadHolds_unique h.2.1 h'.2.1, loadHolds_unique h.2.2 h'.2.2⟩

/-- A record written at offset `1` from `rec·g^j` is the record at `rec·g^(j+1)`. -/
theorem roundRec_succ {rec : E} {j : ℕ} {t cur cl : E}
    (h : RoundRec rd (rec * gen ^ j) 1 t cur cl) :
    RoundRec rd (rec * gen ^ (j + 1)) 0 t cur cl := by
  obtain ⟨h0, h1, h2⟩ := h
  exact ⟨(loadHolds_rec_succ (off := 0)).1 h0, (loadHolds_rec_succ (off := krCap)).1 h1,
    (loadHolds_rec_succ (off := 2 * krCap)).1 h2⟩

theorem gen_pow_ne_one {h : ℕ} (h0 : 0 < h) (hlt : h < ordG) : 1 + gen ^ h ≠ 0 := by
  intro e
  have : gen ^ h = gen ^ 0 := by rw [pow_zero]; exact (e_add_eq_zero_iff.mp e).symm
  have := gen_pow_inj (by unfold ordG at hlt; omega) (by decide) this
  omega

theorem flatMap_pairs_length (msgs : List (E × E)) :
    (msgs.flatMap fun m ↦ [m.1, m.2]).length = 2 * msgs.length := by
  induction msgs with
  | nil => rfl
  | cons m ms ih => simp [List.flatMap_cons, ih]; ring

/-- The invariant after `j` records and `n` coordinates: the messages and challenges so far, the
record `j`, and `packRunF` of the first `n` coordinates from `S₀`, ending at the state its pointer
names. -/
def PackInv (rd : Reader) (rec pt cur hv : E) (S0 : KeccakState) (pts : List E) (j n : ℕ) :
    Prop :=
  ∃ (msgs : List (E × E)) (chs : List E) (t cl : E) (S : KeccakState), msgs.length = n ∧
    chs.length = n ∧ ReadsAt rd cur (msgs.flatMap fun m ↦ [m.1, m.2]) ∧ ReadsAt rd pt chs ∧
    RoundRec rd (rec * gen ^ j) 0 t (cur * gen ^ (2 * n)) cl ∧
    packRunF (pts.take n) msgs hv ⟨S0, []⟩ = ((cl, chs), ⟨S, []⟩) ∧ PtrOf rd t S

theorem packInv_zero {rec pt cur hv t0 : E} {S0 : KeccakState} {pts : List E}
    (h0 : RoundRec rd rec 0 t0 cur hv) (ht : PtrOf rd t0 S0) :
    PackInv rd rec pt cur hv S0 pts 0 0 :=
  ⟨[], [], t0, hv, S0, rfl, rfl, readsAt_nil _ _, readsAt_nil _ _, by simpa using h0, rfl, ht⟩

/-- **A loop's iteration extends the invariant**: from record `j`, the coordinates `n ..` of the
point, the messages at the cursor and the challenges at `point·g^n`, to record `j + 1`. -/
theorem packInv_extend {rec pt cur hv : E} {S0 : KeccakState} {pts : List E} {j n m : ℕ}
    (hI : PackInv rd rec pt cur hv S0 pts j n) {pp : E}
    (hS : PackStep rd m (rec * gen ^ j) pp (pt * gen ^ n))
    (hrs : ∀ rs : List E, rs.length = m → ReadsAt rd pp rs →
      ∀ k (hk : k < rs.length), pts[n + k]? = some rs[k])
    (hlen : n + m ≤ pts.length) :
    PackInv rd rec pt cur hv S0 pts (j + 1) (n + m) := by
  obtain ⟨msgs, chs, t, cl, S, hml, hcl, hrm, hrc, hrec, hrun, htk⟩ := hI
  obtain ⟨t0, cur0, cl0, rs, ms, hrec0, hrl, hmsl, hpp, hms, -, hstep⟩ := hS
  obtain ⟨rfl, hcur, rfl⟩ := roundRec_unique hrec0 hrec
  obtain ⟨S', hrun', hchs, t', hst', hnext⟩ := hstep S htk
  have hrs' := hrs rs hrl hpp
  subst hrl
  have hchl := packRunF_chs_length rs ms cl0 ⟨S, []⟩ hmsl
  have htake : pts.take (n + rs.length) = pts.take n ++ rs := by
    apply List.ext_getElem?
    intro k
    rw [List.getElem?_take]
    rcases Nat.lt_or_ge k n with hk | hk
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take]
      simp [hk, show k < n + rs.length by omega]
    · rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_take, show min n pts.length = n by omega]
      rcases Nat.lt_or_ge k (n + rs.length) with hk' | hk'
      · simp only [hk', ↓reduceIte]
        have := hrs' (k - n) (by omega)
        rw [show n + (k - n) = k by omega] at this
        rw [this, List.getElem?_eq_getElem (by omega)]
      · simp only [show ¬ k < n + rs.length by omega, ↓reduceIte]
        rw [List.getElem?_eq_none (by omega)]
  refine ⟨msgs ++ ms, chs ++ (packRunF rs ms cl0 ⟨S, []⟩).1.2, t',
    (packRunF rs ms cl0 ⟨S, []⟩).1.1, S', by simp [hml, hmsl], by simp [hcl, hchl], ?_, ?_, ?_, ?_,
    hst'.ptrOf⟩
  · rw [List.flatMap_append, readsAt_append, flatMap_pairs_length, hml]
    exact ⟨hrm, hcur ▸ hms⟩
  · rw [readsAt_append, hcl]
    exact ⟨hrc, hchs⟩
  · have := roundRec_succ hnext
    rw [hcur, mul_assoc, ← pow_add, show 2 * n + 2 * rs.length = 2 * (n + rs.length) by ring]
      at this
    exact this
  · rw [htake, packRunF_append _ _ _ _ _ _ (by simp [hml]; omega), hrun]
    simp only
    rw [← hrun']

/-- The coordinates read at `pp·g^n` are the point's from `n`. -/
theorem coords_of_reads {pp : E} {pts rs : List E} {n : ℕ} (hpp : ReadsAt rd pp pts)
    (hr : ReadsAt rd (pp * gen ^ n) rs) (hlen : n + rs.length ≤ pts.length) :
    ∀ k (hk : k < rs.length), pts[n + k]? = some rs[k] := by
  intro k hk
  have h1 := hr k hk
  rw [loadHolds_mul_gen_pow] at h1
  rw [List.getElem?_eq_getElem (by omega), loadHolds_unique (hpp _ (by omega)) h1]

theorem gen_pow_pow (j m : ℕ) : (gen ^ j) ^ m = gen ^ (m * j) := by rw [← pow_mul, mul_comm]

/-- **An iteration of the eight-round loop extends the invariant.** -/
theorem packInv_succ8 {rec pp pt cur hv : E} {S0 : KeccakState} {pts : List E} {j : ℕ}
    (hI : PackInv rd rec pt cur hv S0 pts j (8 * j)) (hS : Pack8Step rd rec pp pt (gen ^ j))
    (hpp : ReadsAt rd pp pts) (hj : 8 * j + 8 ≤ pts.length) :
    PackInv rd rec pt cur hv S0 pts (j + 1) (8 * (j + 1)) := by
  unfold Pack8Step at hS
  simp only [gen_pow_pow] at hS
  have := packInv_extend hI hS (fun rs hl hr ↦ coords_of_reads hpp hr (by omega)) (by omega)
  rwa [show 8 * j + 8 = 8 * (j + 1) by ring] at this

/-- **An iteration of the remainder loop extends the invariant.** -/
theorem packInv_succR {rec pp pt cur hv : E} {S0 : KeccakState} {pts : List E} {s k : ℕ}
    (hI : PackInv rd rec pt cur hv S0 pts (s + k) (8 * s + k))
    (hS : PackRemStep rd (rec * gen ^ s) (pp * gen ^ (8 * s)) (pt * gen ^ (8 * s)) (gen ^ k))
    (hpp : ReadsAt rd pp pts) (hk : 8 * s + k + 1 ≤ pts.length) :
    PackInv rd rec pt cur hv S0 pts (s + k + 1) (8 * s + k + 1) := by
  unfold PackRemStep at hS
  rw [mul_assoc, ← pow_add, mul_assoc, ← pow_add, mul_assoc, ← pow_add] at hS
  exact packInv_extend hI hS (fun rs hl hr ↦ coords_of_reads hpp hr (by omega)) (by omega)

/-- **The pack rounds**: the loops' records chain into `packRunF` of the claim's point `pts`, the
messages read from the cursor and the challenges stored at `point`; the last record
(`rounds·step_g·rem_g`) holds its result. -/
theorem pack_chain {first : ℕ}
    (hfirst : first < 2) {rec pp pt sg rg cur hv curL vL t0 tL : E} {S0 : KeccakState}
    {pts : List E} {y : ℕ}
    (hsg : sg = gen ^ (y / krStep)) (hrg : rg = gen ^ (y % krStep)) (hy32 : y < 32)
    (hpts : pts.length = y) (hpp : ReadsAt rd pp pts)
    (h0 : RoundRec rd rec 0 t0 cur hv) (ht0 : PtrOf rd t0 S0) {tb : E}
    (hloop : IsInK (1 + sg) ∧
      (1 + sg ≠ 0 → coreProgram.Rel rd (packLoopName first) [1, sg, rec, pp, pt, tb] []))
    (hrem : IsInK (1 + rg) ∧
      (1 + rg ≠ 0 → coreProgram.Rel rd (remLoopName first) [1, rg, rec * sg, pp * sg ^ 8, tb,
        pt * sg ^ 8] []))
    (hlast : RoundRec rd (rec * sg * rg) 0 tL curL vL) :
    ∃ (msgs : List (E × E)) (chs : List E), msgs.length = y ∧
      ReadsAt rd cur (msgs.flatMap fun m ↦ [m.1, m.2]) ∧ ReadsAt rd pt chs ∧ chs.length = y ∧
      curL = cur * gen ^ (2 * y) ∧ ∃ S', packRunF pts msgs hv ⟨S0, []⟩ = ((vL, chs), ⟨S', []⟩) ∧
        PtrOf rd tL S' := by
  have hlt : ∀ m, m < 32 → m < ordG := fun m hm ↦ by unfold ordG; omega
  have hsteps : ∀ j < y / krStep, Pack8Step rd rec pp pt (gen ^ j) := by
    intro j hj
    have hne := gen_pow_ne_one (h := y / krStep) (by omega) (hlt _ (by simp [krStep]; omega))
    obtain ⟨fn, hf, hb, hp⟩ := find_pack8 hfirst
    have hrel := hloop.2 (by rw [hsg]; exact hne)
    exact loop_sound (P := coreProgram) (f := packLoopName first) (ps := [sg, rec, pp, pt, tb])
      (N := sg) (m := y / krStep) (B := Pack8Step rd rec pp pt)
      (fun d x h' => pack8_step hf hb hp d x sg rec pp pt tb h') hsg (hlt _ (by simp [krStep]; omega))
      0 (by rw [pow_zero]; exact hrel) j (Nat.zero_le _) hj
  have hrems : ∀ k < y % krStep, PackRemStep rd (rec * sg) (pp * sg ^ 8) (pt * sg ^ 8) (gen ^ k) := by
    intro k hk
    have hne := gen_pow_ne_one (h := y % krStep) (by omega) (hlt _ (by simp [krStep]; omega))
    obtain ⟨fn, hf, hb, hp⟩ := find_packRem hfirst
    have hrel := hrem.2 (by rw [hrg]; exact hne)
    exact loop_sound (P := coreProgram) (f := remLoopName first)
      (ps := [rg, rec * sg, pp * sg ^ 8, tb, pt * sg ^ 8]) (N := rg) (m := y % krStep)
      (B := PackRemStep rd (rec * sg) (pp * sg ^ 8) (pt * sg ^ 8))
      (fun d x h' => packRem_step hf hb hp d x rg _ _ tb _ h') hrg (hlt _ (by simp [krStep]; omega))
      0 (by rw [pow_zero]; exact hrel) k (Nat.zero_le _) hk
  have hinv8 : ∀ j ≤ y / krStep, PackInv rd rec pt cur hv S0 pts j (8 * j) := by
    intro j hj
    induction j with
    | zero => exact packInv_zero h0 ht0
    | succ j ih =>
      exact packInv_succ8 (ih (by omega)) (hsteps j (by omega)) hpp (by simp [krStep] at hj; omega)
  have hinvR : ∀ k ≤ y % krStep, PackInv rd rec pt cur hv S0 pts (y / krStep + k)
      (8 * (y / krStep) + k) := by
    intro k hk
    induction k with
    | zero => exact hinv8 _ le_rfl
    | succ k ih =>
      have := packInv_succR (s := y / krStep) (k := k) (ih (by omega))
        (by rw [← gen_pow_pow, ← hsg]; exact hrems k (by omega)) hpp
        (by simp [krStep] at hk ⊢; omega)
      simpa [Nat.add_assoc] using this
  obtain ⟨msgs, chs, t, cl, S, hml, hcl, hrm, hrc, hrec, hrun, htk⟩ := hinvR _ le_rfl
  have hy : 8 * (y / krStep) + y % krStep = y := by simp only [krStep]; omega
  rw [hy] at hml hcl hrec hrun
  rw [hsg, hrg, mul_assoc, ← pow_add] at hlast
  obtain ⟨rfl, hcur, rfl⟩ := roundRec_unique hlast hrec
  rw [List.take_of_length_le (by omega)] at hrun
  exact ⟨msgs, chs, hml, hrm, hrc, hcl, hcur, S, hrun, htk⟩

end
end LeanVM.Guest.Functions.VerifySub
