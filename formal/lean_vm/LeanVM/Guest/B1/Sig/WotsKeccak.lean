/-
  LeanVM.Guest.B1.Sig.WotsKeccak

  The one-time key's `KECCAK` commands are exact: a chain's rows and the key's ten rows over the
  stream, both schemes' (`lxChain`, `xLeaf`).
-/

module

public import LeanVM.Guest.B1.Sig.LinkKeccakF
public import LeanVM.Guest.B1.Sig.XmssWots
public import LeanVM.Guest.B1.Sig.XmssPath
public import LeanVM.Guest.B1.Sig.KStream
public import LeanVM.Guest.B1.Sig.XmssSig
import Mathlib.Tactic.IntervalCases

/-!
# A one-time key's rows, exact

Generic in the rows' prefixes, as the soundness side (`XmssWots.lean`, `XmssPath.lean`):

* `lxChain_ok`: chain `i` from digit `d < 4` over the prefixes `pre` (`ChainPre`), its value at
  digit `d` the hinted `x`. Row `d + k` hashes `cval pre d x k` (`kstate`), its token
  `.ctk g v (t + 2 + k)` naming that state while a row follows; the last row writes the chain's end
  `kWalk pre d x` into the stream's window (`xEnd`).
* `xLeaf_ok`: the key's ten rows over the stream, the first reading the 40-byte prefix `pre`; row
  `b`'s token `.tk (b + 2)` names the sponge's state after `b + 1` blocks of `leafMsg pre ρ`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

/-! ## A chain -/

/-- The state of a row over the 40-byte prefix `pre` and the payload `x`. -/
def kstate (pre x : List UInt8) : KeccakState := keccakF1600 (xorRate zeroState (padBlock (pre ++ x)))

theorem kstep_eq (pre x : List UInt8) : kstep pre x = outputValue (kstate pre x) := rfl

/-- The value row `d + k` of a chain from digit `d` hashes, from the value `x`. -/
def cval (pre : ℕ → List UInt8) (d : ℕ) (x : List UInt8) : ℕ → List UInt8
  | 0 => x
  | k + 1 => kstep (pre (d + k)) (cval pre d x k)

local macro "flg" : tactic =>
  `(tactic| simp [KeccakFlags.ofBits, KeccakFlagBits.valid, KeccakFlagBits.linked])

variable {rd : Reader} {ρ : XName → E}

/-- A row writing the stream's window of chain `i`: its cell `0` without a low limb, its two cells' window the
value. -/
theorem kOutOk_end {f : KeccakFlags} {i : ℕ} (hsw : f.sw = some ⟨i % 8, Nat.mod_lt _ (by decide)⟩) {c0 : E}
    (h0 : c0.limb 0 = 0) {O : KeccakState} (h : xEnd ρ i = outputValue O) :
    KOutOk rd f c0 ([Tm.v (XName.st ((48 + 18 * i) / 16 - 3)), .v (.st ((48 + 18 * i) / 16 - 3 + 1))].map
      (Tm.eval ρ)) O :=
  kOutOk_stream hsw h0 h

/-- A row naming its output by its third written word. -/
theorem kOutOk_more {X : Type} {ρ : X → E} {f : KeccakFlags} (hsw : f.sw = none) (h0 : f.w0 = false)
    (h1 : f.w1 = false) {a b c : Tm X} {c0 : E} {O : KeccakState} (h : rd.TokenOf (c.eval ρ) O) :
    KOutOk rd f c0 ([a, b, c].map (Tm.eval ρ)) O :=
  kOutOk_cells hsw (fun h' => by rw [h0] at h'; cases h') (fun h' => by rw [h1] at h'; cases h') fun _ => h

/-- **A chain's `start` row is exact with its value `x`**: row `j < 3` over the prefix `pre j`. -/
theorem lxStart_okV {i : ℕ} {pre : ℕ → List UInt8} (hpre : ChainPre ρ i pre) (x : Vector UInt8 18)
    {f : KeccakFlags} {j : ℕ} (hs : f.start = true) (hk : f.kp = true) (hsh : f.shift = none) (hdg : f.dig = false)
    (hl : f.nodeL = false) (hj : j < 3) (os : List E) (tk : Tm XName)
    (hout : KOutOk rd f (ρ (.c 0)) os (kstate (pre j) x.toList)) :
    KExactWV rd (chainMsgs.map (Tm.eval ρ)) (tk.eval ρ) os (chainImm i j) f x :=
  kwv_start hs (hpre _ hk hsh hdg hl _ hj) (chain_cells hdg hl ρ).2.2.2 x ((chain_cells hdg hl ρ).1 ▸ hout)

/-- **A chain's rows are exact**: chain `i` from digit `d` over the prefixes `pre`, its value at `d`
the hinted `x`; while a row follows, row `d + k`'s token names its state; the last row's end is the
stream's window, its cell `0` (`c[0]`) without a low limb. -/
theorem lxChain_ok {g v t i d : ℕ} (hd : d < 4) {pre : ℕ → List UInt8} (hpre : ChainPre ρ i pre)
    (hc0 : (ρ (.c 0)).limb 0 = 0) (x : Vector UInt8 18)
    (htok : ∀ k, d + k < 2 → rd.TokenOf (ρ (.ctk g v (t + 2 + k))) (kstate (pre (d + k)) (cval pre d x.toList k)))
    (hend : d < 3 → xEnd ρ i = kWalk pre d x.toList) :
    ∀ c ∈ lxChain g v t i d, KOk rd ρ c := by
  have hst : ∀ {f : KeccakFlags} {j : ℕ}, f.start = true → f.kp = true → f.shift = none → f.dig = false →
      f.nodeL = false → j < 3 → ∀ (os : List E) (tk : Tm XName),
      KOutOk rd f (ρ (.c 0)) os (kstate (pre j) x.toList) →
        KExactW rd (chainMsgs.map (Tm.eval ρ)) (tk.eval ρ) os (chainImm i j) f :=
    fun hs hk hsh hdg hl hj os tk hout => (lxStart_okV hpre x hs hk hsh hdg hl hj os tk hout).exactW
  have hch : ∀ {f : KeccakFlags} {j : ℕ}, f.chain = true → f.enc = false → f.kp = true → f.shift = none →
      f.dig = false → f.nodeL = false → j < 3 → ∀ (os : List E) (tk : Tm XName) (prev : KeccakState),
      rd.TokenOf (tk.eval ρ) prev → KOutOk rd f (ρ (.c 0)) os (kstate (pre j) (outputValue prev)) →
      KExactW rd (chainMsgs.map (Tm.eval ρ)) (tk.eval ρ) os (chainImm i j) f :=
    fun hc he hk hsh hdg hl hj os tk prev hp hout =>
      kw_chain hc he (hpre _ hk hsh hdg hl _ hj) (chain_cells hdg hl ρ).2.2.2 prev hp
        ((chain_cells hdg hl ρ).1 ▸ hout)
  have tk : ∀ {a b : ℕ} {S : KeccakState}, rd.TokenOf (ρ (.ctk g v a)) S → a = b →
      rd.TokenOf (Tm.eval ρ (.v (.ctk g v b))) S := fun h e => e ▸ h
  interval_cases d
  · -- digit 0: a `start` row, two `chain` rows
    simp only [lxChain, show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 2 by decide, ↓reduceIte,
      show List.range' (0 + 1) (2 - 0) = [1, 2] from rfl, List.map_cons, List.map_nil,
      show (1 : ℕ) ≠ 2 by decide, List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl | rfl)
    · exact hst (by flg) (by flg) (by flg) (by flg) (by flg) (by decide) _ _
        (kOutOk_more (by flg) (by flg) (by flg) (tk (htok 0 (by decide)) rfl))
    · exact hch (by flg) (by flg) (by flg) (by flg) (by flg) (by flg) (by decide) _ _ (kstate (pre 0) x.toList)
        (tk (htok 0 (by decide)) (by omega))
        (kOutOk_more (by flg) (by flg) (by flg) (tk (htok 1 (by decide)) (by omega)))
    · exact hch (by flg) (by flg) (by flg) (by flg) (by flg) (by flg) (by decide) _ _
        (kstate (pre 1) (kstep (pre 0) x.toList)) (tk (htok 1 (by decide)) (by omega))
        (kOutOk_end (by flg) hc0 (hend (by decide)))
  · -- digit 1: a `start` row, one `chain` row
    simp only [lxChain, show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte,
      show List.range' (1 + 1) (2 - 1) = [2] from rfl, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl)
    · exact hst (by flg) (by flg) (by flg) (by flg) (by flg) (by decide) _ _
        (kOutOk_more (by flg) (by flg) (by flg) (tk (htok 0 (by decide)) rfl))
    · exact hch (by flg) (by flg) (by flg) (by flg) (by flg) (by flg) (by decide) _ _ (kstate (pre 1) x.toList)
        (tk (htok 0 (by decide)) (by omega)) (kOutOk_end (by flg) hc0 (hend (by decide)))
  · -- digit 2: one `start` row writing the end
    simp only [lxChain, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
    rintro c rfl
    exact hst (by flg) (by flg) (by flg) (by flg) (by flg) (by decide) _ _ (kOutOk_end (by flg) hc0 (hend (by decide)))
  · simp [lxChain]

/-! ## The key's rows over the stream -/

/-- The key's state after block `0`, from which blocks `1` to `9` continue. -/
noncomputable def leafS0 (pre : List UInt8) (ρ : XName → E) : KeccakState :=
  absorbChunks 1 zeroState (leafMsg pre ρ)

/-- **The key's sponge from block `1`** is a chain over the stream's cells from cell `6`. -/
theorem leaf_chunks {pre : List UInt8} (hpre : pre.length = 40) (k : ℕ) :
    absorbChunks (1 + k) zeroState (leafMsg pre ρ) =
      absorbChunks k (leafS0 pre ρ) (cellsBytes ((xStreamCells ρ).drop 6)) := by
  have e : leafMsg pre ρ = (pre ++ cellsBytes ((xStreamCells ρ).take 6)) ++ cellsBytes ((xStreamCells ρ).drop 6) := by
    rw [List.append_assoc, ← cellsBytes_append, List.take_append_drop]; rfl
  have hl : (pre ++ cellsBytes ((xStreamCells ρ).take 6)).length = rate * 1 := by
    simp [hpre, length_xStreamCells, rate]
  have h1 : absorbChunks 1 zeroState (pre ++ cellsBytes ((xStreamCells ρ).take 6)) = leafS0 pre ρ := by
    have hl' : (pre ++ cellsBytes ((xStreamCells ρ).take 6)).length = rate := by rw [hl, Nat.mul_one]
    rw [leafS0, e]
    simp only [absorbChunks]
    rw [List.take_left' hl', List.take_of_length_le hl'.le]
  rw [e, absorbChunks_append 1 k _ _ _ hl, h1]

theorem leafFlagsB_plain (b : ℕ) : plainFlags (leafFlagsB b) = true := by
  unfold leafFlagsB KeccakFlags.ofBits; cases (b % 2 == 0) <;> rfl

/-- **The key's ten rows are exact**: the first reads the 40-byte prefix `pre`, each row's token
names the sponge's state after its block. -/
theorem xLeaf_ok {pre : List UInt8} (hpre : pre.length = 40)
    (hp0 : RowPrefix leafFlags0 (cells9 (leafMsgs0.map (Tm.eval ρ))) (K.ofBits 0) pre)
    (htok : ∀ b < 10, rd.TokenOf (ρ (.tk (b + 2))) (absorbChunks (b + 1) zeroState (leafMsg pre ρ))) :
    ∀ c ∈ xLeaf, KOk rd ρ c := by
  rw [xLeaf_eq]
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · -- block 0: the prefix and the stream's first six cells
    have hp := hp0
    rw [← cells9_leaf0] at hp
    have hS : ∀ c : Fin 9, 3 ≤ c.val → cellsOf leafFlags0 (leafMsgs0.map (Tm.eval ρ)) c =
        (xStreamCells ρ).getD (c.val - 3) 0 := by
      intro c hc
      rw [cells9_leaf0]
      fin_cases c
      all_goals first
        | (exfalso; simp at hc; done)
        | (simp only [cells9, leafMsgs0, List.map, Tm.eval, List.getD_cons_succ, List.getD_cons_zero]
           rw [getD_xStreamCells ρ (by norm_num)])
    refine kw_fresh default (by decide) (keccakInput_streamHead rfl rfl rfl rfl rfl rfl rfl rfl hp hS _ _)
      (kOutOk_more (by decide) (by decide) (by decide) ?_)
    have h := htok 0 (by decide)
    rwa [show absorbChunks (0 + 1) zeroState (leafMsg pre ρ) = keccakF1600 (xorRate zeroState (leafMsg pre ρ)) by
      simp only [absorbChunks]; rw [absorbBlock_take]; rfl] at h
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hb1, hb10⟩ : 1 ≤ b ∧ b < 10 := by simpa using List.mem_range'_1.mp hb
    have hmore : ∀ j, 1 ≤ j → j < 10 → rd.TokenOf (ρ (.tk (j + 2)))
        (absorbChunks (j - 1 + 1) (leafS0 pre ρ) (cellsBytes ((xStreamCells ρ).drop 6))) := by
      intro j hj1 hj
      have h := htok j hj
      rwa [show j + 1 = 1 + (j - 1 + 1) by omega, leaf_chunks hpre] at h
    refine kw_block (P := (xStreamCells ρ).drop 6) (S0 := leafS0 pre ρ) (k := b - 1) (leafFlagsB_plain b) ?_ ?_
      ?_ (fun h => by rw [leafFlagsB_field b (·.cont)] at h; cases h) (leafFlagsB_field b (·.sw))
      (fun h => by rw [leafFlagsB_field b (·.w0)] at h; cases h)
      (fun h => by rw [leafFlagsB_field b (·.w1)] at h; cases h) fun _ => hmore b hb1 hb10
    · rw [leafFlagsB_field b (·.odd), inLayout]
      rcases Nat.even_or_odd' b with ⟨u, rfl | rfl⟩
      · simp only [show 2 * u % 2 = 0 by omega, show (2 * u - 1) % 2 = 1 by omega, beq_self_eq_true]
      · simp only [show (2 * u + 1) % 2 = 1 by omega, show (2 * u + 1 - 1) % 2 = 0 by omega]; rfl
    · rw [withImmediate_zero]
      apply cells9_eq_blockMsg
      rw [leafMsgsB_eval b hb10 hb1, List.drop_drop]
      congr 2
      omega
    · intro _
      by_cases h1 : b = 1
      · subst h1
        have h := htok 0 (by decide)
        rwa [show (0 : ℕ) + 1 = 1 + 0 by rfl, leaf_chunks hpre] at h
      · have h := hmore (b - 1) (by omega) (by omega)
        rwa [show b - 1 - 1 + 1 = b - 1 by omega, show b - 1 + 2 = b + 1 by omega] at h

/-! ## A digit group -/

theorem getElem_map_range {α : Type} (f : ℕ → α) {n j : ℕ} (hj : j < ((List.range n).map f).length) :
    ((List.range n).map f)[j] = f j := by
  simp

/-- **A digit group's `match` is exact**: at the arm its byte takes, each of its four chains', over
the prefixes `pre i`, from the hinted values `vals i`, cell `c[0]` without a low limb. -/
theorem lxGroup_ok {pre : ℕ → ℕ → List UInt8} (hpre : ∀ i < 72, ChainPre ρ i (pre i))
    (hc0 : (ρ (.c 0)).limb 0 = 0)
    {vals : ℕ → Vector UInt8 18}
    (htok : ∀ i < 72, ∀ k, xDigit ρ i + k < 2 →
      rd.TokenOf (ρ (.ctk (i / 4) (xArm ρ (i / 4)) (tokStart (xArm ρ (i / 4)) (i % 4) + 2 + k)))
        (kstate (pre i (xDigit ρ i + k)) (cval (pre i) (xDigit ρ i) (vals i).toList k)))
    (hend : ∀ i < 72, xDigit ρ i < 3 → xEnd ρ i = kWalk (pre i) (xDigit ρ i) (vals i).toList)
    {g : ℕ} (hg : g < 18) :
    COk rd ρ (.match_ (.v (.grp g)) ((List.range 256).map (lxGroup g))) := by
  simp only [COk]
  intro j hj hx c hc
  have hj' : j < 256 := by simpa using hj
  rw [getElem_map_range] at hc
  have harm : xArm ρ g = j := logG_eq hj' (by norm_num) hx
  simp only [lxGroup, unroll_def, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with ⟨c', hc', hm⟩ | rfl | rfl
  · have hc4 : c' < 4 := by simpa using (List.mem_range'_1.mp hc').2
    have e4 : (4 * g + c') / 4 = g ∧ (4 * g + c') % 4 = c' := by omega
    have hi : 4 * g + c' < 72 := by omega
    have hd : xDigit ρ (4 * g + c') = byteDigit j c' := by rw [xDigit, e4.1, e4.2, harm]
    refine lxChain_ok (byteDigit_lt _ _) (hpre _ hi) hc0 (vals (4 * g + c')) (fun k hk => ?_)
      (fun hk => by rw [← hd]; exact hend _ hi (by rw [hd]; exact hk)) c hm
    have t := htok _ hi k (by rw [hd]; exact hk)
    rwa [e4.1, e4.2, harm, hd] at t
  all_goals trivial

end
end LeanVM.Guest.B1.Sig
