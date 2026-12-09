/-
  LeanVM.Guest.B1.Digest.MonoOwnFirst

  The gap walk's first frame, its records' accesses, and its frames stepping the sponge.
-/

module

public import LeanVM.Guest.B1.Digest.MonoOwnSel
import Mathlib.Tactic.Ring
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.child_claim_list_mono

/-!
# The gap walk's first frame

* `mrecAccs c0 F`: a gap walk's record accesses over `F` frames: record `1` stored, each record `1 ≤ r < F` read then
  record `r + 1` stored, record `F` read.
* `mono_first`: a run's first frame of `G` claims stores in record `1` the walk's slot and entry before claim `G`, and
  decorates its stored token with the sponge after those claims.
* `mframes_step`: frame `i` of `G` claims after the first `base` steps the sponge by their cells.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **A gap walk's record accesses** over `F` frames: record `1` stored, each record `1 ≤ r < F` read then record
`r + 1` stored, record `F` read. -/
def mrecAccs (c0 F : ℕ) : List TokAcc :=
  if F = 0 then [] else (true, mrecTok c0 1) :: mrecRun c0 1 (F - 1) ++ [(false, mrecTok c0 F)]

theorem popsKids_length {P : Core.Program} {rd : Reader} : ∀ ks : List Tree, (Tree.popsKids P rd ks).length = ks.length
  | [] => by rw [Tree.popsKids]; rfl
  | k :: ks => by rw [Tree.popsKids, List.length_cons, popsKids_length ks, List.length_cons]

theorem pops_phantom {P : Core.Program} {rd : Reader} {g : FnId} {σ : Val} : (Tree.phantom g σ).pops P rd = [] := by
  rw [Tree.pops]

/-- **Frames from claim `base` step the sponge**: frame `i` of `G` claims after the first `base` claims. -/
theorem mframes_step {cells : List E} {n : ℕ} (hl : cells.length = claimCells * n) {base G nb M : ℕ}
    (hG : G = claimGroup ∨ G = claimBig) (hbase : claimGroup ∣ base) (hnb : 16 * (claimCells * G) = rate * nb)
    (hM : base + G * M ≤ n) :
    ∀ i < M, clSt cells (base + G * (i + 1)) = absorbChunks nb (clSt cells (base + G * i))
      (cellsBytes (cellsOf cells (base + G * i) G)) := by
  intro i hi
  have hle : G * (i + 1) ≤ G * M := Nat.mul_le_mul_left _ hi
  rw [show base + G * (i + 1) = (base + G * i) + G by ring]
  rw [clSt_step (m := base + G * i) (G := G) ?_ hnb ?_, cellsOf_takeM]
  · rw [hl]; apply Nat.mul_le_mul_left; rw [Nat.mul_add, Nat.mul_one] at hle; omega
  · obtain ⟨k, rfl⟩ := hbase
    rcases hG with rfl | rfl <;> simp only [claimCells, claimGroup, claimBig, rate] <;> omega
  · rw [hl]; apply Nat.mul_le_mul_left; rw [Nat.mul_add, Nat.mul_one] at hle; omega

/-- **A run's first frame**: popping the gaps of the first `G` claims from `region` and `entries`, it stores in
record `1` of the chain at `g^c0` the walk's slot and entry before claim `G`, and its stored token's decoration is the
sponge after those claims. -/
theorem mono_first {l : List Stmt} {s : ChainSpec} {G cw ew : ℕ} {kc ke cv ev tout : V}
    (hok : frameOk l s G cw ew kc ke cv ev tout = true) (hcw : word cw 0 = gen ^ G)
    (hew : word ew 0 = gen ^ (claimCells * G)) (hG : 0 < G) (hfin : s.final = false) {rd : Reader} {σ : Val}
    (hat : ∀ a ∈ mbAs l, a.Holds rd σ) {rg eP c0 L n : ℕ} {o : ℕ → ℕ} {cells : List E} {mks : ℕ → E}
    (hmem : ChildMem rd rg eP L n o cells mks) (hinc : ∀ j < n, mStart o j ≤ o j) (hGn : G ≤ n)
    (hl : cells.length = claimCells * n)
    (hR : σ (.n (val% «child_claim_list_mono» "region")) = gen ^ rg)
    (hE : σ (.n (val% «child_claim_list_mono» "entries_ptr")) = gen ^ eP)
    (hC : σ (.n (val% «child_claim_list_mono» "chain")) = gen ^ c0)
    (hpo : ((mbAs l).flatMap atomWit).map (fun p => (p.1, p.2.words rd σ)) = gapPops o 0 G) :
    RecWalk rd c0 rg eP o 1 G ∧ s.spOf σ zeroState tout = clSt cells G := by
  simp only [frameOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
  obtain ⟨-, hwl, hcq, hkc, hke, hsc, hse, hml, hld, hnb, hnb0, hsp, hto, hmo, -, -⟩ := hok
  obtain ⟨cq, eq, hcq', heq', hcv, hev⟩ : ∃ cq eq, covPtr (mbAs l) ((mbAs l).flatMap atomWit)
      (.n (val% «child_claim_list_mono» "region")) G = some cq ∧
      gapPtr (mbAs l) ((mbAs l).flatMap atomWit) (.n (val% «child_claim_list_mono» "entries_ptr")) G = some eq ∧
      mulBy (mbAs l) cq kc = some cv ∧ mulBy (mbAs l) eq ke = some ev := by
    split at hcq
    · rename_i cq eq h1 h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcq
      exact ⟨cq, eq, h1, h2, hcq.1, hcq.2⟩
    · exact absurd hcq (by simp)
  have hinc' : ∀ i < G, mStart o (0 + i) ≤ o (0 + i) := fun i hi => hinc _ (by omega)
  have hm0 : mStart o 0 = 0 := by simp [mStart]
  obtain ⟨vcv, vev⟩ := walk_next (rg := rg) (eP := eP) hat hG hpo hinc' (by rw [hR, hm0, Nat.add_zero])
    (by rw [hE, hm0, Nat.mul_zero, Nat.add_zero]) hcq' heq' hcv hev
    (by rw [const_sound hkc hat, hcw]) (by rw [const_sound hke hat, hew])
  refine ⟨?_, ?_⟩
  · have h1 := loadedAt_sound hsc hat
    have h2 := loadedAt_sound hse hat
    rw [hC, vcv, loadHolds_gpow (a := c0) (off := monoRec + keccakState) (a' := c0 + monoRec * 1) (off' := keccakState) (by ring), Nat.zero_add] at h1
    rw [hC, vev, loadHolds_gpow (a := c0) (off := monoRec + keccakState + 1) (a' := c0 + monoRec * 1) (off' := keccakState + 1) (by ring), Nat.zero_add] at h2
    exact ⟨h1, h2⟩
  · have hvals : s.vals σ = cells.take (claimCells * G) := by
      rw [gap_vals hml (fun i hi => List.all_eq_true.mp hld i (List.mem_range.mpr hi)) hat (S := 0)
        (by rw [hE, hm0, Nat.mul_zero, Nat.add_zero]) hpo hinc' hmem (by omega), cellsOf_takeM (by rw [hl]; exact Nat.mul_le_mul_left _ (by omega))]
      simp
    have hS := ChainSpec.sp_spOf hsp σ (S0 := zeroState) fun _ => rfl
    have hlt : s.nb - 1 < s.nb := by omega
    have h := (hS.2.2 _ hlt hmo).2
    rw [show s.nb - 1 + 1 = s.nb by omega] at h
    rw [← hto]
    exact h.trans <| first_frame hfin hnb hvals (by rw [hl]; exact Nat.mul_le_mul_left _ hGn)

end

end LeanVM.Guest.B1.Digest
