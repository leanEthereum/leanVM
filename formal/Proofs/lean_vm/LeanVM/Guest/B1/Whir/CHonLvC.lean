/-
  LeanVM.Guest.B1.Whir.CHonLvC

  The pieces of a level's calls and memory at the honest data, from `OsHA`.
-/

module

public import LeanVM.Guest.B1.Whir.CHonCall
import LeanVM.Guest.B1.Whir.CHonMemLv
import LeanVM.Guest.B1.Fs.Templates
public import LeanVM.Guest.B1.Whir.CHonStatic
public import LeanVM.Guest.B1.Whir.CHonBuf

/-!
# A level's pieces, honestly

The cursor's words of a level (`segR`, `segF`), the buffers' fixed words (`fixedAt_own`), the grinds' lanes (`grind_lane`), and the levels' honest values: the samples (`OsHD.word`), the sponge's state (`OsHD.SAt`), the guest's claim (`OsHD.claimAt`) and the words (`OsHD.xsAt`) before each level.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **A grind's lane** from its proof of work. -/
theorem grind_lane {S : KeccakState} {bits : ℕ} (h : powOk bits (Keccak.lane S 3) = true) :
    ((powLane S).limb 0).lane.toNat % 2 ^ bits = 0 := by
  rw [powLane_lane]; rwa [powOk, decide_eq_true_iff] at h

/-! ## The cursor's words -/

section Cursor

variable {rd : K → Option E} {c : OsCfg} {b : ℕ} {own : List (List E)} {cur tabs : E} {xs ys : List E}

/-- The words `ys`, a suffix of the cursor's, from their offset. -/
theorem readsAt_suffix (h : ReadsAt rd cur xs) (hs : ys <:+ xs) :
    ReadsAt rd (cur * gen ^ (xs.length - ys.length)) ys := by
  obtain ⟨pre, rfl⟩ := hs
  have := readsAt_shift h pre.length ys.length (by simp)
  rw [List.length_append, Nat.add_sub_cancel]
  rwa [List.drop_left', List.take_of_length_le le_rfl] at this

/-- **`m` words of the suffix `ys` from `k`**, at the cursor. -/
theorem segR (h : ReadsAt rd cur xs) (hs : ys <:+ xs) {k m : ℕ} (hkm : k + m ≤ ys.length) :
    ReadsAt rd (cur * gen ^ (xs.length - ys.length + k)) ((ys.drop k).take m) := by
  have := readsAt_shift (readsAt_suffix h hs) k m hkm
  rwa [mul_gen_pow_add] at this

/-- **`m` words of the suffix `ys` from `k` are fixed.** -/
theorem segF (hs : ys <:+ xs) {k m : ℕ} (hkm : k + m ≤ ys.length) :
    FixedAt c b own cur tabs xs (cur * gen ^ (xs.length - ys.length + k)) m :=
  fixedAt_cur (by have := hs.length_le; omega)

end Cursor

/-! ## The buffers' fixed words -/

namespace OsHD

variable (h : OsHD) {rd : Reader} {b : ℕ} {cur tabs : E} {xs : List E}

theorem own_length {j : ℕ} (hj : j < (osSizesL h.c).length) :
    (h.own.getD j []).length = (osSizesL h.c).getD j 0 := by
  rw [h.own_getD hj, ownAt, fitTo_length]

/-- **A buffer's words are fixed.** -/
theorem fixedAt_own {j o m : ℕ} (hj : j < (osSizesL h.c).length) (hne : j ≠ osIxQposA)
    (hom : o + m ≤ (osSizesL h.c).getD j 0) :
    FixedAt h.c b h.own cur tabs xs (osPtrA h.c b j * gen ^ o) m :=
  fixedAt_buf hj hne (by rw [h.own_length hj]; exact hom)

theorem fixedAt_own0 {j m : ℕ} (hj : j < (osSizesL h.c).length) (hne : j ≠ osIxQposA)
    (hom : m ≤ (osSizesL h.c).getD j 0) :
    FixedAt h.c b h.own cur tabs xs (osPtrA h.c b j) m := by
  have := h.fixedAt_own (b := b) (cur := cur) (tabs := tabs) (xs := xs) (o := 0) (m := m) hj hne (by omega)
  simpa using this

/-! ## The levels' honest values -/

/-- Sample `j` of level `l`'s positions. -/
def word (l j : ℕ) : E := (h.L l).word h.logN j

/-- The sponge's state before level `l`, the closing rounds' after the levels. -/
def SAt (l : ℕ) : KeccakState := if l ≤ h.c.yrLevel then (h.L l).S else (h.Lf.F3 h.logN).state

/-- The guest's claim before level `l`, after the final level's folds after the levels. -/
def claimAt (l : ℕ) : E := if l ≤ h.c.yrLevel then h.gclAt l else h.cl1F

/-- The words from level `l` on, the closing rounds' after the levels. -/
def xsAt (l : ℕ) : List E := if l ≤ h.c.yrLevel then (h.L l).xs else tailWords h.Lf.fw.pairs


end OsHD

end
end LeanVM.Guest.B1.Whir
