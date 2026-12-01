module

public import X86.Pilot.HashMany
public import X86.Cfg.SpecWHashFromStateKit
public import X86.Cfg.SpecWMemcpy
public import X86.Cfg.SpecWMemset
public import X86.Cfg.SpecWPermuteAvx2

/-!
# `hash_many_from_state_uninit`, every step's writes confined: the window and the walks' writes

`Wt m` is what `Post` frames: the digests and the stack below the return address. The walks write the frame from `G`
(`covG`), the pushes (`covSA`), lane `i` of the states (`covLane`), a group's digests (`covOutF`) or a remaining
input's (`covOutD`); every callee's window is two ranges of the frame (`gWin2`). Each walk's writes by a fresh
decision.
-/

namespace X86.Pilot.HashMany

open X86.Sym X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a

@[expose] public section

theorem wE_w : allWithin (run code jumps [10] 0 SE) [(0, 0, 48)] = true := by decide +kernel
theorem wP_w : allWithin (run code jumps [72, 304] 10 SP) [(0, 0, 2944)] = true := by decide +kernel
theorem wG_w : allWithin (run code jumps [72, 304] 72 SF) [(0, 0, 2944)] = true := by decide +kernel
theorem wS_w : allWithin (run code jumps [] 92 SS) [(0, 0, 2944)] = true := by decide +kernel
theorem wM_w : allWithin (run code jumps [207, 107] 105 SF) [(0, 0, 2944)] = true := by decide +kernel
theorem wK2_w : allWithin (run code jumps [207, 107] 240 SF) [(0, 0, 2944)] = true := by decide +kernel
theorem wC_w : allWithin (run code jumps [117, 147] 107 SF) [] = true := by decide +kernel
theorem wF_w : allWithin (run code jumps [72, 304] 260 SO) [(0, 0, 2944), (2, 0, 128)] = true := by decide +kernel
theorem wRj_w : allWithin (run code jumps [356, 324] 304 SF) [(0, 0, 2944)] = true := by decide +kernel
theorem wQ_w : allWithin (run code jumps [356, 324] 324 SF) [(0, 0, 2944)] = true := by decide +kernel
theorem wQ2_w : allWithin (run code jumps [356, 324] 349 SD) [(2, 0, 32)] = true := by decide +kernel
theorem wX_w : allWithin (run code jumps [] 356 SX) [] = true := by decide +kernel
theorem wT_w : allWithin (run code jumps [160, 251] 160 SF) [(0, 0, 2944)] = true := by decide +kernel
theorem wU3_w : allWithin (run code jumps [160, 251] 177 (SU 3)) [(0, 0, 2944)] = true := by decide +kernel
theorem wK_w : allWithin (run code jumps [207] 207 SK) [(0, 0, 2944), (2, 0, 32)] = true := by decide +kernel
theorem wW_w : allWithin (run code jumps [117, 147] 117 SW) [(0, 0, 2944), (2, 0, 32)] = true := by decide +kernel
theorem wB_w : allWithin (run code jumps [160, 251] 147 SB) [(0, 0, 2944)] = true := by decide +kernel
theorem wU_w : ∀ l < 3, allWithin (wU l) [(0, 0, 2944)] = true := by decide +kernel
theorem wV_w : ∀ w < 17, allWithin (wV w) [(0, 0, 2944)] = true := by decide +kernel

/-- What every step may write: the digests, the stack below the return address (`Wr m (nOf m)`). -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := fun p => InRange (outOf m) (32 * nOf m) p ∨ InRange (T m) 3024 p

variable [XHostV]

/-- The frame from `G`. -/
theorem covG {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (G m).toNat + 0 ≤ q.toNat → q.toNat < (G m).toNat + 2944 → Wt m q := by
  have hn := (mapG hpre (Kept.refl _) (n := 2944) (by decide)).2
  unfold NoWrap at hn
  exact fun q h1 h2 => .inr (gT0 hpre (Nat.le_refl _) (inRange_of_nat hn (by omega) h2))

/-- The pushes. -/
theorem covSA {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (SA m).toNat + 0 ≤ q.toNat → q.toNat < (SA m).toNat + 48 → Wt m q := by
  have hn := (mapSA hpre (Kept.refl _)).2
  unfold NoWrap at hn
  exact fun q h1 h2 => .inr (saT hpre (inRange_of_nat (by omega) (by omega) h2))

/-- Frame bytes `[o, o + n)` from `G`. -/
theorem covLane {m : MachineData} (hpre : Pre m) {o n : Nat} (h : o + n < 2944) :
    ∀ q : BitVec 64, (G m + BitVec.ofNat 64 o).toNat + 0 ≤ q.toNat →
      q.toNat < (G m + BitVec.ofNat 64 o).toNat + n → Wt m q := by
  have hn := (mapG hpre (Kept.refl _) (n := 2944) (by decide)).2
  unfold NoWrap at hn
  have e : (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := toNat_add_ofNat _ _ (by omega)
  rw [e]
  exact fun q h1 h2 => covG hpre q (by omega) (by omega)

/-- Group `g`'s digests. -/
theorem covOutF {m : MachineData} (hpre : Pre m) {g : Nat} (hlt : 4 * g + 4 ≤ nOf m) :
    ∀ q : BitVec 64, (outOf m + BitVec.ofNat 64 (128 * g)).toNat + 0 ≤ q.toNat →
      q.toNat < (outOf m + BitVec.ofNat 64 (128 * g)).toNat + 128 → Wt m q := by
  have P := pn hpre
  have o1 := P.o1
  have ol := P.ol
  rw [eO_nat hpre hlt]
  exact fun q h1 h2 => .inl (inRange_of_nat (by omega) (by omega) (by omega))

/-- Remaining input `i`'s digest. -/
theorem covOutD {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < nOf m) :
    ∀ q : BitVec 64, (outOf m + BitVec.ofNat 64 (32 * i)).toNat + 0 ≤ q.toNat →
      q.toNat < (outOf m + BitVec.ofNat 64 (32 * i)).toNat + 32 → Wt m q := by
  have P := pn hpre
  have o1 := P.o1
  have ol := P.ol
  rw [eD_nat hpre hi]
  exact fun q h1 h2 => .inl (inRange_of_nat (by omega) (by omega) (by omega))

/-- A callee's window: two ranges of the frame. -/
theorem gWin2 {m : MachineData} (hpre : Pre m) {a n b n' : Nat} (h1 : a + n ≤ 2944) (h2 : b + n' ≤ 2944) :
    ∀ p, InRange (G m + BitVec.ofNat 64 a) n p ∨ InRange (G m + BitVec.ofNat 64 b) n' p → Wt m p :=
  fun _ h => .inr (h.elim (gT hpre h1) (gT hpre h2))

end

end X86.Pilot.HashMany
