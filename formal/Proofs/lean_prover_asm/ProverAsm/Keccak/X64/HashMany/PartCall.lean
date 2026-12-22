module

public import ProverAsm.Keccak.X64.HashMany.PartHead

/-!
# The partial word's calls

The values the partial word's walks compute (`pw_slots`: the tail's whole words' end `X = blk + 8 w`,
the inputs' tails, the bytes left), their bounds checks' forms (`pw_atoms`), and the steps of the
partial word: from `p1C` to the padding's head when the tail has no partial word, else to the first
`memcpy`; after each call to the next; after the last to the padding's head.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open ProverAsm.Model.Keccak.Sponge

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The tail's whole words' end: `blk + (tail & 248)`. -/
def xS : Sym := .bin .add .W64 blkS (.bin .and .W32 tailS (.lit 248))

end

public section

theorem slotV_pw : slotV 1088 = xS ∧ slotV 1072 = .bin .add .W64 xS (.var 3) ∧
    slotV 1064 = .bin .add .W64 xS (.bin .mul .W64 (.var 3) (.lit 2)) ∧
    slotV 1056 = .bin .add .W64 xS (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 3) (.lit 2))) ∧
    slotV 1080 = .bin .sub .W64 (.bin .mul .W64 (.var 3) (.lit 4)) xS ∧
    slotV 648 = .bin .sub .W64 (.bin .mul .W64 (.var 3) (.lit 4)) (.bin .add .W64 xS (.var 3)) ∧
    slotV 640 = .bin .sub .W64 (.bin .mul .W64 (.var 3) (.lit 4))
      (.bin .add .W64 xS (.bin .mul .W64 (.var 3) (.lit 2))) ∧
    slotV 632 = .bin .sub .W64 (.bin .mul .W64 (.var 3) (.lit 4))
      (.bin .add .W64 xS (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 3) (.lit 2)))) ∧
    slotV 1136 = .bin .and .W32 (.un .trunc .W32 tailS) (.lit 7) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem and248 : ∀ y < 136, y &&& 248 = 8 * (y / 8) := by decide +kernel

theorem and7 : ∀ y < 136, y &&& 7 = y % 8 := by decide +kernel

section
variable [Kraken.Labels] {E : Env} {L : Nat}

/-- **The partial word's values** over `len` (`L`): the whole words' end `X`, the inputs' tails
from the group's base, what is left after them. -/
theorem pw_slots (h3 : (E.vars 3).toNat = L) (h4 : 4 * L < 2 ^ 64) :
    let X := 136 * (L / 136) + 8 * (L % 136 / 8)
    (slotV 1088).eval E = BitVec.ofNat 64 X ∧ (slotV 1072).eval E = BitVec.ofNat 64 (X + L) ∧
    (slotV 1064).eval E = BitVec.ofNat 64 (X + 2 * L) ∧
    (slotV 1056).eval E = BitVec.ofNat 64 (X + 3 * L) ∧
    (slotV 1080).eval E = BitVec.ofNat 64 (4 * L - X) ∧
    (slotV 648).eval E = BitVec.ofNat 64 (3 * L - X) ∧
    (slotV 640).eval E = BitVec.ofNat 64 (2 * L - X) ∧
    (slotV 632).eval E = BitVec.ofNat 64 (L - X) ∧
    (slotV 1136).eval E = BitVec.ofNat 64 (L % 136 % 8) := by
  intro X
  have hb := blk_toNat h3
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := slotV_pw
  have hdm := Nat.div_add_mod L 136
  have hml := Nat.mod_lt L (show 136 > 0 by decide)
  have h8 := Nat.div_add_mod (L % 136) 8
  have ht : (tailS.eval E).toNat = L % 136 := by
    simp only [tailS, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, h3, hb]
    omega
  have hx : (xS.eval E).toNat = X := by
    simp only [xS, Sym.eval, BinOp.apply, low, ext, BitVec.toNat_add, BitVec.toNat_setWidth,
      BitVec.toNat_and, BitVec.toNat_ofNat, ht, hb, Width.bits]
    rw [Nat.mod_eq_of_lt (show L % 136 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show 248 < 2 ^ 32 by omega),
      and248 _ hml]
    have : 8 * (L % 136 / 8) ≤ L % 136 := by omega
    omega
  have hxL : X ≤ L := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply toNat_eq_ofNat
  · rw [e1, hx]
  · rw [e2]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, h3, hx]; omega
  · rw [e3]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_ofNat, h3, hx]; omega
  · rw [e4]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_ofNat, h3, hx]; omega
  · rw [e5]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_mul,
      BitVec.toNat_ofNat, h3, hx]; omega
  · rw [e6]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_add,
      BitVec.toNat_mul, BitVec.toNat_ofNat, h3, hx]; omega
  · rw [e7]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_add,
      BitVec.toNat_mul, BitVec.toNat_ofNat, h3, hx]; omega
  · rw [e8]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_add,
      BitVec.toNat_mul, BitVec.toNat_ofNat, h3, hx]; omega
  · rw [e9]
    simp only [Sym.eval, BinOp.apply, UnOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_and,
      BitVec.toNat_ofNat, ht, Width.bits]
    have h32 : L % 136 < 2 ^ 32 := by omega
    have h64 : L % 136 < 2 ^ 64 := by omega
    simp only [Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt (show 7 < 2 ^ 32 by omega),
      and7 _ hml]
    omega

/-- **The partial word's bounds checks' forms** hold over `len` and the whole words' end. -/
theorem pw_atoms (h3 : (E.vars 3).toNat = L) (h4 : 4 * L < 2 ^ 64) :
    AtomOk pwAtom E L (136 * (L / 136) + 8 * (L % 136 / 8)) := by
  have hs := pw_slots h3 h4
  dsimp only at hs
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hs
  have hdm := Nat.div_add_mod L 136
  have h8 := Nat.div_add_mod (L % 136) 8
  have hml := Nat.mod_lt L (show 136 > 0 by decide)
  intro s f h
  unfold pwAtom at h
  by_cases c1 : s = .var 3
  · simp only [c1, ↓reduceIte] at h; cases h; subst c1; simp only [Lin.val]
    show ((E.vars 3).toNat : Int) = _; rw [h3]; omega
  simp only [c1, ↓reduceIte] at h
  by_cases c2 : s = slotV 1088
  · simp only [c2, ↓reduceIte] at h; cases h; simp only [Lin.val]
    rw [c2, e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [c2, ↓reduceIte] at h
  by_cases c3 : s = slotV 1072
  · simp only [c3, ↓reduceIte] at h; cases h; simp only [Lin.val]
    rw [c3, e2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [c3, ↓reduceIte] at h
  by_cases c4 : s = slotV 1064
  · simp only [c4, ↓reduceIte] at h; cases h; simp only [Lin.val]
    rw [c4, e3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [c4, ↓reduceIte] at h
  by_cases c5 : s = slotV 1056
  · simp only [c5, ↓reduceIte] at h; cases h; simp only [Lin.val]
    rw [c5, e4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [c5, ↓reduceIte] at h
  by_cases c6 : s = slotV 1080
  · simp only [c6, ↓reduceIte] at h; cases h; simp only [Lin.val]
    rw [c6, e5, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [c6, ↓reduceIte] at h
  by_cases c7 : s = slotV 648
  · simp only [c7, ↓reduceIte] at h; cases h; simp only [Lin.val]
    rw [c7, e6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [c7, ↓reduceIte] at h
  by_cases c8 : s = slotV 640
  · simp only [c8, ↓reduceIte] at h; cases h; simp only [Lin.val]
    rw [c8, e7, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [c8, ↓reduceIte] at h
  by_cases c9 : s = slotV 632
  · simp only [c9, ↓reduceIte] at h; cases h; simp only [Lin.val]
    rw [c9, e8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [c9, ↓reduceIte] at h
  by_cases c10 : s = slotV 1136
  · simp only [c10, ↓reduceIte] at h; cases h; simp only [Lin.val]
    rw [c10, e9, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [c10, ↓reduceIte] at h
  cases h

end

section
variable [Host] {k S : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st st' : MachineState}

/-- **A leaf at a cut of the partial word**: `A` and `B` over the partial word's regions, dirty
ranges and bounds, under `σ` that keeps the ghosts below 50 and the return address's slot. -/
theorem next_pw {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {S' : SState}
    (hA : At2 k m0 48 (Out S m0) (outH m0) A P g st)
    (hm : Match (A.envAt k g st.data) S' st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} (hok : edgeOk2 σ A B 11 S' pwLim = true)
    (hArs : A.rs = pwRs) (hAd : A.dirty = [(0, 0, 48), (9, 0, 3136), (10, 0, 8)])
    (hbd : ∀ q ∈ frameC.bounds, q ∈ A.S.bounds)
    (hBrs : B.rs = pwRs) (hBd : B.dirty = [(0, 0, 48), (9, 0, 3136), (10, 0, 8)])
    (hBb : B.bounds = frameC.bounds) (hBal : B.aliases = [(.ptr 9 (-8), 10, 0)])
    (hlow : ∀ j < 50, sv σ j = .var j) (h64 : sv σ 64 = .var 64)
    (h6440 : g 64 = g 40 - BitVec.ofNat 64 8)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out S m0) (outH m0) B P' (gOf σ (A.envAt k g st.data)) st' := by
  have hg : ∀ j, (j < 50 ∨ j = 64) → gOf σ (A.envAt k g st.data) j = g j := fun j hj => by
    rcases hj with hj | rfl
    · simp only [gOf, hlow j hj]; rfl
    · simp only [gOf, h64]; rfl
  have hreg : ∀ r < 11, (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).regions[r]? =
      (A.envAt k g st.data).regions[r]? := by
    intro r hr
    show (B.regions _)[r]? = (A.regions g)[r]?
    rw [Cut.regions_get, Cut.regions_get, hArs, hBrs, pwRs_eq]
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ =>
      simp only [rsE, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some]
      rw [hg _ (by decide)]
  have hbase : ∀ r < 11, (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base r =
      (A.envAt k g st.data).base r := fun r hr => by unfold Env.base; rw [hreg r hr]
  obtain ⟨-, a9, a10, -⟩ := pw_regions (c := A.toCut) hArs g
  refine hA.next (B := B) hm hpc hok (fresh2_none (by rw [hBrs, pwRs_eq]; decide)) ?_ ?_ ?_ hP
  · intro q hq
    rw [hBal, List.mem_singleton] at hq
    subst hq
    show Env.base _ 9 + BitVec.ofInt 64 (-8) = Env.base _ 10 + BitVec.ofInt 64 0
    rw [hbase 9 (by decide), hbase 10 (by decide), Env.base_eq a9, Env.base_eq a10, h6440,
      show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 by decide, ← BitVec.sub_eq_add_neg,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · intro q hq
    rw [hBb] at hq
    have h0 := hA.m.bounds _ _ (hbd q hq)
    simp only [frameC, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only [alignFact, Sym.eval] at h0 ⊢
    · rw [hbase 9 (by decide)]; exact h0
    · rw [hbase 3 (by decide)]; exact h0
    · rw [hbase 4 (by decide)]; exact h0
  · rintro a (h | h)
    · refine .inl (inLim_mono (fun q hq _ => ?_) h)
      simp only [hAd, pwLim, hBd, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hq ⊢
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by simp, hreg 0 (by decide)⟩
      · exact ⟨by simp, hreg 9 (by decide)⟩
      · exact ⟨by simp, hreg 10 (by decide)⟩
      · exact ⟨by simp, hreg 9 (by decide)⟩
      · exact ⟨by simp, hreg 10 (by decide)⟩
    · exact .inr h

end

end

end ProverAsm.Keccak.X64.HashMany
