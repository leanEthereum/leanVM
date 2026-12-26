module

public import ProverX64V3Clmul.Ntt.Transpose.LaneLoop
public meta import ProverX64V3Clmul.Ntt.Transpose.Walks

/-!
# `transpose_lane_major`'s task closure: a lane's end

After a lane's last row, from any cut of the lane loop (`c192`, `c210`, `c240`, at `PL`), an edge
whose writes are in the tile's words reaches the next lane (`next_lane`, `c192`) or, after the last
lane, the copy out (`end_lane`, `c306`), given the lanes up to it filled after the edge.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

/-- `-8 + u`, `8 ≤ u`. -/
theorem m8_add_ofNat {u : Nat} (h : 8 ≤ u) (hu : u < 2 ^ 64) :
    BitVec.ofNat 64 m8 + BitVec.ofNat 64 u = BitVec.ofNat 64 (u - 8) := by
  rw [← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show m8 + u = (u - 8) + 2 ^ 64 by unfold m8; omega,
    Nat.add_mod_right]

/-- A range within a larger one from the same base. -/
theorem InRange.mono {a p : BitVec 64} {n m : Nat} (h : InRange a n p) (hnm : n ≤ m) : InRange a m p := by
  unfold InRange at *; omega

/-- Byte `k` of word `w` of a block of `N` words. -/
theorem word_inTile {b : BitVec 64} {N w k : Nat} (hw : w < N) (hk : k < 8) :
    InRange b (8 * N) (b + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 k) := by
  rw [ProverAsm.Runtime.add_ofNat_add]; exact inRange_self (by omega)

/-- A region of a cut lies below its regions' count. -/
theorem regions_lt {B : Cut2} {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (B.regions g)[r]? = some (b, n)) : r < B.rs.length := by
  obtain ⟨q, hq, -, -⟩ := regions_some h
  exact (List.getElem?_eq_some_iff.mp hq).1

variable [Host] {k : Nat} {x : Ctx}

/-- **The next lane** (`c192`) after a lane's last row, from a cut `A` of the lane loop. -/
theorem next_lane (hx : Ok x) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 176 x.Out (Hh x) A P g st (rtRel x.Rel))
    (e18 : g 18 = gotAddr "memcpy") (e19 : g 19 = gotAddr "memset")
    (hPL : PL x g st.data) {S : SState} {lim : List (Nat × Nat × Nat)} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + 192))
    (hok : edgeOk2 σNext A c192 14 S lim = true) (hcov : A.dirty.all (covered σNext [] A c192) = true)
    (hW : ∀ a, InLim (A.envAt k g st.data) lim a → InRange (g 54) (8 * x.c.chunk) a)
    (hne : (g 47).toNat + 1 ≠ x.c.rowWords)
    (hfill : Filled x (g 54) (g 30).toNat ((g 47).toNat + 1) st'.data.dmem) :
    ∃ g', At2 k x.m0 176 x.Out (Hh x) c192 (PL x) g' st' (rtRel x.Rel) ∧ (g' 47).toNat = (g 47).toNat + 1 := by
  obtain ⟨hTS, h36, h37, hlane, e55, e48, e52, e49, e53, l, len, hIn, hle, e54, -⟩ := hPL
  have hTS0 := hTS
  obtain ⟨hHG, hVG, -, -, -, hmo, -⟩ := hTS0
  let env := A.envAt k g st.data
  let g' := gOf σNext env
  have hwi : writesWithin S lim = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hk := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf hwi
  obtain ⟨_, _, hF, _, hR⟩ := id hIn
  have hlenl : len ≤ l.2 := hF.2.2.2.1.2
  have hcw : ∀ a, InRange (g 54) (8 * x.c.chunk) a → InRange (lineBlock l).1 (lineBlock l).2 a :=
    fun a h ↦ by rw [e54] at h; exact InRange.mono h (by unfold lineBlock lineBytes; dsimp only; omega)
  obtain ⟨hTS', hIn'⟩ := lane_mem hx hTS hIn hk hs (fun a h ↦ hcw a (hW a h)) hm.df
  obtain ⟨hrwc, h8c, -⟩ := lane_bounds hx hTS
  set lane := (g 47).toNat with hl
  have hl1 : lane + 1 < x.c.rowWords := by omega
  have e47 : g' 47 = BitVec.ofNat 64 (lane + 1) := by
    show g 47 + BitVec.ofNat 64 1 = _
    have hg47 : g 47 = BitVec.ofNat 64 lane := by rw [hl, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [hg47, ← BitVec.ofNat_add]
  have e47n : (g' 47).toNat = lane + 1 := by rw [e47, toNat_ofNat_lt (by omega)]
  have e55' : g' 55 = g 54 + BitVec.ofNat 64 (8 * (lane + 1)) := by
    show g 55 + BitVec.ofNat 64 8 = _
    rw [e55, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  have e54' : g' 54 = l.1 := e54
  have hk' : KeptRel (rtRel x.Rel) x.m0.dmem st'.data.dmem := hA.kept.trans hk
  have hb14 : (c192.regions g')[14]? = some (g' 55, 8) := rfl
  refine ⟨g', lane_edge hA hm hpc hok hcov rfl (fun a h ↦ (hR.linesOut hx.tlsT (hcw a (hW a h))).elim
      .inl .inr) ?_ ?_ (fun q hq ↦ by simp [c192, base] at hq) ?_, e47n⟩
  · refine fresh_lane hx (B := c192) (g := g') rfl hHG hVG (g17_eq hA : g 17 = x.fb) (hA.fixed.regs .rdi : g 5 = _)
      e18 e19 hk' hIn' (le_refl _) (fun r h ↦ h) (fun r hr b n hb ↦ ?_) (fun r r2 b b2 hne' hr hr2 hb hb2 _ _ ↦ ?_)
    · have h15 := regions_lt hb
      obtain rfl : r = 14 := by have : c192.rs.length = 15 := rfl; omega
      rw [hb14, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact Or.inl ⟨by decide, rfl, lane + 1, by omega, by rw [e55', e54]⟩
    · have h1 := regions_lt hb
      have h2 := regions_lt hb2
      have : c192.rs.length = 15 := rfl
      omega
  · intro q hq
    rw [show c192.aliases = aliasesV ++ [lwAlias] from rfl, List.mem_append] at hq
    rcases hq with hq | hq
    · exact aliasesV_eval (k := k) (c := c192) (g' := g') hx rfl hHG hVG hTS'.2.2.2.2.2.1 q hq
    · rw [List.mem_singleton] at hq
      subst hq
      show g' 54 + g' 47 * BitVec.ofNat 64 8 = (c192.envAt k g' st'.data).base 14 + BitVec.ofInt 64 0
      rw [Env.base_eq (env := c192.envAt k g' st'.data) hb14, e47, ofNat_mul_ofNat, e55',
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.mul_comm]
      rfl
  · refine ⟨hTS', h36, h37, by rw [e47n]; exact hl1,
      e55'.trans (congrArg (fun v ↦ g 54 + BitVec.ofNat 64 (8 * v)) e47n.symm), ?_, ?_, ?_, ?_, l, len,
      hIn', hle, e54', by rw [e47n]; exact hfill⟩
    · show BitVec.ofNat 64 8 + g 48 = g 55 + BitVec.ofNat 64 8
      rw [e48, BitVec.add_comm]
    · show BitVec.ofNat 64 8 + g 52 = g 55 + BitVec.ofNat 64 8 + _
      rw [e52, BitVec.add_comm, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 _) (BitVec.ofNat 64 8),
        ← BitVec.add_assoc]
    · show BitVec.ofNat 64 m8 + g 49 = _
      rw [e49, m8_add_ofNat (by omega) (by omega), e47n]
      congr 1
    · show BitVec.ofNat 64 m8 + g 53 = BitVec.ofNat 64 m8 + g 49 - _
      rw [e53, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

/-- **The copy out** (`c306`) after the last lane's last row, from a cut `A` of the lane loop. -/
theorem end_lane (hx : Ok x) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 176 x.Out (Hh x) A P g st (rtRel x.Rel))
    (hPL : PL x g st.data) {S : SState} {lim : List (Nat × Nat × Nat)} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + 306))
    (hok : edgeOk2 [] A c306 14 S lim = true) (hcov : A.dirty.all (covered [] [] A c306) = true)
    (hW : ∀ a, InLim (A.envAt k g st.data) lim a → InRange (g 54) (8 * x.c.chunk) a)
    (hfill : Filled x (g 54) (g 30).toNat x.c.rowWords st'.data.dmem) :
    ∃ g', At2 k x.m0 176 x.Out (Hh x) c306 (P306 x) g' st' (rtRel x.Rel) := by
  obtain ⟨hTS, -, -, -, -, -, -, -, -, l, len, hIn, hle, e54, -⟩ := hPL
  have hTS0 := hTS
  obtain ⟨hHG, hVG, -, -, -, -, -⟩ := hTS0
  let env := A.envAt k g st.data
  have hwi : writesWithin S lim = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hk := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf hwi
  obtain ⟨_, _, hF, _, hR⟩ := id hIn
  have hlenl : len ≤ l.2 := hF.2.2.2.1.2
  have hcw : ∀ a, InRange (g 54) (8 * x.c.chunk) a → InRange (lineBlock l).1 (lineBlock l).2 a :=
    fun a h ↦ by rw [e54] at h; exact InRange.mono h (by unfold lineBlock lineBytes; dsimp only; omega)
  obtain ⟨hTS', hIn'⟩ := lane_mem hx hTS hIn hk hs (fun a h ↦ hcw a (hW a h)) hm.df
  exact ⟨gOf [] env, lane_edge hA hm hpc hok hcov rfl (fun a h ↦ (hR.linesOut hx.tlsT (hcw a (hW a h))).elim
      .inl .inr) (fresh2_none (by decide))
    (fun q hq ↦ aliasesV_eval (c := c306) hx rfl hHG hVG hTS'.2.2.2.2.2.1 q
      (by rw [show c306.aliases = aliasesV from rfl] at hq; exact hq))
    (fun q hq ↦ by simp [c306, base] at hq) ⟨hTS', l, len, hIn', hle, e54, hfill⟩⟩

end

end ProverX64V3Clmul.Ntt.Transpose
