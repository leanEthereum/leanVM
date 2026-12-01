module

public import X86.Pilot.PairSteps7

/-!
# `keccak_gkr::table::Summand::pair`: back from the second product

The walk from the second product's return adds the product into accumulator `k` (`accN`) and goes to the next `k`
(`leafK`), the next turn (`leafM`), the next lane (`leafO`) or, past the last turn, the final `memcpy` of both
accumulators to 1760 (`leafC`, to `AM`). The branches test the flag byte, the turns left and the next lane (`fC`,
`zC`, `lC`); `back` decides them for each `k`.
-/

namespace X86.Pilot.PairSteps8

open X86.Sym X86.Code.F.Pair_5591b055 X86.Pilot.PairWalks X86.Pilot.PairWalksB X86.Pilot.PairModel X86.Pilot.PairInv
open X86.Pilot.PairSteps X86.Pilot.PairSteps2 X86.Pilot.PairSteps6
open X86.Pilot.Along (along)

@[expose] public section

def fC : SBool := .not (.cmp .eq .W8 (.bin .and .W8 (.load 0 79 1) (.lit 1)) (.lit 0))
def zC : SBool := .not (.cmp .eq .W64 (.bin .and .W64 (.load 0 176 8) (.load 0 176 8)) (.lit 0))
def lC : SBool := .not (.cmp .eq .W64 (.load 0 88 8) (.lit 25))

/-- The walk back's leaves, as `wTb0` and `wTb1` have them. -/
def backL (S0 S1 S2 S3 : SState) : List Leaf :=
  [⟨[(fC, true)], S0, .at 154⟩, ⟨[(zC, true), (fC, false)], S1, .at 60⟩,
    ⟨[(lC, true), (zC, false), (fC, false)], S2, .at 41⟩,
    ⟨[(lC, false), (zC, false), (fC, false)], S3, .call "memcpy" 238⟩]

theorem inW1 {g x a b : Nat} (h : ∃ q ∈ [(0, a, b)], g + q.2.1 ≤ x ∧ x < g + q.2.2) : g + a ≤ x ∧ x < g + b := by
  obtain ⟨q, hq, h1, h2⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  subst hq
  exact ⟨h1, h2⟩

theorem inW2 {g x a b c d : Nat} (h : ∃ q ∈ [(0, a, b), (0, c, d)], g + q.2.1 ≤ x ∧ x < g + q.2.2) :
    (g + a ≤ x ∧ x < g + b) ∨ (g + c ≤ x ∧ x < g + d) := by
  obtain ⟨q, hq, h1, h2⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact .inl ⟨h1, h2⟩
  · exact .inr ⟨h1, h2⟩

section
variable [XHostV]

/-- Where the walk back goes. -/
def BackQ (kk : Nat) (m : MachineData) (t k : Nat) (st : MachineState) : Prop :=
  (k = 0 ∧ KH kk m t 1 st) ∨
    (k = 1 ∧ (MH kk m (t + 1) st ∨ ((t + 1) % 8 = 0 ∧ OH kk m ((t + 1) / 8) st) ∨ AM kk m st))

abbrev EB (m : MachineData) (st : MachineState) (kk : Nat) : Env :=
  Env.ofMachine st.data [(G m, 2304)] (fun _ => 0) (Host.addrOf (kk + 238)).toBitVec

theorem fC_eval {m : MachineData} (hpre : Pre m) {st : MachineState} (hk : Kept m.dmem st.data.dmem) (kk : Nat) :
    SBool.eval (EB m st kk) fC = !decide (flagB m st.data.dmem % 2 = 0) := by
  obtain ⟨hmG, -⟩ := mapG hpre hk
  show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 ((EB m st kk).load 0 79 1) (BitVec.ofNat 64 1))
    (BitVec.ofNat 64 0)) = _
  rw [tst1, load_eqN (r := 0) rfl hmG (by decide), flagB_eq hpre hk]

theorem zC_eval {m : MachineData} (hpre : Pre m) {st : MachineState} (hk : Kept m.dmem st.data.dmem) (kk : Nat) :
    SBool.eval (EB m st kk) zC = !decide ((word st.data.dmem (G m + BitVec.ofNat 64 176)).toNat = 0) := by
  obtain ⟨hmG, -⟩ := mapG hpre hk
  show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((EB m st kk).load 0 176 8) ((EB m st kk).load 0 176 8))
    (BitVec.ofNat 64 0)) = _
  rw [andZ, load_eq (r := 0) rfl hmG (by decide)]

theorem lC_eval {m : MachineData} (hpre : Pre m) {st : MachineState} (hk : Kept m.dmem st.data.dmem) (kk : Nat) :
    SBool.eval (EB m st kk) lC = !decide ((word st.data.dmem (G m + BitVec.ofNat 64 88)).toNat = 25) := by
  obtain ⟨hmG, -⟩ := mapG hpre hk
  show (!CmpOp.apply .eq .W64 ((EB m st kk).load 0 88 8) (BitVec.ofNat 64 25)) = _
  rw [eqLit (by decide), load_eq (r := 0) rfl hmG (by decide)]

theorem blocks_keepB {m : MachineData} (hpre : Pre m) {t : Nat} {d d' : DataMem} (hB : Blocks m t d)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ p, X p → ((G m).toNat + 56 ≤ p.toNat ∧ p.toNat < (G m).toNat + 64) ∨
      ((G m).toNat + 992 ≤ p.toNat ∧ p.toNat < (G m).toNat + 1504)) : Blocks m t d' := by
  have kg : ∀ o, 168 ≤ o → o + 8 ≤ 992 ∨ 1504 ≤ o → o + 8 ≤ 2304 →
      word d' (G m + BitVec.ofNat 64 o) = word d (G m + BitVec.ofNat 64 o) := fun o h1 h2 h3 =>
    keepG hpre hf (by omega) fun p hp => by have := hX p hp; omega
  refine ⟨fun k hk e he h hh => ?_, fun k hk e he h hh => ?_, fun e he h hh => ?_, fun e he h hh => ?_, ?_, ?_, ?_⟩
  · rw [kg _ (by omega) (by omega) (by omega)]; exact hB.x k hk e he h hh
  · rw [kg _ (by omega) (by omega) (by omega)]; exact hB.y k hk e he h hh
  · rw [kg _ (by omega) (by omega) (by omega)]; exact hB.c e he h hh
  · rw [kg _ (by omega) (by omega) (by omega)]; exact hB.z e he h hh
  · rw [kg 184 (by decide) (by decide) (by decide)]; exact hB.wp
  · rw [kg 168 (by decide) (by decide) (by decide)]; exact hB.nz
  · rw [kg 176 (by decide) (by decide) (by decide)]; exact hB.nl

/-- **The accumulators after the walk back**: accumulator `k` plus the turn's product. -/
theorem accN {kk : Nat} {m : MachineData} (hpre : Pre m) {t k : Nat} {st st' : MachineState} (hA : ATb kk m t k st)
    {S : SState} (hwf : (EB m st kk).WF) (hm' : Match (EB m st kk) S st'.data) (hacc : accOk S k = true)
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ p, X p → ((G m).toNat + 56 ≤ p.toNat ∧ p.toNat < (G m).toNat + 64) ∨
      ((G m).toNat + 992 + 256 * k ≤ p.toNat ∧ p.toNat < (G m).toNat + 1248 + 256 * k)) :
    ∀ k' < 2, ∀ e < 8, ∀ c < 2, ∀ q < 2, word st'.data.dmem (G m + BitVec.ofNat 64 (992 + 256 * k' + accOff e c q)) =
      accAt m (if k' ≤ k then t + 1 else t) k' e c q := by
  intro k' hk' e he c hc q hq
  have hk2 := hA.mid.k2
  have hlt := accOff_lt he hc hq
  have h8 : accOff e c q % 8 = 0 := by unfold accOff; omega
  obtain ⟨-, hld⟩ := envO hpre hA.mid.fix.kept (Host.addrOf (kk + 238)).toBitVec
  by_cases hkk : k' = k
  · subst hkk
    unfold accOk at hacc
    simp only [Bool.and_eq_true] at hacc
    obtain ⟨hall, hrg⟩ := hacc
    rw [hm'.word hwf (r := 0) (sz := 2304) (by rw [beq_iff_eq.mp hrg]; rfl) rfl (o := 992 + 256 * k' + accOff e c q)
      (by omega), show 992 + 256 * k' + accOff e c q = 992 + 256 * k' + 8 * (accOff e c q / 8) by omega,
      beq_iff_eq.mp (List.all_eq_true.mp hall _ (List.mem_range.mpr (by omega)))]
    show BinOp.apply .xor .W64 ((Sym.load 0 _ 8).eval _) ((Sym.load 0 _ 8).eval _) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hld _ (by omega), hld _ (by omega), show 1760 + 8 * (accOff e c q / 8) = 1760 + accOff e c q by omega,
      show 992 + 256 * k' + 8 * (accOff e c q / 8) = 992 + 256 * k' + accOff e c q by omega, hA.term e he c hc q hq,
      hA.mid.acc k' hk' e he c hc q hq]
    simp only [Nat.lt_irrefl, Nat.le_refl, ↓reduceIte]
    rw [BitVec.xor_comm]
    rfl
  · rw [keepG hpre hf (o := 992 + 256 * k' + accOff e c q) (by omega) fun p hp => by have := hX p hp; omega,
      hA.mid.acc k' hk' e he c hc q hq]
    rcases (show k' < k ∨ k < k' by omega) with h | h
    · simp only [h, show k' ≤ k by omega, ↓reduceIte]
    · simp only [show ¬k' < k by omega, show ¬k' ≤ k by omega, ↓reduceIte]

end

end

end X86.Pilot.PairSteps8
