module

public import X86.Pilot.ADRows12

/-!
# `aggregate_deferred_claims`'s rows: the dot products are the model's rows

`dv_model`: the family's dot product of live row `i` at `dispatch`'s entry is the model's row `3 P + i`
(`rows0`, `rowsV` of the low `eq` table). `B421`: back from `dispatch`.
-/

namespace X86.Pilot.ADRows

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.ADHigh X86.Pilot.ADLR X86.Pilot.ADWt X86.Pilot.SampleVecModel

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [AllocModel] in
theorem inOf_tw (m : MachineData) (j : Nat) :
    (inOf m).tw j = word m.dmem (tbP m + BitVec.ofNat 64 (8 * j)) := by simp only [inOf]

/-- **Back from `dispatch`** (421): the buffer holds the live rows' dot products, the model's rows `3 P..16 P`. -/
structure B421 (k K : Nat) (m : MachineData) (n : Nat) (P : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 421)
  rc : RC K m n st
  hp : Heap K m st.data.dmem (hs6 m) [(P, 208 * per m)]
  p0 : P ≠ 0
  pm : Mapped st.data.dmem P (208 * per m)
  pn : NoWrap P (208 * per m)
  le : vecV st.data.dmem (fa m 208) = eqT gS (rlo gS (inOf m) n 10).2.1
  rw : vecV st.data.dmem (fa m 128) = List.replicate (nW m / 2 ^ 10) 0
  dots : ∀ i < 13 * per m,
    word128 st.data.dmem (P + BitVec.ofNat 64 (16 * i)) = (rows0 gS (inOf m) n).getD (3 * per m + i) 0
  rbx : st.data.regs.get64 .rbx = P
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (per m)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (16 * per m)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (208 * per m)
  ws : WordsAt st.data.dmem (G m) [(0, BitVec.ofNat 64 (13 * per m)), (32, ptrAt st.data.dmem (fa m 208))]

/-- **The family's dot products are the model's rows.** -/
theorem dv_model (hpre : Pre K Kc m) {n : Nat} {st : MachineState} (hB : Body K m st) (P : BitVec 64)
    (hle : vecV st.data.dmem (fa m 208) = eqT gS (rlo gS (inOf m) n 10).2.1) {i : Nat} (hi : i < 13 * per m) :
    ADFam.dvOf st.data.dmem (adr m st.data.dmem P) i = (rows0 gS (inOf m) n).getD (3 * per m + i) 0 := by
  obtain ⟨eN, p8, p26, -⟩ := per_facts hpre
  obtain ⟨eR, tN, eT⟩ := rows_in hpre
  have hll := le_len hle
  have hr : 3 * per m + i < (inOf m).nW / blk := by rw [inOf_nW]; unfold blk; omega
  have hlo : rowsLo (inOf m) = 3 * per m := by unfold rowsLo per; rw [inOf_nW]
  have hhi : rowsHi (inOf m) = 16 * per m := by unfold rowsHi per; rw [inOf_nW]
  unfold rows0 rowsV
  rw [← gd (by rw [List.length_map, List.length_range]; exact hr), List.getElem_map, List.getElem_range, hlo, hhi,
    ite_eq_left (by omega)]
  unfold ADFam.dvOf dotV
  have hw : ∀ j < 1024, ADFam.wv st.data.dmem (adr m st.data.dmem P) j =
      (eqT gS (rlo gS (inOf m) n 10).2.1).getD j 0 := fun j hj => by
    rw [← hle, vecV_get (by omega)]; rfl
  have hrw : ∀ j < 1024, ADFam.rv st.data.dmem (adr m st.data.dmem P) i j = (inOf m).tw (blk * (3 * per m + i) + j) :=
    fun j hj => by
    unfold ADFam.rv
    rw [inOf_tw]
    show word st.data.dmem (tbP m + BitVec.ofNat 64 (24576 * per m) + BitVec.ofNat 64 (8 * (1024 * i + j))) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24576 * per m + 8 * (1024 * i + j) =
      8 * (blk * (3 * per m + i) + j) by unfold blk; omega]
    exact RoPart.word (ro_part hpre hB (r := (tbP m, 8 * nW m)) (by simp [roL]) (b := tbP m) (n := 8 * nW m)
      (Nat.le_refl _) (by dsimp only; omega) (by omega)) (by unfold blk; omega)
  rw [ADFam.dotC_congr 1024 hw (hrw · ·), ADFam.dotC_congr (c := 0) 1024 hw (hrw · ·)]
  rfl

end

end

end X86.Pilot.ADRows
