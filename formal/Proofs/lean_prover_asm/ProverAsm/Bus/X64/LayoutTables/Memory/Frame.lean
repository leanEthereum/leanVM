module

public import ProverAsm.Bus.X64.LayoutTables.Memory.Step
public import ProverAsm.Bus.X64.LayoutTables.Arith.Entry
public import ProverAsm.Bus.X64.LayoutTables.Term.Entry
public import ProverAsm.Bus.X64.LayoutTables.Memory.Facts

/-!
# The entry cut and the regions of a method of `Flushes`

For any frame `F`: the entry cut from regions that are the function's to read (`LabOk`), the caller's `rest` and the
label regions `labs` (`entry_lab`); a later cut's regions (`regs_of`); a label region's base (`lab_base`); the label
regions that the constants and the runtime give (`got_ok`, `gen_ok`, `one_ok`, `tab_lab`) and their words.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Memory

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Arith (LabOk litsW litsW_bytes)

set_option Elab.async false

@[expose] public section

/-- A label region: its address and size. -/
abbrev labR [Kraken.Labels] (q : Label × Nat) : BitVec 64 × Nat := ((Kraken.Labels.label! q.1).toBitVec, q.2)

section
variable [Host] {k : Nat} {rt : Runtime} {S F N : Nat} {σ0 : RtState} {m0 : MachineData}

/-! ## The label regions -/

/-- **A GOT slot is the function's to read.** -/
theorem got_ok (hR : RtPre rt S σ0 m0) {l : Label} (hl : l ∈ runtimeSyms) : LabOk σ0 S m0 (labR (gotLabel l, 8)) := by
  have hgs := hR.2.2.2.2.1
  obtain ⟨-, hnw, hown⟩ := hgs.1 l hl
  have hS0 := hR.1.1
  have hS1 := hR.1.2.1
  show LabOk σ0 S m0 (gotAddr l, 8)
  refine ⟨fun i hi => by rw [GotSlots.byte hgs hl hi]; rfl, ⟨hnw, ?_⟩, fun i hi => hown i hi⟩
  exact apart_of_pt (n := 8) (by decide) (by omega) fun i hi j hj he => hR.2.2.2.2.2 _ hl i hi (by
    rw [he]; unfold scratchRet InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hj)

variable {areas : List (BitVec 64 × Nat)}

/-- `E::GEN` is the function's to read. -/
theorem gen_ok (hc : FlushesConstsAt σ0 S areas m0) : LabOk σ0 S m0 (labR (genLabel, 24)) := by
  obtain ⟨hes, hoff, -, hown⟩ := hc.1 (genLabel, eGen) (by simp)
  exact ⟨esAt_mapped hes, hoff, hown⟩

/-- `E::ONE` is the function's to read. -/
theorem one_ok (hc : FlushesConstsAt σ0 S areas m0) : LabOk σ0 S m0 (labR (oneLabel, 24)) := by
  obtain ⟨hes, hoff, -, hown⟩ := hc.1 (oneLabel, eNew 1 0 0) (by simp)
  exact ⟨esAt_mapped hes, hoff, hown⟩

/-- A table of the flushes' read-only data, its bytes and that it is the function's to read. -/
theorem tab_lab (hc : FlushesConstsAt σ0 S areas m0) {t : Label × List UInt8} (ht : t ∈ flushesRodata) :
    Statement.TableAt m0 S t ∧ LabOk σ0 S m0 (labR (t.1, t.2.length)) := by
  obtain ⟨hT, -, ho⟩ := hc.2 flushesRodata (by simp)
  obtain ⟨⟨h1, h2⟩, hmap, hnw, hap⟩ := hT t ht
  exact ⟨⟨⟨h1, h2⟩, hmap, hnw, hap⟩, hmap, ⟨hnw, hap⟩, ho t ht⟩

omit [Host] in
/-- **`E::GEN`'s words** in any region. -/
theorem gen_words [Kraken.Labels] {d : DataMem} {a : BitVec 64} (hx : EsAt d a [eGen]) {env : Env} {r : Nat} :
    ∀ w ∈ litsW r [2, 0, 0], ∀ i < w.n, d.get? (a + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval env) i) := by
  intro w hw i hi
  simp only [Arith.litsW, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false, Nat.zero_add] at hw
  rcases hw with rfl | rfl | rfl <;> simp only at hi ⊢
  · exact (esAt_byte hx (j := 0 + i) (by omega)).trans (gen_bytes 0 (by decide) i hi)
  · exact (esAt_byte hx (j := 8 + i) (by omega)).trans (gen_bytes 1 (by decide) i hi)
  · exact (esAt_byte hx (j := 16 + i) (by omega)).trans (gen_bytes 2 (by decide) i hi)

omit [Host] in
/-- **`E::ONE`'s words** in any region. -/
theorem one_words [Kraken.Labels] {d : DataMem} {a : BitVec 64} (hx : EsAt d a [eNew 1 0 0]) {env : Env} {r : Nat} :
    ∀ w ∈ litsW r [1, 0, 0], ∀ i < w.n, d.get? (a + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval env) i) := by
  intro w hw i hi
  simp only [Arith.litsW, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false, Nat.zero_add] at hw
  rcases hw with rfl | rfl | rfl <;> simp only at hi ⊢
  · exact (esAt_byte hx (j := 0 + i) (by omega)).trans (one_bytes 0 (by decide) i hi)
  · exact (esAt_byte hx (j := 8 + i) (by omega)).trans (one_bytes 1 (by decide) i hi)
  · exact (esAt_byte hx (j := 16 + i) (by omega)).trans (one_bytes 2 (by decide) i hi)

omit [Host] in
theorem litsW_r {r : Nat} {xs : List Nat} {w : Write} (hw : w ∈ litsW r xs) : w.r = r := by
  simp only [Arith.litsW, List.mem_map] at hw
  obtain ⟨_, -, rfl⟩ := hw
  rfl

/-! ## The entry -/

variable {rest : List (Nat × Nat)} {labs : List (Label × Nat)} {lw : List Write} {ret : Nat} {ro : List Nat}

/-- **The entry's regions**: the frame, or one that is the function's to read. -/
theorem entry_reg (h18 : ∀ q ∈ rest, q.1 < 18) (hL : ∀ q ∈ rest, LabOk σ0 S m0 (fixedG m0 F q.1, q.2))
    (hlab : ∀ q ∈ labs, LabOk σ0 S m0 (labR q)) {r : Nat} {b : BitVec 64} {n : Nat}
    (h : ((Cut2.entry F rest labs lw ret ro).regions (entryG m0 F labs))[r]? = some (b, n)) :
    (r = 0 ∧ b = frB F m0 ∧ n = F + 8) ∨ (0 < r ∧ r ≤ rest.length + labs.length ∧ LabOk σ0 S m0 (b, n)) := by
  rw [Cut.regions_get] at h
  obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp h
  cases hqe
  match r, hq with
  | 0, hq =>
    cases hq
    exact .inl ⟨rfl, by rw [entryG_low (show 17 < 18 by decide)]; rfl, rfl⟩
  | i + 1, hq =>
    simp only [Cut2.entry, Cut.entry, List.getElem?_cons_succ] at hq
    have hi : i < (rest ++ labs.mapIdx fun j q => (18 + j, q.2)).length := by
      rcases Nat.lt_or_ge i (rest ++ labs.mapIdx fun j q => (18 + j, q.2)).length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hq; cases hq
    simp only [List.length_append, List.length_mapIdx] at hi
    refine .inr ⟨Nat.succ_pos _, hi, ?_⟩
    rcases List.mem_append.mp (List.mem_of_getElem? hq) with hm | hm
    · rw [entryG_low (h18 q hm)]
      exact hL q hm
    · obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hm
      have hg : entryG m0 F labs (18 + j) = (Kraken.Labels.label! labs[j].1).toBitVec := by
        unfold entryG
        rw [dite_eq_left ⟨by omega, by omega⟩]
        simp only [show 18 + j - 18 = j by omega]
      show LabOk σ0 S m0 (entryG m0 F labs (18 + j), labs[j].2)
      rw [hg]
      exact hlab _ (List.getElem_mem hj)

/-- **At the entry**: the caller's regions `rest` (named by the entry's registers) and the label regions `labs` are the
function's to read, all but the frame read-only, the words `lw` the label regions' bytes. -/
theorem entry_lab (hC : Ctx F S [] σ0 m0) (h18 : ∀ q ∈ rest, q.1 < 18)
    (hL : ∀ q ∈ rest, LabOk σ0 S m0 (fixedG m0 F q.1, q.2)) (hlab : ∀ q ∈ labs, LabOk σ0 S m0 (labR q))
    (hro : ∀ i, 0 < i → i ≤ rest.length + labs.length → i ∈ ro)
    (hw : ∀ w ∈ lw, ∀ i < w.n,
      m0.dmem.get? (((Cut2.entry F rest labs lw ret ro).envAt k (entryG m0 F labs) m0).base w.r +
        BitVec.ofNat 64 (w.off + i)) =
          some (byteOf (w.v.eval ((Cut2.entry F rest labs lw ret ro).envAt k (entryG m0 F labs) m0)) i))
    (hdf : m0.df = false) :
    At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) (Cut2.entry F rest labs lw ret ro) (fun _ d => d.df = false)
      (entryG m0 F labs) ⟨m0, Host.addrOf k⟩ (rtRel σ0.own) := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  have hlo := rsp_sub (x := rspOf m0) (n := F) (by omega)
  have hreg := fun {r : Nat} {b : BitVec 64} {n : Nat}
    (h : ((Cut2.entry F rest labs lw ret ro).regions (entryG m0 F labs))[r]? = some (b, n)) => entry_reg h18 hL hlab h
  refine (At2.entry2 ⟨fun r b n hb => ?_, fun r b n hb => ?_, fun r r' b b' n n' hr hne hb hb' => ?_⟩ hw
    (fun r b n hr i hi => ?_) hdf).toRel
  · rcases hreg hb with ⟨-, rfl, rfl⟩ | ⟨-, -, -, ⟨hnw, -⟩, -⟩
    · unfold frB; rw [hlo]; omega
    · exact hnw
  · rcases hreg hb with ⟨-, rfl, rfl⟩ | ⟨-, -, hmap, -⟩
    · exact fun i hi => (frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2).1
    · exact hmap
  · rcases hreg hb with ⟨rfl, rfl, rfl⟩ | ⟨h1, h2, -⟩
    · rcases hreg hb' with ⟨rfl, -, -⟩ | ⟨-, -, -, ⟨-, hap⟩, -⟩
      · exact absurd rfl hne
      · exact Or.symm (apart_frame hC (F := F) hap)
    · exact absurd (hro r h1 h2) hr
  · rcases hreg hr with ⟨-, rfl, rfl⟩ | ⟨-, -, hmap, hoff, hown⟩
    · exact (frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2).2.2
    · exact (mine_of_region hC hmap hoff hown (fun _ _ => not_inRegions_nil) hi).not_out hC

/-! ## A later cut -/

/-- **A label region's base** at a cut. -/
theorem lab_base {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k F S σ0 m0 c P g st) {l : Label} {r q n : Nat} (hl : c.labels.lookup l = some r)
    (hr : c.rs[r]? = some (q, n)) : g q = (Kraken.Labels.label! l).toBitVec := by
  have h1 := hA.m.labels l r hl
  rwa [Env.base_eq (env := c.envAt k g st.data) (b := g q) (n := n)
    (by show (c.regions g)[r]? = _; rw [Cut.regions_get, hr]; rfl)] at h1

/-- **A cut's regions below `N`**, `rs0`: the frame, then regions that are the function's to read. -/
theorem regs_of (hC : Ctx F S [] σ0 m0) {σ' : RtState} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtF k F S σ' m0 c P g st) {rs1 : List (Nat × Nat)}
    (hrs : c.rs.take N = (17, F + 8) :: rs1) (hL : ∀ q ∈ rs1, LabOk σ0 S m0 (g q.1, q.2)) :
    RegsOk F N σ0 S m0 c g := by
  have hget : ∀ i < N, c.rs[i]? = ((17, F + 8) :: rs1)[i]? := fun i hi => by
    rw [← hrs, List.getElem?_take, ite_eq_left hi]
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at hrs
    · exact h
  refine ⟨by rw [Cut.regions_get, hget 0 hN, ← base17 hA]; rfl, fun i b n h0 hi _ hb j hj => ?_⟩
  rw [Cut.regions_get, hget i hi] at hb
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [List.getElem?_cons_succ] at hb
  obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hb
  cases hqe
  obtain ⟨hmap, hoff, hown⟩ := hL q (List.mem_of_getElem? hq)
  exact mine_of_region hC hmap hoff hown (fun _ _ => not_inRegions_nil) hj

end

end

end ProverAsm.Bus.X64.LayoutTables.Memory
