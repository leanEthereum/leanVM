module

public import ProverAsm.Bus.X64.LayoutTables.Arith.Facts
public import ProverAsm.Bus.X64.LayoutTables.Term.Entry

/-!
# `flushes_arith`: the entry cut

The entry cut (`entry`: the frame, the eight label regions) from `FlushesArithPre` (`entry_at`): its regions are the
frame and `labRegs` (`entry_region`), well formed (`entry_wf`); the label regions' words are their bytes at the entry
(`labW_bytes`): the GOT slots', `E::ONE`'s, the tables' words (`litsW_bytes`) and `TOWER_LANES`' slices' addresses
and lengths (`RefTableAt`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term

set_option Elab.async false

@[expose] public section

/-- A word of `wordsLE xs` byte by byte: word `i`'s byte `t` is `byteOf xs[i] t`. -/
def LitsOk (xs : List Nat) : Prop :=
  ∀ i < xs.length, ∀ t < 8, (wordsLE xs)[8 * i + t]? = some (byteOf (BitVec.ofNat 64 (xs.getD i 0)) t)

theorem lits_one : LitsOk [0, 0, 8, 0] := by unfold LitsOk; decide
theorem lits_lane0 : LitsOk [0, 0, 1, 2, 2, 1] := by unfold LitsOk; decide
theorem lits_lane1 : LitsOk [0, 1, 1, 0, 1, 2, 2, 1, 2, 2] := by unfold LitsOk; decide
theorem lits_lane2 : LitsOk [0, 2, 1, 1, 2, 0, 2, 2] := by unfold LitsOk; decide

/-- **A table's words**: the words `litsW r xs` of a table holding `wordsLE xs` at `a` are its bytes. -/
theorem litsW_bytes [Kraken.Labels] {d : DataMem} {a : BitVec 64} {xs : List Nat} (hb : BytesAt d a (wordsLE xs))
    (hx : LitsOk xs) {r : Nat} {env : Env} :
    ∀ w ∈ litsW r xs, ∀ i < w.n, d.get? (a + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval env) i) := by
  intro w hw i hi
  unfold litsW at hw
  obtain ⟨⟨x, j⟩, hj, rfl⟩ := List.mem_map.mp hw
  have hjx := List.mem_zipIdx hj
  simp only [Nat.zero_add] at hjx
  obtain ⟨-, hjl, hxj⟩ := hjx
  simp only at hi ⊢
  have hlen : 8 * j + i < (wordsLE xs).length := by
    have : (wordsLE xs).length = 8 * xs.length := by
      simp [wordsLE, List.length_flatMap, LeanVM.Protocol.KeccakHash.wordBytes]
      omega
    omega
  rw [hb _ hlen, ← List.getElem?_eq_getElem hlen, hx j hjl i hi, hxj, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hjl]
  rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {mul : Bool} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 688 labs

/-- **The entry's regions**: the frame, then the label regions. -/
theorem entry_region {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (entry.envAt k (g0 m0) d).regions[r]? = some (b, n)) :
    (r = 0 ∧ b = rspOf m0 - BitVec.ofNat 64 688 ∧ n = 696) ∨ (1 ≤ r ∧ ∃ hj : r - 1 < labs.length,
      (b, n) = ((Kraken.Labels.label! labs[r - 1].1).toBitVec, labs[r - 1].2)) := by
  have h' : (entry.regions (g0 m0))[r]? = some (b, n) := h
  rw [Cut.regions_get] at h'
  obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp h'
  cases hqe
  match r, hq with
  | 0, hq =>
    cases hq
    exact .inl ⟨rfl, by rw [g0, entryG_low (by decide)]; rfl, rfl⟩
  | j + 1, hq =>
    simp only [entry, Cut2.entry, Cut.entry, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_mapIdx] at hq
    obtain ⟨p, hp, hpe⟩ := Option.map_eq_some_iff.mp hq
    cases hpe
    have hj : j < labs.length := by
      rcases Nat.lt_or_ge j labs.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hp; cases hp
    rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hp
    subst hp
    refine .inr ⟨by omega, hj, ?_⟩
    show (entryG m0 688 labs (18 + j), _) = _
    unfold entryG
    rw [dite_eq_left ⟨by omega, by omega⟩]
    simp only [show 18 + j - 18 = j by omega, Nat.add_sub_cancel]

theorem labRegs_get {j : Nat} (hj : j < labs.length) :
    ((Kraken.Labels.label! labs[j].1).toBitVec, labs[j].2) ∈ labRegs :=
  List.mem_map.mpr ⟨_, List.getElem_mem hj, rfl⟩

/-- **The entry's environment is well formed.** -/
theorem entry_wf (h : FlushesArithPre rt S σ0 mul m0) (hC : Ctx 688 S [] σ0 m0) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  have hlo := rsp_sub (x := rspOf m0) (n := 688) (by omega)
  refine ⟨fun r b n hb => ?_, fun r b n hb => ?_, fun r r' b b' n n' hro hne hb hb' => ?_⟩
  · rcases entry_region hb with ⟨-, rfl, rfl⟩ | ⟨-, hj, he⟩
    · rw [hlo]; omega
    · obtain ⟨-, ⟨hnw, -⟩, -⟩ := lab_ok h _ (labRegs_get hj)
      rw [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hnw
  · rcases entry_region hb with ⟨-, rfl, rfl⟩ | ⟨-, hj, he⟩
    · intro i hi
      exact (frame_ok hC (a := rspOf m0 - BitVec.ofNat 64 688 + BitVec.ofNat 64 i)
        (frame_in hC hi).1 (frame_in hC hi).2).1
    · obtain ⟨hmap, -, -⟩ := lab_ok h _ (labRegs_get hj)
      rw [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hmap
  · -- only the frame is writable: the label regions are off the stack
    have hro' : r ∉ [1, 2, 3, 4, 5, 6, 7, 8] := hro
    have hfr : ∀ q ∈ labRegs, Apart (rspOf m0 - BitVec.ofNat 64 688) 696 q.1 q.2 := fun q hq => by
      obtain ⟨-, ⟨hnw, hap⟩, -⟩ := lab_ok h q hq
      have := apart_frame hC (F := 688) hap
      unfold Apart at this ⊢
      omega
    rcases entry_region hb with ⟨rfl, rfl, rfl⟩ | ⟨h1, hj, he⟩
    · rcases entry_region hb' with ⟨rfl, -, -⟩ | ⟨-, hj', he'⟩
      · exact absurd rfl hne
      · rw [Prod.mk.injEq] at he'
        obtain ⟨rfl, rfl⟩ := he'
        have := hfr _ (labRegs_get hj')
        unfold Apart at this
        exact this
    · exfalso
      have : r - 1 < 8 := hj
      apply hro'
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega

/-- The label regions' bases at the entry: label region `1 + j`'s base is `labs[j]`'s address. -/
theorem entry_base {j : Nat} (hj : j < labs.length) :
    (entry.envAt k (g0 m0) m0).base (1 + j) = (Kraken.Labels.label! labs[j].1).toBitVec :=
  entry_label_base (rest := []) (k := k) (j := j) hj

/-- `E::ONE`'s words. -/
theorem one_lits {d : DataMem} {a : BitVec 64} (hx : EsAt d a [eNew 1 0 0]) {env : Env} :
    ∀ w ∈ litsW 3 [1, 0, 0], ∀ i < w.n, d.get? (a + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval env) i) := by
  intro w hw i hi
  simp only [litsW, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false, Nat.zero_add] at hw
  rcases hw with rfl | rfl | rfl <;> simp only at hi ⊢
  · exact (esAt_byte hx (j := 0 + i) (by omega)).trans (one_bytes 0 (by decide) i hi)
  · exact (esAt_byte hx (j := 8 + i) (by omega)).trans (one_bytes 1 (by decide) i hi)
  · exact (esAt_byte hx (j := 16 + i) (by omega)).trans (one_bytes 2 (by decide) i hi)

/-- **The label regions' words are their bytes at the entry.** -/
theorem labW_bytes (h : FlushesArithPre rt S σ0 mul m0) :
    ∀ w ∈ labW, ∀ i < w.n,
      m0.dmem.get? ((entry.envAt k (g0 m0) m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (entry.envAt k (g0 m0) m0)) i) := by
  have hgs := (pre_rt h).2.2.2.2.1
  have hbase : ∀ j (hj : j < labs.length), (entry.envAt k (g0 m0) m0).base (1 + j) =
      (Kraken.Labels.label! labs[j].1).toBitVec := fun j hj => entry_base hj
  have htab : ∀ t ∈ flushesArithRodata ++ stateDerivedRodata ++ flushesRodata,
      BytesAt m0.dmem (Kraken.label! t.1).toBitVec t.2 := fun t ht => (tab_ok h ht).1.1.1
  intro w hw i hi
  simp only [labW, List.mem_append] at hw
  rcases hw with ((((((hw | hw) | hw) | hw) | hw) | hw) | hw)
  · -- the GOT slots
    simp only [gotWords, List.mapIdx_cons, List.mapIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp only at hi ⊢
    · rw [hbase 0 (by decide), Nat.zero_add]
      exact GotSlots.byte hgs (by simp [runtimeSyms]) hi
    · rw [hbase 1 (by decide), Nat.zero_add]
      exact GotSlots.byte hgs (by simp [runtimeSyms]) hi
  · -- `E::ONE`
    obtain ⟨hes, -⟩ := h.2.2.2.2.1.1 (oneLabel, eNew 1 0 0) (by simp)
    have hr : w.r = 1 + 2 := by
      simp only [litsW, List.mem_map] at hw; obtain ⟨_, -, rfl⟩ := hw; rfl
    rw [hr, hbase 2 (by decide)]
    exact one_lits hes w hw i hi
  · -- `.LCPI1191_0`
    have hr : w.r = 1 + 3 := by
      simp only [litsW, List.mem_map] at hw; obtain ⟨_, -, rfl⟩ := hw; rfl
    rw [hr, hbase 3 (by decide)]
    exact litsW_bytes (htab (lcpi, wordsLE [0, 0, 8, 0]) (by decide)) lits_one w hw i hi
  · -- `TOWER_LANES`: each slice's address and its length
    obtain ⟨-, -, -, hrefs⟩ := h.2.2.2.2.2.2.2.2.2
    have h5 : (entry.envAt k (g0 m0) m0).base 5 = (Kraken.Labels.label! towerLanesLabel).toBitVec := hbase 4 (by decide)
    have hu : ∀ (o v : Nat), UsizeAt m0.dmem (off (Kraken.label! towerLanesLabel).toBitVec o) v → ∀ t < 8,
        m0.dmem.get? ((Kraken.Labels.label! towerLanesLabel).toBitVec + BitVec.ofNat 64 (o + t)) =
          some (byteOf (BitVec.ofNat 64 v) t) := fun o v hv t ht => by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact bytes_of_usizeAt hv t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hi ⊢ <;> rw [h5]
    · have := hu 0 _ (hrefs 0 (by decide)).1 i hi
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    · exact hu 8 _ (hrefs 0 (by decide)).2 i hi
    · have := hu 16 _ (hrefs 1 (by decide)).1 i hi
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    · exact hu 24 _ (hrefs 1 (by decide)).2 i hi
    · have := hu 32 _ (hrefs 2 (by decide)).1 i hi
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    · exact hu 40 _ (hrefs 2 (by decide)).2 i hi
  · have hr : w.r = 1 + 5 := by
      simp only [litsW, List.mem_map] at hw; obtain ⟨_, -, rfl⟩ := hw; rfl
    rw [hr, hbase 5 (by decide)]
    exact litsW_bytes (htab (lane0, wordsLE [0, 0, 1, 2, 2, 1]) (by decide)) lits_lane0 w hw i hi
  · have hr : w.r = 1 + 6 := by
      simp only [litsW, List.mem_map] at hw; obtain ⟨_, -, rfl⟩ := hw; rfl
    rw [hr, hbase 6 (by decide)]
    exact litsW_bytes (htab (lane1, wordsLE [0, 1, 1, 0, 1, 2, 2, 1, 2, 2]) (by decide)) lits_lane1 w hw i hi
  · have hr : w.r = 1 + 7 := by
      simp only [litsW, List.mem_map] at hw; obtain ⟨_, -, rfl⟩ := hw; rfl
    rw [hr, hbase 7 (by decide)]
    exact litsW_bytes (htab (lane2, wordsLE [0, 2, 1, 1, 2, 0, 2, 2]) (by decide)) lits_lane2 w hw i hi

/-- **At the entry.** -/
theorem entry_at (h : FlushesArithPre rt S σ0 mul m0) (hC : Ctx 688 S [] σ0 m0) :
    At2 k m0 688 (Out 688 [] σ0 S m0) (Hp σ0 m0) entry (fun _ d => d.df = false) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  refine At2.entry2 (entry_wf h hC) (labW_bytes h) (fun r b n hr i hi => ?_) h.1.2.1
  rcases entry_region (k := k) (d := m0) hr with ⟨-, rfl, rfl⟩ | ⟨-, hj, he⟩
  · exact (frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2).2.2
  · rw [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact (lab_mine h hC (labRegs_get hj) hi).not_out hC

end

end

end ProverAsm.Bus.X64.LayoutTables.Arith
