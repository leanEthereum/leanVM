module

public import ProverAsm.Bus.X64.LayoutTables.Memory.Facts
public import ProverAsm.Bus.X64.LayoutTables.Term.Entry

/-!
# `Flushes::memory`: the entry cut

The entry cut (`entry`: the frame, the address, the four label regions) from `MemoryPre` (`entry_at`): its regions
are the frame and `regs0` (`entry_region`), well formed (`entry_wf`); the label regions' words are their bytes at
the entry (`labW_bytes`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Memory

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Bus.X64.LayoutTables.Arith (LabOk litsW_bytes lits_one)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S H : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat} {fA : FormRs}
  {tA : Option Node} {vs : Vector FormRs 3} {tv : List (Option Node)} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 208 labs

/-- **The entry's regions**: the frame, then `regs0`. -/
theorem entry_region {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (entry.envAt k (g0 m0) d).regions[r]? = some (b, n)) :
    (r = 0 ∧ b = rspOf m0 - BitVec.ofNat 64 208 ∧ n = 216) ∨
      (1 ≤ r ∧ ∃ hj : r - 1 < (regs0 m0).length, (b, n) = (regs0 m0)[r - 1]) := by
  have h' : (entry.regions (g0 m0))[r]? = some (b, n) := h
  rw [Cut.regions_get] at h'
  obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp h'
  cases hqe
  match r, hq with
  | 0, hq =>
    cases hq
    exact .inl ⟨rfl, by rw [g0, entryG_low (by decide)]; rfl, rfl⟩
  | 1, hq =>
    cases hq
    refine .inr ⟨le_refl _, by simp [labRegs, labs, gotLabs], ?_⟩
    show (entryG m0 208 labs 4, 24) = (NativeRustcX64.reg m0 .rsi, 24)
    rw [entryG_low (by decide)]
    exact congrArg (·, 24) (fixedG_reg m0 208 .rsi)
  | j + 2, hq =>
    simp only [entry, Cut2.entry, Cut.entry, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_mapIdx] at hq
    obtain ⟨p, hp, hpe⟩ := Option.map_eq_some_iff.mp hq
    cases hpe
    have hj : j < labs.length := by
      rcases Nat.lt_or_ge j labs.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hp; cases hp
    rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hp
    subst hp
    refine .inr ⟨by omega, by simp [labRegs]; omega, ?_⟩
    show (entryG m0 208 labs (18 + j), _) = _
    unfold entryG
    rw [dite_eq_left ⟨by omega, by omega⟩]
    simp [labRegs, show 18 + j - 18 = j by omega]

/-- **The entry's environment is well formed.** -/
theorem entry_wf (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hC : Ctx 208 S [] σ0 m0) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  have hlo := rsp_sub (x := rspOf m0) (n := 208) (by omega)
  refine ⟨fun r b n hb => ?_, fun r b n hb => ?_, fun r r' b b' n n' hro hne hb hb' => ?_⟩
  · rcases entry_region hb with ⟨-, rfl, rfl⟩ | ⟨-, hj, he⟩
    · rw [hlo]; omega
    · obtain ⟨-, ⟨hnw, -⟩, -⟩ := regs0_ok h _ (List.getElem_mem hj)
      rw [← he] at hnw
      exact hnw
  · rcases entry_region hb with ⟨-, rfl, rfl⟩ | ⟨-, hj, he⟩
    · intro i hi
      exact (frame_ok hC (a := rspOf m0 - BitVec.ofNat 64 208 + BitVec.ofNat 64 i)
        (frame_in hC hi).1 (frame_in hC hi).2).1
    · obtain ⟨hmap, -, -⟩ := regs0_ok h _ (List.getElem_mem hj)
      rw [← he] at hmap
      exact hmap
  · -- only the frame is writable: the other regions are off the stack
    have hro' : r ∉ [1, 2, 3, 4, 5] := hro
    have hfr : ∀ q ∈ regs0 m0, Apart (rspOf m0 - BitVec.ofNat 64 208) 216 q.1 q.2 := fun q hq => by
      obtain ⟨-, ⟨hnw, hap⟩, -⟩ := regs0_ok h q hq
      have := apart_frame hC (F := 208) hap
      unfold Apart at this ⊢
      omega
    rcases entry_region hb with ⟨rfl, rfl, rfl⟩ | ⟨h1, hj, he⟩
    · rcases entry_region hb' with ⟨rfl, -, -⟩ | ⟨-, hj', he'⟩
      · exact absurd rfl hne
      · have := hfr _ (List.getElem_mem hj')
        rw [← he'] at this
        exact this
    · exfalso
      have : r - 1 < 5 := hj
      apply hro'
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega

/-- The label regions' bases at the entry: label region `2 + j`'s base is `labs[j]`'s address. -/
theorem entry_base {j : Nat} (hj : j < labs.length) :
    (entry.envAt k (g0 m0) m0).base (2 + j) = (Kraken.Labels.label! labs[j].1).toBitVec := by
  have := entry_label_base (rest := [(4, 24)]) (k := k) (m0 := m0) (lw := labW) (ret := 12) (ro := [1, 2, 3, 4, 5])
    (bd := []) (fsz := 208) hj
  rw [show 1 + [(4, 24)].length + j = 2 + j by simp] at this
  exact this

/-- **The label regions' words are their bytes at the entry.** -/
theorem labW_bytes (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) :
    ∀ w ∈ labW, ∀ i < w.n,
      m0.dmem.get? ((entry.envAt k (g0 m0) m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (entry.envAt k (g0 m0) m0)) i) := by
  have hgs := (pre_rt h).2.2.2.2.1
  have hbase : ∀ j (hj : j < labs.length), (entry.envAt k (g0 m0) m0).base (2 + j) =
      (Kraken.Labels.label! labs[j].1).toBitVec := fun j hj => entry_base hj
  intro w hw i hi
  simp only [labW, List.mem_append] at hw
  rcases hw with (((hw | hw) | hw) | hw)
  · -- the GOT slot
    simp only [gotWords, List.mapIdx_cons, List.mapIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    simp only at hi ⊢
    rw [hbase 0 (by decide), Nat.zero_add]
    exact GotSlots.byte hgs (by simp [runtimeSyms]) hi
  · -- `.LCPI1187_0`
    have hr : w.r = 2 + 1 := by
      simp only [Arith.litsW, List.mem_map] at hw; obtain ⟨_, -, rfl⟩ := hw; rfl
    rw [hr, hbase 1 (by decide)]
    exact litsW_bytes (tab_ok h (t := (lcpi, wordsLE [0, 0, 8, 0])) (by decide)).1.1.1 lits_one w hw i hi
  · -- `E::GEN`
    obtain ⟨hes, -⟩ := h.2.2.2.2.2.2.2.1 (genLabel, eGen) (by simp)
    have hr : w.r = 2 + 2 := by
      simp only [Arith.litsW, List.mem_map] at hw; obtain ⟨_, -, rfl⟩ := hw; rfl
    rw [hr, hbase 2 (by decide)]
    exact gen_lits hes w hw i hi
  · -- `E::ONE`
    obtain ⟨hes, -⟩ := h.2.2.2.2.2.2.2.1 (oneLabel, eNew 1 0 0) (by simp)
    have hr : w.r = 2 + 3 := by
      simp only [Arith.litsW, List.mem_map] at hw; obtain ⟨_, -, rfl⟩ := hw; rfl
    rw [hr, hbase 3 (by decide)]
    exact one_lits5 hes w hw i hi

/-- **At the entry.** -/
theorem entry_at (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hC : Ctx 208 S [] σ0 m0) :
    At2 k m0 208 (Out 208 [] σ0 S m0) (Hp σ0 m0) entry (fun _ d => d.df = false) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  refine At2.entry2 (entry_wf h hC) (labW_bytes h) (fun r b n hr i hi => ?_) h.1.2.1
  rcases entry_region (k := k) (d := m0) hr with ⟨-, rfl, rfl⟩ | ⟨-, hj, he⟩
  · exact (frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2).2.2
  · have hm := List.getElem_mem hj
    rw [← he] at hm
    exact (regs0_mine h hC hm hi).not_out hC

end

end

end ProverAsm.Bus.X64.LayoutTables.Memory
