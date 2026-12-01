module

public import X86.Pilot.TWPCuts
public meta import X86.Code.F.Table_write_pairs_5f5a922d
public meta import X86.Sym

/-!
# `write_pairs`: the entry to the join

`w0` pushes and stores the captures, the view, `n` and `blocks`; an empty `out` goes to the join with the dangling 16
(`toA45z`), else `malloc(64 blocks)` (`toA38`); `w38` stores the capacity and goes to the join (`step38`).
-/

namespace X86.Pilot.TWP

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TWPWalks
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)
open X86.Code.F.Table_write_pairs_5f5a922d

@[expose] public section

/-- A word of a walk's table. -/
theorem wAt [Labels] {d : DataMem} {B : BitVec 64} {E : Env} {tbl : List (Nat × Sym)}
    (h : WordsAt d B (tbl.map fun p => (p.1, p.2.eval E))) {o : Nat} {s : Sym} (hs : (o, s) ∈ tbl) :
    word d (B + BitVec.ofNat 64 o) = s.eval E :=
  h _ (List.mem_map.mpr ⟨(o, s), hs, rfl⟩)

theorem keepR [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {qs : List Reg64}
    (h : keeps S qs = true) {q : Reg64} (hq : q ∈ qs) : d.regs.get64 q = E.regs q :=
  hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h q hq))

section
variable [AllocModel] [XHostV]

/-- The entry's values: `n`, `blocks`, `64 blocks`, `eq.len`. -/
structure V0 (m : MachineData) (E : Env) : Prop where
  n : nS.eval E = BitVec.ofNat 64 (nC m)
  t : tS.eval E = BitVec.ofNat 64 (nT m)
  sz : szS.eval E = BitVec.ofNat 64 (64 * nT m)

theorem v0 {D : Nat} {X : Ix} {m : MachineData} (h : Pre D X m) (r : BitVec 64) :
    V0 m (Env.ofMachine m [(B0 m, 352)] (fun _ => 0) r) := by
  have hN := nums h
  have hl := hN.l60
  have hn : nS.eval (Env.ofMachine m [(B0 m, 352)] (fun _ => 0) r) = BitVec.ofNat 64 (nC m) := nS_eval _ hl
  have ht := tS_eval _ hn (by have := hN.c57; omega)
  exact ⟨hn, ht, szS_eval _ ht (by unfold nT at *; omega)⟩

/-- The words of the entry's stores, from the walk's table. -/
theorem entWords {D : Nat} {X : Ix} {m : MachineData} (h : Pre D X m) {r : BitVec 64}
    {d : DataMem} (hW : WordsAt d (B0 m) (wsEnt.map fun p => (p.1, p.2.eval (Env.ofMachine m [(B0 m, 352)] (fun _ => 0)
      r)))) (hret : word d (B0 m + BitVec.ofNat 64 336) = word m.dmem (rspOf m)) : WordsAt d (B0 m) (wsA m) := by
  obtain ⟨b0m, -, -, -, -⟩ := reg0 h
  have hV := v0 h r
  have e344 : (Sym.load 0 344 8).eval (Env.ofMachine m [(B0 m, 352)] (fun _ => 0) r) = eqN m := by
    rw [show (Sym.load 0 344 8).eval (Env.ofMachine m [(B0 m, 352)] (fun _ => 0) r) =
      (Env.ofMachine m [(B0 m, 352)] (fun _ => 0) r).load 0 344 8 from rfl, load_eq rfl b0m (by decide)]
    unfold eqN
    rw [← b336 m, BitVec.add_assoc, ← BitVec.ofNat_add]
  intro w hw
  simp only [wsA, wsS, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (wAt (s := .reg .rdi) hW (by simp [wsEnt]))
  · exact (wAt (s := .reg .rbx) hW (by simp [wsEnt]))
  · exact (wAt (s := .reg .r12) hW (by simp [wsEnt]))
  · exact (wAt (s := .reg .r13) hW (by simp [wsEnt]))
  · exact (wAt (s := .reg .r14) hW (by simp [wsEnt]))
  · exact (wAt (s := .reg .r15) hW (by simp [wsEnt]))
  · exact (wAt (s := .reg .rbp) hW (by simp [wsEnt]))
  · exact hret
  · exact (wAt (s := nS) hW (by simp [wsEnt])).trans hV.n
  · exact (wAt (s := tS) hW (by simp [wsEnt])).trans hV.t
  · exact (wAt (s := .reg .rsi) hW (by simp [wsEnt]))
  · exact (wAt (s := .reg .rdx) hW (by simp [wsEnt]))
  · exact (wAt (s := .reg .r9) hW (by simp [wsEnt]))
  · exact (wAt (s := .load 0 344 8) hW (by simp [wsEnt])).trans e344
  · exact (wAt (s := .reg .rcx) hW (by simp [wsEnt]))
  · exact (wAt (s := .lit 3200) hW (by simp [wsEnt]))
  · exact (wAt (s := .reg .r8) hW (by simp [wsEnt]))
  · exact (wAt (s := nS) hW (by simp [wsEnt])).trans hV.n
  · exact (wAt (s := .ptr 0 168) hW (by simp [wsEnt])).trans (eval_ptr rfl 168)
  · exact (wAt (s := .ptr 0 136) hW (by simp [wsEnt])).trans (eval_ptr rfl 136)

omit [AllocModel] [XHostV] in
theorem entRegs_ok {S : SState} (h : entRegs S = true) : S.reg .rbp = some tS ∧ S.reg .r12 = some szS ∧
    S.reg .r13 = some (.reg .r8) ∧ S.reg .rbx = some (.ptr 0 168) ∧ S.reg .r15 = some (.ptr 0 136) ∧
    keeps S [.r14] = true := by
  simp only [entRegs, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := h
  exact ⟨a, b, c, d, e, f⟩

omit [AllocModel] [XHostV] in
theorem wsA_le {m : MachineData} : ∀ w ∈ wsA m, 112 ≤ w.1 ∧ w.1 + 8 ≤ 352 := by
  have h : (wsA m).all (fun w => decide (112 ≤ w.1 ∧ w.1 + 8 ≤ 352)) = true := rfl
  intro w hw
  exact of_decide_eq_true (List.all_eq_true.mp h w hw)

end

end

end X86.Pilot.TWP
