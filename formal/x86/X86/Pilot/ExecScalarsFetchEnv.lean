module

public import X86.Pilot.ExecScalarsFetchG

/-!
# `cpu::execute::execute_scalars`: the fetch's environment

The regions of the fetch's walks `wA t` (`ExecScalarsFetchWalks`): the frame with its return slot, the bytecode
count `bcA` of `pc`, the `prog` header, the instruction's record, the jump table's entry `t`. `envA`: they are data
memory, do not wrap, are pairwise apart: the count's block is fresh with respect to the entry, the program's bytes and
the jump table are the entry's (`agree_m`).
-/

namespace X86.Pilot.ExecScalarsFetch

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsLiveKit

@[expose] public section

theorem apart_sub {a b a' b' : BitVec 64} {n k n' k' : Nat} (h : Apart a n b k) (h1 : a.toNat ≤ a'.toNat)
    (h2 : a'.toNat + n' ≤ a.toNat + n) (h3 : b.toNat ≤ b'.toNat) (h4 : b'.toNat + k' ≤ b.toNat + k) :
    Apart a' n' b' k' := by
  unfold Apart at *
  omega

/-- A range fresh in `d` is apart from one mapped in `d`. -/
theorem apart_fm {d : DataMem} {a b : BitVec 64} {n k : Nat} (hf : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = none)
    (hm : Mapped d b k) (ha : NoWrap a n) (hn : 0 < n) (hk : 0 < k) : Apart a n b k :=
  apart_of_out ha hn hk fun i hi hin => by
    obtain ⟨hj, he⟩ := inRange_eq hin
    have h1 := hm i hi
    rw [← he, hf _ hj] at h1
    exact absurd h1 (by decide)

variable [AllocModel]

/-- The program's bytes and the jump table: the entry's data memory, outside the window and the registry. -/
theorem agree_m {S : Sem} {GR : GRep S} {m : MachineData} {st : MachineState} (bd : Body GR m st) {a : BitVec 64}
    {n : Nat} (hm : Mapped m.dmem a n) (hnw : NoWrap a n) (hW : Apart a n (Wn m) nWn) (hG : Apart a n base size) :
    Agree m.dmem st.data.dmem a n := fun i hi =>
  bd.keep _ (not_inRange_of_apart hW hnw (win_facts bd.stk).1 hi) (not_inRange_of_apart hG hnw base_nw hi) (hm i hi)

/-- The count of `pc`. -/
def bcA (d : DataMem) (m : MachineData) (pc : Nat) : BitVec 64 := ptrAt d (at' (Fr m) 880) + BitVec.ofNat 64 (4 * pc)

section
variable [XHostV]

/-- The fetch's regions. -/
def RA (d : DataMem) (m : MachineData) (pc t : Nat) : List (BitVec 64 × Nat) :=
  [(F8 m, 1752), (bcA d m pc, 4), (progP m, 24), (opA m pc, 40), (jtT + BitVec.ofNat 64 (8 * t), 8)]

theorem envA {S : Sem} {GR : GRep S} {m : MachineData} {st : MachineState} (bd : Body GR m st) (hj : JtOk m)
    {pc t : Nat} (ht : t < 6) (hlt : pc < (ctx m).nops) :
    (Env.ofMachine st.data (RA st.data.dmem m pc t) (fun _ => 0) 0).WF := by
  have hs := bd.stk
  have hr := bd.rep
  have hP := bd.prog
  have e3 := f8_nat hs
  have e2 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  have hWn := (win_facts hs).1
  unfold NoWrap nWn at hWn
  have p0 := f8_map hs bd
  -- the count
  have hbB : vblk st.data.dmem (at' (Fr m) 880) 4 ∈ blocks GR st.data.dmem (Fr m) (ctx m).nops :=
    mem_O GR _ _ _ (by simp)
  have hle := hr.bc.le
  have hbl := hr.bcLen
  have hcap : capAt st.data.dmem (at' (Fr m) 880) ≠ 0 := by omega
  obtain ⟨-, -, bM, bN, -, -⟩ := hr.bc.own hcap
  have hblk : (vblk st.data.dmem (at' (Fr m) 880) 4).2 = capAt st.data.dmem (at' (Fr m) 880) * 4 := by
    show blkAt _ _ _ = _
    unfold blkAt
    simp only [hcap, ↓reduceIte]
  have bN' := bN
  unfold NoWrap at bN'
  have eA : (bcA st.data.dmem m pc).toNat = (ptrAt st.data.dmem (at' (Fr m) 880)).toNat + 4 * pc :=
    X86.Sym.toNat_add_ofNat _ _ (by omega)
  have p1 : Mapped st.data.dmem (bcA st.data.dmem m pc) 4 ∧ NoWrap (bcA st.data.dmem m pc) 4 :=
    part_ok bM bN (Kept.refl _) (by omega) (by omega)
  have hfr : ∀ i < capAt st.data.dmem (at' (Fr m) 880) * 4,
      m.dmem.get? (ptrAt st.data.dmem (at' (Fr m) 880) + BitVec.ofNat 64 i) = none :=
    fun i hi => hr.fresh _ hbB i (by rw [hblk]; exact hi)
  have hWb : Apart (ptrAt st.data.dmem (at' (Fr m) 880)) (capAt st.data.dmem (at' (Fr m) 880) * 4) (Wn m) nWn := by
    have h := hr.win _ hbB (by rw [hblk]; omega)
    rwa [hblk] at h
  -- the program
  have aH := agree_m bd hP.hMap hP.hNw hP.hW hP.hG
  have p2 : Mapped st.data.dmem (progP m) 24 ∧ NoWrap (progP m) 24 := ⟨Agree.mapped aH hP.hMap, hP.hNw⟩
  obtain ⟨rM, rN, rW, rG, rH⟩ := hP.recs pc hlt
  have aR := agree_m bd rM rN rW rG
  have p3 : Mapped st.data.dmem (opA m pc) 40 ∧ NoWrap (opA m pc) 40 := ⟨Agree.mapped aR rM, rN⟩
  -- the jump table
  have aJ := agree_m bd hj.map hj.nw hj.w hj.g
  have jN := hj.nw
  unfold NoWrap at jN
  have eJ : (jtT + BitVec.ofNat 64 (8 * t)).toNat = jtT.toNat + 8 * t := X86.Sym.toNat_add_ofNat _ _ (by omega)
  have p4 : Mapped st.data.dmem (jtT + BitVec.ofNat 64 (8 * t)) 8 ∧ NoWrap (jtT + BitVec.ofNat 64 (8 * t)) 8 :=
    part_ok (Agree.mapped aJ hj.map) hj.nw (Kept.refl _) (by omega) (by omega)
  have hPN := hP.hNw
  unfold NoWrap at hPN rN
  -- the pairs
  have a01 : Apart (F8 m) 1752 (bcA st.data.dmem m pc) 4 :=
    apart_sub (apart_symm hWb) (by omega_only [e3, e2, hsp, hc])
      (by unfold nWn; omega_only [e3, e2, hsp, hc]) (by omega) (by omega)
  have a02 : Apart (F8 m) 1752 (progP m) 24 :=
    apart_sub (apart_symm hP.hW) (by omega_only [e3, e2, hsp, hc])
      (by unfold nWn; omega_only [e3, e2, hsp, hc]) (Nat.le_refl _) (Nat.le_refl _)
  have a03 : Apart (F8 m) 1752 (opA m pc) 40 :=
    apart_sub (apart_symm rW) (by omega_only [e3, e2, hsp, hc])
      (by unfold nWn; omega_only [e3, e2, hsp, hc]) (Nat.le_refl _) (Nat.le_refl _)
  have a04 : Apart (F8 m) 1752 (jtT + BitVec.ofNat 64 (8 * t)) 8 :=
    apart_sub (apart_symm hj.w) (by omega_only [e3, e2, hsp, hc])
      (by unfold nWn; omega_only [e3, e2, hsp, hc]) (by omega) (by omega)
  have a12 : Apart (bcA st.data.dmem m pc) 4 (progP m) 24 :=
    apart_sub (apart_fm hfr hP.hMap bN (by omega) (by decide)) (by omega) (by omega) (Nat.le_refl _)
      (Nat.le_refl _)
  have a13 : Apart (bcA st.data.dmem m pc) 4 (opA m pc) 40 :=
    apart_sub (apart_fm hfr rM bN (by omega) (by decide)) (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _)
  have a14 : Apart (bcA st.data.dmem m pc) 4 (jtT + BitVec.ofNat 64 (8 * t)) 8 :=
    apart_sub (apart_fm hfr hj.map bN (by omega) (by decide)) (by omega) (by omega) (by omega) (by omega)
  have a23 : Apart (progP m) 24 (opA m pc) 40 := apart_symm rH
  have a24 : Apart (progP m) 24 (jtT + BitVec.ofNat 64 (8 * t)) 8 :=
    apart_sub (apart_symm hj.hdr) (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega)
  have a34 : Apart (opA m pc) 40 (jtT + BitVec.ofNat 64 (8 * t)) 8 :=
    apart_sub (apart_symm (hj.recs pc hlt)) (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega)
  refine Env.wf_of ?_ ?_
  · simp only [RA, Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
    exact ⟨p0, p1, p2, p3, p4, trivial⟩
  · simp only [RA, Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    exact ⟨⟨a01, a02, a03, a04⟩, ⟨a12, a13, a14⟩, ⟨a23, a24⟩, a34⟩

end

end

end X86.Pilot.ExecScalarsFetch
