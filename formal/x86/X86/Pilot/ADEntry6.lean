module

public import X86.Pilot.ADEntry5
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s entry: the decrement at 62, `EntryOk`

The walk from 62 (`step62`): RBX decremented; while nonzero back to 56; past the third zero, the claims' count tested
(none: the cells observed, `C2`) and the children's count `min(npi, nc - nc / 2) = npi` stored at 24 (nonzero: the
children's loop, `C1 0`). `entryOk`: `EntryOk` from the steps of `ADEntry1` to `ADEntry6`.
-/

namespace X86.Pilot.ADEntry

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit X86.Pilot.ADKit2
open X86.Pilot.ADCallPre X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
open X86.Pilot.SampleVecModel

@[expose] public section

variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

theorem r0_1016 (hpre : Pre K Kc m) : R0 m + BitVec.ofNat 64 1016 = rspOf m + 8#64 := by
  obtain ⟨-, -, h3, -, -, -, hr, h8⟩ := geo hpre
  have := w_le hpre
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by omega), hr, h8]
  omega

omit [XHostV] [AllocModel] in
theorem nc_lt (m : MachineData) : nc m < 2 ^ 64 := (word m.dmem (rspOf m + 8#64)).isLt

/-- The claims' count, as the walks read it. -/
theorem nc_load (hpre : Pre K Kc m) {st : MachineState} (hB : Body K m st) {ret : BitVec 64} :
    (Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) ret).load 0 1016 8 = BitVec.ofNat 64 (nc m) := by
  rw [load_eq (r := 0) rfl (r0_map hpre hB.ko).1 (by decide), r0_1016 hpre, hB.args.1]
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (nc_lt m)]; rfl)


/-- **Past the padding with no children**: the cells observed. -/
theorem c2_of (hpre : Pre K Kc m) {k : Nat} {st st' : MachineState} (hA : A62 k K m 2 st)
    (hd : st'.data.dmem = st.data.dmem) (hsp : rspOf st'.data = G m) (hdf : st'.data.df = st.data.df)
    (hpc : st'.pc = Host.addrOf (k + 158)) (h0 : npi m = 0) : C2 k K m st' := by
  have hB : Body K m ⟨st'.data, st'.pc⟩ :=
    body_lo hpre hA.bd (X := fun _ => False) (fun q _ => by rw [hd]) (fun _ h => h.elim)
      (by rw [hd]; exact Kept.refl _) hdf hsp
  refine ⟨hpc, hB, fun p hp => ?_, ?_, by rw [hd]; exact hA.hp, by rw [hd]; exact hA.sm⟩
  · rw [hd]; exact hA.ws p (List.mem_cons_of_mem _ hp)
  · rw [hd]
    have := hA.fs
    show FsAt m st.data.dmem (obsAll (f0 (inOf m)) (cells (inOf m)))
    rw [cells_eq, inOf_npi, h0, cellsTo_zero]
    exact this

/-- **Past the padding with children**: the children's loop at child `0`. -/
theorem c1_of (hpre : Pre K Kc m) {k : Nat} {st st' : MachineState} (hA : A62 k K m 2 st)
    (hf : SameOutside st.data.dmem st'.data.dmem (InLim m [(0, 32, 40)])) (hk : Kept st.data.dmem st'.data.dmem)
    (hsp : rspOf st'.data = G m) (hdf : st'.data.df = st.data.df) (hpc : st'.pc = Host.addrOf (k + 77))
    (hlt : 0 < npi m) (hax : st'.data.regs.get64 .rax = 0) (h14 : st'.data.regs.get64 .r14 = fa m 488)
    (h24 : word st'.data.dmem (G m + BitVec.ofNat 64 24) = BitVec.ofNat 64 (npi m)) : C1 k K m 0 st' := by
  obtain ⟨-, -, h3, -, hg, -, hr, -⟩ := geo hpre
  have := w_le hpre
  have hX : ∀ q, InLim m [(0, 32, 40)] q → (R0 m).toNat + 32 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 40 :=
    fun q ⟨p, hp, a, b⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨a, b⟩
  have hX3 : ∀ q, InLim m [(0, 32, 40)] q → (W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 := fun q h => by
    have := hX q h; have := lo_nat hpre (q := q) (by omega) (by omega); exact ⟨this.1, by have := this.2; omega⟩
  have hB : Body K m ⟨st'.data, st'.pc⟩ :=
    body_lo hpre hA.bd hf (fun q h => lo_nat hpre (by have := hX q h; omega) (by have := hX q h; omega)) hk hdf hsp
  have hws1' : WordsAt st.data.dmem (G m) [(16, piP m)] := fun p hp => hA.ws p (by simp at hp; simp [hp])
  have hws2' : WordsAt st.data.dmem (G m) (wsT m) := fun p hp => hA.ws p (List.mem_cons_of_mem _ hp)
  have hws1 := ws_keep hpre hws1' hf (a := 16) (b := 24) (fun q h => .inr (by have := hX q h; omega)) (by simp)
  have hws2 := ws_keep hpre hws2' hf (a := 32) (b := 176) (fun q h => .inl (by have := hX q h; omega))
    (by simp [wsT])
  refine ⟨hpc, hB, hlt, hax, h14, fun p hp => ?_, ?_, ?_,
    sums_lo hpre hA.sm hf fun q h => lo_nat hpre (by have := hX q h; omega) (by have := hX q h; omega)⟩
  · simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · exact hws1 _ (by simp)
    · exact h24
    · exact hws2 p hp
  · have := fs_low hpre hA.fs hf fun q h => by have := hX q h; omega
    show FsAt m _ (obsAll (f0 (inOf m)) (cellsTo (inOf m) 0))
    rw [cellsTo_zero]
    exact this
  · exact heap_lo hpre hA.hp hf hX3 (fun v hv i hi hx => by
      rw [List.mem_singleton] at hv; subst hv; exact sv_win hpre (hX3 _ hx) i hi rfl) hk

end

end X86.Pilot.ADEntry
