module

public import ProverAsm.Bus.X64.LeafLayout.Kit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LeafLayout.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLayout

/-!
# `leaf::layout`: from the entry to `malloc`

From the entry (`entry_step`): no blocks, to the call of `stack_offsets` (`so`) with the dangling pointer `8`; else
`malloc(8 n)` through the GOT, to `pm`.
-/

namespace ProverAsm.Bus.X64.LeafLayout

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Contract.Bus.LeafLayout ProverAsm.Model.Bus.Balance
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Bus.X64.LayoutOf.StackOffsets (Out Hp Mine base17 and64 eq64 mul8 mul8_toNat)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverX64V3Clmul.Bus.LeafLayout

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

/-- The edge from the entry to `so`, no blocks: the dangling pointer. -/
def σN : List (Nat × Sym) := [(21, .lit 8)]

/-- The call of `malloc`'s edge to `pm`: the byte count `8 n`. -/
def σM : List (Nat × Sym) := [(20, .bin .mul .W64 (.var 3) (.lit 8))]

/-- Where a run of `layout` ends: the return with `LeafLayoutPost`, or a stop entry. -/
def Done [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (bs : List Block) (m0 : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ LeafLayoutPost rt S σ0 bs m0 st.data) ∨ AtStop st

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {bs : List Block} {m0 : MachineData}

/-- The entry's RDX is `n`. -/
theorem g0_3 (hpre : LeafLayoutPre rt S σ0 bs m0) : (g0 m0 3).toNat = bs.length :=
  (g0_reg (m0 := m0) .rdx).symm ▸ (pre_parts hpre).2.2.2.1

/-- **From the entry**: no blocks, to `so`; else `malloc(8 n)`, to `pm`. -/
theorem entry_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 80 ≤ S)
    (hpre : LeafLayoutPre rt S σ0 bs m0) :
    Eventually (step1 Host.exe)
      (fun st => (∃ g, At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) so (PSo rt σ0 m0 bs) g st) ∨
        ∃ g, At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) pm (PPm rt σ0 m0 bs) g st)
      ⟨m0, Host.addrOf k⟩ := by
  have hS : 80 ≤ S := by omega
  have hrt := pre_rt hpre
  have hA := entry_at (k := k) hpre hS
  have hdf := (pre_parts hpre).2.2.2.2.2.2.2.2
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have hn40 := len40 hpre
  have h3 := g0_3 hpre
  have hrtA : RtAt rt σ0 m0 σ0 m0 := ⟨hrt.2.1, ⟨hrt.2.2.1, hrt.2.2.2.2.1⟩, fun a h => .inl h⟩
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no blocks
    have hc1 : (BinOp.apply .and .W64 (g0 m0 3) (g0 m0 3) == 0#64) = true := by
      have := hc.1; simpa [SBool.eval, Sym.eval, eq64] using this
    have h0 : g0 m0 3 = 0#64 := by simpa [and64] using hc1
    have hn0 : bs = [] := List.eq_nil_of_length_eq_zero (by rw [← h3, h0]; rfl)
    refine .done _ (.inl ⟨_, hA.next (B := so) hm hpc (σ := σN) (p := 4) (lim := [(0, 0, 80)])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨(Coarsen.df_leaf hm).trans hdf, .inl ⟨hn0, rfl,
        rtAt_leaf (lim := [(0, 0, 80)]) hrt hS hA rfl hm (by decide +kernel) (by decide +kernel) hrtA⟩⟩⟩)
  · -- `malloc(8 n)`
    have hc1 : (BinOp.apply .and .W64 (g0 m0 3) (g0 m0 3) == 0#64) = false := by
      have := hc.1; simpa [SBool.eval, Sym.eval, eq64] using this
    have h0 : g0 m0 3 ≠ 0#64 := by simpa [and64] using hc1
    have hnpos : 0 < bs.length := by
      rw [← h3]
      exact Nat.pos_of_ne_zero fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
    have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
    have h17 := base17 hA
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 80 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (env := entry.envAt k (g0 m0) m0) (b := g0 m0 17) (n := 88) rfl, h17]
      exact BitVec.add_zero _
    have e20 : (BinOp.apply .mul .W64 (g0 m0 3) (BitVec.ofNat 64 8)).toNat = 8 * bs.length := by
      rw [mul8, mul8_toNat (by omega), h3]
    have hrdi : (reg st1.data .rdi).toNat = 8 * bs.length := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.bin .mul .W64 (.var 3) (.lit 8)) rfl]
      exact e20
    have hrt1 : RtAt rt σ0 m0 σ0 st1.data :=
      rtAt_leaf (lim := [(0, 0, 80)]) hrt hS hA rfl hm (by decide +kernel) (by decide +kernel) hrtA
    have hPc := callee_rtPre hrt hSr hrsp hk0 hrt1
    have h80 := toNat_sub_ofNat (x := rspOf m0) (n := 80) (by omega)
    refine Eventually.mono (At2.call hA hm hpc (hmal σ0)
      ⟨hPc, by rw [hrdi]; omega, (Coarsen.df_leaf hm).trans hdf⟩ rfl
      (σ := σM) (res := [(.rax, 21)]) (resM := []) (p := 4) (lim := [(0, 0, 80)]) (clim := []) (cp := [])
      (Rc := fun a => σ0.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
      (by decide +kernel) ?_) fun st2 h => .inr ⟨_, h⟩
    intro st2 ⟨⟨σ1, hal⟩, hdf2⟩
    have hpost := hal.1
    refine ⟨CallEff.of_rtpost hpost hk0 (fun a h => .inl (.inl h))
        (fun a h => .inl (callee_scratch hrt hSr hrsp h).1) (fun a h => h.elim)
        (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi h => ?_),
      (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq), (fun q hq => by cases hq),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 21)] []) (gC_gok _ _ _ _ _)
        (by decide +kernel) h)) (fun h => .inr (.inl h)), ?_⟩
    · -- the callee's footprint misses the entry's regions
      have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
      rw [entry_regions] at hr'
      rcases List.mem_cons.mp (List.mem_of_getElem? hr') with he | hmem
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have hfr : (rspOf m0 - BitVec.ofNat 64 80 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 80 + i := by
          rw [toNat_add_ofNat _ _ (by omega), h80]
        rcases h with h | h | h
        · exact (frame_ok hrt hS (by rw [hfr]; omega) (by rw [hfr]; omega)).2.1 h
        · have := (callee_scratch hrt hSr hrsp h).2.1; rw [hfr] at this; omega
        · exact h
      · have hmine := ((rest_facts hpre).1 _ hmem).2.2 i hi
        rcases h with h | h | h
        · exact hmine.2.1 h
        · exact hmine.2.2 (callee_scratch hrt hSr hrsp h).2.2
        · exact h
    · -- after the call
      have e21 : gC σM [(.rax, 21)] [] (entry.envAt k (g0 m0) m0) st2.data 21 = reg st2.data .rax := rfl
      have e20' : (gC σM [(.rax, 21)] [] (entry.envAt k (g0 m0) m0) st2.data 20).toNat = 8 * bs.length := e20
      refine ⟨hdf2, e20', hnpos, σ1, ⟨hpost.2.1, ⟨hpost.2.2.1, hpost.2.2.2.2.2⟩, fun a h => ?_⟩, ?_⟩
      · rcases hpost.2.2.2.2.1 a h with h | h | h
        · exact .inl h
        · exact .inr (ProverAsm.Commit.X64.unm_of_kept hk0 h)
        · exact h.elim
      · rw [e21]
        rcases hal.2 with ⟨h0, hl⟩ | ⟨h0, hH, -, hl⟩
        · exact .inl ⟨h0, hl⟩
        · rw [hrdi] at hl hH
          refine .inr ⟨h0, ⟨hpost.2.1, ⟨hpost.2.2.1, hpost.2.2.2.2.2⟩, fun a h => ?_⟩, hl,
            ⟨hH.1, hH.2.1, fun i hi => ⟨?_, (hH.2.2 i hi).2.1⟩⟩, h0⟩
          · rcases hpost.2.2.2.2.1 a h with h | h | h
            · exact .inl h
            · exact .inr (ProverAsm.Commit.X64.unm_of_kept hk0 h)
            · exact h.elim
          · rcases (hH.2.2 i hi).1 with h | h | h
            · exact .inl h
            · exact .inr (ProverAsm.Commit.X64.unm_of_kept hk0 h)
            · exact h.elim

end

end

end ProverAsm.Bus.X64.LeafLayout
