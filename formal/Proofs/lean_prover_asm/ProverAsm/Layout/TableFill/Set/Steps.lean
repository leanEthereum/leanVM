module

public import ProverAsm.Layout.TableFill.Set.Walks
public import ProverAsm.Layout.TableFill.Tls

/-!
# `SetTable::fill`: from the head to `__tls_get_addr`'s return

`toJ`: from the head, the run reaches a stop or the windows' checks' end (`cJ`) with every window tested
(`WinSite.headStep`, then `WinSite.chain`). `toT`: from `cJ`, a stop (the padding row's `panic_bounds_check`) or
`__tls_get_addr`'s return (`cT`, `tls_call`), the thread's block in ghost `63`. Memory since the entry is the call's
stack and the bytes the fill writes (`MemAt`) all the way.
-/

namespace ProverAsm.Layout.TableFill.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Contract.Layout
open ProverX64V3Clmul.Witness.TableFill (code)

@[expose] public section

variable [Host] {k : Nat} {c : Call} (he : Entry c) (hk : c.kind = .set) (hS : O.fsz ≤ c.S)
  (hp : Placed code k)
include he hk hS hp

omit [Host] he hS hp in
theorem n_eq : c.n = 8 := by simp [Call.n, hk, ProverAsm.Model.Witness.Tables.TableKind.nCommittedColumns]

omit [Host] he hS hp in
theorem offsOk : OffsOk O c := ⟨by rw [n_eq hk]; rfl, by decide, by rw [hk]; rfl, by rw [hk]; rfl⟩

omit he hk hS in
/-- The stop calls' sites reach a stop. -/
theorem stop_sites : ∀ d ∈ stops, ∀ st : MachineState, st.pc = Host.addrOf (k + d) → 8 ≤ (rspOf st.data).toNat →
    Mapped st.data.dmem (rspOf st.data - 8#64) 8 → Eventually (step1 Host.exe) AtStop st :=
  fun d hd _ hpc h8 hmap => stop_site hp (List.all_eq_true.mp stops_ok d hd) hpc h8 hmap

/-- **From the head to the windows' checks' end**. -/
theorem toJ {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) head P g st) (hmem : MemAt c st.data) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cJ
      (fun g d => WinsP W.G c 8 none g ∧ MemAt c d) g' st') st := by
  have hn : W.n = c.n := (n_eq hk).symm
  have hG : W.G.Ok c.n := by rw [n_eq hk]; decide
  refine Eventually.bind (W.headStep he hS W_ok hn hG hp headWalk (stop_sites hp) (X := fun _ d => MemAt c d) hA
    fun _ d _ hfs => MemAt.step he hS hmem hfs) fun st1 h => ?_
  rcases h with h | ⟨ne, g1, h⟩
  · exact .done _ (.inl h)
  · exact W.chain he hS W_ok hn hG hp walks (stop_sites hp) (fun _ _ _ _ _ hfs hm => MemAt.step he hS hm hfs) 7 1 ne g1
      st1 rfl (by decide) (by decide) h

/-- **From the windows' checks' end to `__tls_get_addr`'s return**: ghost `63` the thread's block. -/
theorem toT {Sr : Nat} (hSr : Sr + O.fsz ≤ c.S) (htls : TlsGetAddrSpec c.rt Sr c.tb)
    (hplt : PltJmp "__tls_get_addr") {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cJ (fun g d => WinsP W.G c 8 none g ∧ MemAt c d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cT
      (AfterTls c Sr 63) g' st') st := by
  have hsh : HeadShape O cJ := ⟨rfl, rfl, rfl, fun q hq => by simp [cJ] at hq; exact .inl hq⟩
  have hTsh : HeadShape O cT := ⟨rfl, rfl, rfl, fun q hq => by
    simp only [cT, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq⟩
  refine hA.walk hp wJ ⟨trivial, show (Host.addrOf (k + 266)).toBitVec = _ from rfl, trivial⟩ ⟨fun st1 hl => ?_, fun st1 hl => ?_, trivial⟩
  · obtain ⟨hm, -, hpc⟩ := hl
    exact (fill_stop (W := W) hA rfl (by decide) hm wJ_0 (stop_sites hp 571 (by decide)) hpc).mono fun _ h => .inl h
  · obtain ⟨hm, -, hpc⟩ := hl
    refine (tls_call he hS (offsOk hk) hSr htls hplt hA hsh hTsh rfl hA.p.2 hm hpc wJ_1regs.1 wJ_1regs.2
      (fun q hq => (show ∀ q ∈ σJ, 26 ≤ q.1 by decide) q hq) (by decide)
      (fun q hq => by simp only [frF, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq)
      wJ_1 wJ_1cov fun _ σ' hpost hlive hdf hmem h63 => ⟨_, σ', hmem, hpost, hlive, hdf, h63⟩).mono fun _ h => .inr ⟨_, h⟩

end

end ProverAsm.Layout.TableFill.Set
