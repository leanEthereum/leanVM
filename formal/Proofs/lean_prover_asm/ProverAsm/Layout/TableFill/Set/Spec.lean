module

public import ProverAsm.Layout.TableFill.Set.Head
public import ProverAsm.Layout.TableFill.End

/-!
# `SetTable::fill`'s contract, from its dispatch's

`toHead`: the prologue's walk takes the entry to the head. Then `toJ` and `toT` (`Set.Steps`) to `__tls_get_addr`'s
return, the dispatch (`FillDisp`, `setDisp`: lane B's kit at `SET`'s site, `fillDisp_of setD setI`) to its end (`cD`),
and the return (`fill_exit`). `set_spec`: `TableFillSpec`'s clause for `SET`.
-/

namespace ProverAsm.Layout.TableFill.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverX64V3Clmul.Witness.TableFill (code)

@[expose] public section

variable [Host] {k : Nat}

section
variable {c : Call} (he : Entry c) (hk : c.kind = .set) (hS : O.fsz ≤ c.S) (hp : Placed code k)
include he hk hS hp

/-- **The prologue**: from the entry to the head, memory since the entry `MemAt`. -/
theorem toHead : Eventually (step1 Host.exe) (fun st => ∃ g, At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) head
    (fun _ d => MemAt c d) g st) ⟨c.m0, Host.addrOf k⟩ := by
  have hO := offsOk hk
  have hA := entry_at (k := k) he hS hO.n hO.pos (os := slots) (by decide) (H := fun _ _ => False)
    (P := fun _ d => MemAt c d) (MemAt.entry he)
  refine hA.walk hp wE ⟨trivial, trivial⟩ ⟨fun st1 hl => .done _ ⟨_, head_at he hS hO.n hO.pos hO.pad
    hO.rows hA hl.1 hl.2.2 (ex := [(50, .load 0 16 8), (51, .load 0 8 8), (52, .load 0 88 8)]) (by decide) wE_0
    wE_cov fun hfs => MemAt.step he hS (MemAt.entry he) hfs⟩, trivial⟩

/-- **The fill's run**, under `__tls_get_addr`'s contract and the dispatch's: a stop or the return with
`TableFillPost`. -/
theorem run {Sr : Nat} (hSr : Sr + O.fsz ≤ c.S) (htls : TlsGetAddrSpec c.rt Sr c.tb)
    (hplt : PltJmp "__tls_get_addr") (hd : FillDisp k O cT cD c (TP c Sr)) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
      TableFillPost c.rt c.S c.σ c.T c.pool c.wp c.cell c.tb c.sc c.kind c.a c.m0 st.data) ∨ AtStop st)
      ⟨c.m0, Host.addrOf k⟩ := by
  refine (toHead he hk hS hp).bind fun st1 ⟨_, h1⟩ => ?_
  refine (toJ he hk hS hp h1 h1.p).bind fun st2 h2 => ?_
  rcases h2 with h2 | ⟨_, h2⟩
  · exact .done _ (.inr h2)
  refine (toT he hk hS hp hSr htls hplt h2).bind fun st3 h3 => ?_
  rcases h3 with h3 | ⟨_, h3⟩
  · exact .done _ (.inr h3)
  refine (hd _ _ h3).bind fun st4 h4 => ?_
  rcases h4 with h4 | ⟨_, h4⟩
  · exact .done _ (.inr h4)
  exact h4.walk hp wD ⟨trivial, trivial⟩ ⟨fun st5 hl => .done _ (.inl (fill_exit h4 hl.1 hl.2.2 wD_exit)),
    trivial⟩

end

/-- **`SET`'s dispatch**, lane B's kit at its site (`fillDisp_of setD setI`, the head's facts `fillHead`), under
`drain`'s contract on a fill's job (`Sj` bytes of stack), the trampolines' and the futex wake's (`Sw`). -/
theorem setDisp {k : Nat} (hp : Placed code k) {c : Call} (he : Entry c) (hk : c.kind = .set) {Sr Sj Sw : Nat}
    (hSj : Sj + drainFrame + 8 ≤ c.S - O.fsz) (hSw : Sw + 8 ≤ c.S - O.fsz)
    (htb : c.sc.tbs 0 = c.tb) (hdrain : FillDrainSpec c.rt Sj c.sc.off c.cell) (hjob : FillJobSpec c.rt Sj c.sc.off c.cell)
    (hwake : FutexWakeSpec Sw) : FillDisp k O cT cD c (TP c Sr) := by
  have hS : O.fsz ≤ c.S := by have : O.fsz = 2352 := rfl; omega
  have hO : FrameNums O c := ⟨by decide, by decide, by omega⟩
  exact fillDisp_of setD setI hp he hO rfl (by decide) htb
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by rw [hk]; rfl) (v := setVtable)
    (by rw [hk]; simp [tableKinds, tableVtables, ProverAsm.Model.Witness.Tables.tables]) (by decide)
    ⟨rfl, rfl, rfl, fun q hq => by simp only [cT, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq⟩
    (by decide) (fun w hw => memW (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hw))))
    (res := 63) (fun _ _ h => h.1) hSj hSw hdrain hjob hwake fun _ _ hA => fillHead he hk hS hO hA

/-- **`SetTable::fill`'s contract** (`TableFillSpec`'s clause for `SET`), under `__tls_get_addr`'s contract with `Sr`
bytes of stack, `drain`'s on a fill's job and the trampolines' with `Sj`, and the futex wake's with `Sw`. -/
theorem set_spec (hp : Placed code k) {rt : Runtime} {S Sr Sj Sw : Nat} (hSr : Sr + O.fsz ≤ S)
    (hSj : Sj + drainFrame + 8 ≤ S - O.fsz) (hSw : Sw + 8 ≤ S - O.fsz) {cell tb : BitVec 64}
    {off : Nat} (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") (hdrain : FillDrainSpec rt Sj off cell)
    (hjob : FillJobSpec rt Sj off cell) (hwake : FutexWakeSpec Sw)
    (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (a : FillArgs) (htb : sc.tbs 0 = tb)
    (hoff : sc.off = off) :
    SpecOrStop (Kraken.label! setVtable.fill) (TableFillPre rt S σ T pool wp cell tb sc .set a)
      (TableFillPost rt S σ T pool wp cell tb sc .set a) := by
  intro m hpre
  have hl : Kraken.label! setVtable.fill = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  let c : Call := ⟨rt, S, σ, T, pool, wp, cell, tb, sc, .set, a, m⟩
  have he : Entry c := Entry.of_pre hpre
  subst hoff
  exact run he rfl (show O.fsz ≤ S by omega) hp hSr htls hplt (setDisp hp he rfl hSj hSw htb hdrain hjob hwake)

end

end ProverAsm.Layout.TableFill.Set
