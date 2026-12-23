module

public import ProverAsm.Layout.TableFill.Set.Steps
public import ProverAsm.Layout.TableFill.End

/-!
# `SetTable::fill`'s contract, from its dispatch's

`toHead`: the prologue's walk takes the entry to the head. Then `toJ` and `toT` (`Set.Steps`) to `__tls_get_addr`'s
return, the dispatch (`FillDisp`, a hypothesis until lane B's kit fits `SET`'s site) to its end (`cD`), and the
return (`fill_exit`). `set_spec`: `TableFillSpec`'s clause for `SET`.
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
    (hplt : PltJmp "__tls_get_addr") (hd : FillDisp k O cT cD c (AfterTls c Sr 63)) :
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

/-- **`SetTable::fill`'s contract** (`TableFillSpec`'s clause for `SET`), under `__tls_get_addr`'s contract with `Sr`
bytes of stack and its dispatch's (`FillDisp`). -/
theorem set_spec (hp : Placed code k) {rt : Runtime} {S Sr : Nat} (hSr : Sr + O.fsz ≤ S) {cell tb : BitVec 64}
    (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hd : ∀ c : Call, Entry c → c.rt = rt → c.S = S → c.tb = tb → c.kind = .set → FillDisp k O cT cD c (AfterTls c Sr 63))
    (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (a : FillArgs) :
    SpecOrStop (Kraken.label! setVtable.fill) (TableFillPre rt S σ T pool wp cell tb sc .set a)
      (TableFillPost rt S σ T pool wp cell tb sc .set a) := by
  intro m hpre
  have hl : Kraken.label! setVtable.fill = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  let c : Call := ⟨rt, S, σ, T, pool, wp, cell, tb, sc, .set, a, m⟩
  have he : Entry c := Entry.of_pre hpre
  exact run he rfl (show O.fsz ≤ S by omega) hp hSr htls hplt (hd c he rfl rfl rfl rfl)

end

end ProverAsm.Layout.TableFill.Set
