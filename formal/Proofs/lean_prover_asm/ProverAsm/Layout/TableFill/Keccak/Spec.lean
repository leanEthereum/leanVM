module

public import ProverAsm.Layout.TableFill.Keccak.Steps
public import ProverAsm.Layout.TableFill.Keccak.Turns
public import ProverAsm.Layout.TableFill.End

/-!
# `KeccakTable::fill`'s contract, from its dispatch's

`run`: the prologue (`toHead`), the windows' checks (`toK`, `kChain`), the array's copy (`toM1`), the padding block
(`toP0`, `pChain`), its copy (`toM2`), `__tls_get_addr` (`toT`), then the dispatch (`KDisp`, a hypothesis until the
dispatch kit's bridge lands) and the return (`fill_exit`). `keccak_spec`: `TableFillSpec`'s clause for `KECCAK`.
-/

namespace ProverAsm.Layout.TableFill.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Contract.Layout
open ProverX64V3Clmul.Witness.TableFill4 (code)

@[expose] public section

variable [Host] {k : Nat}

/-- **`KECCAK`'s dispatch**, its code at `k`: from `__tls_get_addr`'s return (`cT`, `AfterTls` and the job's frame
words `KX`) to a stop or the dispatch's end (`cD`) with `DoneP`. -/
def KDisp (k : Nat) (c : Call) (Sr : Nat) : Prop :=
  ∀ g st, At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cT (fun g d => AfterTls c Sr 63 g d ∧ KX c g d) g st →
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k c.m0 O.fsz (Out O c) (fun _ _ => True) cD (DoneP c) g' st') st

section
variable {c : Call} (he : Entry c) (hk : c.kind = .keccak) (hS : O.fsz ≤ c.S) (hp : Placed code k)
include he hk hS hp

/-- **The fill's run**, under `memcpy`'s and `__tls_get_addr`'s contracts and the dispatch's: a stop or the return
with `TableFillPost`. -/
theorem run {Sr : Nat} (hSr : Sr + O.fsz ≤ c.S) (hmc : MemcpySpec Sr) (htls : TlsGetAddrSpec c.rt Sr c.tb)
    (hplt : PltJmp "__tls_get_addr") (hd : KDisp k c Sr) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
      TableFillPost c.rt c.S c.σ c.T c.pool c.wp c.cell c.tb c.sc c.kind c.a c.m0 st.data) ∨ AtStop st)
      ⟨c.m0, Host.addrOf k⟩ := by
  refine (toHead he hk hS hp).bind fun st1 ⟨_, h1⟩ => ?_
  refine (toK he hk hS hp h1).bind fun st2 h2 => ?_
  rcases h2 with h2 | ⟨_, h2⟩
  · exact .done _ (.inr h2)
  refine (kChain he hk hS hp kOk_all 136 0 rfl _ _ h2).bind fun st3 h3 => ?_
  rcases h3 with h3 | ⟨_, h3⟩
  · exact .done _ (.inr h3)
  refine (toM1 he hk hS hp hSr hmc h3).bind fun st4 h4 => ?_
  rcases h4 with h4 | ⟨_, h4⟩
  · exact .done _ (.inr h4)
  refine (toP0 he hk hS hp h4).bind fun st5 ⟨_, h5⟩ => ?_
  refine (pChain he hk hS hp pOk_all 136 0 rfl _ _ h5).bind fun st6 h6 => ?_
  rcases h6 with h6 | ⟨_, h6⟩
  · exact .done _ (.inr h6)
  refine (toM2 he hk hS hp hSr hmc h6).bind fun st7 h7 => ?_
  rcases h7 with h7 | ⟨_, h7⟩
  · exact .done _ (.inr h7)
  refine (toT he hk hS hp hSr htls hplt h7).bind fun st8 ⟨_, h8⟩ => ?_
  refine (hd _ _ h8).bind fun st9 h9 => ?_
  rcases h9 with h9 | ⟨_, h9⟩
  · exact .done _ (.inr h9)
  exact h9.walk hp wD ⟨trivial, trivial⟩ ⟨fun st10 hl => .done _ (.inl (fill_exit h9 hl.1 hl.2.2 wD_exit)),
    trivial⟩

end

/-- **`KeccakTable::fill`'s contract** (`TableFillSpec`'s clause for `KECCAK`), under `memcpy`'s and
`__tls_get_addr`'s contracts with `Sr` bytes of stack and its dispatch's (`KDisp`). -/
theorem keccak_spec (hp : Placed code k) {rt : Runtime} {S Sr : Nat} (hSr : Sr + O.fsz ≤ S) {cell tb : BitVec 64}
    (hmc : MemcpySpec Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hd : ∀ c : Call, Entry c → c.rt = rt → c.S = S → c.tb = tb → c.kind = .keccak → KDisp k c Sr)
    (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : ProverAsm.Statement.Commit.X64.Scratches) (a : FillArgs) :
    SpecOrStop (Kraken.label! ProverAsm.Statement.Build.X64.keccakVtable.fill)
      (TableFillPre rt S σ T pool wp cell tb sc .keccak a) (TableFillPost rt S σ T pool wp cell tb sc .keccak a) := by
  intro m hpre
  have hl : Kraken.label! ProverAsm.Statement.Build.X64.keccakVtable.fill = Host.addrOf (k + 0) :=
    hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  let c : Call := ⟨rt, S, σ, T, pool, wp, cell, tb, sc, .keccak, a, m⟩
  have he : Entry c := Entry.of_pre hpre
  exact run he rfl (show O.fsz ≤ S by omega) hp hSr hmc htls hplt (hd c he rfl rfl rfl rfl)

end

#guard_axioms keccak_spec

end ProverAsm.Layout.TableFill.Keccak
