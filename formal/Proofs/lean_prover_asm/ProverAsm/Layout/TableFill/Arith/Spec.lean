module

public import ProverAsm.Layout.TableFill.Arith.StepsT
public import ProverAsm.Layout.TableFill.Arith.StepsF

/-!
# `Arith::fill`'s contract

`arith_spec`: `TableFillSpec`'s clause for `XOR` (`is_xor` set) and `MUL`, both `Arith::fill`, by `runT` and `runF`.
The fill reads `is_xor` after it probes its stack: the byte at RDI is one the fill reads (`Entry.selfReads`), so off
the stack and the runtime's (`self_off`).
-/

namespace ProverAsm.Layout.TableFill.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Contract.Layout
open ProverX64V3Clmul.Witness.TableFill5 (code)

@[expose] public section

/-- **`Arith`'s receiver byte is off the stack and the runtime's**: the fill reads it. -/
theorem self_off [Kraken.Labels] {c : Call} (he : Entry c) {x : Bool} (hk : c.kind = .arith x) :
    Off c (reg c.m0 .rdi) :=
  have h := he.readsOff _ (he.selfReads x hk)
  ⟨h.1, h.2.1⟩

variable [Host] {k : Nat}

/-- **`Arith::fill`'s contract** (`TableFillSpec`'s clause for `XOR` and `MUL`), under `memcpy`'s and
`__tls_get_addr`'s contracts with `Sr` bytes of stack and its dispatch's (`FillDisp`). -/
theorem arith_spec (hp : Placed code k) {rt : Runtime} {S Sr : Nat} (hSr : Sr + 8176 ≤ S) {cell tb : BitVec 64}
    (hmc : MemcpySpec Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hd : ∀ x, ∀ c : Call, Entry c → c.rt = rt → c.S = S → c.tb = tb → c.kind = .arith x →
      FillDisp k (O x) (cT x) (cD x) c (AfterTls c Sr 63))
    (x : Bool) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : ProverAsm.Statement.Commit.X64.Scratches)
    (a : FillArgs) :
    SpecOrStop (Kraken.label! ProverAsm.Statement.Build.X64.arithVtable.fill)
      (TableFillPre rt S σ T pool wp cell tb sc (.arith x) a)
      (TableFillPost rt S σ T pool wp cell tb sc (.arith x) a) := by
  intro m hpre
  have hl : Kraken.label! ProverAsm.Statement.Build.X64.arithVtable.fill = Host.addrOf (k + 0) :=
    hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  let c : Call := ⟨rt, S, σ, T, pool, wp, cell, tb, sc, .arith x, a, m⟩
  have he : Entry c := Entry.of_pre hpre
  have hfs : (O x).fsz = 8176 := by cases x <;> rfl
  cases x
  · exact runF he rfl (by rw [hfs]; show 8176 ≤ S; omega) hp (by rw [hfs]; show Sr + 8176 ≤ S; omega) hmc htls
      hplt (self_off he rfl) (hd false c he rfl rfl rfl rfl)
  · exact runT he rfl (by rw [hfs]; show 8176 ≤ S; omega) hp (by rw [hfs]; show Sr + 8176 ≤ S; omega) hmc htls
      hplt (self_off he rfl) (hd true c he rfl rfl rfl rfl)

end

end ProverAsm.Layout.TableFill.Arith
