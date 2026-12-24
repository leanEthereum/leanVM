module

public import ProverAsm.Layout.TableFill.Arith.StepsT
public import ProverAsm.Layout.TableFill.Arith.StepsF
public import ProverAsm.Layout.TableFill.Arith.Disp
public import ProverAsm.Layout.TableFill.Deref.Head

/-!
# `Arith::fill`'s contract

`arith_spec`: `TableFillSpec`'s clause for `XOR` (`is_xor` set) and `MUL`, both `Arith::fill`, by `runT` and `runF`,
and the dispatch (`arithDisp`: lane B's kit at `arithK`, `fillDisp_of arithD arithI`, the head's facts by `DEREF`'s
`Deref.headCols`, `fillHead`).
The fill reads `is_xor` after it probes its stack: the byte at RDI is one the fill reads (`Entry.selfReads`), so off
the stack and the runtime's (`self_off`).
-/

namespace ProverAsm.Layout.TableFill.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout ProverX64V3Clmul.DispKit
open ProverAsm.Model.Witness.Tables (runRows)
open ProverX64V3Clmul.Witness.TableFill5 (code)

@[expose] public section

/-- **`Arith`'s receiver byte is off the stack and the runtime's**: the fill reads it. -/
theorem self_off [Kraken.Labels] {c : Call} (he : Entry c) {x : Bool} (hk : c.kind = .arith x) :
    Off c (reg c.m0 .rdi) :=
  have h := he.readsOff _ (he.selfReads x hk)
  ⟨h.1, h.2.1⟩

theorem arithK_like : Deref.DerefLike arithK := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

section
variable [Host] {k : Nat} {c : Call} (he : Entry c) {x : Bool} (hk : c.kind = .arith x)
include he hk

/-- **`FillHead` and the kit's head at `cT x`**, from `cT x`'s words and `TP` (`DEREF`'s, `Deref.headCols`). -/
theorem fillHead (hS : (O x).fsz ≤ c.S) (hO : FrameNums (O x) c) {Sr : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 (O x).fsz (Out (O x) c) (fun _ _ => False) (cT x) (Deref.TP c Sr) g st) :
    ∃ y, FillHead (O x) arithK c y st.data ∧ y.data = arithK.e (kctx (O x) c 0) ∧
      (c.a.height + runRows - 1) / runRows < 2 ^ 64 ∧
      ∀ w0 σc, HeadInv arithK (kctx (O x) c w0) σc c.sc.lines st.data →
        AtHeadK arithK k (kctx (O x) c w0) σc c.sc.lines ((c.a.height + runRows - 1) / runRows) st := by
  obtain ⟨hT, hW, ⟨h61, ta, hta, h62⟩, hpad, h64⟩ := hA.p
  exact Deref.headCols he hS hO (by cases x <;> rfl) (.inr ⟨x, hk⟩) arithK_like (B := cT x)
    ⟨rfl, rfl, rfl, fun q hq => by simp only [cT, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq⟩
    (by cases x <;> rfl) rfl
    rfl rfl rfl rfl rfl hA hT hW h61 hta h62 hpad h64

/-- **`Arith`'s dispatch**, lane B's kit at its site (`fillDisp_of arithD arithI`, the head's facts `fillHead`),
under `drain`'s contract on a fill's job (`Sj` bytes of stack), the trampolines' and the futex wake's (`Sw`). -/
theorem arithDisp (hp : Placed code k) {Sr Sj Sw : Nat}
    (hSj : Sj + drainFrame + 8 ≤ c.S - (O x).fsz) (hSw : Sw + 8 ≤ c.S - (O x).fsz) (htb : c.sc.tbs 0 = c.tb)
    (hdrain : FillDrainSpec c.rt Sj c.sc.off c.cell) (hjob : FillJobSpec c.rt Sj c.sc.off c.cell)
    (hwake : FutexWakeSpec Sw) : FillDisp k (O x) (cT x) (cD x) c (Deref.TP c Sr) := by
  have hfs : (O x).fsz = 8176 := by cases x <;> rfl
  have hS : (O x).fsz ≤ c.S := by omega
  have hO : FrameNums (O x) c := ⟨by rw [hfs], by rw [hfs]; decide, by omega⟩
  exact fillDisp_of arithD arithI hp he hO (by rw [hfs]; rfl) (by rw [hfs]; decide) htb
    (List.mem_cons_self ..) (by rw [hk]; rfl) (v := arithVtable)
    (by rw [hk]; cases x <;> simp [tableKinds, tableVtables, ProverAsm.Model.Witness.Tables.tables]) (by decide)
    ⟨rfl, rfl, rfl, fun q hq => by simp only [cT, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq⟩
    (by cases x <;> decide) (fun w hw => by
      cases x <;> exact Deref.memW (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hw))))
    (res := 63) (fun _ _ h => h.1) hSj hSw hdrain hjob hwake fun _ _ hA => fillHead he hk hS hO hA

end

variable [Host] {k : Nat}

/-- **`Arith::fill`'s contract** (`TableFillSpec`'s clause for `XOR` and `MUL`), under `memcpy`'s and
`__tls_get_addr`'s contracts with `Sr` bytes of stack, `drain`'s on a fill's job and the trampolines' with `Sj`, and
the futex wake's with `Sw`. -/
theorem arith_spec (hp : Placed code k) {rt : Runtime} {S Sr Sj Sw : Nat} (hSr : Sr + 8176 ≤ S)
    (hSj : Sj + drainFrame + 8 ≤ S - 8176) (hSw : Sw + 8 ≤ S - 8176) {cell tb : BitVec 64} {off : Nat}
    (hmc : MemcpySpec Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hdrain : FillDrainSpec rt Sj off cell) (hjob : FillJobSpec rt Sj off cell) (hwake : FutexWakeSpec Sw)
    (x : Bool) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (a : FillArgs) (htb : sc.tbs 0 = tb)
    (hoff : sc.off = off) :
    SpecOrStop (Kraken.label! arithVtable.fill) (TableFillPre rt S σ T pool wp cell tb sc (.arith x) a)
      (TableFillPost rt S σ T pool wp cell tb sc (.arith x) a) := by
  intro m hpre
  have hl : Kraken.label! arithVtable.fill = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  let c : Call := ⟨rt, S, σ, T, pool, wp, cell, tb, sc, .arith x, a, m⟩
  have he : Entry c := Entry.of_pre hpre
  subst hoff
  have hfs : (O x).fsz = 8176 := by cases x <;> rfl
  have hd := arithDisp (Sr := Sr) he rfl hp (by rw [hfs]; exact hSj) (by rw [hfs]; exact hSw) htb hdrain hjob hwake
  cases x
  · exact runF he rfl (by rw [hfs]; show 8176 ≤ S; omega) hp (by rw [hfs]; show Sr + 8176 ≤ S; omega) hmc htls
      hplt (self_off he rfl) hd
  · exact runT he rfl (by rw [hfs]; show 8176 ≤ S; omega) hp (by rw [hfs]; show Sr + 8176 ≤ S; omega) hmc htls
      hplt (self_off he rfl) hd

end

end ProverAsm.Layout.TableFill.Arith
