module

public import X86.Pilot.NC10RowHead
public import X86.Pilot.NC10RowTab
public import X86.Pilot.NC10RowHeadWalks
public import X86.Pilot.NC10RowCnt

/-!
# `New_call_10`'s row: the trace row's head, its reads (`w129`)

The table, `row_len` (twice, from the switch tables), `trace.rows[table]`, its slice's bounds, `r[0]` (`pc`) and
`r[1]` (`fp`) against `gpow`'s length, `g(pc)`; to 157 (`At157`).
-/

namespace X86.Pilot.NC10RowTrace

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_f142c997 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowWalks X86.Pilot.NC10RowCall X86.Pilot.NC10RowHead
open X86.Pilot.NC10RowTab X86.Pilot.NC10RowHeadWalks X86.Pilot.NC10RowLoopWalks
open X86.Pilot.NC10RowCnt X86.Pilot.NC10Stage2Kit

@[expose] public section

/-- Apart, from the places as numbers. -/
theorem ap_num {x y : BitVec 64} {w w' X Y : Nat} (hx : x.toNat = X) (hy : y.toNat = Y)
    (h : X + w ≤ Y ∨ Y + w' ≤ X) : Apart x w y w' := by
  unfold Apart
  rw [hx, hy]
  exact h

variable [AllocModel] [XHostV]

/-- **At 157**: past the reads of the row's head, `g(pc)` in R10. -/
structure At157 (k : Nat) (cv : Cv) (m : MachineData) (t j : Nat) (c p : BitVec 64) (i : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 157)
  fix : Fix cv m t j c p i st
  lt : rowOf t j i < nRows m
  rax : reg st.data .rax = BitVec.ofNat 64 (fpOf m (rowOf t j i))
  rcx : reg st.data .rcx = BitVec.ofNat 64 (tabOf m)
  rdi : reg st.data .rdi = BitVec.ofNat 64 (pcOf m (rowOf t j i))
  rsi : reg st.data .rsi = BitVec.ofNat 64 (rl m)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (rl m)
  r8 : reg st.data .r8 = BitVec.ofNat 64 (gpowN m)
  r9 : reg st.data .r9 = gpowP m
  r10 : reg st.data .r10 = g m (pcOf m (rowOf t j i))
  r11 : reg st.data .r11 = rowsP m
  r12 : reg st.data .r12 = BitVec.ofNat 64 (sl m t j - i)
  r13 : reg st.data .r13 = vP m p i
  r14 : reg st.data .r14 = BitVec.ofNat 64 (widthOf m)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (rowOf t j i)
  cf : CallFrame m (G m) (wsW m t c p j i ++ [(40, BitVec.ofNat 64 (sl m t j - i))]) st.data

/-- The reads' environment. -/
abbrev E129 (d m : MachineData) (R : Nat) : Env :=
  Env.ofMachine d [(G m, 392), (cw m 24, 1), (cw m 16, 32), (swA "" + BitVec.ofNat 64 (tabOf m), 1), (rowsE m, 24),
    (swA ".803" + BitVec.ofNat 64 (tabOf m), 1), (rowsP m + BitVec.ofNat 64 (4 * (rl m * R)), 8),
    (gpowP m + BitVec.ofNat 64 (8 * pcOf m R), 8)] (fun _ => 0) 0

/-- The first slots' environment: `g(fp)`, the slots, the `opEnd` table's entry, `self`. -/
abbrev E157 (d m : MachineData) (p : BitVec 64) (i R : Nat) : Env :=
  Env.ofMachine d [(G m, 392), (gpowP m + BitVec.ofNat 64 (8 * fpOf m R), 8), (vP m p i, 16),
    (swA ".804" + BitVec.ofNat 64 (tabOf m), 1), (cw m 16, 40)] (fun _ => 0) 0

end

end X86.Pilot.NC10RowTrace
