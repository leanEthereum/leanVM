module

public import ProverAsm.Layout.X64.Build.S4Bufs
public import ProverAsm.Layout.X64.Build.S2Post
public import ProverAsm.Model.Witness.Columns.WinsH

/-!
# S4's buffers linked to `build`'s model, and `g_powers`' buffer

What the segments before S4 (S1 to D3) give at S4's start `c4` besides `PD4`:

- `Link4 a M`: S4's model buffers `M` are `Columns.build`'s up to `place`: `split_stack`'s on `bufs0` (S2 and D2,
  `WinsS3`), the windows redirected to the `KECCAK` words' buffers (`virtualWindows`) and to `q_keccak`'s spare slots
  (`spareWindows`), the committed states placed (`place`, `write_committed`), the tables' columns `a.fill`;
- `GPowAt a g d`: `g_powers`' buffer (ghost 22, its length ghost 26) holds `gPowers a.run.span`;
- `HdrAt a M g d`: the buffers' headers `S2Bufs` states;
- `WinsH a M`: each table's windows empty or of its height `2^{taus[t]}` (`TableFillPre`'s), from `Link4` and
  `BuildPre`'s `TableVars` (`winsH_of_link4`); `X4` is these three and the log-sizes;
- `TabKeep m0 d`: `TABLES` as at the start when it was built then.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Columns (Win committedLen splitStack virtualWindows spareWindows place gPowers)
open LeanVM.Protocol.Verifier (qkeccak qkeccakSlots keccakOutputWords keccakInputWords)

@[expose] public section

/-- **S4's model buffers are `build`'s** up to `place`, the tables' columns `a.fill`. -/
def Link4 (a : BuildArgs) (M : Model4) : Prop :=
  M.fill = a.fill ∧ ∃ qLen b wins, committedLen a.stackLayout.mu a.stackLayout.nLanes = some qLen ∧
    splitStack (bufs0 qLen (stepsOf a)) a.stackLayout.placements = some (b, wins) ∧
    let vw := virtualWindows wins (stepsOf a)
    let qk := vw.getD qkeccak Win.empty
    qkeccakSlots * stepsOf a ≤ qk.len ∧
    M.wins = spareWindows (vw.set! qkeccak Win.empty) qk (stepsOf a) ∧
    place b ⟨qk.buf, qk.off, qkeccakSlots * stepsOf a⟩ a.run.blocks a.run.keccakRows = some M.b

/-- **`g_powers`' buffer** (ghost 22, ghost 26 its length) holds `gPowers a.run.span`. -/
def GPowAt (a : BuildArgs) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g 26).toNat = a.run.span ∧ KsAt d.dmem (g 22) (gPowers a.run.span).toList

/-- **The buffers' headers** as `S2Bufs` states them: `q`'s buffer at ghost 67, its length (ghost 68) the model's, the
output and input words' `Vec`s (at ghosts 98 and 99) pointing at the model's buffers, `2^{taus[KECCAK]}` slots each. -/
def HdrAt (a : BuildArgs) (M : Model4) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  M.ba.q = g 67 ∧ (g 68).toNat = M.b.q.size ∧
    (∀ w < keccakOutputWords, VecAt d.dmem (off (g 98) (24 * w)) (M.ba.words w) (stepsOf a)) ∧
    (∀ v < keccakInputWords, VecAt d.dmem (off (g 99) (24 * v)) (M.ba.inputs v) (stepsOf a))

section
variable [Kraken.Labels]

/-- **`TABLES` kept since the start** `m0`, when it was built then. -/
def TabKeep (m0 d : MachineData) : Prop :=
  ProverAsm.Statement.Build.X64.TablesBuilt m0.dmem → ∀ i < 56,
    d.dmem.get? (addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel + BitVec.ofNat 64 i) =
      m0.dmem.get? (addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel + BitVec.ofNat 64 i)

end

/-- **Each table's windows are empty or of its height** `2^{taus[t]}`, what `TableFillPre` asks of a fill's windows. -/
def WinsH (a : BuildArgs) (M : Model4) : Prop :=
  ∀ t < 6, ∀ i < LeanVM.Protocol.Verifier.tableWidths.getD t 0,
    (ProverAsm.Model.Witness.Columns.tableWin M.wins t i).len = 0 ∨
      (ProverAsm.Model.Witness.Columns.tableWin M.wins t i).len = 2 ^ a.layout.taus.toList.getD t 0

/-- **`build`'s windows are empty or of their tables' heights** when each placed column of a table is over its
height (`TableVars`, `BuildPre`'s). -/
theorem winsH_of_link4 {a : BuildArgs} {M : Model4} (hT : TableVars a.layout) (hL : Link4 a M) : WinsH a M := by
  obtain ⟨-, qLen, b, wins, -, hs, -, hw, -⟩ := hL
  intro t ht i hi
  rw [hw]
  exact ProverAsm.Model.Witness.Columns.splitStack_hwins (pl := a.layout.placements) hT hs rfl t ht i hi

/-- **The ghosts the tables' fill calls read** at S4's start, with `ins` the `KECCAK` fill's input lanes
(`keccakInputsOf`): their count `50 · steps` (ghost 62 the shift), the program's instruction count (ghost 21), each
table's height's shift (`44 + t`), `g_powers`' buffer none of the model's buffers, and the input lanes at ghost 204: the
slots `o` to `o + |ins|` of a model buffer `buf` that hold `ins` and that no nonempty window of `M.wins` covers. -/
def Kin4 (a : BuildArgs) (M : Model4) (g : Nat → BitVec 64) : Prop :=
  (BinOp.apply .shl .W64 (BitVec.ofNat 64 50) (g 62)).toNat = (keccakInputsOf a.blocks (stepsOf a)).size ∧
    (g 21).toNat = a.prog.size ∧
    (∀ t < 6, (BinOp.apply .shl .W64 1#64 (g (44 + t))).toNat = 2 ^ a.layout.taus.toList.getD t 0) ∧
    (g 22, 8 * (g 26).toNat) ∉ M.ba.blocks M.b ∧
    ∃ buf o, g 204 = M.ba.at buf + BitVec.ofNat 64 (8 * o) ∧
      (∀ j (hj : j < (keccakInputsOf a.blocks (stepsOf a)).size),
        M.b.get buf (o + j) = some (keccakInputsOf a.blocks (stepsOf a))[j]) ∧
      ∀ c (hc : c < M.wins.size), M.wins[c].len ≠ 0 → M.wins[c].buf = buf →
        M.wins[c].off + M.wins[c].len ≤ o ∨ o + (keccakInputsOf a.blocks (stepsOf a)).size ≤ M.wins[c].off

/-- `Kin4` reads ghosts below 215. -/
theorem Kin4.congr {a : BuildArgs} {M : Model4} {g g' : Nat → BitVec 64} (he : ∀ j < 215, g' j = g j)
    (h : Kin4 a M g) : Kin4 a M g' := by
  obtain ⟨h62, h21, h44, h22, buf, o, h204, hs⟩ := h
  refine ⟨by rw [he 62 (by omega)]; exact h62, by rw [he 21 (by omega)]; exact h21,
    fun t ht => by rw [he (44 + t) (by omega)]; exact h44 t ht,
    by rw [he 22 (by omega), he 26 (by omega)]; exact h22, buf, o, by rw [he 204 (by omega)]; exact h204, hs⟩

/-- **What S4's start holds besides `PD4`**: `g_powers`' buffer (`GPowAt`), the buffers' headers (`HdrAt`), the
memory's log-size (ghost 69, `2144(%rsp)`), the `KECCAK` reduction's steps' log (ghost 214, `296(%rsp)`), the
tables' windows empty or of their heights (`WinsH`) and the ghosts the tables' fill calls read (`Kin4`). -/
def X4 (a : BuildArgs) (M : Model4) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GPowAt a g d ∧ HdrAt a M g d ∧ (g 69).toNat = a.mem.len.log2 ∧
    (g 214).toNat = ProverAsm.Model.Witness.Columns.nStepsLog a.run.keccakRows ∧ WinsH a M ∧ Kin4 a M g

end

end ProverAsm.Layout.X64.Build
