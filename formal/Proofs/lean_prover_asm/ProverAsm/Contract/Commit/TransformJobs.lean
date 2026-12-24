module

public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.Order
public import ProverAsm.Runtime.Sites.Commit.Ntt
public import ProverAsm.Model.Ntt.Drivers.Transform

/-!
# The contracts of the jobs `transform` dispatches and of `source::replicate`

`AdditiveNttF64::transform` (pinned assembly lines 244801 to 247029) inlines four pool dispatches and
calls one function that dispatches. Two have proved contracts: `transpose_lane_major`'s task closure
(`Ntt.Transpose.TlmSpec`) and `replicate`'s task closure (`Ntt.Replicate.ReplSpec`). The others are
stated here as hypotheses of `transform_spec`, each on its own. Each is a proof obligation, not an
assumption of the end theorem: a machine proof of its closure (a `JobSpec` instance) or of `replicate`
must discharge it, as `tlm_spec` and `repl_spec` discharge `TlmSpec` and `ReplSpec`.

| contract | code | where `transform` reaches it |
| --- | --- | --- |
| `GatheredRunSpec` | `GatheredPass::run`'s task closure (`gatheredRunVtableLabel`'s trampoline) | its job at directive 659 (`drain`), its call at 728 (inline) |
| `DeepInPlaceSpec` | `DeepPass::in_place`'s `for_each_chunks_mut` closure (`deepInPlaceVtableLabel`'s) | its job at 1077, its call at 1155 |
| `HandOverSpec` | `hand_over`'s `for_each_chunks_mut` closure (`handOverVtableLabel`'s) | its job at 1286 (the inline path, 1356 to 1413, calls the sink itself) |
| `ReplicateFnSpec` | `ntt::source::replicate` | its call at 840 |

The three task closures are stated as the pool's `JobSpec` of their job: a claim `[lo, hi)` runs the
tasks `lo, …, hi - 1` of the model's site (`Runtime.Sites.Commit.Ntt`), its effect on the window's
words the tasks' (`loopEff`, `ownEff` of the site's owner) on the window read as the model's buffer
(`winBuf`), written back (`writeWin`). `loopEff` is the pool's (`Runtime.Order`), as every task
model's; `writeWin` is the one write of a window's words, by `writeBytes` (`Runtime.Bytes`): no
existing contract of `transform`'s callees writes a window as the model's buffer (`TlmSpec` and
`ReplSpec` state their words by `BytesAt`). Each job's environment is the words the assembly stores
before the publication, listed by offset:

- `GatheredPass::run` (directives 555 to 601): the environment at RDI, four words (the pass, the
  window, the table, the address of a word holding the window's words); the pass's 193 bytes
  (`gpassWords`, from `transform`'s frame offset `320`).
- `DeepPass::in_place` (directives 903 to 963, 1014 to 1019): the environment a word holding the
  address of two words, the closure's captures' address and the `chunks_mut` view (the window's
  words, the task's words, the window's words' count); the captures, ten addresses (`deepCaps`).
- `hand_over` (directives 1189 to 1228): the environment a word holding the address of two words,
  the sink's captures' address and the view; the captures' word the address of the sink, its
  vtable, and the addresses of `first_row` and `log_rows`.

`ReplicateFnSpec` is a function's contract, as `RowsSpec`: from `transform`'s call (RDI the window's
words, RSI their count, RDX the message or `0` for the window's own first replica, RCX the message's
words), the window's words `replicate` leaves (`ProverAsm.Model.Ntt.replicate`), memory changed only
there and in what code that dispatches may write (`DispatchPostAt`). `replicate` inlines the pool's
dispatch, so its entry states, as `MleEvalParPre`, `IN_TASK` clear, its `tls_index` and the job's
vtable as regions.
-/

@[expose] public section

namespace ProverAsm.Contract.Commit.TransformJobs

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64 ProverAsm.Model.Ntt

/-! ## The window as the model's buffer -/

/-- Word `l` of row `p` of a window whose words are at `w`, `numNtts` a row, from row `firstRow`. -/
def winAddr (w : BitVec 64) (numNtts firstRow p l : Nat) : BitVec 64 :=
  off w (8 * ((p - firstRow) * numNtts + l))

/-- The window's words in memory as the model's buffer, its rows global. -/
def winBuf (d : DataMem) (w : BitVec 64) (numNtts firstRow : Nat) : Buf :=
  fun p l ↦ K.ofLane (UInt64.ofNat (wordOf d (winAddr w numNtts firstRow p l) 8))

/-- Memory `d` with the window's `held` rows from `firstRow` set to the buffer `f`'s: byte `b` of the
window's words is byte `b % 8` of word `b / 8`, lane `b / 8 % numNtts` of row `firstRow + b / 8 / numNtts`. -/
def writeWin (d : DataMem) (w : BitVec 64) (numNtts firstRow held : Nat) (f : Buf) : DataMem :=
  writeBytes d w (fun b ↦ (f (firstRow + b / 8 / numNtts) (b / 8 % numNtts)).toBytes.getD (b % 8) 0)
    (8 * (held * numNtts))

/-- **The written window's words**: word `l` of row `firstRow + i` is the buffer's, as `BytesAt` (the
outputs of `TlmSpec` and `ReplSpec`), for a window that does not wrap around. -/
theorem bytesAt_writeWin {d : DataMem} {w : BitVec 64} {numNtts firstRow held : Nat} {f : Buf}
    (hnw : 8 * (held * numNtts) ≤ 2 ^ 64) {i l : Nat} (hi : i < held) (hl : l < numNtts) :
    BytesAt (writeWin d w numNtts firstRow held f) (winAddr w numNtts firstRow (firstRow + i) l)
      (f (firstRow + i) l).toBytes := by
  intro j hj
  have hj8 : j < 8 := by simpa [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes] using hj
  have hrow : (i + 1) * numNtts ≤ held * numNtts := Nat.mul_le_mul_right _ hi
  have hlt : 8 * (i * numNtts + l) + j < 8 * (held * numNtts) := by
    rw [Nat.succ_mul] at hrow; omega
  have hb : (winAddr w numNtts firstRow (firstRow + i) l + BitVec.ofNat 64 j - w).toNat =
      8 * (i * numNtts + l) + j := by
    unfold winAddr off
    rw [Nat.add_sub_cancel_left, BitVec.add_assoc, BitVec.add_comm w, BitVec.add_sub_cancel,
      ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold writeWin
  rw [get?_writeBytes _ _ _ _ _ hnw, hb, ite_eq_left hlt]
  have h8 : (8 * (i * numNtts + l) + j) / 8 = i * numNtts + l := by omega
  have hn : 0 < numNtts := by omega
  rw [h8, show (8 * (i * numNtts + l) + j) % 8 = j by omega, Nat.add_comm (i * numNtts) l,
    Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hl, Nat.zero_add, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

/-- The window's `held` rows of `numNtts` words at `w`, from `firstRow`. -/
def winRegion (w : BitVec 64) (numNtts held : Nat) : BitVec 64 × Nat := (w, 8 * (held * numNtts))

/-- The trampoline a vtable of `transformVtables` holds. -/
def vtEntry [Kraken.Labels] (v : Label) : Int64 := Kraken.label! ((transformVtables.lookup v).getD "")

/-- The words `ws` (offset, value) from `a`. -/
def WordsAt (d : DataMem) (a : BitVec 64) (ws : List (Nat × Nat)) : Prop :=
  ∀ w ∈ ws, UsizeAt d (off a w.1) w.2

/-! ## A claim that uses its worker's scratch -/

/-- A byte of worker `0`'s `SCRATCH` cell, at the dispatcher's block of thread-local storage `tb` (`@DTPOFF`
`off`). -/
abbrev ScratchCellByte (tb : BitVec 64) (off : Nat) (p : BitVec 64) : Prop :=
  InRange (scratchCell tb off) scratchCellBytes p

/-- Equal but on worker `0`'s `SCRATCH` cell. A claim that runs `with_scratch` writes the cell (the state byte
on the thread's first use, the borrow flag, and the lines' `Vec` when it regrows them), and the pool's frame
(`RtFrame`) does not cover the cell, which is none of the runtime's and none of the lines (`TlsScratch`). -/
def CellSame (tb : BitVec 64) (off : Nat) (d e : DataMem) : Prop := SameOutside d e (ScratchCellByte tb off)

/-- `CellSame`, then `base`: the `Same` of a job whose claims run `with_scratch` and whose effect is stated
up to `base`. -/
def SameAfterCell (tb : BitVec 64) (off : Nat) (base : DataMem → DataMem → Prop) (d e : DataMem) : Prop :=
  ∃ d', CellSame tb off d d' ∧ base d' e

/-! ## `GatheredPass::run` -/

/-- The kind of a gathered pass's source, and its tag (`Source`'s discriminant): the window's own
blocks (`0`), the window's first block (`1`), the lane-major message at `msg`, `len` words, `nLanes`
lanes (`3`). -/
inductive GSrc where
  | replicas
  | inPlace
  | lanes (msg : BitVec 64) (len nLanes : Nat)

/-- The source's tag. -/
def GSrc.tag : GSrc → Nat
  | .replicas => 0
  | .inPlace => 1
  | .lanes .. => 3

/-- Whether the pass stages a lane-major message. -/
def GSrc.staged : GSrc → Bool
  | .lanes .. => true
  | _ => false

/-- **A gathered pass in memory** (`GatheredPass::new`'s fields at `transform`'s frame offsets `320`
to `512`): the source's tag and, of a lane-major message, its words, length and lane count, the stage's
(its message, the step's log, `block_rows`, `num_ntts`); `layer`, `g`, `num_ntts`, the first block, the
blocks, `block_rows`, `step`, the group's row width, the residues a task takes (`batch`), the stage's and
the scratch's words, the drain's pieces, and whether it streams. -/
def gpassWords (gp : Gathered) (src : GSrc) (stream : Bool) : List (Nat × Nat) :=
  let width := if src.staged then 64 else gp.numNtts
  let batch := if src.staged then 8 else 1
  let usesStage := src.staged || src matches .inPlace
  let group := 2 ^ gp.g * width
  let nBlocks := gp.held / gp.B
  [(0, src.tag), (56, gp.logStep), (64, gp.B), (72, gp.numNtts), (80, gp.layer), (88, gp.g),
    (96, gp.numNtts), (104, gp.firstBlock), (112, gp.firstBlock), (120, gp.firstBlock + nBlocks),
    (128, gp.B), (136, gp.step), (144, width), (152, batch), (160, if usesStage then group else 0),
    (168, if !usesStage || 1 < nBlocks then group else 0),
    (176, if src.staged || stream then 8 else gp.numNtts),
    (184, if src.staged then gp.numNtts else if stream then 8 else gp.numNtts)] ++
  match src with
  | .lanes msg len nLanes => [(8, msg.toNat), (16, len), (24, nLanes), (32, msg.toNat), (40, len), (48, nLanes)]
  | _ => [(32, 0)]

/-- **A gathered pass's environment** at `env`: the pass at `pass` (`gpassWords`, the stream byte at
`192`), the window at `win` (`WindowAt`, its words at `w`), the table at `ntt`, the address `basep`
of a word holding `w`. -/
def GEnvAt (d : DataMem) (env pass win ntt basep w : BitVec 64) (gp : Gathered) (src : GSrc)
    (stream : Bool) : Prop :=
  UsizeAt d env pass.toNat ∧ UsizeAt d (off env 8) win.toNat ∧ UsizeAt d (off env 16) ntt.toNat ∧
    UsizeAt d (off env 24) basep.toNat ∧ UsizeAt d basep w.toNat ∧
    WordsAt d pass (gpassWords gp src stream) ∧ BytesAt d (off pass 192) [if stream then 1 else 0] ∧
    WindowAt d win w (gp.held * gp.numNtts) gp.numNtts gp.firstRow

/-- The model's source of a gathered pass, of the message `msg` (the lanes, `GSrc.lanes`). -/
def GSrc.model (src : GSrc) (msg : Array K) : Source :=
  match src with
  | .replicas => .replicas
  | .inPlace => .inPlace
  | .lanes _ _ nLanes => .lanes msg nLanes

/-- A gathered task's layers on the source's replicas (`gathered_deterministic`'s `G`). -/
def gatheredG (gp : Gathered) (src : Source) : Buf → Buf :=
  fun f ↦ layers (AdditiveNtt.standard gp.D).twiddle gp.D gp.layer gp.g (src.buf gp.B gp.firstRow gp.numNtts f)

/-- The owner of a row in a gathered pass of `batch` residues a task (`gatheredOwn`). -/
def gatheredOwnOf (gp : Gathered) (batch : Nat) : Nat → Option Nat :=
  gatheredOwn (gp.D - gp.layer) gp.logStep batch gp.firstBlock (gp.held / gp.B)

/-- A claim of a gathered pass: its tasks' rows (`ownEff`) set to the layers. -/
def gatheredEff (gp : Gathered) (src : Source) (batch : Nat) (w : BitVec 64) (c : Claim)
    (d : DataMem) : DataMem :=
  writeWin d w gp.numNtts gp.firstRow gp.held
    (loopEff (ownEff (gatheredOwnOf gp batch) (fun f p ↦ gatheredG gp src f p)) c (winBuf d w gp.numNtts gp.firstRow))

/-- **`GatheredPass::run`'s task closure**, on a pool of `T` threads, `S` bytes of stack, the workers'
scratches at `tbs` (`SCRATCH` at `@DTPOFF` `off`), the dispatcher's `WORKER_ID` at `cell`: for a pass
`gp` (`Gathered.Ok`, a table of `standard(D)` at `ntt`) from the source `src` (the lanes `lane` of the
message at `msg`), its job (the environment `env`, the vtable `gatheredRunVtableLabel`, `step / batch`
tasks) meets the pool's `JobSpec`, its claims handing out no block they keep but scratch lines
(`KeepsLiveJob`: a claim may regrow its worker's line, `with_scratch`): memory holds the environment, the
table, the message and `SCRATCH`'s `tls_index` (`Inv`), its claims read and write the window's words, the
environment, the pass, the table, the message and the `tls_index` (`J`), and a claim's effect is its tasks' layers
on the window (`gatheredEff`), up to worker `0`'s `SCRATCH` cell (`CellSame`: `with_scratch` writes the cell, its
state byte on the thread's first use and its lines' `Vec` when it regrows them), with no heap. Each claim calls
`__tls_get_addr` on `SCRATCH`'s `tls_index` (its offset `0`, `TlsIndexAt`; `@DTPOFF` `off`, `ScratchDtpoff`) and,
on the thread's first use, registers its destructor (`CxaThreadAtexitLinked`). A pass from the message's lanes (`src.staged`, the first pass when it reads the lanes)
takes whole 8-lane batches (`8 ∣ num_ntts`) and at least 8 rows a step (`3 ≤ log_step`, `gatheredPass_eq`'s
`hlanes`); every pass has `0 < num_ntts`, a step's words below `2^64`, and a streamed pass's
window 64-byte aligned, as `drain`'s `vmovntdq` stores need. `stream` is the pass's flag (its byte at `192`), the
value `Window::streams_lines` computes (`crates/prover/pcs/src/ntt/window.rs:65`: the window's `stream` byte,
`num_ntts % 8 = 0` and the words 64-byte aligned; stored by `GatheredPass::new`, `gathered.rs:104`), not the
window's own `stream` byte, which may be set over unaligned words.
(pinned assembly: the closure `_RNCNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt8gatheredNtB4_12GatheredPass3run0B8_`,
`transform`'s directives 555 to 659 and 722 to 728.) -/
def GatheredRunSpec [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) (tbs : Nat → BitVec 64) (off : Nat) :
    Prop :=
  ∀ T (gp : Gathered) (src : GSrc) (stream : Bool) (msg : Array K) (env pass win ntt basep w ev tb : BitVec 64),
    gp.Ok → 0 < gp.numNtts → (src.staged → 8 ∣ gp.numNtts ∧ 3 ≤ gp.logStep) → gp.step * gp.numNtts < 2 ^ 64 →
    (stream = true → 64 ∣ w.toNat) → ScratchDtpoff off → CxaThreadAtexitLinked →
    let batch := if src.staged then 8 else 1
    let job : Job := ⟨env, addrOf gatheredRunVtableLabel, gp.step / batch, vtEntry gatheredRunVtableLabel⟩
    let rs : List (BitVec 64 × Nat) :=
      [(env, 32), (pass, 193), (win, windowHdrBytes), (basep, 8), winRegion w gp.numNtts gp.held] ++
        nttRegions ntt ev tb gp.D ++ tableRegions transformTables ++ tlsIndexRegions [addrOf scratchTlsIndexLabel] ++
        (match src with | .lanes m len _ => [(m, 8 * len)] | _ => [])
    KeepsLiveJob rt S T tbs off job cell
      (fun d ↦ GEnvAt d env pass win ntt basep w gp src stream ∧ NttAt d ntt ev tb gp.D ∧
        (∀ t ∈ transformTables, BytesAt d (addrOf t.1) t.2) ∧ TlsIndexAt d (addrOf scratchTlsIndexLabel) ∧
        (match src with | .lanes m len _ => KsAt d m msg.toList ∧ msg.size = len | _ => True))
      (fun p ↦ InRegions rs p) (fun _ _ ↦ True) (gatheredEff gp (src.model msg) batch w) (CellSame (tbs 0) off)
      (fun _ ↦ [])

/-! ## A claim that calls the sink -/

/-- **The sink's calls compose** (one claim calling the sink on several blocks in a row), for its bytes `J`,
its heap `H` and the caller's bytes `Out`, off `J`, that its effect keeps:
- `refl`: `Same` is reflexive;
- `mapped`: `J` is mapped wherever `Inv` holds;
- `keep`: a call's effect keeps a byte of `Out` off the heap's blocks, and leaves it off them;
- `transfer`: `Inv`, the blocks not done, their fit and their `Pre` move from the calls' effects `e` to the
  memory `m` the calls leave (`SinkRel`), across bytes `G` off `J` and the heap;
- `step`: the next call, from memory with its `Pre`, composes (`SinkJob.Composes.step`).
What a call changes in memory itself is a fact of its run, not of the model: the sink's contract states it. -/
structure SinkSeq (j : SinkJob) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat))
    (Out : BitVec 64 → Prop) : Prop where
  refl : ∀ d, j.Same d d
  mapped : ∀ d p, j.Inv d → J p → (d.get? p).isSome
  keep : ∀ f xs d p, Out p → ¬ HeapAt H d p → (j.eff f xs d).get? p = d.get? p ∧ ¬ HeapAt H (j.eff f xs d) p
  transfer : ∀ (G : BitVec 64 → Prop) m e, (∀ p, G p → ¬ J p ∧ ¬ HeapAt H m p) → SinkRel j G m e →
    (j.Inv e → j.Inv m) ∧ (∀ f, ¬ j.Done e f → ¬ j.Done m f) ∧
      (∀ k f n, j.Fits k f n e → j.Fits k f n m) ∧ ∀ f xs, j.Pre f xs e → j.Pre f xs m
  step : ∀ (G F : BitVec 64 → Prop) f xs m e m', j.Pre f xs m →
    (∀ p, G p → ¬ J p ∧ ¬ HeapAt H m p) → (∀ p, F p → ¬ J p ∧ ¬ HeapAt H m' p) →
    SinkRel j G m e → SinkRel j F m' (j.eff f xs m) →
    SinkRel j (fun p ↦ (G p ∧ ¬ NewHeap H m m' p) ∨ F p) m' (j.eff f xs e)

/-- **A job that composes composes in a row**, its heap reading only `J` and its blocks (`HeapReads`), for
caller's bytes `Out` off `J` and off the bytes `Fresh` where the model places the blocks it allocates. -/
theorem SinkSeq.of_composes {j : SinkJob} {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}
    {Out : BitVec 64 → Prop} (hc : j.Composes J H) (hR : HeapReads J H) (hJ : ∀ p, Out p → ¬ J p)
    (hA : ∀ p, Out p → ¬ j.Fresh p) : SinkSeq j J H Out where
  refl := hc.refl
  mapped := hc.mapped
  keep f xs d p ho hh := by
    have hn : ¬ HeapAt H (j.eff f xs d) p := fun h' ↦ (hc.heap f xs d p h').elim hh (hA p ho)
    exact ⟨hc.writes f xs d p fun h' ↦ h'.elim (hJ p ho) hn, hn⟩
  transfer G m e hG := by
    rintro ⟨d, hd, hdm⟩
    -- `m` and `d` agree on `J` and `m`'s heap, so they have one heap, and agree on `J` and `d`'s heap
    have hmd : AgreeJH J H m d := fun p hp ↦ hdm p fun hg ↦ hp.elim (hG p hg).1 (hG p hg).2
    have hH : H m = H d := hR m d hmd
    have hdm' : AgreeJH J H d m := fun p hp ↦
      (hmd p (hp.imp id fun ⟨b, hb, hin⟩ ↦ ⟨b, by rw [hH]; exact hb, hin⟩)).symm
    have hed := hc.symm d e hd
    exact ⟨fun hi ↦ hc.inv d m hdm' (hc.invSame e d hed hi),
      fun f hn ↦ hc.notDone d m hdm' f (hc.notDoneSame e d hed f hn),
      fun k f n hf ↦ hc.fits d m hdm' k f n (hc.fitsSame e d hed k f n hf),
      fun f xs hp ↦ hc.pre d m hdm' f xs (hc.preSame e d hed f xs hp)⟩
  step := hc.step

/-- **The context of a claim that calls the sink** on several blocks in a row (`HandOverSpec`,
`DeepInPlaceSpec`), the sink `s` with `Ss` bytes of stack, its job `j`, bytes `J` and heap `H`, the claim's
regions `rs`, the caller's bytes `Out` that the sink's effect keeps: the sink meets its contract
(`SinkSpec`), its calls keep the next aligned block ready (`SinkJob.Steps`) and compose (`SinkSeq`), and the
claim's regions are none of the sink's bytes. -/
structure SinkCallCtx [Host] (rt : Runtime) (Ss : Nat) (s : Sink) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (rs : List (BitVec 64 × Nat)) (Out : BitVec 64 → Prop) : Prop where
  spec : SinkSpec rt Ss s j J H
  steps : j.Steps
  seq : SinkSeq j J H Out
  apart : ∀ p, InRegions rs p → ¬ J p

/-- **What a claim that calls the sink needs of memory** for the sink `s` and its job `j`, the heap `H`, the
claim's regions `rs`: the sink's `call` slot holds its entry, the sink's invariant, and no byte of the heap's
blocks in the regions. -/
def SinkInv [Kraken.Labels] (s : Sink) (j : SinkJob) (H : DataMem → List (BitVec 64 × Nat))
    (rs : List (BitVec 64 × Nat)) (d : DataMem) : Prop :=
  VtableSlotAt d s.vtable vtableCall s.entry ∧ j.Inv d ∧ ∀ b ∈ H d, ∀ i < b.2, ¬ InRegions rs (b.1 + BitVec.ofNat 64 i)

/-! ## `DeepPass::in_place` -/

/-- **`DeepPass::in_place`'s captures** at `cl`, ten words (`transform`'s directives 929 to 963), the
addresses `a0` to `a9` (`a3` the table `ntt`): the addresses of the window's first task, the plan's copy (of which
the closure reads only the defer byte at `80`), the task's words, the table, `log_d`, `num_ntts`, `deep_start`,
`outer`, the sink's two words, `log_task`. -/
def DeepCapsAt (d : DataMem) (cl ntt a0 a1 a2 a4 a5 a6 a7 a8 a9 : BitVec 64) (p : Plan) (lt firstRow : Nat)
    (sink : Option Sink) (defer : Bool) : Prop :=
    WordsAt d cl [(0, a0.toNat), (8, a1.toNat), (16, a2.toNat), (24, ntt.toNat), (32, a4.toNat), (40, a5.toNat),
      (48, a6.toNat), (56, a7.toNat), (64, a8.toNat), (72, a9.toNat)] ∧
    UsizeAt d a0 (firstRow / 2 ^ lt) ∧ BytesAt d (off a1 80) [if defer then 1 else 0] ∧
    UsizeAt d a2 (p.numNtts * 2 ^ lt) ∧ UsizeAt d a4 p.logD ∧ UsizeAt d a5 p.numNtts ∧
    UsizeAt d a6 p.deepStart ∧ UsizeAt d a7 (p.logD - lt) ∧
    UsizeAt d a8 ((sink.map (·.data.toNat)).getD 0) ∧ UsizeAt d a9 lt ∧
    ∀ s ∈ sink, UsizeAt d (off a8 8) s.vtable.toNat

/-- **A `chunks_mut` job's environment** at `env`: a word holding the address `e` of two words, the
closure's captures' address `cl` (through a word holding it, at `clp`) and the view at `view`: the
window's words `w`, a task's words `chunk`, the words' count `len`. The closure reads `e`'s words at
every task, so `e` is named: the job's regions hold its 16 bytes. -/
def ChunksEnvAt (d : DataMem) (env e clp cl view w : BitVec 64) (chunk len : Nat) : Prop :=
  UsizeAt d env e.toNat ∧ UsizeAt d e clp.toNat ∧ UsizeAt d (off e 8) view.toNat ∧
    UsizeAt d clp cl.toNat ∧ UsizeAt d view w.toNat ∧ UsizeAt d (off view 8) chunk ∧ UsizeAt d (off view 16) len

/-- Task `k`'s rows, `2^lt` from row `k · 2^lt`, after the deep layers on the buffer `f`, as the list
the sink is handed. -/
def deepRows (p : Plan) (lt k : Nat) (f : Buf) : List K :=
  (List.range (2 ^ lt * p.numNtts)).map fun x ↦
    layers (AdditiveNtt.standard p.logD).twiddle p.logD p.deepStart (p.logD - p.deepStart) f
      (k * 2 ^ lt + x / p.numNtts) (x % p.numNtts)

/-- Task `i` of `DeepPass::in_place` on the window from `firstRow` (`held` rows at `w`): unless
deferred, its rows set to the deep layers; then, with a sink, the sink's call on them. -/
def deepTaskEff (p : Plan) (lt firstRow held : Nat) (w : BitVec 64) (sink : Option SinkJob) (defer : Bool)
    (i : Nat) (d : DataMem) : DataMem :=
  let k := firstRow / 2 ^ lt + i
  let f := winBuf d w p.numNtts firstRow
  let d' := if defer then d else
    writeWin d w p.numNtts firstRow held
      (ownEff (deepOwn lt (firstRow / 2 ^ lt))
        (layers (AdditiveNtt.standard p.logD).twiddle p.logD p.deepStart (p.logD - p.deepStart)) i f)
  match sink with
  | some j => j.eff (k * 2 ^ lt) (deepRows p lt k f) d'
  | none => d'

/-- A task of `DeepPass::in_place` is ready for the sink: its block not done, fitting, with its `Pre`. -/
def deepReady (p : Plan) (lt firstRow : Nat) (w : BitVec 64) (sink : Option SinkJob) (c : Claim)
    (d : DataMem) : Prop :=
  ∀ j ∈ sink, ∀ i, c.start ≤ i → i < c.stop →
    let k := firstRow / 2 ^ lt + i
    ¬ j.Done d (k * 2 ^ lt) ∧ j.Fits lt (k * 2 ^ lt) (2 ^ lt * p.numNtts) d ∧
      j.Pre (k * 2 ^ lt) (deepRows p lt k (winBuf d w p.numNtts firstRow)) d

/-- **`DeepPass::in_place`'s `chunks_mut` closure**, on a pool of `T` threads: for the plan `p` (its
deep pass `log_task = lt`, at least the deep layers, `log_d ≤ 63`), the window of `held` rows from
`firstRow` at `w`, inside the domain, a table of `standard(log_d)` at `ntt`, and the sink `sink` (in the
context of a claim that calls it, `SinkCallCtx`, with the job `j`, its bytes `J` and heap `H`, its `Same`
surviving the window's write, `SinkJob.SameWrite`) or none, the job (the environment `env`, the vtable
`deepInPlaceVtableLabel`, `held / 2^lt` tasks) meets the pool's `JobSpec`, the blocks its claims hand out
and keep in the heap (`JobSpecInLive` at `LiveInHeap`): memory holds the environment, the captures (their targets `a0` to `a9`
named, as `HandOverSpec` names `pf` and `pl`), the table, `twiddle`'s tables, `SCRATCH`'s `tls_index`
(`TlsIndexAt`), the window mapped and, with a sink, the sink's (`SinkInv`); its claims read and write the
window's words, the environment, the captures, the bytes the closure reads through them (`rs`: `a1`'s byte `80`,
the defer flag, the only byte of the plan's copy the closure reads (`cmpb $0, 80(%rcx)`, assembly line 250829;
no other line of 250735 to 251078 reads through `a1`), the other targets' words, and with a sink `a8`'s second
word, the sink's vtable) and the `tls_index`, besides the sink's bytes `J`; a claim
is ready when each of its tasks' blocks is (`deepReady`); its effect is its tasks' in order (`deepTaskEff`), up
to worker `0`'s `SCRATCH` cell and then the sink's `Same` (`SameAfterCell`), with the sink's heap. The regions
do not wrap around, the window is apart from the others and from `run_layers`' tables, and the heap reads only
the sink's bytes `J` and its blocks (`HeapReads`), with no sink its blocks alone (no sink, `J` is none of the job's
bytes, so the claim's stack may lie in `J`); with no sink the heap is empty (no `SinkInv` puts its blocks off
the window there). The sink runs `160` bytes below the claim's stack
pointer, its `Ss` bytes inside the claim's `S`.

Each claim with a task calls `__tls_get_addr` on `SCRATCH`'s `tls_index`, whose offset is `0` (`TlsIndexAt`)
and whose `@DTPOFF` is `off` (`ScratchDtpoff`). A deferred pass (`defer`) runs its layers in the worker's scratch
(`with_scratch`): the first use registers the thread's destructor (`CxaThreadAtexitLinked`), and a short scratch
is regrown. So the cell changes, and the effect is stated up to it. `run_layers` asks for `0 < num_ntts` (with
`num_ntts = 0` the closure's `div` by the chunk panics) and for its first layer `deep_start ≤ log_d`.
(pinned assembly: the closure
`…for_each_chunks_mut…DeepPass8in_place0E0E0E0B2C_`, `transform`'s directives 903 to 1155, the closure's
lines 250735 to 251078.)

With the Merkle sink this is a job of the linearizable route: `JobSpec` states one claim on its own,
not the concurrency of the claims. The dispatch of this job needs, besides it, the sink's steps
realized by the claims (decision 10's `StepsRealized`, or the trusted route of today). -/
def DeepInPlaceSpec [Host] (rt : Runtime) (S Ss : Nat) (cell : BitVec 64) (tbs : Nat → BitVec 64) (off : Nat) :
    Prop :=
  ∀ T (p : Plan) (lt firstRow held : Nat) (defer : Bool)
    (env e clp cl view w ntt ev tb a0 a1 a2 a4 a5 a6 a7 a8 a9 : BitVec 64)
    (sink : Option (Sink × SinkJob)) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)),
    let win := winRegion w p.numNtts held
    let rs : List (BitVec 64 × Nat) :=
      [(env, 8), (e, 16), (clp, 8), (view, 24), (cl, 80), (a0, 8), (a1 + 80#64, 1),
        (a2, 8), (a4, 8), (a5, 8), (a6, 8), (a7, 8), (a8, 8), (a9, 8)] ++
        nttRegions ntt ev tb p.logD ++ tableRegions transformTables ++
        tlsIndexRegions [addrOf scratchTlsIndexLabel] ++
        (sink.map fun s ↦ (s.1.vtable + BitVec.ofNat 64 vtableCall, 8)).toList ++
        (sink.map fun _ ↦ (a8 + 8#64, 8)).toList
    0 < p.numNtts → p.deepStart ≤ p.logD →
    p.logD - p.deepStart ≤ lt → lt ≤ p.logD → p.logD ≤ 63 → 2 ^ lt ∣ firstRow → 2 ^ lt ∣ held →
    firstRow + held ≤ 2 ^ p.logD → Ss + 160 ≤ S → ScratchDtpoff off → CxaThreadAtexitLinked →
    (∀ r ∈ rs ++ [win], NoWrap r.1 r.2) → (∀ q, InRegions rs q → ¬ InRange win.1 win.2 q) →
    ApartTables w (8 * (held * p.numNtts)) runLayersTables → HeapReads (fun q ↦ sink.isSome ∧ J q) H →
    (sink = none → ∀ d, H d = []) →
    (∀ s ∈ sink, SinkCallCtx rt Ss s.1 s.2 J H (rs ++ [win]) (InRange win.1 win.2) ∧ s.2.SameWrite J H) →
    let job : Job := ⟨env, addrOf deepInPlaceVtableLabel, held / 2 ^ lt, vtEntry deepInPlaceVtableLabel⟩
    JobSpecInLive rt S T tbs off job cell
      (fun d ↦ ChunksEnvAt d env e clp cl view w (p.numNtts * 2 ^ lt) (held * p.numNtts) ∧
        DeepCapsAt d cl ntt a0 a1 a2 a4 a5 a6 a7 a8 a9 p lt firstRow (sink.map (·.1)) defer ∧
        NttAt d ntt ev tb p.logD ∧ (∀ t ∈ transformTables, BytesAt d (addrOf t.1) t.2) ∧
        TlsIndexAt d (addrOf scratchTlsIndexLabel) ∧
        Mapped d w (8 * (held * p.numNtts)) ∧ ∀ s ∈ sink, SinkInv s.1 s.2 H (rs ++ [win]) d)
      (fun q ↦ InRegions (rs ++ [win]) q ∨ (sink.isSome ∧ J q))
      (deepReady p lt firstRow w (sink.map (·.2)))
      (loopEff (deepTaskEff p lt firstRow held w (sink.map (·.2)) defer))
      (SameAfterCell (tbs 0) off (match sink with | some s => s.2.Same | none => Eq)) H
      (fun q ↦ ∀ s ∈ sink, s.2.Fresh q)
      (LiveInHeap T H)

/-! ## `hand_over` -/

/-- Block `i` of `2^lr` rows of the window from `firstRow`, handed to the sink: its words. -/
def handRows (numNtts firstRow lr i : Nat) (f : Buf) : List K :=
  (List.range (2 ^ lr * numNtts)).map fun x ↦ f (firstRow + i * 2 ^ lr + x / numNtts) (x % numNtts)


/-- **`hand_over`'s `chunks_mut` closure**, on a pool of `T` threads: for the window of `held` rows
from `firstRow` at `w`, `numNtts` words a row, blocks of `2^lr` rows, and the sink `s` meeting
`SinkSpec` with the job `j`, its bytes `J` and heap `H`, the job (the environment `env`, the vtable
`handOverVtableLabel`, `held / 2^lr` tasks) meets the pool's `JobSpec`, the blocks its claims hand out and
keep in the heap (`JobSpecInLive` at `LiveInHeap`): memory holds the environment, the sink's captures (`hs`: the sink's two
words, the addresses of `first_row` and `log_rows`), the window's words mapped and the sink's (`SinkInv`: its
`call` slot, its invariant, the heap off the regions); a claim is ready when each of
its blocks is; its effect is the sink's calls on its blocks in order, handed the window's rows, up to
the sink's `Same`. (pinned assembly: the closure `…for_each_chunks_mut…hand_over0E0E0E0B2E_`,
`transform`'s directives 1187 to 1286.)

A claim calls the sink once a block, in the context `SinkCallCtx`: the calls must compose (`SinkSeq`, the
window's words kept by its effect), and each call must find the next block ready (`SinkJob.Steps` on aligned blocks,
`2^lr ∣ firstRow`). The sink runs 32 bytes below the claim's stack pointer (three pushes and the return
address), with its `Ss` bytes inside the claim's `S`. Its first row, `firstRow + i · 2^lr`, is computed
modulo `2^64`, hence `firstRow + held < 2^64`; the claim's regions do not wrap around, and they
(the window's words, the rows the sink is handed, among them) are neither the sink's bytes nor in its
heap's blocks, which read only its bytes and themselves (`HeapReads`).

With the Merkle sink this is a job of the linearizable route: `JobSpec` states one claim on its own,
not the concurrency of the claims. The dispatch of this job needs, besides it, the sink's steps
realized by the claims (decision 10's `StepsRealized`, or the trusted route of today). -/
def HandOverSpec [Host] (rt : Runtime) (S Ss : Nat) (cell : BitVec 64) (tbs : Nat → BitVec 64) (off : Nat) :
    Prop :=
  ∀ T (numNtts firstRow held lr : Nat) (env e clp hs view w pf pl : BitVec 64) (s : Sink) (j : SinkJob)
    (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)),
    let rs : List (BitVec 64 × Nat) := [(env, 8), (e, 16), (clp, 8), (view, 24), (hs, 32), (pf, 8), (pl, 1),
      (s.vtable + BitVec.ofNat 64 vtableCall, 8), winRegion w numNtts held]
    lr ≤ 63 → 2 ^ lr ∣ held → 2 ^ lr ∣ firstRow → firstRow + held < 2 ^ 64 → Ss + 32 ≤ S →
    (∀ r ∈ rs, NoWrap r.1 r.2) → HeapReads J H →
    SinkCallCtx rt Ss s j J H rs (InRange w (8 * (held * numNtts))) →
    let job : Job := ⟨env, addrOf handOverVtableLabel, held / 2 ^ lr, vtEntry handOverVtableLabel⟩
    JobSpecInLive rt S T tbs off job cell
      (fun d ↦ ChunksEnvAt d env e clp hs view w (numNtts * 2 ^ lr) (held * numNtts) ∧
        WordsAt d hs [(0, s.data.toNat), (8, s.vtable.toNat), (16, pf.toNat), (24, pl.toNat)] ∧
        UsizeAt d pf firstRow ∧ BytesAt d pl [UInt8.ofNat lr] ∧ Mapped d w (8 * (held * numNtts)) ∧
        SinkInv s j H rs d)
      (fun q ↦ InRegions rs q ∨ J q)
      (fun c d ↦ ∀ i, c.start ≤ i → i < c.stop →
        ¬ j.Done d (firstRow + i * 2 ^ lr) ∧ j.Fits lr (firstRow + i * 2 ^ lr) (2 ^ lr * numNtts) d ∧
          j.Pre (firstRow + i * 2 ^ lr) (handRows numNtts firstRow lr i (winBuf d w numNtts firstRow)) d)
      (loopEff fun i d ↦ j.eff (firstRow + i * 2 ^ lr) (handRows numNtts firstRow lr i (winBuf d w numNtts firstRow)) d)
      j.Same H j.Fresh (LiveInHeap T H)

/-! ## `source::replicate` -/

/-- `replicate`'s job's vtable, with its trampoline (`for_each`'s closure). -/
def replicateVtables : List (Label × Label) :=
  [(replicateVtableLabel, (transformVtables.lookup replicateVtableLabel).getD "")]

/-- The regions `replicate` writes: the window's words, `IN_TASK` (set, then cleared); and those it reads:
the message held apart (none when it is the window's first replica), `IN_TASK`'s `tls_index`. -/
def replRegions [Kraken.Labels] (m : MachineData) (numNtts held : Nat) (msgW : List K) (tb : BitVec 64) :
    List (BitVec 64 × Nat) :=
  winRegion (reg m .rdi) numNtts held :: (if reg m .rdx = 0 then [] else [(reg m .rdx, 8 * msgW.length)]) ++
    [(tb + addrOf inTaskDtpoffLabel, 1)] ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]

/-- `replicate`'s entry, with `S` bytes of stack: the runtime at `σ` and the pool set up with the
workers' scratches `sc`; RDI the window's words `w`, RSI their count, `held` rows of `numNtts` words; RCX the
message's words, `msgRows` rows (a divisor of `held`, `held / msgRows` replicas); RDX the message held apart
(`msgW` its words) or `0`, the window's first replica; `replicate`'s job's vtable (`replicateVtables`),
read-only; what the dispatch it inlines needs (`InlineDispatchPre`: the vtable and `IN_TASK`'s `tls_index`
none of the runtime's or the pool's, the workers' scratches off the stack, the `tls_index` with offset word
`0`, `IN_TASK` clear); the regions (`replRegions`, which holds `IN_TASK`'s byte and the `tls_index`, and the
vtable's) apart, off the stack and none of the runtime's (`Regions`, `ScratchPre`, `PanicFree`,
`SharedApart`). -/
def ReplicateFnPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (numNtts held msgRows : Nat) (msgW : List K) (m : MachineData) : Prop :=
  let w := reg m .rdi
  let rs := replRegions m numNtts held msgW (sc.tbs 0)
  let ro := vtableRegions (dispatchVtables replicateVtables)
  m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ RtPre rt S σ m ∧ PoolReady σ T pool wp cell sc m.dmem ∧
    (reg m .rsi).toNat = held * numNtts ∧ (reg m .rcx).toNat = msgRows * numNtts ∧ 0 < numNtts ∧
    0 < msgRows ∧ msgRows ∣ held ∧ Mapped m.dmem w (8 * (held * numNtts)) ∧ NoWrap w (8 * (held * numNtts)) ∧
    (reg m .rdx ≠ 0 → KsAt m.dmem (reg m .rdx) msgW ∧ msgW.length = msgRows * numNtts) ∧
    VtablesAt m.dmem replicateVtables ∧ InlineDispatchPre S σ T pool wp sc replicateVtables m ∧
    Regions σ m S (rs ++ ro) ∧ ScratchPre T sc (rs ++ ro) ∧ PanicFree S (rs ++ ro ++ sc.regions T) m ∧
    SharedApart σ S pool wp T cell sc (rs ++ ro) m

/-- `replicate`'s return: the window's words as `replicate` leaves them (`ProverAsm.Model.Ntt.replicate`,
the message the words `msgW` or the window's first replica), memory changed only there and in what code
that dispatches may write, the pool ready for the next dispatch (`DispatchPostAt`); each block live after
it that was not live before or was a scratch line a scratch line after it (`NewLiveIn` with no `extra`:
`replicate` keeps no block, its closure only copies). The memory `writeWin` states holds every byte
`replicate` writes, so no other byte is left unstated (`W` empty): the window's words are exactly the
model's. -/
def ReplicateFnPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (numNtts firstRow held msgRows : Nat) (msgW : List K) (m m' : MachineData) : Prop :=
  let w := reg m .rdi
  let msg : Option Buf := if reg m .rdx = 0 then none else some fun i l ↦ msgW.getD (i * numNtts + l) 0
  ∃ σ' lines', DispatchPostAt rt S σ σ' pool wp cell T sc (fun _ ↦ False)
    (writeWin m.dmem w numNtts firstRow held
      (replicate msg numNtts msgRows firstRow held (winBuf m.dmem w numNtts firstRow))) lines' m m' ∧
    NewLiveIn σ σ' T sc.lines lines' []

/-- **`source::replicate`'s contract**, on a pool of `T` threads, the dispatcher's `WORKER_ID` at `cell`, its
block of thread-local storage at `tb` and `SCRATCH` at its `@DTPOFF` `off` (as `RowsSpec`).
(pinned assembly: `_RNvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6source9replicate`, called at `transform`'s
directive 840.) -/
def ReplicateFnSpec [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat) : Prop :=
  ∀ σ T pool wp (sc : Scratches) numNtts firstRow held msgRows msgW, sc.tbs 0 = tb → sc.off = off →
    SpecOrStop (Kraken.label! "_RNvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6source9replicate")
      (ReplicateFnPre rt S σ T pool wp cell sc numNtts held msgRows msgW)
      (ReplicateFnPost rt S σ T pool wp cell sc numNtts firstRow held msgRows msgW)

end ProverAsm.Contract.Commit.TransformJobs
