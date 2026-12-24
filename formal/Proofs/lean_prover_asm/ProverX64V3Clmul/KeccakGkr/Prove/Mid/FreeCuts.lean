module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Seams

/-!
# `Witness::prove` after `step_sums`' dispatch: the cuts of the frees and `to_vec` (x86-64)

From `IN_TASK` cleared (directive `1153`, `.LBB220_204` plus the clear) to the `AtInstance` stored
(`c1239`): the `BitFold`s' two buffers each (`.LBB220_207`, `1165`, a loop over the folds), the
folds' buffer (`1183`), table 0's and table 1's slots (`1190`, `1196`), the groups (`1202`), then
`block_weights.to_vec()`: `malloc(24 len)` (`1214`), `memcpy` (`1221`), or the dangling `8` for no
weight (`1225`), and the stores `1227`–`1238`.

Code offset `o` of RSP is region `0`'s `o + 16`. The frame's words (from the asm):
- `sums`, the `Vec<[F192; 2]>` of `n` entries: pointer at code `48` (`904`), capacity `n` at `56`
  (`908`), `n` at `304` (`1009`), `n >> 32` at `528` (`996`);
- the folds' `Vec<BitFold>`: capacity at `240`, pointer at `248` (`884`–`885`, from code `576`),
  length the groups' count at `256` (`883`);
- `block_weights` (code `128`, `144`), `committed_weights` (`192`, `200`, `208`), the slots and the
  groups as at `c883`; table 1's slots' buffer also in RBP (from `c883`, restored at `1134`).

A `BitFold` (56 bytes, `ProverX64V3Clmul.BitFold.NewPost`): its tables' `Vec` (capacity at `0`,
buffer at `8`), its nibbles' `Vec` (capacity at `24`, buffer at `32`). The loop's cursor R14 is a
fold's address plus `32` (`1157`, `1162`), so it reads the capacities at `-32` and `-8`, the
buffers at `-24` and `0` (`1166`–`1174`); R15 counts the folds left (`1154`, `1163`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `sums`' words (ghosts `82` pointer, `81` capacity, `83` its length `n`) and `n >> 32`. -/
def sumsWordsF : List Write :=
  [⟨0, 64, 8, .var 82⟩, ⟨0, 72, 8, .var 81⟩, ⟨0, 320, 8, .var 83⟩,
    ⟨0, 544, 8, .bin .shr .W64 (.var 83) (.lit 32)⟩]

/-- `block_weights`' pointer and length (code `128`, `144`). -/
def bwWordsF : List Write := [⟨0, 144, 8, .var 54⟩, ⟨0, 160, 8, .var 55⟩]

/-- `committed_weights`' `Vec` (code `192` capacity, `200` pointer, `208` length). -/
def cwWordsF : List Write := [⟨0, 208, 8, .var 60⟩, ⟨0, 216, 8, .var 61⟩, ⟨0, 224, 8, .var 62⟩]

/-- The words every cut of the stretch keeps. -/
def frWordsF : List Write := seamWords ++ tlsWords ++ sumsWordsF ++ bwWordsF ++ cwWordsF

/-- The folds' `Vec` (code `240` capacity `107`, `248` pointer `108`, `256` length `102`). -/
def foldWordsF : List Write := [⟨0, 256, 8, .var 107⟩, ⟨0, 264, 8, .var 108⟩, ⟨0, 272, 8, .var 102⟩]

/-- Table 0's slots (code `16` buffer `103`, `24` capacity `104`). -/
def slots0WordsF : List Write := [⟨0, 32, 8, .var 103⟩, ⟨0, 40, 8, .var 104⟩]

/-- Table 1's slots: buffer at code `0` (`105`), capacity at `40` (`106`). -/
def slots1WordsF : List Write := [⟨0, 16, 8, .var 105⟩, ⟨0, 56, 8, .var 106⟩]

/-- The groups' capacity and buffer (code `88`, `96`). -/
def grWordsF : List Write := [⟨0, 104, 8, .var 100⟩, ⟨0, 112, 8, .var 101⟩]

/-- The words from `IN_TASK` cleared to the folds' buffer freed. -/
def foldsAllF : List Write := frWordsF ++ foldWordsF ++ slots0WordsF ++ slots1WordsF ++ grWordsF

/-- **`IN_TASK` cleared** (directive `1153`): RBP table 1's slots' buffer. -/
def c1153 : Cut2 := base 1153 [(.rbp, .var 105)] foldsAllF

/-- The loop's registers: RBX the folds' buffer, R14 the cursor (ghost `122`, the current fold's
address plus `32`), R15 the folds left (ghost `123`), R13 `free` (from its GOT slot, `1158`), RBP
table 1's slots' buffer. -/
def loopRegsF : List (Reg64 × Sym) :=
  [(.rbx, .var 108), (.r14, .var 122), (.r15, .var 123), (.r13, .label "free"), (.rbp, .var 105)]

/-- A cut of the folds' loop at directive `i`: region `8` the current fold (ghost `124`, `56`
bytes, a block of the run, born), the cursor `32` bytes into it. -/
def foldCut (i ret : Nat) : Cut2 :=
  let c := base i loopRegsF foldsAllF ret
  let c' : Cut2 := { c with rs := rs0 ++ [(124, 56)], born := [8] }
  { c' with toCut := { c'.toCut with aliases := [(.var 122, 8, 32)] } }

/-- **A fold's head** (`.LBB220_207`, directive `1165`). -/
def c1165 : Cut2 := foldCut 1165 1171

/-- **The fold's tables freed** (directive `1171`). -/
def c1171 : Cut2 := foldCut 1171 1177

/-- **The fold's nibbles freed** (directive `1177`). -/
def c1177 : Cut2 := foldCut 1177 0

/-- **The folds' blocks freed** (`.LBB220_211`, directive `1178`): RBX the folds' buffer. -/
def c1178 : Cut2 := base 1178 [(.rbx, .var 108), (.rbp, .var 105)] foldsAllF 1184

/-- **The folds' buffer freed or kept** (`.LBB220_213`, directive `1184`). -/
def c1184 : Cut2 := base 1184 [(.rbp, .var 105)] (frWordsF ++ slots0WordsF ++ slots1WordsF ++ grWordsF) 1191

/-- **Table 0's slots freed or kept** (`.LBB220_215`, directive `1191`): RBX table 1's capacity. -/
def c1191 : Cut2 :=
  base 1191 [(.rbx, .var 106), (.rbp, .var 105)] (frWordsF ++ slots1WordsF ++ grWordsF) 1197

/-- **Table 1's slots freed or kept** (`.LBB220_217`, directive `1197`). -/
def c1197 : Cut2 := base 1197 [] (frWordsF ++ grWordsF) 1203

/-- **The groups freed or kept** (`.LBB220_219`, directive `1203`). -/
def c1203 : Cut2 := base 1203 [] frWordsF 1215

/-- `to_vec`'s registers: R13, R15, R14 `committed_weights`' `Vec`, RBP the bytes `24 len`. -/
def tvRegsF : List (Reg64 × Sym) :=
  [(.r13, .var 60), (.r15, .var 61), (.r14, .var 62), (.rbp, times24 (.var 55))]

/-- **After `to_vec`'s `malloc`** (directive `1215`): RAX the clone (ghost `88`). -/
def c1215 : Cut2 := base 1215 ((.rax, .var 88) :: tvRegsF) frWordsF 1222

/-- **After `to_vec`'s `memcpy`** (directive `1222`): RBX the clone. -/
def c1222 : Cut2 := base 1222 ((.rbx, .var 88) :: tvRegsF) frWordsF 1239

end

end ProverX64V3Clmul.KeccakGkr.Prove
