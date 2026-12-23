module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Seams
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.GotRegion

/-!
# `step_sums`' sums buffer and job: the cuts (x86-64)

From the `BitFold`s built (`c883`) to the sums dispatch's head (`c1018`, `IN_TASK`'s test):

- `883`–`902`: the folds' `Vec` moved to code `240` (`883`–`885`); `n` (code `320`) in R14, `48 n`
  in RBX; `n` above `isize::MAX / 48` to `handle_error` (`896`, a stop); `malloc(48 n)` (`902`,
  returning at `c903`);
- `903`–`909`: the buffer at code `48` (ghost `82`), its capacity `n` at `56`; null to
  `.LBB220_440` and `handle_error`; `n < 2` to `.LBB220_170` (`964`, infeasible: `n ≥ 512`);
- `910`–`918` (`c910`, `memset`'s GOT slot a region): `memset(buf, 0, 48 n - 48)` (`918`, returning
  at `c919`);
- `919`–`999`: the registers back (`919`–`926`), the last entry's `48` zero bytes (`c970`, `972`,
  `973`; region `8`, ghost `126`);
  `step_sums`' closure at code `576` (`&groups`, `&folds`, `committed`'s pointer and length, `&n`)
  and `&f` at `552`; the chunks' slice at `344` (the buffer, `w = min 512 n` (ghost `122`), `n`);
  `n >> 32` at `528`; `n = 0` to `.LBB220_381` (`2254`, infeasible); then `divq %rcx` (`c1000`) or,
  `n >> 32` being `0`, `divl %ecx` (`c1006`);
- after the division (`c1001`, `c1007`): RAX the quotient (ghost `123`), RDX the remainder (`124`);
  `n` at code `304`, the task count `⌈n / w⌉` in RBX (`1010`, `1011`); `pr` at `328` (`&fr`, `&view`)
  and `data` at `168`: the head `c1018`, RBX the task count (ghost `125`).

Code offset `o` of RSP is region `0`'s `o + 16`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `n · 16`, `888`. -/
def n16S : Sym := .bin .shl .W64 nS (.lit 4)

/-- `48 n`, as `889` computes it: `16 n + 2 · 16 n`. -/
def n48S : Sym := .bin .add .W64 n16S (.bin .mul .W64 n16S (.lit 2))

/-- The buffer's last entry, `buf + 48 n - 48` (`919`, `920`). -/
def lastS : Sym := .bin .add .W64 (.lit 18446744073709551568) (.bin .add .W64 (.var 82) n48S)

/-- `min 512 n`, as `cmovb` leaves it (`987`–`989`). -/
def chunk2S : Sym := .ite (.cmp .ult .W64 nS (.lit 512)) nS (.lit 512)

/-- The words of `c883` this stretch keeps. -/
def words883 : List Write := seamWords ++ scanWords ++ groupWords ++ tlsWords

/-- The folds' `Vec` at code `240` (capacity `107`, buffer `108`, length the groups' count). -/
def foldsWords2 : List Write :=
  [⟨0, 272, 8, .var 102⟩, ⟨0, 256, 8, .var 107⟩, ⟨0, 264, 8, .var 108⟩]

/-- **After the buffer's `malloc`** (directive `903`): RAX the buffer (ghost `82`), RBX `48 n`, R13
`IN_TASK`'s address, R14 `n`, RBP table 1's slots' buffer. -/
def c903 : Cut2 :=
  base 903 [(.rax, .var 82), (.rbx, n48S), (.r13, .var 112), (.r14, nS), (.rbp, .var 105)]
    (words883 ++ foldsWords2) 919

/-- The words from the buffer's stores (`904`, `908`) on: the buffer at code `48` (ghost `82`), its
capacity `n` at `56`. -/
def words919 : List Write := words883 ++ foldsWords2 ++ [⟨0, 64, 8, .var 82⟩, ⟨0, 72, 8, nS⟩]

/-- `memset`'s GOT slot's label. -/
def msGot : Label := gotLabel "memset"

/-- **Before `memset`** (`.LBB220_162`, directive `910`), `memset`'s GOT slot a read-only region
(`8`, ghost `127`) without its label (`c910X0`, the edge adds it), then with its label and word
(`c910`): RBX `48 n`, R13 `IN_TASK`'s address, R14 `n`, RBP table 1's slots' buffer. -/
def c910X0 : Cut2 :=
  let c := base 910 [(.rbx, n48S), (.r13, .var 112), (.r14, nS), (.rbp, .var 105)] words919 919
  { c with rs := rs0 ++ [(127, 8)], ro := entryC.ro ++ [8] }

def c910 : Cut2 :=
  { c910X0 with labels := c910X0.labels ++ [(msGot, 8)], words := c910X0.words ++ [gotWord "memset" 8] }

/-- The edge into `c910X0`: the slot at its label. -/
def σ910 : List (Nat × Sym) := [(127, .label msGot)]

/-- **After `memset`** (directive `919`): RBX `48 n`, RBP `n`, R13 table 1's slots' buffer, R14 the
buffer, R15 `IN_TASK`'s address. -/
def c919 : Cut2 :=
  base 919 [(.rbx, n48S), (.rbp, nS), (.r13, .var 105), (.r14, .var 82), (.r15, .var 112)] words919

/-- **The last entry's stores** (`.LBB220_171`, directive `970`): RAX `n`, RCX the last entry
(`lastS`, region `8`: ghost `126`, `48` bytes, born), RDX `committed`'s length, R13 `IN_TASK`'s
address, R14 `n`, R15 `&groups`, RBP table 1's slots' buffer. -/
def c970 : Cut2 :=
  let c := base 970 [(.rax, nS), (.rcx, lastS), (.rdx, .var 8), (.r13, .var 112), (.r14, nS),
    (.r15, .ptr 0 104), (.rbp, .var 105)] words919
  let c' : Cut2 := { c with rs := rs0 ++ [(126, 48)], born := [8] }
  { c' with toCut := { c'.toCut with aliases := [(lastS, 8, 0)] } }

/-- The edge into `c970`: the last entry's address. -/
def σ970 : List (Nat × Sym) := [(126, lastS)]

/-- The words from the closure's stores on (`975`–`996`): `step_sums`' closure at code `576`, `&f`
at `552`, the chunks' slice at `344`, `n >> 32` at `528`. -/
def cloWords : List Write :=
  [⟨0, 592, 8, .ptr 0 104⟩, ⟨0, 600, 8, .ptr 0 256⟩, ⟨0, 608, 8, .var 2⟩, ⟨0, 616, 8, .var 8⟩,
    ⟨0, 624, 8, .ptr 0 336⟩, ⟨0, 568, 8, .ptr 0 592⟩,
    ⟨0, 360, 8, .var 82⟩, ⟨0, 368, 8, .var 122⟩, ⟨0, 376, 8, nS⟩,
    ⟨0, 544, 8, .bin .shr .W64 nS (.lit 32)⟩]

/-- The words at the division. -/
def wordsDiv : List Write := words919 ++ cloWords

/-- **At the division** (`divq %rcx` at `1000`, `divl %ecx` at `1006`): RAX `n` (its low half for
`divl`), RCX the chunk (ghost `122`), RDX `0`, R13 `IN_TASK`'s address, R14 `n`, RBP table 1's
slots' buffer. -/
def cDiv2 (i : Nat) (rax : Sym) : Cut2 :=
  base i [(.rax, rax), (.rcx, .var 122), (.rdx, .lit 0), (.r13, .var 112), (.r14, nS),
    (.rbp, .var 105)] wordsDiv

def c1000 : Cut2 := cDiv2 1000 nS
def c1006 : Cut2 := cDiv2 1006 (.un .trunc .W32 nS)

/-- The edge into the division: the chunk, the quotient `n >> 9`, the remainder `0`. -/
def σDiv2 : List (Nat × Sym) := [(122, chunk2S), (123, .bin .shr .W64 nS (.lit 9)), (124, .lit 0)]

/-- **After the division** (`1001` after `divq`, `1007` after `divl`): RAX the quotient (ghost
`123`), RDX the remainder (`124`). -/
def cQuot2 (i : Nat) : Cut2 :=
  base i [(.rax, .var 123), (.rdx, .var 124), (.rcx, .var 122), (.r13, .var 112), (.r14, nS),
    (.rbp, .var 105)] wordsDiv

def c1001 : Cut2 := cQuot2 1001
def c1007 : Cut2 := cQuot2 1007

/-- `⌈n / w⌉`, as `1010`, `1011` compute it from the quotient `q` and the remainder (ghost `124`):
`q + 1 - [rem < 1]`. -/
def tasksOf (q : Sym) : Sym :=
  .bin .sub .W64 (.bin .sub .W64 q (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.var 124) (.lit 1)) (.lit 1) (.lit 0))

/-- The edges into the head: the task count after `divq` (RBX the quotient) and after `divl` (RBX
its low half). -/
def σ1018q : List (Nat × Sym) := [(125, tasksOf (.var 123))]
def σ1018l : List (Nat × Sym) := [(125, tasksOf (.un .trunc .W32 (.var 123)))]

/-- The words from `n`'s store (`1009`) on: `n` at code `304`, `pr` at `328` (`&fr`, `&view`),
`data` at `168`. -/
def jobWords : List Write :=
  [⟨0, 320, 8, nS⟩, ⟨0, 344, 8, .ptr 0 568⟩, ⟨0, 352, 8, .ptr 0 360⟩, ⟨0, 184, 8, .ptr 0 344⟩]

/-- The words at the head. -/
def wordsHead : List Write := wordsDiv ++ jobWords

/-- **The sums dispatch's head** (directive `1018`, `IN_TASK`'s test): R13 `IN_TASK`'s address, RBX
the task count (ghost `125`), RBP table 1's slots' buffer. -/
def c1018 : Cut2 := base 1018 [(.r13, .var 112), (.rbx, .var 125), (.rbp, .var 105)] wordsHead

end

end ProverX64V3Clmul.KeccakGkr.Prove

namespace NativeRustcX64

@[expose] public section

/-- The value reads only the ghosts off `bad` and the regions' bases (and labels). -/
def Sym.ghostOff (bad : Nat → Bool) : Sym → Bool
  | .lit _ => true
  | .var i => !bad i
  | .ptr _ _ => true
  | .label _ => true
  | .bin _ _ a b => a.ghostOff bad && b.ghostOff bad
  | .un _ _ a => a.ghostOff bad
  | _ => false

end

public section

/-- A ghost-only value off `bad` has the same value in two environments that agree on the ghosts
off `bad` and on the regions. -/
theorem Sym.eval_ghostOff [Kraken.Labels] {bad : Nat → Bool} {env env' : Env}
    (hv : ∀ i, bad i = false → env.vars i = env'.vars i) (hr : env.regions = env'.regions) :
    ∀ s : Sym, s.ghostOff bad = true → s.eval env = s.eval env'
  | .lit _, _ => rfl
  | .var i, h => by
    simp only [Sym.ghostOff, Bool.not_eq_true'] at h
    simp only [Sym.eval, hv i h]
  | .ptr r o, _ => by simp only [Sym.eval, Env.base, hr]
  | .label _, _ => rfl
  | .bin op w a b, h => by
    simp only [Sym.ghostOff, Bool.and_eq_true] at h
    simp only [Sym.eval, eval_ghostOff hv hr a h.1, eval_ghostOff hv hr b h.2]
  | .un op w a, h => by
    simp only [Sym.ghostOff] at h
    simp only [Sym.eval, eval_ghostOff hv hr a h]
  | .reg _, h => Bool.noConfusion h
  | .load .., h => Bool.noConfusion h
  | .loadx .., h => Bool.noConfusion h
  | .retAddr, h => Bool.noConfusion h
  | .vreg .., h => Bool.noConfusion h
  | .tern .., h => Bool.noConfusion h
  | .ite .., h => Bool.noConfusion h

end

end NativeRustcX64

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `sums`' capacity's and length's ghosts. -/
def badS (j : Nat) : Bool := j == 81 || j == 83

/-- `c1153`'s words that are no ghost-only word of `c1018` off `81` and `83`: `sums`' capacity,
`n`, `n >> 32`. -/
def nWords : List Write :=
  [⟨0, 72, 8, .var 81⟩, ⟨0, 320, 8, .var 83⟩, ⟨0, 544, 8, .bin .shr .W64 (.var 83) (.lit 32)⟩]

end

end ProverX64V3Clmul.KeccakGkr.Prove
