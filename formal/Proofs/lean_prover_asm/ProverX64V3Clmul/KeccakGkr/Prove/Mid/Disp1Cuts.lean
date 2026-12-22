module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Seams

/-!
# `Witness::prove`'s `BitFold`s' buffer: the cuts (x86-64)

From the groups built (`c702`, `.LBB220_121`) the code stores the closure's captures (`&groups` at
code `176`, `703`–`704`; the two weight slices' address `&1032` at `184`, `705`–`706`), checks
`n · 56` for overflow (`707`–`710`, else `handle_error` at `716`, a stop), and allocates the
`BitFold`s' buffer: `malloc(56 n)` (`723`, returning at `724`; null to `.LBB220_438` (`2594`) and
`handle_error`, a stop), or, for no group, the dangling `8` with capacity `0` (`728`–`730`). Both
meet at `.LBB220_128` (`c731`): RAX the buffer (ghost `108`), RCX the capacity (`107`).

Code offset `o` of RSP is region `0`'s `o + 16`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The closure's captures (`703`–`706`): `&groups` (code `88`) at code `176`, the weight slices'
address (code `1032`) at `184`. -/
def capWords : List Write := [⟨0, 192, 8, .ptr 0 104⟩, ⟨0, 200, 8, .ptr 0 1048⟩]

/-- The words from `c702` on: `c702`'s and the captures. -/
def d1Words : List Write := seamWords ++ scanWords ++ groupWords ++ capWords

/-- **After the buffer's `malloc`** (directive `724`): RAX the buffer (ghost `108`), R14 the groups'
count, R15 `&groups`. -/
def c724 : Cut2 := base 724 [(.rax, .var 108), (.r14, .var 102), (.r15, .ptr 0 104)] d1Words

/-- **The buffer** (`.LBB220_128`, directive `731`): RAX the buffer (ghost `108`), RCX its capacity
(`107`), R14 the groups' count, R15 `&groups`. -/
def c731 : Cut2 :=
  base 731 [(.rax, .var 108), (.rcx, .var 107), (.r14, .var 102), (.r15, .ptr 0 104)] d1Words 745

/-- The edge from `c702` with no group: the dangling buffer `8`, capacity `0`. -/
def σ731z : List (Nat × Sym) := [(108, .lit 8), (107, .lit 0)]

/-- The edge from `c724`: the capacity the groups' count. -/
def σ731 : List (Nat × Sym) := [(107, .var 102)]

/-- The words from `c731`'s stores on (`732`–`742`): the `BitFold`s' `Vec` at code `576` (capacity
`107`, buffer `108`, length `0`); `base`, the buffer, at code `168`; the `for_each` closure at code
`240` (`&base` at `240`, `&f` at `248`); the job's `data` at code `328`, the closure's address. -/
def bufWords : List Write :=
  [⟨0, 592, 8, .var 107⟩, ⟨0, 600, 8, .var 108⟩, ⟨0, 608, 8, .lit 0⟩, ⟨0, 184, 8, .var 108⟩,
    ⟨0, 256, 8, .ptr 0 184⟩, ⟨0, 264, 8, .ptr 0 192⟩, ⟨0, 344, 8, .ptr 0 256⟩]

/-- The frame below the first claim's `mu` (region `0`'s `1576`): the walks of this stretch write
only there, so `mu` keeps its bytes. -/
def limMu : List (Nat × Nat × Nat) := [(0, 8, 1576)]

/-- The edge into the head: `IN_TASK`'s address (ghost `112`), RAX plus `IN_TASK@DTPOFF`. -/
def σ746 : List (Nat × Sym) :=
  [(112, .bin .add .W64 (.var 113) (.label ProverX64V3Clmul.Mle.FillTab.inTaskDtpoff))]

/-- The words from `__tls_get_addr`'s return on. -/
def d2Words : List Write := d1Words ++ bufWords

/-- **`__tls_get_addr` returned** (directive `745`): RAX the thread's block plus `IN_TASK`'s
`tls_index` offset (ghost `113`), R14 the groups' count, R15 `&groups`, RBP table 1's slots'
buffer. -/
def c745 : Cut2 :=
  base 745 [(.rax, .var 113), (.r14, .var 102), (.r15, .ptr 0 104), (.rbp, .var 105)] d2Words

/-- **The dispatch's head** (directive `746`, `IN_TASK`'s test): `c745` with RAX stored at code
`72`. -/
def c746 : Cut2 :=
  base 746 [(.rax, .var 113), (.r14, .var 102), (.r15, .ptr 0 104), (.rbp, .var 105)]
    (d2Words ++ [⟨0, 88, 8, .var 113⟩])

end

end ProverX64V3Clmul.KeccakGkr.Prove
