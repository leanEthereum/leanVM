module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Seams

/-!
# `AtInstance::value`'s dispatch: its cuts (x86-64)

From `c1239` (the `AtInstance` stored) the code computes `chunk = min(512, n)` (`1241`–`1244`,
stored at code `168`), divides `n` by it (`divq %rdi` at `1250` when `n >> 32` is not `0`, else
`divl %edi` at `1254`), stores the task count at code `128` (`1256`) and builds `fold_reduce`'s
closures (`1257`–`1271`), then reads `TOPOLOGY`'s `Once` word (`1272`).

- `c1250`, `c1254`: at the division, RAX `n` (ghost `83`), RDI the chunk (`122`), RDX `0`;
- `c1251`, `c1255`: after it, RAX the task count (`123`);
- `c1272`: at `TOPOLOGY`'s read, the closures in the frame (`closureWords`).

Ghosts: `122` the chunk, `123` the task count, `124` the division's remainder.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The words at `1239`. -/
def words1239 : List Write :=
  seamWords ++ tlsWords ++ atWords ++
    [⟨0, 320, 8, .var 83⟩, ⟨0, 544, 8, .bin .shr .W64 (.var 83) (.lit 32)⟩]

/-- `min(512, n)`, as `cmovb` leaves it (`1241`–`1243`). -/
def chunkS : Sym := .ite (.cmp .ult .W64 (.var 83) (.lit 512)) (.var 83) (.lit 512)

/-- The words from the chunk's store on: the chunk at code `168`. -/
def wChunk : List Write := words1239 ++ [⟨0, 184, 8, .var 122⟩]

/-- **At the division** (`divq` at `1250`, `divl` at `1254`): RAX `n`, RDI the chunk, RDX `0`, RCX
and RSI `eq`'s buffer and length (`1239`, `1240`). -/
def cDiv (i : Nat) : Cut2 :=
  base i [(.rax, .var 83), (.rdi, .var 122), (.rdx, .lit 0), (.rcx, .var 52), (.rsi, .var 53)]
    wChunk

def c1250 : Cut2 := cDiv 1250
def c1254 : Cut2 := cDiv 1254

/-- **After the division** (`1251` after `divq`, `.LBB220_227` at `1255`): RAX the task count. -/
def cQuot (i : Nat) : Cut2 :=
  base i [(.rax, .var 123), (.rcx, .var 52), (.rsi, .var 53)] wChunk

def c1251 : Cut2 := cQuot 1251
def c1255 : Cut2 := cQuot 1255

/-- `fold_reduce`'s closures in the frame (`1256`–`1271`; code offset `o` is region `0`'s `o + 16`):
the task count at `128`; `fold` (`[&chunk, eq.ptr, eq.len, &at_instance]`) at `576`; `&fold` at
`176`; `init`'s and `state_init`'s environments (`&87(rsp)`) at `328`, `240`; `run`
(`[&init, &state_init, &fold_ref]`) at `240`. -/
def closureWords : List Write :=
  [⟨0, 144, 8, .var 123⟩, ⟨0, 592, 8, .ptr 0 184⟩, ⟨0, 600, 8, .var 52⟩, ⟨0, 608, 8, .var 53⟩,
    ⟨0, 616, 8, .ptr 0 360⟩, ⟨0, 344, 8, .ptr 0 103⟩, ⟨0, 192, 8, .ptr 0 592⟩,
    ⟨0, 256, 8, .ptr 0 103⟩, ⟨0, 264, 8, .ptr 0 344⟩, ⟨0, 272, 8, .ptr 0 192⟩]

/-- **At `TOPOLOGY`'s read** (directive `1272`), the closures built. -/
def c1272 : Cut2 := base 1272 [] (wChunk ++ closureWords)

/-- The edge into the division: the chunk, the task count `n >> 9`, the remainder `0`. -/
def σDiv : List (Nat × Sym) :=
  [(122, chunkS), (123, .bin .shr .W64 (.var 83) (.lit 9)), (124, .lit 0)]

/-- The state after `div`: RAX and RDX the quotient's and the remainder's ghosts, the flags
unknown. -/
def afterDiv (S : SState) : SState :=
  ((S.setReg .rax (some (.var 123))).setReg .rdx (some (.var 124))).setFlags unknownFlags

end

end ProverX64V3Clmul.KeccakGkr.Prove
