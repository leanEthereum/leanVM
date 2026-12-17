# A fixed layout for one wrapper

This construction specializes the verification of one child proof to a public shape. See [the theorem](README.md) for its scope. Letters for sizes count cells or rows, starting at index zero. Use `m = 2^18`, `L = 32m = 2^23`, `N = 8L` memory cells, `2m` bytecode slots, and a WHIR inverse rate of 16. Use these numbers of instructions, counting every dummy instruction.

| Instruction | Rows | Purpose of the extra rows |
| --- | ---: | --- |
| `MUL` | `m` | Read a fresh word against zero, copy a word against one, or use public constants |
| `XOR` | `m/2` | Add two fresh words |
| `JUMP` | 8192 | Check two base field operands with a zero condition |
| `KECCAK` | 4096 | Apply the permutation to a fresh 1600 bit input |
| `DEREF` | 2048 | Use a public pointer in frame mode with a fresh local word |
| `SET` | 2048 | Write constants |

Keep the frame at zero. Use a single taken jump with public operands to the halt position and skip the rest of the bytecode. Pad the skipped part with legal instructions. The untaken jumps are `assert_in_k` in `crates/zkdsl_compiler/zkDSL.md`. Their destination and frame vary, their control flow stays fixed. For `DEREF` set `f_fp = 1`, `f_pc = 0`. Let the target be a cell holding the encoded frame and use a different fresh address for each local read. For `KECCAK` use the even layout, full state output, zero spare limb on input, no placed writes and no value slots in use. Supply the mandatory zero cells at the unused slot addresses. Contiguous operands of an instruction occupy consecutive cells.

Take every fresh word independently uniform in `E`, except for the base field operands of dummy jumps, uniform in `K`, and the inputs of dummy permutations, uniform in their stated bits. The verifier imposes no distribution test. Only the honest prover needs these coins. A witness hint writes a word before the corresponding instruction. It does not increment the memory count. Fill unused memory specified below by hints too, including the last cell so the execution uses exactly `N` cells. All counts, addresses, flags, program counters and frames are public. An extra row cannot affect the verdict.

## Where the blocks land

The placement in `crates/verifier/src/layout.rs` and `stack_offsets` sorts by decreasing size and breaks ties by index. The stack begins with four regions of length `8L`, one per memory limb and then the final counts. All other columns fit in lane 32. Their sizes sum to less than `32m`. The terms in units of cells are `2m` for the bytecode counts, `64·4096` for `q_keccak`, `15m + 15m/2` for arithmetic, `35·4096` for the remaining committed hash columns, `14·8192` for jumps, `15·2048` for dereferences and `8·2048` for sets. The stack has log size 29 and 33 committed lanes. Lane 32 starts with public bytecode counts. Write `V` for the entire lane, including its zero suffix. The last 31 lanes are zero.

The two bus sides have depth 27. Each starts with memory. Measure the following offsets from its end, in units of `m`.

| Interval | Block |
| --- | --- |
| `[0,2)` | Bytecode |
| `[2,4)` | Multiplication state and bytecode |
| `[4,5)`, `[5,6)`, `[6,7)` | Multiplication inputs A and B, then result C |
| `[7,8)` | Addition state and bytecode |
| `[8,9)` | Addition inputs A and B together |
| `[9,9.5)` | Addition result C |
| `[9.5,9.65625)` | Jumps |
| `[9.65625,10.15625)` | Permutations |
| Inside `[10.15625,11)` | Sets, dereferences, the boundary state and padding |

The count tree is public. In every row the variable part of a push equals that of its pull. On a single access at a fresh address the four fingerprint values are particularly simple. Put `X = β + α₀g + α₁g^address + α₂ + a(x)`, where `a(x) = α₃x₀ + α₄x₁ + α₅x₂` on the three limbs of the word, and `d = α₂(g+1)`. The memory push and table pull are `X`. The memory pull and table push are `X+d`. Require `a` invertible over `K` and `d ≠ 0`. In unused memory both sides are `X`. All the `X` of independent fresh words are uniform in `E`. A zero fingerprint anywhere on these two sides costs at most `2^28/|E|` before the tape test, by the independent `β`.

## Arithmetic rows and addresses

Divide the first `4m` memory cells into blocks of 256. For `0 ≤ i < 1024` call the four blocks in group `i`, in order, `P_i, Q_i, R_i, S_i`. Put the real work in this region too. Leave cells `0,1` for the public input. Leave the rest of the first `L` memory cells public, for example zero. The seven other intervals of length `L` in memory hold independent unused words.

Divide both multiplication input columns into blocks `A_i, B_i` of 256 rows with the same indices. A fresh read in `A_i` means `x·0 = 0` with a fresh address for `x` and public zero addresses for the other operands. A fresh read in `B_i` means `0·x = 0`. Each such word uses one location in the named memory block. Use indices modulo 1024.

### Rows for the linear calculation

1. Reserve the rows of residue 15 modulo 16 throughout the multiplication table. In block `i` the eight rows `16k+15` for `k` in `positions(i)` of [rank.py](rank.py) are fresh reads in A from `P_i`. The other eight are `0·1 = 0`.
2. For each residue 0 to 14 in each block use one fresh A read from `Q_i` and one fresh B read from `S_i`. Use different rows. Place these after reserving the rows in the next subsection.
3. Include at least eight fresh A reads per edge to `P_i, Q_i, P_(i+1)` and eight fresh B reads per edge to `R_i, S_i, R_(i+1)`. Count the preceding reads and the ones in the next subsection. Add eight B reads from `Q_0` in block 1023. These edges connect the two rings.
4. In at least 64 other rows copy a fresh word with `x·1 = x` to a different fresh address. For at least 64 addition rows use `x+y = z` with two fresh independent inputs and a fresh address for the result. Use at least 96 dummy jumps with independent destination and frame in six aligned groups of 16. Keep the taken jump separate.

### Rows for products of 4, 16 and 64 leaves

In every even group `i` except group 0 use four fresh reads from `P_i` in `A_i`. Their offsets on both sides are `84c`, for `c = 0,1,2,3`. These offsets have base four digits `ccc0`. For each of these four reads and each `s = 4,16,64` use two more fresh reads at offsets in the same aligned group of `s`, in the other children of size `s/4`. Use the following choices on the two sides.

- In `A_i` these 24 reads come from `Q_i`.
- In `P_i` these 24 locations supply reads in `A_(i-1)`.

Choose the offsets by changing the digit of weight `s/4` to each of the next two digits modulo four, leaving the rest unchanged. Thus all 28 offsets on a side are distinct and avoid residue 15. The other ends of the 24 reads can use any free positions in the named block, avoiding residue 15 in the table. Allocate all other positions in increasing order where a choice remains. No reserved address is used twice.

### Space

Leave at least eight unused cells per memory block. Fill each of these and all the reserved unused half blocks by independent uniform extension words. In every `R_i` leave offsets 128 to 255 unused. In sixteen `S_i` use offsets 128 to 255 for the fresh dereference locals. Map each consecutive aligned group of 128 dereference rows to one of these intervals, in order. Reserve these intervals first. Give the ordinary work the rest. The choices need only a fixed, public allocation. The proof applies to schedules fitting it. In particular all of the prescribed dummy multiplication rows fit. Even a block with 28 prescribed offsets has fewer than 16 occurrences of any one residue among those offsets, leaving space for the two reads per residue. Use the spare slots for the single access edges and the copies. The [schedule](schedule.md) gives the precise interface to the child calculation.
