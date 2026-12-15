module

/-!
# A pure Lean specification of `stack_offsets`

`stackOffsets sizes` lays out blocks of `2 ^ sizes[i]` end to end, largest first and ties by index, and gives their
offsets and the log size of their total, `log2Ceil`. It specifies `verifier::multilinear::stack_offsets`
(`crates/verifier/src/multilinear.rs`) for totals below `2 ^ 64`, where the Rust sum does not wrap.

The definitions of `bitLength`, `log2Ceil` and `stackOffsets` restate the statement's
(`LeanVM.bitLength` and `LeanVM.log2Ceil` in `formal/Statement/Keccak.lean`, `LeanVM.Protocol.Verifier.stackOffsets`
in `formal/Statement/Verifier/Layout.lean`), restated because this project requires Kraken alone, not `Statement`.
In the gate, `formal/tools/spec-copy-check.sh` checks that they elaborate to the statement's kernel declarations, and
`formal/tools/spec-copy-scan.py` that this module holds no other command but its namespace's and the guards and that
the package holds no command that changes how this module's names elaborate.

The first `#guard`s below evaluate `stackOffsets` on the inputs of the stub's cases of at most 96 entries
(`replay/start-stack-table.S`) and compare it with each case's expected offsets and log size. `replay.sh` runs the
linked Rust on the same cases and checks its result against the same words, so the guards tie the specification to
the native runs. The last four evaluate it on small inputs that no stub case covers, with results worked from the
definition: one block of `2 ^ 1`, two equal blocks placed by index, a larger block placed before an earlier smaller
one, and three blocks whose total, `3`, is no power of two. `spec-copy-scan.py` also checks that each guard's lists
are the stub's words or those of the small inputs.
-/

@[expose] public section

namespace StackOffsetsX64.StackOffsetsSpec

/-- The number of bits of `n`, zero for zero. -/
def bitLength (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1

/-- `log2_ceil`: the bit length of `value - 1`, the least `h` with `value ≤ 2 ^ h`, and zero for zero. -/
def log2Ceil (value : Nat) : Nat := bitLength (value - 1)

/-- `stack_offsets`: blocks of `2 ^ size` laid end to end, largest first, ties by index; their offsets, and the
log size of the total. -/
def stackOffsets (sizes : List Nat) : List Nat × Nat :=
  let size := fun i ↦ sizes.getD i 0
  let order := (List.range sizes.length).mergeSort fun i j ↦
    decide (size j < size i) || (decide (size i = size j) && decide (i ≤ j))
  let placed := order.foldl (fun (acc : List Nat × Nat) i ↦
    (acc.1.set i acc.2, acc.2 + 2 ^ size i)) (List.replicate sizes.length 0, 0)
  (placed.1, log2Ceil placed.2)

end StackOffsetsX64.StackOffsetsSpec

open StackOffsetsX64.StackOffsetsSpec

#guard stackOffsets [] == ([], 0)
#guard stackOffsets [0] == ([0], 0)
#guard stackOffsets [63] == ([0], 63)
#guard stackOffsets [2, 1, 2, 0] == ([0, 8, 4, 10], 4)
#guard stackOffsets [0, 2, 4, 0, 2, 4, 0, 2, 4, 0, 2, 4, 0, 2, 4, 0, 2, 4, 0, 2, 4, 0, 2, 4, 0, 2, 4, 0, 2, 4, 0, 2,
    4, 0, 2, 4, 0, 2, 4, 0, 2, 4, 0, 2, 4, 0, 2, 4, 0, 2, 4, 0, 2, 4, 0, 2, 4, 0, 2, 4, 0, 2, 4, 0, 2, 4, 0, 2, 4, 0,
    2, 4, 0, 2, 4, 0, 2, 4, 0, 2, 4, 0, 2, 4, 0, 2, 4, 0, 2, 4, 0, 2, 4, 0, 2, 4] == ([640, 512, 0, 641, 516, 16, 642,
    520, 32, 643, 524, 48, 644, 528, 64, 645, 532, 80, 646, 536, 96, 647, 540, 112, 648, 544, 128, 649, 548, 144, 650,
    552, 160, 651, 556, 176, 652, 560, 192, 653, 564, 208, 654, 568, 224, 655, 572, 240, 656, 576, 256, 657, 580, 272,
    658, 584, 288, 659, 588, 304, 660, 592, 320, 661, 596, 336, 662, 600, 352, 663, 604, 368, 664, 608, 384, 665, 612,
    400, 666, 616, 416, 667, 620, 432, 668, 624, 448, 669, 628, 464, 670, 632, 480, 671, 636, 496], 10)
#guard stackOffsets [0, 7, 5, 2, 2, 7, 4, 6, 4, 6, 6, 6, 8, 5, 3, 0, 0, 6, 3, 5, 3, 4, 4, 4, 7, 5, 1, 0, 7, 5, 0, 4,
    0, 2, 4, 2, 6, 1, 1, 5, 7, 4, 8, 3, 8, 2, 0, 2, 5, 3, 1, 3, 3, 3, 0, 7, 5, 7, 2, 2, 0, 6, 8, 5, 1, 7, 4, 1, 8, 5,
    5, 0, 3, 1, 2, 1, 3, 1, 1, 5, 5, 7, 0, 3, 7, 6, 6, 6, 8, 5, 4, 8, 0, 3] == ([4472, 1792, 3712, 4416, 4420, 1920,
    4160, 3072, 4176, 3136, 3200, 3264, 0, 3744, 4320, 4473, 4474, 3328, 4328, 3776, 4336, 4192, 4208, 4224, 2048,
    3808, 4452, 4475, 2176, 3840, 4476, 4240, 4477, 4424, 4256, 4428, 3392, 4454, 4456, 3872, 2304, 4272, 256, 4344,
    512, 4432, 4478, 4436, 3904, 4352, 4458, 4360, 4368, 4376, 4479, 2432, 3936, 2560, 4440, 4444, 4480, 3456, 768,
    3968, 4460, 2688, 4288, 4462, 1024, 4000, 4032, 4481, 4384, 4464, 4448, 4466, 4392, 4468, 4470, 4064, 4096, 2816,
    4482, 4400, 2944, 3520, 3584, 3648, 1280, 4128, 4304, 1536, 4483, 4408], 13)
#guard stackOffsets [0, 7, 5, 2, 2, 7, 4, 6, 4, 6, 6, 6, 8, 5, 3, 0, 0, 6, 3, 5, 3, 4, 4, 4, 7, 5, 1, 0, 7, 5, 0, 4,
    0, 2, 4, 2, 6, 1, 1, 5, 7, 4, 8, 3, 8, 2, 0, 2, 5, 3, 1, 3, 3, 3] == ([2240, 768, 1792, 2208, 2212, 896, 2016,
    1408, 2032, 1472, 1536, 1600, 0, 1824, 2144, 2241, 2242, 1664, 2152, 1856, 2160, 2048, 2064, 2080, 1024, 1888,
    2232, 2243, 1152, 1920, 2244, 2096, 2245, 2216, 2112, 2220, 1728, 2234, 2236, 1952, 1280, 2128, 256, 2168, 512,
    2224, 2246, 2228, 1984, 2176, 2238, 2184, 2192, 2200], 12)
#guard stackOffsets [0, 7, 5, 2, 2, 7, 4, 6, 4, 6, 6, 6, 8, 5, 3, 0, 0, 6, 3, 5, 3, 4, 4, 4, 7, 5, 1, 0, 7, 5, 0, 4,
    0, 2, 4, 2, 6, 1, 1, 5, 7, 4, 8, 3, 8] == ([2166, 768, 1792, 2144, 2148, 896, 1984, 1408, 2000, 1472, 1536, 1600,
    0, 1824, 2112, 2167, 2168, 1664, 2120, 1856, 2128, 2016, 2032, 2048, 1024, 1888, 2160, 2169, 1152, 1920, 2170,
    2064, 2171, 2152, 2080, 2156, 1728, 2162, 2164, 1952, 1280, 2096, 256, 2136, 512], 12)
#guard stackOffsets [1] == ([0], 1)
#guard stackOffsets [0, 0] == ([0, 1], 1)
#guard stackOffsets [0, 1] == ([2, 0], 2)
#guard stackOffsets [0, 0, 0] == ([0, 1, 2], 2)
