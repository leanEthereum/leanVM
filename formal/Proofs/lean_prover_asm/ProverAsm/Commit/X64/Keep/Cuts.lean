module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverAsm.Statement.Runtime
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `commit_keeping` inlined into `cpu::prove_execution`: the fragment's cuts

The fragment of `ProverAsm.Statement.Commit.X64.proveCommitLoc`, from directive 3267 of
`ProverX64V3Clmul.Prove.CpuProveExecution.code` (`movq 1992(%rsp), %r13`, pinned assembly line 103586) to
directive 3673 (`leaq 960(%rsp), %rdi`, line 104003). Its calls, each with the directive it returns to:

| directive | callee | back at |
| --- | --- | --- |
| 3313 | `MerkleBuilder::new` (the builder at `1344(%rsp)`) | 3314 |
| 3316 | `AdditiveNttF64::standard` (the table at `1712(%rsp)`) | 3317 |
| 3496 | `malloc` through the GOT (the window's words) | 3497 |
| 3567 | `AdditiveNttF64::transform`, once per window (the loop at `.LBB325_553`, 3539) | 3568 |
| 3614 | `free` through the GOT (the deferred plan with nothing kept) | 3615 |
| 3630 | `memcpy(480(%rsp), 1344(%rsp), 328)` through the GOT, the builder's copy | 3631 |
| 3633 | `MerkleBuilder::finish` (the tree at `240(%rsp)`) | 3634 |

The sink `transform` calls is `commit_keeping`'s closure (`.Lanon.8452a034753561ef8dfe2924a1481160.188`'s `call`
slot, `movq (%rdi), %rdi; jmp MerkleBuilder::absorb`), its environment the word at `296(%rsp)` holding the
builder's address. `TOPOLOGY`'s `Once` word (`+16`) is `0` (`TopologyAt`), so the branch to its
`OnceLock::initialize` (`.LBB325_1168`) folds away. The other exits are panics (`.LBB325_1078` to `_1140`,
`_1283`, `_1284`) and `handle_error` (`.LBB325_541`, after a failed `malloc` at `_1286`).

The cuts: `c0` the start (3267); `cN` after `new`; `cS` after `standard`; `cM` after `malloc`; `cL` the loop's
head; `cT` after `transform`; `cFr` at `free`'s call (3614), whose return is not `memcpy`'s; `cF` after `free`;
`cC` after `memcpy`; `cX` after `finish`; `cY` at the root's load (3639), where the root's 32 bytes become a
region; `cE` the stop (3673). A walk's calls return to its cut's `ret`, so the
calls of stop entries are cuts too (`stopSites`), each run on its own (`Keep.Stops`).

The regions: 0 the enclosing frame, from the callees' return slot 8 bytes below RSP to `2888` above it (the slots
the fragment reads and writes, up to `ProverData`'s `row_words` at `2880`), so that frame slot `o(%rsp)` is offset
`o + 8` of region 0 (`fsz = 8`: ghost 17 is RSP − 8); 1 `TOPOLOGY`'s 20 bytes; 2, 3, 4 the GOT
slots of `malloc`, `free`, `memcpy`, read-only label regions. From the windows' loop on (`cL`)
`TOPOLOGY` is dropped (`rsL`: the GOT slots are regions 1, 2, 3): nothing after the plan reads it. Ghosts
from 22: the live-in frame words `136` (`log_inv_rate`, 22), `1832` (the message's buffer, 23), `1840` (its
length, 24), `1992` (`log_n`, 25), `2000` (the lane blocks, 26), `920` (`2^63 - 8`, 27), `1696` (28).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- A jump table of the code the fragment runs: its own jumps and those of the panic blocks from
directive 6800 on (`jumpTable code` restricted, so that the kernel never searches the whole function). -/
def jt : List (Nat × Nat) :=
  [(3269, 6988), (3280, 6996), (3282, 7001), (3289, 7007), (3293, 7016), (3320, 6852), (3326, 3332), (3331, 3337),
   (3343, 7026), (3347, 6864), (3354, 3401), (3367, 3374), (3376, 3404), (3379, 7374), (3395, 6864), (3400, 3406),
   (3403, 3469), (3415, 3466), (3419, 3469), (3436, 3469), (3442, 3447), (3446, 2229), (3450, 3443), (3453, 3443),
   (3458, 3443), (3465, 3443), (3484, 3489), (3488, 8023), (3492, 3504), (3499, 7863), (3503, 3507), (3509, 7207),
   (3517, 7846), (3522, 3527), (3526, 3531), (3534, 7213), (3573, 3539), (3576, 3592), (3591, 3622), (3598, 7846),
   (3606, 3616), (3611, 3622), (3615, 3622), (3636, 7853), (6805, 8023), (6813, 8023), (6816, 6839), (6821, 6839),
   (6829, 8023), (6834, 6839), (6842, 8023), (6851, 8023), (6856, 6872), (6863, 8023), (6874, 8023), (6881, 8023),
   (6887, 6895), (6899, 8023), (6904, 6909), (6912, 8023), (6919, 8023), (6923, 1885), (6926, 2393), (6929, 2461),
   (6936, 3036), (6943, 3068), (6950, 3099), (6957, 3130), (6964, 3161), (6971, 3192), (6979, 3224), (6987, 3257),
   (6995, 7021), (7000, 7011), (7006, 7021), (7015, 8023), (7025, 8023), (7033, 8023), (7039, 8023), (7043, 1895),
   (7051, 1906), (7058, 1911), (7069, 8023), (7077, 8023), (7084, 1963), (7090, 1968), (7100, 8023), (7111, 1985),
   (7112, 1990), (7125, 2009), (7126, 1999), (7129, 2181), (7132, 2471), (7139, 2482), (7145, 2487), (7155, 8023),
   (7162, 8023), (7169, 2537), (7175, 2542), (7185, 8023), (7194, 2559), (7195, 2564), (7205, 2581), (7206, 2572),
   (7212, 8023), (7220, 8023), (7226, 8023), (7234, 3716), (7239, 8023), (7244, 8023), (7250, 1152), (7252, 1152),
   (7258, 1164), (7260, 1164), (7266, 1978), (7268, 1978), (7274, 1990), (7276, 1990), (7279, 2194), (7286, 2206),
   (7293, 2211), (7304, 8023), (7311, 8023), (7318, 2262), (7324, 2267), (7334, 8023), (7347, 2284), (7348, 2289),
   (7360, 2336), (7361, 2297), (7365, 2552), (7367, 2552), (7371, 2564), (7373, 2564), (7376, 3380), (7387, 4291),
   (7399, 4309), (7408, 4325), (7415, 8023), (7418, 7435), (7423, 7437), (7427, 7435), (7432, 7437), (7439, 8023),
   (7446, 5854), (7452, 8023), (7456, 7517), (7461, 8023), (7464, 593), (7472, 2277), (7474, 2277), (7482, 2289),
   (7484, 2289), (7495, 8023), (7506, 6230), (7513, 8023), (7522, 8023), (7527, 8023), (7532, 8023), (7536, 7563),
   (7541, 8023), (7546, 8023), (7551, 7581), (7560, 8023), (7567, 8023), (7572, 8023), (7578, 7584), (7590, 8023),
   (7595, 8023), (7600, 8023), (7605, 8023), (7609, 7617), (7613, 7617), (7621, 8023), (7631, 8023), (7634, 632),
   (7638, 632), (7642, 632), (7646, 632), (7650, 632), (7654, 632), (7658, 632), (7662, 632), (7666, 632),
   (7670, 632), (7674, 632), (7678, 632), (7682, 632), (7686, 632), (7690, 632), (7694, 632), (7698, 632),
   (7702, 632), (7706, 632), (7710, 632), (7714, 632), (7718, 632), (7722, 632), (7726, 632), (7730, 632),
   (7734, 632), (7739, 632), (7742, 7820), (7745, 7820), (7748, 7820), (7751, 7820), (7754, 7820), (7757, 7820),
   (7760, 7820), (7763, 7820), (7766, 7820), (7769, 7820), (7772, 7820), (7775, 7820), (7778, 7820), (7781, 7820),
   (7784, 7820), (7787, 7820), (7790, 7820), (7793, 7820), (7796, 7820), (7799, 7820), (7802, 7820), (7805, 7820),
   (7808, 7820), (7811, 7820), (7814, 7820), (7817, 7820), (7824, 8023), (7828, 8023), (7835, 8023), (7840, 8023),
   (7845, 8023), (7852, 8023), (7857, 8023), (7862, 8023), (7866, 3486), (7873, 907), (7878, 8023), (7885, 8023),
   (7890, 8023), (7895, 8023), (7898, 8005), (7900, 7912), (7906, 8023), (7909, 8005), (7911, 7946), (7914, 7554),
   (7919, 8023), (7924, 8023), (7929, 8023), (7934, 8023), (7940, 8023), (7945, 8023), (7956, 8016), (7964, 7998),
   (7970, 7584), (7974, 7982), (7978, 7982), (7985, 8023), (7991, 8023), (7997, 8023), (8004, 7576), (8015, 8023),
   (8029, 8854), (8033, 8036), (8035, 8916), (8040, 8916), (8043, 8732), (8050, 8296), (8054, 8066), (8057, 8161),
   (8060, 8757), (8070, 8434), (8072, 8430), (8077, 8082), (8087, 8434), (8092, 8097), (8099, 8110), (8101, 8105),
   (8107, 8110), (8112, 8600), (8115, 8600), (8118, 8603), (8123, 8765), (8126, 8760), (8129, 8765), (8134, 8795),
   (8139, 8939), (8141, 8216), (8145, 8723), (8150, 8238), (8152, 8243), (8155, 8267), (8163, 8166), (8165, 8854),
   (8170, 8854), (8173, 8606), (8177, 8299), (8180, 8299), (8183, 8299), (8187, 8318), (8188, 8939), (8193, 8624),
   (8199, 8207), (8202, 8207), (8212, 8358), (8214, 8338), (8218, 8459), (8220, 8222), (8224, 8529), (8227, 8566),
   (8232, 8847), (8237, 8241), (8240, 8847), (8246, 8847), (8249, 8629), (8252, 8350), (8255, 8945), (8260, 8977),
   (8264, 8267), (8269, 8275), (8272, 8939), (8274, 8937), (8277, 8282), (8281, 8270), (8284, 8278), (8287, 8278),
   (8290, 9019), (8292, 8426), (8301, 8308), (8303, 8313), (8306, 8318), (8307, 8939), (8312, 8304), (8317, 8939),
   (8320, 8937), (8324, 8852), (8326, 8752), (8328, 8793), (8333, 8812), (8336, 8737), (8341, 8443), (8343, 8963),
   (8346, 8350), (8352, 8355), (8361, 8942), (8366, 8737), (8372, 8831), (8374, 8379), (8377, 8462), (8382, 8854),
   (8385, 8854), (8388, 8798), (8393, 8415), (8395, 8455), (8404, 8400), (8409, 8415), (8414, 8410), (8419, 8459),
   (8424, 8723), (8428, 8710), (8437, 8867), (8440, 8939), (8447, 8344), (8448, 8963), (8453, 8485), (8465, 8723),
   (8474, 8470), (8479, 8485), (8484, 8480), (8495, 8836), (8500, 8525), (8505, 8529), (8514, 8510), (8519, 8525),
   (8524, 8520), (8532, 8573), (8537, 8562), (8542, 8566), (8551, 8547), (8556, 8562), (8561, 8557), (8570, 8812),
   (8575, 8583), (8581, 8639), (8582, 8588), (8587, 8639), (8592, 8642), (8593, 8645), (8597, 8812), (8602, 8606),
   (8614, 8874), (8621, 8840), (8626, 8629), (8632, 8358), (8638, 8588), (8641, 8645), (8652, 8843), (8656, 8642),
   (8657, 8645), (8661, 8664), (8674, 8869), (8679, 8706), (8686, 8743), (8695, 8691), (8700, 8706), (8705, 8701),
   (8716, 8745), (8717, 9059), (8720, 8358), (8725, 8836), (8729, 8732), (8734, 8737), (8740, 8754), (8749, 9062),
   (8750, 9065), (8756, 8772), (8762, 8765), (8771, 8795), (8776, 8781), (8780, 8757), (8783, 8786), (8788, 8777),
   (8791, 8777), (8802, 8882), (8805, 8942), (8809, 8812), (8816, 8847), (8818, 8845), (8822, 8825), (8827, 9068),
   (8833, 8836), (8842, 8847), (8850, 8977), (8858, 8900), (8862, 8865), (8876, 8879), (8888, 8894), (8892, 8942),
   (8893, 8945), (8896, 8950), (8899, 8950), (8902, 8908), (8907, 8859), (8910, 8904), (8913, 8904), (8918, 8925),
   (8920, 8930), (8923, 8939), (8924, 8935), (8929, 8921), (8934, 8939), (8947, 8950), (8962, 8344), (8967, 8347),
   (8968, 8350), (8972, 8996), (8980, 8986), (8985, 8992), (8988, 8982), (8991, 8982), (8995, 9021), (9000, 9006),
   (9005, 8973), (9008, 9002), (9011, 9002), (9015, 9031), (9023, 9026), (9025, 9051), (9030, 9051), (9036, 9042),
   (9041, 9016), (9044, 9038), (9047, 9038), (9053, 9056), (9058, 9065), (9061, 9065), (9072, 9082), (9081, 9076),
   (9085, 9088), (9091, 9094), (9106, 9062), (9107, 9065)]

/-- The calls of stop entries: `panic_fmt` (7024, 6873), `assert_failed` (7014, 7032, 7219), `panic` (7211),
`expect_failed` (7851), `handle_error` (3487), `panic_bounds_check` (7856). -/
def stopSites : List Nat := [3487, 6873, 7014, 7024, 7032, 7211, 7219, 7851, 7856]

/-- The cuts' directives. -/
def cuts : List Nat :=
  [3314, 3317, 3337, 3374, 3400, 3469, 3497, 3539, 3568, 3614, 3615, 3631, 3634, 3639, 3673] ++ stopSites

/-- The regions of the cuts up to `cM`: the frame, `TOPOLOGY`, the GOT slots. -/
def rsF : List (Nat × Nat) := [(17, 2896), (18, 20), (19, 8), (20, 8), (21, 8)]

/-- The label regions. -/
def labsF : List (Label × Nat) :=
  [(ProverAsm.Runtime.topologyLabel, 1), (gotLabel "malloc", 2), (gotLabel "free", 3), (gotLabel "memcpy", 4)]

/-- `TOPOLOGY`'s `Once` word and the GOT slots' words. -/
def fixedW : List Write :=
  [⟨1, 16, 4, .lit 0⟩, ⟨2, 0, 8, .label "malloc"⟩, ⟨3, 0, 8, .label "free"⟩, ⟨4, 0, 8, .label "memcpy"⟩]

/-- From the windows' loop on (`cL`), the regions without `TOPOLOGY`, which the fragment reads only up to the
plan: the frame and the GOT slots. `transform`'s dispatch may write memory `FragmentFrame` does not put
`TOPOLOGY` apart from (the workers' scratches), and nothing after it reads `TOPOLOGY`. -/
def rsL : List (Nat × Nat) := [(17, 2896), (19, 8), (20, 8), (21, 8)]

/-- The label regions from `cL` on. -/
def labsL : List (Label × Nat) := [(gotLabel "malloc", 1), (gotLabel "free", 2), (gotLabel "memcpy", 3)]

/-- The GOT slots' words from `cL` on. -/
def gotW : List Write := [⟨1, 0, 8, .label "malloc"⟩, ⟨2, 0, 8, .label "free"⟩, ⟨3, 0, 8, .label "memcpy"⟩]

/-- The live-in frame words. -/
def inW : List Write :=
  [⟨0, 144, 8, .var 22⟩, ⟨0, 928, 8, .var 27⟩, ⟨0, 1704, 8, .var 28⟩, ⟨0, 1840, 8, .var 23⟩,
    ⟨0, 1848, 8, .var 24⟩, ⟨0, 2000, 8, .var 25⟩, ⟨0, 2008, 8, .var 26⟩]

/-- **The start**: RSP 8 into the frame, RBP `2^61 - 1` (ghost 5's value, a live-in); `new` returns to 3314. -/
def c0 : Cut2 where
  i := 3267
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbp, .var Reg64.rbp.idx)]
  words := fixedW ++ inW
  labels := labsF
  ro := [1, 2, 3, 4]
  ret := 3314

/-- The frame's ranges `(0, lo, hi)` the fragment may change (`proveCommitLoc`'s `frame` and its results, each
`+ 8`), and the callees' return slot at `0`. -/
def dirtyF : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 8, 16), (0, 88, 96), (0, 104, 112), (0, 112, 120), (0, 120, 128), (0, 128, 136), (0, 152, 160),
    (0, 168, 176), (0, 200, 208), (0, 248, 288), (0, 304, 312), (0, 328, 400), (0, 488, 816), (0, 1272, 1312),
    (0, 1352, 1680), (0, 1720, 1768), (0, 2696, 2728), (0, 2728, 2800), (0, 2800, 2848), (0, 2848, 2888),
    (0, 2888, 2896)]

/-- The words `new`'s set-up leaves: `n_lanes` (`112`, ghost 32), the message's length and buffer (`144`,
`160`), `row_words` (`192`, ghost 33). -/
def setupW : List Write :=
  [⟨0, 120, 8, .var 32⟩, ⟨0, 152, 8, .var 24⟩, ⟨0, 168, 8, .var 23⟩, ⟨0, 200, 8, .var 33⟩]

/-- The callee-saved registers from `new` on: RBX `log_n - 6 + log_inv_rate` (ghost 29), R12 `n_lanes - 1`
(30), R13 `log_n`, R14 the builder, R15 RBX's low six bits (31), RBP as at the start. -/
def savedR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .var 29), (.rbp, .var Reg64.rbp.idx), (.r12, .var 30), (.r13, .var 25),
    (.r14, .ptr 0 1352), (.r15, .var 31)]

/-- **After `new`**; `standard` returns to 3317. -/
def cN : Cut2 where
  i := 3314
  rs := rsF
  regs := savedR
  words := fixedW ++ inW ++ setupW
  dirty := dirtyF
  labels := labsF
  ro := [1, 2, 3, 4]
  ret := 3317

/-- **After `standard`**; `malloc` returns to 3497. -/
def cS : Cut2 where
  i := 3317
  rs := rsF
  regs := savedR
  words := fixedW ++ inW ++ setupW
  dirty := dirtyF
  labels := labsF
  ro := [1, 2, 3, 4]
  ret := 3497

/-- The builder's address at `296` (`304` in the frame), from `standard` on. -/
def builderW : Write := ⟨0, 304, 8, .ptr 0 1352⟩

/-- **After the division of the message's length by `n_lanes`** (`.LBB325_518`, 3337), its quotient in R8
(ghost 34); RCX the length, RSI `n_lanes`, RDI `row_words`. -/
def cQ : Cut2 where
  i := 3337
  rs := rsF
  regs := savedR ++ [(.rcx, .var 24), (.rsi, .var 32), (.rdi, .var 33), (.r8, .var 34)]
  words := fixedW ++ inW ++ setupW ++ [builderW]
  dirty := dirtyF
  labels := labsF
  ro := [1, 2, 3, 4]
  ret := 3497

/-- The words the shape checks leave: `log_n` at `120` (`128`), the row count `n_rows` at `320` (`328`, ghost
34), `n_rows · n_lanes` at `480` (`488`). -/
def shapeW : List Write :=
  [⟨0, 128, 8, .var 25⟩, ⟨0, 328, 8, .var 34⟩, ⟨0, 488, 8, .bin .mul .W64 (.var 34) (.var 32)⟩]

/-- **The thread count's branch** (`.LBB325_523`, 3374): RBP and R8 `n_rows` (ghost 34), RBX its log
(`tzcnt`, ghost 35), R12 the deep pass's log (ghost 36), R14 `RBX + log_inv_rate` (ghost 37). -/
def cR : Cut2 where
  i := 3374
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 35), (.rbp, .var 34), (.r12, .var 36), (.r13, .var 25),
    (.r14, .var 37), (.r15, .var 31), (.rsi, .var 32), (.rdi, .var 33), (.r8, .var 34)]
  words := fixedW ++ inW ++ setupW ++ [builderW] ++ shapeW
  dirty := dirtyF
  labels := labsF
  ro := [1, 2, 3, 4]
  ret := 3497

/-- **The deep pass's parallel log** (`.LBB325_529`, 3400): RAX `planParLog` (ghost 45), the rest as at `cR`. Past
`cR` the word at `320` holds the pool's thread count rounded up, not `n_rows`. -/
def cD : Cut2 where
  i := 3400
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 45), (.rbx, .var 35), (.rbp, .var 34), (.r8, .var 34), (.r12, .var 36),
    (.r13, .var 25), (.r14, .var 37)]
  words := fixedW ++ inW ++ setupW ++ [builderW, ⟨0, 128, 8, .var 25⟩]
  dirty := dirtyF
  labels := labsF
  ro := [1, 2, 3, 4]
  ret := 3497

/-- **The plan** (`.LBB325_539`, 3469): R15 the by-halves flag (ghost 38), RCX a dead value (ghost 39), R8
`n_rows`, RDI `row_words`, RBP `2^61 - 1` (ghost 44: the start's RBP from `cQ`, a literal from `cD`). -/
def cP : Cut2 where
  i := 3469
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 44), (.r8, .var 34), (.rdi, .var 33),
    (.r15, .var 38), (.rcx, .var 39)]
  words := fixedW ++ inW ++ setupW ++ [builderW, ⟨0, 128, 8, .var 25⟩]
  dirty := dirtyF
  labels := labsF
  ro := [1, 2, 3, 4]
  ret := 3497

/-- `log_inv_rate`'s low six bits, the shift count of `1 << log_inv_rate`. -/
def rate63 : Sym := .bin .and .W32 (.var 22) (.lit 63)

/-- The windows' rows over `n_rows`, `(1 << rate63) >> b` (`b` the by-halves flag, ghost 38): `2^(ρ - b)`. -/
def heldS : Sym := .bin .shr .W64 (.bin .shl .W64 (.lit 1) rate63) (.var 38)

/-- The window's word count, `n_rows · row_words · heldS` (ghosts 34, 33; `imulq`, wrapping). -/
def wordsS : Sym := .bin .mul .W64 (.bin .mul .W64 (.var 34) (.var 33)) heldS

/-- The window's bytes, `malloc`'s size: `wordsS · 8`. -/
def bytesS : Sym := .bin .mul .W64 wordsS (.lit 8)

/-- RBP in the windows' loop: `n_rows` (ghost 34) with its low byte whether the window has `2^23` words or more
(ghost 43), the byte `transform`'s window takes at `40`. -/
def onRowsS : Sym :=
  .bin .merge .W8 (.var 34) (.ite (.not (.cmp .ult .W64 (.var 43) (.lit 8388608))) (.lit 1) (.lit 0))

/-- A window's rows, `heldS · n_rows`. -/
def winRowsS : Sym := .bin .mul .W64 heldS (.var 34)

/-- The windows, `2^ρ` over `heldS` rounded up: `(1 << rate63) >> (rate63 - b)`, plus one if `heldS - 1` has
bit `rate63`. -/
def winsS : Sym :=
  .bin .add .W64 (.bin .shr .W64 (.bin .shl .W64 (.lit 1) rate63) (.bin .sub .W32 rate63 (.un (.zext .W8) .W32 (.var 38))))
    (.ite (.cmp .bit .W64 (.bin .add .W64 heldS (.lit 18446744073709551615)) rate63) (.lit 1) (.lit 0))

/-- **After `malloc`** of the window's words (3497): RAX the block (ghost 42), RBX `rate63`, RBP `n_rows`,
R13 the windows of the domain's half or whole (`heldS`), R14 `1 << rate63`, R15 the by-halves flag; the
window's word count at `104` (`112`, ghost 43). -/
def cM : Cut2 where
  i := 3497
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 42), (.rbx, rate63), (.rbp, .var 34), (.r13, heldS),
    (.r14, .bin .shl .W64 (.lit 1) rate63), (.r15, .var 38)]
  words := fixedW ++ inW ++ setupW ++ [builderW, ⟨0, 128, 8, .var 25⟩, ⟨0, 112, 8, .var 43⟩]
  dirty := dirtyF
  labels := labsF
  ro := [1, 2, 3, 4]
  ret := 3497

/-- The words of the loop: `log_n` at `120`, the deferred plan's check at `80` (`88`, ghost 49), the window's
buffer at `96` (`104`, ghost 42) and word count at `104` (`112`, ghost 43). -/
def loopW : List Write :=
  [⟨0, 128, 8, .var 25⟩, ⟨0, 88, 8, .var 49⟩, ⟨0, 104, 8, .var 42⟩, ⟨0, 112, 8, .var 43⟩]

/-- The loop's registers: RBX the sink's environment (`296`), RBP its low byte the `on_rows` flag (ghost 46),
R12 the window (`320`), R13 the window's rows (ghost 47), R14 the source (`240`), R15 the windows left (ghost
48). -/
def loopR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .ptr 0 304), (.rbp, .var 46), (.r12, .ptr 0 328), (.r13, .var 47),
    (.r14, .ptr 0 248), (.r15, .var 48)]

/-- **The windows' loop head** (`.LBB325_553`, 3539); `transform` returns to 3568. -/
def cL : Cut2 where
  i := 3539
  rs := rsL
  regs := loopR
  words := gotW ++ inW ++ setupW ++ [builderW] ++ loopW
  dirty := dirtyF
  labels := labsL
  ro := [1, 2, 3]
  ret := 3568

/-- **After `transform`** (3568), R15 the windows left after this one; `memcpy` returns to 3631. -/
def cT : Cut2 where
  i := 3568
  rs := rsL
  regs := loopR
  words := gotW ++ inW ++ setupW ++ [builderW] ++ loopW
  dirty := dirtyF
  labels := labsL
  ro := [1, 2, 3]
  ret := 3631

/-- The plan `transform` returned, five words at `320 + 8` (`336` in the frame, ghosts 52 to 56): the
codeword's `log_d`, `num_ntts`, `start`, `deep_start`, `max_g`. -/
def planW : List Write :=
  [⟨0, 336, 8, .var 52⟩, ⟨0, 344, 8, .var 53⟩, ⟨0, 352, 8, .var 54⟩, ⟨0, 360, 8, .var 55⟩, ⟨0, 368, 8, .var 56⟩]

/-- `log_n` at `120` (`128` in the frame, ghost 25), which the code after the fragment reads (`proveCommitLoc`'s
`slots`). -/
def logW : Write := ⟨0, 128, 8, .var 25⟩

/-- The codeword's words of a plan that keeps a buffer (`Whole`, tag `0`, or `BeforeDeep`, `1`: ghost 50):
its `Vec` at `48` (capacity, buffer, length: the window's). -/
def keptW : List Write :=
  ⟨0, 328, 8, .var 50⟩ :: planW ++ [⟨0, 376, 8, .var 43⟩, ⟨0, 384, 8, .var 42⟩, ⟨0, 392, 8, .var 43⟩]

/-- The codeword's words of a plan that keeps nothing (`Nothing`, tag `2`): `n_lanes` at `48`. -/
def nothingW : List Write := ⟨0, 328, 8, .lit 2⟩ :: planW ++ [⟨0, 376, 8, .var 32⟩]

/-- The registers after the loop: RBP the frame word `1696`, R13 `log_inv_rate`, R14 the message's length,
R15 `row_words`, R12 the codeword (`320`). -/
def doneR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .var 28), (.r12, .ptr 0 328), (.r13, .var 22), (.r14, .var 24), (.r15, .var 33)]

/-- **At `free`'s call** of the window (3614), its buffer (ghost 42) in RDI, the plan keeping nothing; `free`
returns to 3615. -/
def cFr : Cut2 where
  i := 3614
  rs := rsL
  regs := doneR ++ [(.rbx, .ptr 0 304), (.rdi, .var 42)]
  words := gotW ++ inW ++ setupW ++ [builderW, logW] ++ nothingW
  dirty := dirtyF
  labels := labsL
  ro := [1, 2, 3]
  ret := 3615

/-- **After `free`** of the window (3615), the plan keeping nothing. -/
def cF : Cut2 where
  i := 3615
  rs := rsL
  regs := doneR ++ [(.rbx, .ptr 0 304)]
  words := gotW ++ inW ++ setupW ++ [builderW, logW] ++ nothingW
  dirty := dirtyF
  labels := labsL
  ro := [1, 2, 3]
  ret := 3631

/-- The copies' tags `transform`'s result leaves at `1264` and `1296` after the loop. -/
def copyW : List Write := [⟨0, 1272, 8, .lit 2⟩, ⟨0, 1304, 8, .lit 0⟩]

/-- **After `memcpy`** of the builder to `480` (3631), the plan keeping a buffer; `finish` returns to 3634. -/
def cC : Cut2 where
  i := 3631
  rs := rsL
  regs := doneR ++ [(.rbx, .ptr 0 488)]
  words := gotW ++ inW ++ setupW ++ logW :: copyW ++ keptW
  dirty := dirtyF
  labels := labsL
  ro := [1, 2, 3]
  ret := 3634

/-- **After `memcpy`**, the plan keeping nothing. -/
def cC2 : Cut2 := { cC with words := gotW ++ inW ++ setupW ++ logW :: copyW ++ nothingW }

/-- The tree `finish` left at `240` (`248` in the frame): its nodes' buffer (ghost 57) and their count (ghost
58). -/
def treeW : List Write := [⟨0, 256, 8, .var 57⟩, ⟨0, 264, 8, .var 58⟩]

/-- **After `finish`** (3634), the plan keeping a buffer. -/
def cX : Cut2 where
  i := 3634
  rs := rsL
  regs := doneR
  words := gotW ++ inW ++ setupW ++ logW :: copyW ++ keptW ++ treeW
  dirty := dirtyF
  labels := labsL
  ro := [1, 2, 3]

/-- **After `finish`**, the plan keeping nothing. -/
def cX2 : Cut2 := { cX with words := gotW ++ inW ++ setupW ++ logW :: copyW ++ nothingW ++ treeW }

/-- The root's offset in the nodes' buffer, `32 · (count − 1)` (`shlq $5`). -/
def rootOffS : Sym := .bin .shl .W64 (.bin .sub .W64 (.var 58) (.lit 1)) (.lit 5)

/-- **At the root's load** (3639, the tree has a node), the plan keeping a buffer: RAX the nodes' buffer (ghost
57), RDI the root's offset; region 4 the root, the 32 bytes at ghost 59, `nodes + 32 · (count − 1)`, born in
`finish`. -/
def cY : Cut2 where
  i := 3639
  rs := rsL ++ [(59, 32)]
  regs := doneR ++ [(.rax, .var 57), (.rdi, rootOffS)]
  words := gotW ++ inW ++ setupW ++ logW :: copyW ++ keptW ++ treeW
  dirty := dirtyF
  born := [4]
  labels := labsL
  ro := [1, 2, 3, 4]
  aliases := [(.bin .add .W64 (.var 57) rootOffS, 4, 0)]

/-- **At the root's load**, the plan keeping nothing. -/
def cY2 : Cut2 := { cY with words := gotW ++ inW ++ setupW ++ logW :: copyW ++ nothingW ++ treeW }

/-- The state after a division `step_div` steps over: RAX and RDX the variables `a` and `a + 1` (the quotient
and the remainder), the flags unknown. -/
def divS (S : SState) (a : Nat) : SState :=
  ((S.setReg .rax (some (.var a))).setReg .rdx (some (.var (a + 1)))).setFlags unknownFlags

end

end ProverAsm.Commit.X64.Keep
