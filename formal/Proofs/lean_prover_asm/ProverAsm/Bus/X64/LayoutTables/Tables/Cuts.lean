module

public import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Got
public import ProverAsm.Bus.X64.LayoutTables.Contract
public meta import ProverAsm.Bus.X64.LayoutTables.Contract
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutTables
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutTables
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Bus.X64.LayoutTables.Leaf
public meta import ProverAsm.Bus.X64.LayoutTables.Leaf

/-!
# `verifier::layout::tables`' cuts

`tables() -> Vec<Table>` of the pinned assembly (`ProverX64V3Clmul.Verifier.LayoutTables.code`, 5324 directives).
The frame (region 0) is the six pushes, 2008 bytes and a callee's return slot: 2064 bytes below the return
address. Region 1 is the
result's 24 bytes at RDI.

The function runs in eight phases (directive ranges):

- A (0 to 250): `keccak_columns`: `KECCAK_HEAD`'s names copied, the `in_`, `out_`, `inw_` and `cnt_` names
  formatted, `cnt_bc`;
- B (250 to 1340): `flushes_keccak`;
- C (1290 to 1390): KECCAK's padding row, `keccak_f` of zeros;
- D (1540 to 1670): the XOR and MUL tables (`flushes_arith`);
- E (1680 to 2240): SET (`flushes_set`, inlined);
- F (2240 to 2830): DEREF (`flushes_deref`, inlined);
- G (2850 to 3530): JUMP (`flushes_jump`, inlined; `Flushes::pair`);
- H (3530 to 3680): the six `Table`s into the result's buffer, the temporaries freed, `ret`.

Cuts are at each phase's borders, at each loop's head and after each call.

Ghosts: 5 the entry's RDI (the result).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- The jump table the walks use: `jumpTable code`, as a literal, so that the kernel does not compute it for each
walk (a quadratic search of 5324 directives). A hint only: the walk checks each target it takes. -/
def jt : List (Nat × Nat) :=
  [(12, 4231), (41, 3774), (44, 3774), (51, 56), (55, 4287), (59, 69), (65, 72), (68, 53), (80, 3785), (83, 3785),
    (86, 3796), (108, 4226), (126, 102), (166, 139), (194, 174), (220, 201), (246, 229), (344, 349), (347, 341),
    (356, 361), (359, 332), (360, 393), (378, 383), (381, 375), (389, 399), (392, 366), (398, 4287), (422, 3804),
    (428, 3809), (449, 3814), (455, 3819), (493, 4235), (509, 512), (511, 550), (526, 3701), (533, 3706), (549, 519),
    (560, 598), (573, 3711), (580, 3716), (597, 567), (606, 644), (619, 3721), (626, 3726), (643, 613), (750, 3683),
    (771, 776), (774, 790), (778, 783), (781, 790), (807, 716), (844, 3691), (859, 892), (866, 3731), (877, 3737),
    (890, 894), (903, 3688), (915, 946), (920, 3742), (932, 3749), (986, 3696), (1018, 811), (1022, 4240),
    (1035, 1063), (1046, 1033), (1048, 4245), (1051, 1058), (1062, 1030), (1074, 1082), (1081, 1266), (1084, 1093),
    (1089, 1097), (1092, 1101), (1096, 1090), (1107, 1117), (1112, 1121), (1115, 1125), (1120, 1113), (1160, 1193),
    (1164, 3754), (1192, 1076), (1194, 1230), (1198, 3764), (1228, 1076), (1235, 3759), (1265, 1076), (1272, 1276),
    (1288, 1310), (1295, 4255), (1298, 1305), (1309, 1312), (1338, 3824), (1343, 1352), (1351, 1386), (1355, 3677),
    (1357, 1345), (1372, 1347), (1385, 1347), (1546, 3831), (1565, 1587), (1572, 4261), (1575, 1582), (1586, 1589),
    (1622, 1644), (1629, 4267), (1632, 1639), (1643, 1646), (1717, 3836), (1723, 3841), (1745, 3791), (1750, 3846),
    (1756, 3851), (1773, 3856), (1779, 3861), (1795, 3866), (1801, 3871), (1817, 3876), (1823, 3881), (1838, 3886),
    (1878, 3791), (1889, 3891), (1918, 1941), (1926, 4273), (1929, 1936), (1940, 1944), (2005, 3896), (2011, 3901),
    (2027, 3906), (2039, 3911), (2054, 3916), (2066, 3921), (2109, 3926), (2116, 3931), (2154, 2189), (2183, 2162),
    (2202, 2237), (2232, 2211), (2248, 3936), (2254, 3941), (2269, 3946), (2281, 3951), (2296, 3956), (2308, 3961),
    (2389, 3966), (2395, 3971), (2410, 3976), (2422, 3981), (2437, 3986), (2449, 3991), (2546, 3996), (2552, 4001),
    (2574, 3780), (2579, 4006), (2585, 4011), (2600, 4016), (2606, 4021), (2621, 4026), (2627, 4031), (2642, 4036),
    (2648, 4041), (2663, 4046), (2669, 4051), (2710, 3780), (2717, 4056), (2740, 3780), (2747, 4061), (2768, 3780),
    (2775, 4066), (2811, 2833), (2818, 4278), (2821, 2828), (2832, 2835), (2939, 3769), (2952, 4071), (2984, 4076),
    (2997, 4081), (3012, 4086), (3024, 4091), (3044, 4096), (3050, 4101), (3076, 3769), (3081, 4106), (3087, 4111),
    (3102, 4116), (3109, 4121), (3124, 4126), (3131, 4131), (3146, 4136), (3160, 4141), (3200, 3769), (3211, 4146),
    (3235, 3769), (3247, 4151), (3271, 3769), (3283, 4156), (3307, 3769), (3312, 4161), (3318, 4166), (3333, 4171),
    (3346, 4176), (3365, 4181), (3376, 4186), (3391, 4191), (3397, 4196), (3427, 4201), (3442, 4250), (3466, 4206),
    (3471, 4211), (3496, 4216), (3501, 4221), (3532, 3535), (3543, 3546), (3552, 3555), (3563, 3566), (3577, 3599),
    (3584, 4283), (3587, 3594), (3598, 3601), (3682, 4287), (3687, 4287), (3695, 4287), (3700, 4287), (3705, 4287),
    (3710, 4287), (3715, 4287), (3720, 4287), (3725, 4287), (3730, 4287), (3736, 4287), (3741, 4287), (3748, 4287),
    (3753, 4287), (3758, 4287), (3763, 4287), (3768, 4287), (3773, 4287), (3779, 4287), (3784, 4287), (3790, 4287),
    (3795, 4287), (3803, 88), (3808, 4287), (3813, 4287), (3818, 4287), (3823, 4287), (3830, 4287), (3835, 4287),
    (3840, 4287), (3845, 4287), (3850, 4287), (3855, 4287), (3860, 4287), (3865, 4287), (3870, 4287), (3875, 4287),
    (3880, 4287), (3885, 4287), (3890, 4287), (3895, 4287), (3900, 4287), (3905, 4287), (3910, 4287), (3915, 4287),
    (3920, 4287), (3925, 4287), (3930, 4287), (3935, 4287), (3940, 4287), (3945, 4287), (3950, 4287), (3955, 4287),
    (3960, 4287), (3965, 4287), (3970, 4287), (3975, 4287), (3980, 4287), (3985, 4287), (3990, 4287), (3995, 4287),
    (4000, 4287), (4005, 4287), (4010, 4287), (4015, 4287), (4020, 4287), (4025, 4287), (4030, 4287), (4035, 4287),
    (4040, 4287), (4045, 4287), (4050, 4287), (4055, 4287), (4060, 4287), (4065, 4287), (4070, 4287), (4075, 4287),
    (4080, 4287), (4085, 4287), (4090, 4287), (4095, 4287), (4100, 4287), (4105, 4287), (4110, 4287), (4115, 4287),
    (4120, 4287), (4125, 4287), (4130, 4287), (4135, 4287), (4140, 4287), (4145, 4287), (4150, 4287), (4155, 4287),
    (4160, 4287), (4165, 4287), (4170, 4287), (4175, 4287), (4180, 4287), (4185, 4287), (4190, 4287), (4195, 4287),
    (4200, 4287), (4205, 4287), (4210, 4287), (4215, 4287), (4220, 4287), (4225, 4287), (4230, 4287), (4239, 4287),
    (4244, 4287), (4249, 4287), (4254, 4287), (4260, 4287), (4266, 4287), (4272, 4287), (4277, 4287), (4282, 4287),
    (4290, 4437), (4296, 5146), (4305, 5151), (4314, 5154), (4323, 5157), (4332, 5160), (4347, 4352), (4358, 4663),
    (4362, 4663), (4370, 4688), (4377, 4688), (4381, 4711), (4383, 4814), (4385, 5139), (4387, 4807), (4389, 4807),
    (4391, 5139), (4396, 5141), (4398, 5139), (4403, 5141), (4406, 5148), (4408, 4927), (4410, 4963), (4413, 4979),
    (4416, 5151), (4419, 5154), (4424, 5157), (4427, 5157), (4432, 5160), (4435, 5160), (4440, 5279), (4443, 5279),
    (4449, 5279), (4453, 4456), (4460, 5141), (4464, 4458), (4470, 4473), (4477, 4356), (4481, 4475), (4486, 5144),
    (4495, 4929), (4506, 4965), (4511, 5053), (4513, 5097), (4519, 5192), (4525, 5192), (4530, 5132), (4536, 5132),
    (4543, 4549), (4553, 5132), (4563, 5192), (4565, 4567), (4569, 5192), (4572, 4597), (4576, 4592), (4580, 4586),
    (4590, 5192), (4596, 5192), (4600, 5192), (4606, 5279), (4608, 5097), (4615, 5279), (4618, 5259), (4620, 4628),
    (4622, 4628), (4624, 4628), (4626, 4628), (4640, 5097), (4646, 5279), (4648, 5097), (4651, 5282), (4656, 4659),
    (4668, 5141), (4670, 4680), (4675, 4678), (4684, 4688), (4685, 5141), (4691, 5141), (4698, 4701), (4704, 4713),
    (4709, 4713), (4716, 4816), (4721, 4724), (4727, 4816), (4729, 4772), (4731, 4814), (4733, 4814), (4735, 4814),
    (4737, 4814), (4742, 4745), (4748, 4756), (4753, 4756), (4759, 4767), (4764, 4767), (4770, 4816), (4776, 4816),
    (4778, 4814), (4783, 4786), (4789, 4809), (4794, 4797), (4800, 4809), (4805, 4809), (4812, 5141), (4819, 5141),
    (4822, 4864), (4825, 4864), (4828, 4864), (4833, 4836), (4839, 4847), (4844, 4847), (4850, 4858), (4855, 4858),
    (4867, 5126), (4872, 4861), (4875, 4861), (4880, 4864), (4883, 4864), (4888, 4891), (4894, 5126), (4901, 4904),
    (4907, 4915), (4912, 4915), (4918, 4929), (4925, 4929), (4932, 4965), (4937, 4940), (4943, 4951), (4948, 4951),
    (4954, 4965), (4961, 4965), (4968, 5132), (4973, 4976), (4983, 5132), (4988, 4991), (4994, 5002), (4999, 5002),
    (5005, 5132), (5012, 5132), (5016, 5048), (5021, 5029), (5026, 5029), (5032, 5040), (5037, 5040), (5056, 5154),
    (5063, 5043), (5066, 5043), (5071, 5046), (5074, 5046), (5077, 5132), (5082, 5085), (5088, 5050), (5095, 5279),
    (5099, 5279), (5104, 5107), (5110, 5279), (5115, 5050), (5135, 5151), (5163, 5267), (5174, 5192), (5183, 5192),
    (5194, 5279), (5197, 5279), (5204, 5249), (5210, 5249), (5212, 5220), (5214, 5226), (5216, 5220), (5218, 5226),
    (5224, 5228), (5235, 5279), (5246, 5279), (5252, 5273), (5262, 5279), (5270, 5288), (5275, 5279), (5284, 5291),
    (5287, 5307), (5295, 5301), (5300, 5285), (5303, 5297), (5306, 5297)]

/-- The runtime functions `tables` calls through their GOT slots. -/
def gotSyms : List Label := ["malloc", "free", "memcpy", "memset"]

/-- The entry: the frame, the result (RDI, 24 bytes), the GOT slots; the first `malloc` returns to 11. -/
def entry : Cut2 := Cut2.entryGot 2064 [(5, 24)] gotSyms 11


/-- The cuts' directives. -/
def cuts : List Nat := [11, 3527, 3531, 3535, 3542, 3546, 3551, 3555, 3562, 3566, 3583, 3592, 3594, 4283]

/-! ## Phase H: the six `Table`s into the result's buffer -/

/-- The regions every cut of phase H has: the frame, the result (RDI at the entry), the four GOT slots, the
result's buffer (624 bytes, six `Table`s, born: `malloc`'s). -/
def rsH : List (Nat × Nat) := [(17, 2072), (5, 24), (18, 8), (19, 8), (20, 8), (21, 8), (22, 624)]

/-- The GOT slots' label regions, read-only. -/
def labsH : List (Label × Nat) :=
  [(gotLabel "malloc", 2), (gotLabel "free", 3), (gotLabel "memcpy", 4), (gotLabel "memset", 5)]

/-- The pushed registers and the return address in the frame, the GOT slots' words, the result's buffer and
the result's address on the stack (`1368(%rsp)` and `384(%rsp)` in the body, RSP 8 into the frame). -/
def wordsH : List Write :=
  [⟨0, 2064, 8, .var 16⟩, ⟨0, 2056, 8, .var 7⟩, ⟨0, 2048, 8, .var 15⟩, ⟨0, 2040, 8, .var 14⟩,
    ⟨0, 2032, 8, .var 13⟩, ⟨0, 2024, 8, .var 12⟩, ⟨0, 2016, 8, .var 1⟩,
    ⟨2, 0, 8, .label "malloc"⟩, ⟨3, 0, 8, .label "free"⟩, ⟨4, 0, 8, .label "memcpy"⟩, ⟨5, 0, 8, .label "memset"⟩,
    ⟨0, 392, 8, .ptr 6 0⟩, ⟨0, 1376, 8, .ptr 1 0⟩]

/-- RSP 8 into the frame, 16-aligned: every frame offset 8 past a multiple of 16 is (the body's aligned moves). -/
def alignedH : List (Sym × Nat) := (List.range 129).map fun j => alignFactAt 0 (16 * j + 8) 16

/-- A cut of phase H at `i`, with registers `regs` and the extra regions `extra` (born); its walk's call returns
to `ret`. -/
def cutH (i : Nat) (regs : List (Reg64 × Sym)) (extra : List (Nat × Nat) := []) (ret : Nat := 0) : Cut2 where
  i := i
  ret := ret
  rs := rsH ++ extra
  regs := (.rsp, .ptr 0 8) :: regs
  words := wordsH
  labels := labsH
  ro := [2, 3, 4, 5]
  dirty := [(0, 0, 2064), (6, 0, 624)] ++ (extra.zipIdx.map fun (q, j) => (7 + j, 0, q.2))
  born := 6 :: (extra.zipIdx.map fun (_, j) => 7 + j)
  bounds := alignedH

/-- `.LBB1172_343`: the temporaries freed, the six `Table`s on the stack; `malloc` returns to 3583. No register
is live: the rest of the body reloads what it needs from the frame. -/
def h343 : Cut2 := cutH 3566 [] (ret := 3583)

/-- After `malloc(24 · len)` for JUMP's padding: RAX the block (ghost 23), R15 the length (24), RBX its bytes
(25); `memset` returns to 3592. -/
def hMal : Cut2 := cutH 3583 [(.rax, .var 23), (.r15, .var 24), (.rbx, .var 25)] (ret := 3592)

/-- `.LBB1172_470`: `malloc` failed; `handle_error` (a stop entry) returns to 4287. -/
def hErr : Cut2 := cutH 4283 [] (ret := 4287)

/-- After `memset` of the padding's first `len - 1` elements: R14 the block, R15 the length, RBX its bytes. -/
def hSet : Cut2 := cutH 3592 [(.r14, .var 23), (.r15, .var 24), (.rbx, .var 25)]

/-- `.LBB1172_347`: RAX the padding's last element (region 7, 24 bytes, born, base ghost 26). -/
def h347 : Cut2 := cutH 3594 [(.rax, .ptr 7 0), (.r14, .var 23), (.r15, .var 24)] [(26, 24)]

/-! ## The drops before `h343`

After `Flushes::pair` (3526) the code drops four temporary `Vec<Form>`s, each `drop_glue::<[Form]>` of its
elements and, for a capacity other than `0`, `free` of its buffer. Their headers are on the frame at 408, 432, 200
and 224; the first and the third have one element and their buffers in R12 and R14 (ghosts 27, 28), the others'
buffers and lengths are reloaded from the frame (ghosts 29, 30 the buffers). -/

/-- After `Flushes::pair`; `drop_glue` returns to 3531. -/
def dPair : Cut2 := cutH 3527 [(.r12, .var 27), (.r14, .var 28)] (ret := 3531)

/-- After the first `drop_glue`; `free` returns to 3535. -/
def dD1 : Cut2 := cutH 3531 [(.r12, .var 27), (.r14, .var 28)] (ret := 3535)

/-- `.LBB1172_334`; `drop_glue` returns to 3542. -/
def dF1 : Cut2 := cutH 3535 [(.r14, .var 28)] (ret := 3542)

/-- After the second `drop_glue`: R12 the second buffer; `free` returns to 3546. -/
def dD2 : Cut2 := cutH 3542 [(.r12, .var 29), (.r14, .var 28)] (ret := 3546)

/-- `.LBB1172_337`; `drop_glue` returns to 3551. -/
def dF2 : Cut2 := cutH 3546 [(.r14, .var 28)] (ret := 3551)

/-- After the third `drop_glue`; `free` returns to 3555. -/
def dD3 : Cut2 := cutH 3551 [(.r14, .var 28)] (ret := 3555)

/-- `.LBB1172_340`; `drop_glue` returns to 3562. -/
def dF3 : Cut2 := cutH 3555 [] (ret := 3562)

/-- After the fourth `drop_glue`: R14 the fourth buffer; `free` returns to 3566. -/
def dD4 : Cut2 := cutH 3562 [(.r14, .var 30)] (ret := 3566)


sym_walk wEntry := run code jt cuts entry.i entry.S

sym_walk wH343 := run code jt cuts h343.i h343.S

sym_walk wHMal := run code jt cuts hMal.i hMal.S

sym_walk wHSet := run code jt cuts hSet.i hSet.S

sym_walk wH347 := run code jt cuts h347.i h347.S

sym_walk wHErr := run code jt cuts hErr.i hErr.S

sym_walk wDPair := run code jt cuts dPair.i dPair.S

sym_walk wDD1 := run code jt cuts dD1.i dD1.S

sym_walk wDF1 := run code jt cuts dF1.i dF1.S

sym_walk wDD2 := run code jt cuts dD2.i dD2.S

sym_walk wDF2 := run code jt cuts dF2.i dF2.S

sym_walk wDD3 := run code jt cuts dD3.i dD3.S

sym_walk wDF3 := run code jt cuts dF3.i dF3.S

sym_walk wDD4 := run code jt cuts dD4.i dD4.S

/-! ## The drops' edges -/

/-- `drop_glue`'s leaf from `dPair`: RSP the frame's base, RDI the first buffer, RSI `1`. -/
theorem dPair_regs : wDPair.S0.reg .rsp = some (.ptr 0 0) ∧ wDPair.S0.reg .rdi = some (.var 27) ∧
    wDPair.S0.reg .rsi = some (.lit 1) := by
  decide +kernel

/-- **The first `drop_glue`**, from `dPair` to `dD1`. -/
theorem dPair_call : callOk2 [] [] [] dPair dD1 7 wDPair.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

/-- **The first buffer's capacity `0`**: no `free`, from `dD1` to `dF1`. -/
theorem dD1_skip : edgeOk2 [] dD1 dF1 7 wDD1.S0 [] = true := by decide +kernel

/-- `free`'s leaf from `dD1`: RSP the frame's base, RDI the first buffer. -/
theorem dD1_regs : wDD1.S1.reg .rsp = some (.ptr 0 0) ∧ wDD1.S1.reg .rdi = some (.var 27) := by decide +kernel

/-- **`free` of the first buffer**, from `dD1` to `dF1`. -/
theorem dD1_call : callOk2 [] [] [] dD1 dF1 7 wDD1.S1 [(0, 0, 2064)] [] [] = true := by decide +kernel

/-- `drop_glue`'s leaf from `dF1`: RDI and RSI the second `Vec`'s buffer and length, off the frame. -/
theorem dF1_regs : wDF1.S0.reg .rsp = some (.ptr 0 0) ∧ wDF1.S0.reg .rdi = some (.load 0 440 8) ∧
    wDF1.S0.reg .rsi = some (.load 0 448 8) := by
  decide +kernel

/-- **The second `drop_glue`**, from `dF1` to `dD2`: R12 the second buffer (ghost 29). -/
theorem dF1_call : callOk2 [(29, .load 0 440 8)] [] [] dF1 dD2 7 wDF1.S0 [(0, 0, 2064)] [] [] = true := by
  decide +kernel

/-- **The second buffer's capacity `0`**, from `dD2` to `dF2`. -/
theorem dD2_skip : edgeOk2 [] dD2 dF2 7 wDD2.S0 [] = true := by decide +kernel

/-- `free`'s leaf from `dD2`: RDI the second buffer. -/
theorem dD2_regs : wDD2.S1.reg .rsp = some (.ptr 0 0) ∧ wDD2.S1.reg .rdi = some (.var 29) := by decide +kernel

/-- **`free` of the second buffer**, from `dD2` to `dF2`. -/
theorem dD2_call : callOk2 [] [] [] dD2 dF2 7 wDD2.S1 [(0, 0, 2064)] [] [] = true := by decide +kernel

/-- `drop_glue`'s leaf from `dF2`: RDI the third buffer, RSI `1`. -/
theorem dF2_regs : wDF2.S0.reg .rsp = some (.ptr 0 0) ∧ wDF2.S0.reg .rdi = some (.var 28) ∧
    wDF2.S0.reg .rsi = some (.lit 1) := by
  decide +kernel

/-- **The third `drop_glue`**, from `dF2` to `dD3`. -/
theorem dF2_call : callOk2 [] [] [] dF2 dD3 7 wDF2.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

/-- **The third buffer's capacity `0`**, from `dD3` to `dF3`. -/
theorem dD3_skip : edgeOk2 [] dD3 dF3 7 wDD3.S0 [] = true := by decide +kernel

/-- `free`'s leaf from `dD3`: RDI the third buffer. -/
theorem dD3_regs : wDD3.S1.reg .rsp = some (.ptr 0 0) ∧ wDD3.S1.reg .rdi = some (.var 28) := by decide +kernel

/-- **`free` of the third buffer**, from `dD3` to `dF3`. -/
theorem dD3_call : callOk2 [] [] [] dD3 dF3 7 wDD3.S1 [(0, 0, 2064)] [] [] = true := by decide +kernel

/-- `drop_glue`'s leaf from `dF3`: RDI and RSI the fourth `Vec`'s buffer and length, off the frame. -/
theorem dF3_regs : wDF3.S0.reg .rsp = some (.ptr 0 0) ∧ wDF3.S0.reg .rdi = some (.load 0 232 8) ∧
    wDF3.S0.reg .rsi = some (.load 0 240 8) := by
  decide +kernel

/-- **The fourth `drop_glue`**, from `dF3` to `dD4`: R14 the fourth buffer (ghost 30). -/
theorem dF3_call : callOk2 [(30, .load 0 232 8)] [] [] dF3 dD4 7 wDF3.S0 [(0, 0, 2064)] [] [] = true := by
  decide +kernel

/-- **The fourth buffer's capacity `0`**, from `dD4` to `h343`. -/
theorem dD4_skip : edgeOk2 [] dD4 h343 7 wDD4.S0 [] = true := by decide +kernel

/-- `free`'s leaf from `dD4`: RDI the fourth buffer. -/
theorem dD4_regs : wDD4.S1.reg .rsp = some (.ptr 0 0) ∧ wDD4.S1.reg .rdi = some (.var 30) := by decide +kernel

/-- **`free` of the fourth buffer**, from `dD4` to `h343`. -/
theorem dD4_call : callOk2 [] [] [] dD4 h343 7 wDD4.S1 [(0, 0, 2064)] [] [] = true := by decide +kernel

/-! ## Phase H's edges -/

/-- JUMP's padding's bytes, `24 · len` with `len` JUMP's column count at the frame's 888, as the code computes
them (`leaq (,%r15,8), %rax; leaq (%rax,%rax,2), %rbx`). -/
def padBytes : Sym :=
  .bin .add .W64 (.bin .mul .W64 (.load 0 888 8) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.load 0 888 8) (.lit 8)) (.lit 2))

/-- JUMP's column count (ghost 24) and the padding's bytes (25). -/
def σHMal : List (Nat × Sym) := [(24, .load 0 888 8), (25, padBytes)]

/-- `malloc`'s leaf from `h343`: RSP the frame's base, RDI (and RBX) the padding's bytes. -/
theorem h343_regs : wH343.S1.reg .rsp = some (.ptr 0 0) ∧ wH343.S1.reg .rdi = some padBytes ∧
    wH343.S1.reg .rbx = some padBytes := by
  decide +kernel

/-- **`malloc` for JUMP's padding**, from `h343` to `hMal`. -/
theorem h343_call : callOk2 σHMal [(.rax, 23)] [] h343 hMal 7 wH343.S1 [(0, 0, 2064)] [] [] = true := by
  decide +kernel

/-- **`malloc` failed**, from `hMal` to `hErr`. -/
theorem hMal_err : edgeOk2 [] hMal hErr 7 wHMal.S0 [(0, 0, 2064)] = true := by decide +kernel

/-- **`memset` of the padding's first elements**, from `hMal` to `hSet`. -/
theorem hMal_call : callOk2 [] [] [] hMal hSet 7 wHMal.S2 [(0, 0, 2064)] [] [] = true := by decide +kernel

/-- `memset`'s leaf from `hMal`: RSP the frame's base, RDI the block, RSI `0`, RDX the padding's bytes less one
element. -/
theorem hMal_regs : wHMal.S2.reg .rsp = some (.ptr 0 0) ∧ wHMal.S2.reg .rdi = some (.var 23) ∧
    wHMal.S2.reg .rsi = some (.lit 0) ∧
    wHMal.S2.reg .rdx = some (.bin .add .W64 (.var 25) (.lit 18446744073709551592)) := by
  decide +kernel

/-- The padding's last element: the block (ghost 23) plus its bytes (25) less 24. -/
def lastElt : Sym := .bin .add .W64 (.lit 18446744073709551592) (.bin .add .W64 (.var 23) (.var 25))

/-- **The padding's last element**, from `hSet` to `h347`. -/
theorem hSet_edge : edgeOk2 [(26, lastElt)] hSet h347 7 wHSet.S0 [(0, 0, 2064)] = true := by decide +kernel

/-- **The return**: the six `Table`s copied into the result's buffer, the result's header, the last element. -/
theorem h347_exit :
    exitOk 2064 h347.toCut wH347.S0 (.var 16) [(0, 0, 2064), (6, 0, 624), (1, 0, 24), (7, 0, 24)] = true := by
  decide +kernel

/-! ## Phase H's leaves -/

/-- The records phase H reads off the frame (offset, bytes): the XOR, MUL, SET, DEREF and KECCAK `Table`s, JUMP's
columns, and JUMP's flushes at `fo` (280 at `h343`, 440 once the code has moved them). -/
def recsH (fo : Nat) : List (Nat × Nat) :=
  [(1176, 104), (1032, 104), (920, 104), (88, 104), (1832, 104), (872, 24), (fo, 48)]

/-- **`malloc`'s leaf from `h343`** moves JUMP's flushes from 280 to 440 and leaves the other records alone. -/
theorem h343_writes :
    (copied wH343.S1 0 440 0 280 6 && ((recsH 280).take 6).all fun q => untouched wH343.S1 0 q.1 q.2) = true := by
  decide +kernel

/-- **`memset`'s leaf from `hMal`** leaves the records alone. -/
theorem hMal_writes : ((recsH 440).all fun q => untouched wHMal.S2 0 q.1 q.2) = true := by decide +kernel

/-- **The leaf from `hSet`** writes nothing. -/
theorem hSet_within : writesWithin wHSet.S0 [] = true := by decide +kernel

/-- The records the return's leaf copies into the result's buffer (to, from the frame, words): the five `Table`s,
JUMP's columns and JUMP's flushes. -/
def copiesExit : List (Nat × Nat × Nat) :=
  [(0, 1176, 13), (104, 1032, 13), (208, 920, 13), (312, 88, 13), (416, 872, 3), (464, 440, 6), (520, 1832, 13)]

/-- The words the return's leaf writes (region, offset, value): JUMP's padding's header and its opcode, the result's
header, the padding's last element. -/
def wordsExit : List (Nat × Nat × Sym) :=
  [(6, 440, .var 24), (6, 448, .var 23), (6, 456, .var 24), (6, 512, .lit 4), (1, 0, .lit 6), (1, 8, .ptr 6 0),
    (1, 16, .lit 6), (7, 0, .lit 0), (7, 8, .lit 0), (7, 16, .lit 0)]

/-- **The return's leaf**: its copies and its words. -/
theorem h347_writes : copiesExit.all (fun c => copied wH347.S0 6 c.1 0 c.2.1 c.2.2) = true ∧
    wordsExit.all (fun w => wrote wH347.S0 w.1 w.2.1 w.2.2) = true := by
  decide +kernel

/-- The records the drops keep (offset, bytes): phase H's, JUMP's flushes at 280, and the four temporaries'
headers. -/
def recsD : List (Nat × Nat) := recsH 280 ++ [(408, 24), (432, 24), (200, 24), (224, 24)]

/-- **The drops' leaves leave the records alone.** -/
theorem dPair_writes : (recsD.all fun q => untouched wDPair.S0 0 q.1 q.2) = true := by decide +kernel

theorem dD1_writes : (recsD.all fun q => untouched wDD1.S0 0 q.1 q.2 && untouched wDD1.S1 0 q.1 q.2) = true := by
  decide +kernel

theorem dF1_writes : (recsD.all fun q => untouched wDF1.S0 0 q.1 q.2) = true := by decide +kernel

theorem dD2_writes : (recsD.all fun q => untouched wDD2.S0 0 q.1 q.2 && untouched wDD2.S1 0 q.1 q.2) = true := by
  decide +kernel

theorem dF2_writes : (recsD.all fun q => untouched wDF2.S0 0 q.1 q.2) = true := by decide +kernel

theorem dD3_writes : (recsD.all fun q => untouched wDD3.S0 0 q.1 q.2 && untouched wDD3.S1 0 q.1 q.2) = true := by
  decide +kernel

theorem dF3_writes : (recsD.all fun q => untouched wDF3.S0 0 q.1 q.2) = true := by decide +kernel

theorem dD4_writes : (recsD.all fun q => untouched wDD4.S0 0 q.1 q.2 && untouched wDD4.S1 0 q.1 q.2) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
