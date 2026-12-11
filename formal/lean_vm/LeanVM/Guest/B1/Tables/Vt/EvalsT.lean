/-
  LeanVM.Guest.B1.Tables.Vt.EvalsT

  The templates of `verify_tables`' table evaluations: the `N_COL_EVALS` words read, each copied,
  the permutations between them (the first on the table sumcheck's sponge, read through its pointer),
  the last, whose challenge is the public input's, and the pointer to its state the function returns.
  `scripts/b1c-vt/all.py` writes the data `vtEvalData`, `vtPermData`, `vtSp`, `vtCapAt`, `vtCap0`,
  `vtZ`, `vtLastAt`, `vtLastOut`, `vtPtrAt` and `vtPtr` (`regen-guest.sh`, step `vt`).
-/

module

public import LeanVM.Guest.Compiled
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Tables.Vt.Base
public import LeanVM.Guest.B1.Fs.Templates
public import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts

/-!
# The table evaluations' templates

`vtEvalData[k]`: evaluation `k`'s first statement and its value; it is `fs_next` at the cursor
`cursor@5` (offset `k`, the words `col_eval_words` names), copied into `col_evals`.
`vtPermData[j]`: the permutation before evaluation `4(j + 1)`, its statement and its output run's
first value; its state cells `8 .. 12` are the previous one's outputs, the first's the five reads of
the table sumcheck's sponge pointer `vtSp` (`vtCapT`). `vtLastT`: the permutation after the
evaluations past the last fourth, the padding run's zero `vtZ` past them; its challenge is the
public input's, and `vtPtrT` takes the address of its output run. The data is written by
`scripts/b1c-vt/genevals.py`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The evaluations: first statement, value. -/
def vtEvalData : List (ℕ × ℕ) :=
  [(2386, 2370), (2390, 2374), (2394, 2378), (2398, 2382), (2408, 2404), (2412, 2408),
    (2416, 2412), (2420, 2416), (2425, 2433), (2429, 2437), (2433, 2441), (2437, 2445),
    (2442, 2462), (2636, 2656), (2640, 2660), (2644, 2664), (2649, 2681), (2653, 2685),
    (2657, 2689), (2661, 2693), (2666, 2710), (2670, 2714), (2674, 2718), (2678, 2722),
    (2683, 2739), (2687, 2743), (2890, 2946), (2894, 2950), (2899, 2967), (2903, 2971),
    (2907, 2975), (2911, 2979), (2916, 2996), (3039, 3119), (3043, 3123), (3047, 3127),
    (3052, 3144), (3056, 3148), (3060, 3152), (3064, 3156), (3069, 3173), (3073, 3177),
    (3077, 3181), (3081, 3185), (3086, 3202), (3090, 3206), (3094, 3210), (3301, 3417),
    (3306, 3434), (3310, 3438), (3314, 3442), (3318, 3446), (3323, 3463), (3327, 3467),
    (3331, 3471), (3335, 3475), (3340, 3492), (3344, 3496), (3348, 3500), (3352, 3504),
    (3357, 3521), (3582, 3746), (3586, 3750), (3590, 3754), (3595, 3771), (3599, 3775),
    (3603, 3779), (3607, 3783), (3612, 3800), (3616, 3804), (3620, 3808), (3624, 3812),
    (3629, 3829), (3633, 3833), (3637, 3837), (3641, 3841), (3646, 3858), (3650, 3862),
    (3654, 3866), (3658, 3870), (3663, 3887), (3667, 3891), (3671, 3895), (3675, 3899),
    (3680, 3916), (3684, 3920), (3688, 3924), (3692, 3928), (3697, 3945), (3701, 3949),
    (3705, 3953), (3709, 3957), (3714, 3974), (3718, 3978), (3722, 3982), (3726, 3986),
    (3731, 4003), (3735, 4007), (3739, 4011), (3743, 4015), (3748, 4032), (3752, 4036),
    (3756, 4040), (3760, 4044), (3765, 4061), (3769, 4065), (3773, 4069), (3777, 4073),
    (3782, 4090), (3786, 4094), (3790, 4098), (3794, 4102), (3799, 4119), (3803, 4123),
    (3807, 4127), (3811, 4131), (3816, 4148), (3820, 4152), (3824, 4156), (3828, 4160),
    (3833, 4177), (3837, 4181), (3841, 4185), (3845, 4189), (3850, 4206), (3854, 4210),
    (3858, 4214), (3862, 4218), (3867, 4235), (3871, 4239), (3875, 4243), (3879, 4247),
    (3884, 4264), (3888, 4268), (3892, 4272), (3896, 4276), (3901, 4293), (3905, 4297),
    (3909, 4301), (3913, 4305), (3918, 4322), (3922, 4326), (3926, 4330), (3930, 4334),
    (3935, 4351), (3939, 4355), (3943, 4359), (3947, 4363), (3952, 4380), (3956, 4384),
    (3960, 4388), (3964, 4392), (3969, 4409), (3973, 4413), (3977, 4417), (3981, 4421),
    (3986, 4438), (3990, 4442), (3994, 4446), (3998, 4450), (4003, 4467), (4007, 4471),
    (4011, 4475), (4015, 4479), (4020, 4496), (4024, 4500), (4028, 4504), (4032, 4508),
    (4037, 4525), (4041, 4529), (4045, 4533), (4049, 4537), (4054, 4554), (4058, 4558),
    (4062, 4562), (4066, 4566), (4071, 4583), (4075, 4587), (4079, 4591), (4083, 4595),
    (4088, 4612), (4092, 4616), (4096, 4620), (4100, 4624), (4105, 4641), (4109, 4645),
    (4113, 4649), (4117, 4653), (4122, 4670)]

/-- The permutations: first statement, outputs' first value. -/
def vtPermData : List (ℕ × ℕ) :=
  [(2407, 2391), (2424, 2420), (2441, 2449), (2648, 2668), (2665, 2697), (2682, 2726),
    (2898, 2954), (2915, 2983), (3051, 3131), (3068, 3160), (3085, 3189), (3305, 3421),
    (3322, 3450), (3339, 3479), (3356, 3508), (3594, 3758), (3611, 3787), (3628, 3816),
    (3645, 3845), (3662, 3874), (3679, 3903), (3696, 3932), (3713, 3961), (3730, 3990),
    (3747, 4019), (3764, 4048), (3781, 4077), (3798, 4106), (3815, 4135), (3832, 4164),
    (3849, 4193), (3866, 4222), (3883, 4251), (3900, 4280), (3917, 4309), (3934, 4338),
    (3951, 4367), (3968, 4396), (3985, 4425), (4002, 4454), (4019, 4483), (4036, 4512),
    (4053, 4541), (4070, 4570), (4087, 4599), (4104, 4628), (4121, 4657)]

/-- The table sumcheck's sponge pointer, which the first permutation reads. -/
abbrev vtSp : ℕ := 2366

/-- The position of the first of its five reads. -/
abbrev vtCapAt : ℕ := 2402

/-- The first value read through it: cell `8` of its state. -/
abbrev vtCap0 : ℕ := 2386

/-- The zero of the padding run: the value slots every permutation reads, and the cells the last
one reads past its message. -/
abbrev vtZ : ℕ := 1543

/-- The last permutation's position. -/
abbrev vtLastAt : ℕ := 5714

/-- The last permutation's output run's first value: the public input's challenge. -/
abbrev vtLastOut : ℕ := 6261

/-- The position of the pointer to the last permutation's state. -/
abbrev vtPtrAt : ℕ := 5733

/-- The pointer to the last permutation's state, which the function returns. -/
abbrev vtPtr : ℕ := 6288

/-- Evaluation `k`'s value, read by the recursors (`vtEvB_eq`). -/
def vtEvB (k : ℕ) : ℕ := (elemR vtEvalData k (0, 0)).2

theorem vtEvB_eq (k : ℕ) : vtEvB k = (vtEvalData.getD k (0, 0)).2 := by rw [vtEvB, elemR_getD]

/-- An evaluation's statements. -/
def vtEvalT (b off : ℕ) : List Stmt :=
  fsNextT (.n (val% «verify_tables» "cursor@5")) off b ⧺ [.atom (.copy (.n (b + 3)) (.n b))]

/-- `N_COL_EVALS`: the evaluations read. -/
abbrev vtNEv : ℕ := guest_const% N_COL_EVALS

/-- The permutations between the evaluations: one before each fourth but the first. -/
abbrev vtNPerm : ℕ := (vtNEv - 1) / 4

/-- The evaluations past the last fourth, which the last permutation takes. -/
abbrev vtNLast : ℕ := vtNEv - 4 * vtNPerm

/-- The five reads of the table sumcheck's sponge pointer: its state's cells `8 .. 12`. -/
def vtCapT : List Stmt := stLoadT (.n vtSp) vtCap0

/-- The state cells `8 .. 12` permutation `j` reads: the previous one's outputs, the first's the
pointer's reads. -/
def vtStateIn (j : ℕ) : List V :=
  vRun (if j = 0 then vtCap0 else (vtPermData.getD (j - 1) (0, 0)).2 + 8) 5

/-- The rate cells `fs_next` packs of the words read into `bs`: `b + 1`, `b + 2` each. -/
def vtCells (bs : List ℕ) : List V := bs.flatMap fun b ↦ [V.n (b + 1), .n (b + 1 + 1)]

/-- The rate cells of evaluations `k .. k + n - 1`. -/
def vtRate (k n : ℕ) : List V := vtCells ((List.range n).map fun i ↦ vtEvB (k + i))

/-- Permutation `j`'s statement. -/
def vtPermT (j : ℕ) : Stmt :=
  permA (rateIns 4 (vtRate (4 * j) 4) vtZ ++ vtStateIn j) (vRun (vtPermData.getD j (0, 0)).2 13) vtZ

/-- The last permutation: the last evaluations' rate cells, the padding run's zeros past them;
the public input's challenge at `vtLastOut`. -/
def vtLastT : Stmt :=
  permA (rateIns vtNLast (vtRate (4 * vtNPerm) vtNLast) vtZ ++ vtStateIn vtNPerm) (vRun vtLastOut 13)
    vtZ

/-- The address of the last permutation's output run, which the function returns. -/
def vtPtrT : Stmt := addrT vtPtr (vRun vtLastOut 13)

theorem vtEval_check : ∀ k < vtNEv,
    stmtsEqb (vtEvalT (vtEvalData.getD k (0, 0)).2 k)
      ((vtAt (vtEvalData.getD k (0, 0)).1).take (vtEvalT (vtEvalData.getD k (0, 0)).2 k).length) =
      true := by
  decide +kernel

theorem vtCap_check : stmtsEqb vtCapT ((vtAt vtCapAt).take 5) = true := by
  decide +kernel

theorem vtPerm_check : ∀ j < vtNPerm,
    stmtsEqb [vtPermT j] ((vtAt (vtPermData.getD j (0, 0)).1).take 1) = true := by
  decide +kernel

theorem vtLast_check : stmtsEqb [vtLastT] ((vtAt vtLastAt).take 1) = true := by
  decide +kernel

theorem vtPtr_check : stmtsEqb [vtPtrT] ((vtAt vtPtrAt).take 1) = true := by
  decide +kernel

end
end LeanVM.Guest.B1.Tables
