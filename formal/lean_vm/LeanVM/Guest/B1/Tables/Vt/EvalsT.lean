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
  [(1952, 1955), (1956, 1959), (1960, 1963), (1964, 1967), (1969, 1974), (1973, 1978),
    (1977, 1982), (1981, 1986), (1986, 1993), (1990, 1997), (1994, 2001), (1998, 2005),
    (2003, 2012), (2197, 2206), (2201, 2210), (2205, 2214), (2210, 2221), (2214, 2225),
    (2218, 2229), (2222, 2233), (2227, 2240), (2231, 2244), (2235, 2248), (2239, 2252),
    (2244, 2259), (2248, 2263), (2451, 2466), (2455, 2470), (2460, 2477), (2464, 2481),
    (2468, 2485), (2472, 2489), (2477, 2496), (2600, 2619), (2604, 2623), (2608, 2627),
    (2613, 2634), (2617, 2638), (2621, 2642), (2625, 2646), (2630, 2653), (2634, 2657),
    (2638, 2661), (2642, 2665), (2647, 2672), (2651, 2676), (2655, 2680), (2862, 2887),
    (2867, 2894), (2871, 2898), (2875, 2902), (2879, 2906), (2884, 2913), (2888, 2917),
    (2892, 2921), (2896, 2925), (2901, 2932), (2905, 2936), (2909, 2940), (2913, 2944),
    (2918, 2951), (3143, 3176), (3147, 3180), (3151, 3184), (3156, 3191), (3160, 3195),
    (3164, 3199), (3168, 3203), (3173, 3210), (3177, 3214), (3181, 3218), (3185, 3222),
    (3190, 3229), (3194, 3233), (3198, 3237), (3202, 3241), (3207, 3248), (3211, 3252),
    (3215, 3256), (3219, 3260), (3224, 3267), (3228, 3271), (3232, 3275), (3236, 3279),
    (3241, 3286), (3245, 3290), (3249, 3294), (3253, 3298), (3258, 3305), (3262, 3309),
    (3266, 3313), (3270, 3317), (3275, 3324), (3279, 3328), (3283, 3332), (3287, 3336),
    (3292, 3343), (3296, 3347), (3300, 3351), (3304, 3355), (3309, 3362), (3313, 3366),
    (3317, 3370), (3321, 3374), (3326, 3381), (3330, 3385), (3334, 3389), (3338, 3393),
    (3343, 3400), (3347, 3404), (3351, 3408), (3355, 3412), (3360, 3419), (3364, 3423),
    (3368, 3427), (3372, 3431), (3377, 3438), (3381, 3442), (3385, 3446), (3389, 3450),
    (3394, 3457), (3398, 3461), (3402, 3465), (3406, 3469), (3411, 3476), (3415, 3480),
    (3419, 3484), (3423, 3488), (3428, 3495), (3432, 3499), (3436, 3503), (3440, 3507),
    (3445, 3514), (3449, 3518), (3453, 3522), (3457, 3526), (3462, 3533), (3466, 3537),
    (3470, 3541), (3474, 3545), (3479, 3552), (3483, 3556), (3487, 3560), (3491, 3564),
    (3496, 3571), (3500, 3575), (3504, 3579), (3508, 3583), (3513, 3590), (3517, 3594),
    (3521, 3598), (3525, 3602), (3530, 3609), (3534, 3613), (3538, 3617), (3542, 3621),
    (3547, 3628), (3551, 3632), (3555, 3636), (3559, 3640), (3564, 3647), (3568, 3651),
    (3572, 3655), (3576, 3659), (3581, 3666), (3585, 3670), (3589, 3674), (3593, 3678),
    (3598, 3685), (3602, 3689), (3606, 3693), (3610, 3697), (3615, 3704), (3619, 3708),
    (3623, 3712), (3627, 3716), (3632, 3723), (3636, 3727), (3640, 3731), (3644, 3735),
    (3649, 3742), (3653, 3746), (3657, 3750), (3661, 3754), (3666, 3761), (3670, 3765),
    (3674, 3769), (3678, 3773), (3683, 3780), (3687, 3784), (3691, 3788), (3695, 3792),
    (3700, 3799), (3704, 3803), (3708, 3807), (3712, 3811), (3717, 3818), (3721, 3822),
    (3725, 3826), (3729, 3830), (3734, 3837), (3738, 3841), (3742, 3845), (3746, 3849),
    (3751, 3856), (3755, 3860), (3759, 3864), (3763, 3868), (3768, 3875), (3772, 3879),
    (3776, 3883), (3780, 3887), (3785, 3894), (3789, 3898), (3793, 3902), (3797, 3906),
    (3802, 3913), (3806, 3917), (3810, 3921)]

/-- The permutations: first statement, outputs' first value. -/
def vtPermData : List (ℕ × ℕ) :=
  [(1968, 1971), (1985, 1990), (2002, 2009), (2209, 2218), (2226, 2237), (2243, 2256),
    (2459, 2474), (2476, 2493), (2612, 2631), (2629, 2650), (2646, 2669), (2866, 2891),
    (2883, 2910), (2900, 2929), (2917, 2948), (3155, 3188), (3172, 3207), (3189, 3226),
    (3206, 3245), (3223, 3264), (3240, 3283), (3257, 3302), (3274, 3321), (3291, 3340),
    (3308, 3359), (3325, 3378), (3342, 3397), (3359, 3416), (3376, 3435), (3393, 3454),
    (3410, 3473), (3427, 3492), (3444, 3511), (3461, 3530), (3478, 3549), (3495, 3568),
    (3512, 3587), (3529, 3606), (3546, 3625), (3563, 3644), (3580, 3663), (3597, 3682),
    (3614, 3701), (3631, 3720), (3648, 3739), (3665, 3758), (3682, 3777), (3699, 3796),
    (3716, 3815), (3733, 3834), (3750, 3853), (3767, 3872), (3784, 3891), (3801, 3910)]

/-- The table sumcheck's sponge pointer, which the first permutation reads. -/
abbrev vtSp : ℕ := 0

/-- The position of the first of its five reads. -/
abbrev vtCapAt : ℕ := 0

/-- The first value read through it: cell `8` of its state. -/
abbrev vtCap0 : ℕ := 0

/-- The zero of the padding run the last permutation reads past its message. -/
abbrev vtZ : ℕ := 0

/-- The last permutation's position. -/
abbrev vtLastAt : ℕ := 0

/-- The last permutation's output run's first value: the public input's challenge. -/
abbrev vtLastOut : ℕ := 0

/-- The position of the pointer to the last permutation's state. -/
abbrev vtPtrAt : ℕ := 0

/-- The pointer to the last permutation's state, which the function returns. -/
abbrev vtPtr : ℕ := 0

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
  permA (rateIns 4 (vtRate (4 * j) 4) vtZ ++ vtStateIn j) (vRun (vtPermData.getD j (0, 0)).2 13)

/-- The last permutation: the last evaluations' rate cells, the padding run's zeros past them;
the public input's challenge at `vtLastOut`. -/
def vtLastT : Stmt :=
  permA (rateIns vtNLast (vtRate (4 * vtNPerm) vtNLast) vtZ ++ vtStateIn vtNPerm) (vRun vtLastOut 13)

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
