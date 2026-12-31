/-
  LeanVM.Guest.B1.Tables.Vt.EvalsT

  The templates of `verify_tables`' table evaluations: the `N_COL_EVALS` words read, each copied,
  the permutations between them (the first on the table sumcheck's sponge, read through its pointer),
  the last, whose challenge is the public input's, taking the evaluations past the last fourth, and
  the pointer to its state the function returns. `scripts/b1c-vt/all.py` writes the data `vtEvalData`,
  `vtPermData`, `vtSp`, `vtCapAt`, `vtCap0`, `vtZ`, `vtLastAt`, `vtLastOut`, `vtPtrAt` and `vtPtr`
  (`regen-guest.sh`, step `vt`).
-/

module

public import LeanVM.Core.Compiled
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
import LeanVM.Core.StmtsAppend
public import LeanVM.Guest.B1.Tables.Vt.Base
public import LeanVM.Guest.B1.Fs.Templates
public import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts

/-!
# The table evaluations' templates

`vtEvalData[k]`: evaluation `k`'s first statement and its value; it is `fs_next` at the cursor
`cursor@2` (offset `k`, the words `col_eval_words` names), copied into `col_evals`.
`vtPermData[j]`: the permutation before evaluation `4(j + 1)`, its statement and its output run's
first value; its state cells `8 .. 12` are the previous one's outputs, the first's the five reads of
the table sumcheck's sponge pointer `vtSp` (`vtCapT`). `vtLastT`: the permutation after the
evaluations past the last fourth; its challenge is the public input's, and `vtPtrT` takes the address
of its output run. Every
permutation's value slots read the padding run's zero `vtZ`. The data is written by
`scripts/b1c-vt/genevals.py`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The evaluations: first statement, value. -/
def vtEvalData : List (ℕ × ℕ) :=
  [(2474, 2430), (2485, 2440), (2496, 2450), (2507, 2460), (2524, 2488), (2535, 2498),
    (2546, 2508), (2557, 2518), (2569, 2541), (2580, 2551), (2591, 2561), (2602, 2571),
    (2614, 2594), (2625, 2604), (2636, 2614), (2842, 2819), (2854, 2842), (2865, 2852),
    (2876, 2862), (2887, 2872), (2899, 2895), (2910, 2905), (2921, 2915), (2932, 2925),
    (2944, 2948), (2955, 2958), (2966, 2968), (2977, 2978), (2989, 3001), (3000, 3011),
    (3225, 3235), (3236, 3245), (3248, 3268), (3259, 3278), (3270, 3288), (3281, 3298),
    (3293, 3321), (3304, 3331), (3434, 3460), (3445, 3470), (3457, 3493), (3468, 3503),
    (3479, 3513), (3490, 3523), (3502, 3546), (3513, 3556), (3524, 3566), (3535, 3576),
    (3547, 3599), (3558, 3609), (3569, 3619), (3765, 3814), (3777, 3837), (3788, 3847),
    (3799, 3857), (3810, 3867), (3822, 3890), (3833, 3900), (3844, 3910), (3855, 3920),
    (3867, 3943), (3878, 3953), (3889, 3963), (3900, 3973), (3912, 3996), (4146, 4229),
    (4157, 4239), (4168, 4249), (4180, 4272), (4191, 4282), (4202, 4292), (4213, 4302),
    (4225, 4325), (4236, 4335), (4247, 4345), (4258, 4355), (4270, 4378), (4281, 4388),
    (4292, 4398), (4303, 4408), (4315, 4431), (4326, 4441), (4337, 4451), (4348, 4461),
    (4360, 4484), (4371, 4494), (4382, 4504), (4393, 4514), (4405, 4537), (4416, 4547),
    (4427, 4557), (4438, 4567), (4450, 4590), (4461, 4600), (4472, 4610), (4483, 4620),
    (4495, 4643), (4506, 4653), (4517, 4663), (4528, 4673), (4540, 4696), (4551, 4706),
    (4562, 4716), (4573, 4726), (4585, 4749), (4596, 4759), (4607, 4769), (4618, 4779),
    (4630, 4802), (4641, 4812), (4652, 4822), (4663, 4832), (4675, 4855), (4686, 4865),
    (4697, 4875), (4708, 4885), (4720, 4908), (4731, 4918), (4742, 4928), (4753, 4938),
    (4765, 4961), (4776, 4971), (4787, 4981), (4798, 4991), (4810, 5014), (4821, 5024),
    (4832, 5034), (4843, 5044), (4855, 5067), (4866, 5077), (4877, 5087), (4888, 5097),
    (4900, 5120), (4911, 5130), (4922, 5140), (4933, 5150), (4945, 5173), (4956, 5183),
    (4967, 5193), (4978, 5203), (4990, 5226), (5001, 5236), (5012, 5246), (5023, 5256),
    (5035, 5279), (5046, 5289), (5057, 5299), (5068, 5309), (5080, 5332), (5091, 5342),
    (5102, 5352), (5113, 5362), (5125, 5385), (5136, 5395), (5147, 5405), (5158, 5415),
    (5170, 5438), (5181, 5448), (5192, 5458), (5203, 5468), (5215, 5491), (5226, 5501),
    (5237, 5511), (5248, 5521), (5260, 5544), (5271, 5554), (5282, 5564), (5293, 5574),
    (5305, 5597), (5316, 5607), (5327, 5617), (5338, 5627), (5350, 5650), (5361, 5660),
    (5372, 5670), (5383, 5680), (5395, 5703), (5406, 5713), (5417, 5723), (5428, 5733),
    (5440, 5756), (5451, 5766), (5462, 5776), (5473, 5786), (5485, 5809), (5496, 5819),
    (5507, 5829), (5518, 5839), (5530, 5862), (5541, 5872), (5552, 5882), (5563, 5892),
    (5575, 5915), (5586, 5925), (5597, 5935), (5608, 5945), (5620, 5968), (5631, 5978),
    (5642, 5988), (5653, 5998), (5665, 6021), (5676, 6031)]

/-- The permutations: first statement, outputs' first value. -/
def vtPermData : List (ℕ × ℕ) :=
  [(2523, 2475), (2568, 2528), (2613, 2581), (2853, 2829), (2898, 2882), (2943, 2935),
    (2988, 2988), (3247, 3255), (3292, 3308), (3456, 3480), (3501, 3533), (3546, 3586),
    (3776, 3824), (3821, 3877), (3866, 3930), (3911, 3983), (4179, 4259), (4224, 4312),
    (4269, 4365), (4314, 4418), (4359, 4471), (4404, 4524), (4449, 4577), (4494, 4630),
    (4539, 4683), (4584, 4736), (4629, 4789), (4674, 4842), (4719, 4895), (4764, 4948),
    (4809, 5001), (4854, 5054), (4899, 5107), (4944, 5160), (4989, 5213), (5034, 5266),
    (5079, 5319), (5124, 5372), (5169, 5425), (5214, 5478), (5259, 5531), (5304, 5584),
    (5349, 5637), (5394, 5690), (5439, 5743), (5484, 5796), (5529, 5849), (5574, 5902),
    (5619, 5955), (5664, 6008)]

/-- The table sumcheck's sponge pointer, which the first permutation reads. -/
abbrev vtSp : ℕ := 2426

/-- The position of the first of its five reads. -/
abbrev vtCapAt : ℕ := 2518

/-- The first value read through it: cell `8` of its state. -/
abbrev vtCap0 : ℕ := 2470

/-- The zero of the padding run: the value slots every permutation reads. -/
abbrev vtZ : ℕ := 1282

/-- The last permutation's position. -/
abbrev vtLastAt : ℕ := 7240

/-- The last permutation's output run's first value: `keccak_claims`' challenge. -/
abbrev vtLastOut : ℕ := 7593

/-- The position of the pointer to the last permutation's state. -/
abbrev vtPtrAt : ℕ := 7244

/-- The pointer to the last permutation's state, which the function returns. -/
abbrev vtPtr : ℕ := 7609

/-- Evaluation `k`'s value, read by the recursors (`vtEvB_eq`). -/
def vtEvB (k : ℕ) : ℕ := (elemR vtEvalData k (0, 0)).2

theorem vtEvB_eq (k : ℕ) : vtEvB k = (vtEvalData.getD k (0, 0)).2 := by rw [vtEvB, elemR_getD]

/-- An evaluation's statements. -/
def vtEvalT (b off : ℕ) : List Stmt :=
  fsNextT (.n (val% «verify_tables» "cursor@2")) off b ⧺ [.atom (.copy (.n (b + 9)) (.n b))]

/-- `N_COL_EVALS`: the evaluations read. -/
abbrev vtNEv : ℕ := guest_const% N_COL_EVALS

/-- The permutations between the evaluations: one before each fourth but the first. -/
abbrev vtNPerm : ℕ := (vtNEv - 1) / 4

/-- The evaluations past the last fourth, which the last permutation takes: one to four. -/
abbrev vtNLast : ℕ := vtNEv - 4 * vtNPerm

/-- The five reads of the table sumcheck's sponge pointer: its state's cells `8 .. 12`. -/
def vtCapT : List Stmt := stLoadT (.n vtSp) vtCap0

/-- The state cells `8 .. 12` permutation `j` reads: the previous one's outputs, the first's the
pointer's reads. -/
def vtStateIn (j : ℕ) : List V :=
  vRun (if j = 0 then vtCap0 else (vtPermData.getD (j - 1) (0, 0)).2 + 8) 5

/-- The rate cells `fs_next` packs of the words read into `bs`: `b + 6`, `b + 8` each. -/
def vtCells (bs : List ℕ) : List V := bs.flatMap fun b ↦ [V.n (b + 6), .n (b + 8)]

/-- The rate cells of evaluations `k .. k + n - 1`. -/
def vtRate (k n : ℕ) : List V := vtCells ((List.range n).map fun i ↦ vtEvB (k + i))

/-- Permutation `j`'s statement. -/
def vtPermT (j : ℕ) : Stmt :=
  permA (rateIns 4 (vtRate (4 * j) 4) vtZ ++ vtStateIn j) (vRun (vtPermData.getD j (0, 0)).2 13) vtZ

/-- The last permutation: the rate cells of the evaluations past the last fourth; `keccak_claims`' challenge at
`vtLastOut`. -/
def vtLastT : Stmt :=
  permA (rateIns vtNLast (vtRate (4 * vtNPerm) vtNLast) vtZ ++ vtStateIn vtNPerm)
    (vRun vtLastOut 13) vtZ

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
