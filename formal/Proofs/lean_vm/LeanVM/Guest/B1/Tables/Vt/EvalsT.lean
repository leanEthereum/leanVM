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
  [(2352, 2310), (2363, 2320), (2374, 2330), (2385, 2340), (2402, 2368), (2413, 2378),
    (2424, 2388), (2435, 2398), (2447, 2421), (2458, 2431), (2469, 2441), (2480, 2451),
    (2492, 2474), (2503, 2484), (2514, 2494), (2720, 2699), (2732, 2722), (2743, 2732),
    (2754, 2742), (2765, 2752), (2777, 2775), (2788, 2785), (2799, 2795), (2810, 2805),
    (2822, 2828), (2833, 2838), (2844, 2848), (2855, 2858), (2867, 2881), (2878, 2891),
    (3103, 3115), (3114, 3125), (3126, 3148), (3137, 3158), (3148, 3168), (3159, 3178),
    (3171, 3201), (3182, 3211), (3312, 3340), (3323, 3350), (3335, 3373), (3346, 3383),
    (3357, 3393), (3368, 3403), (3380, 3426), (3391, 3436), (3402, 3446), (3413, 3456),
    (3425, 3479), (3436, 3489), (3447, 3499), (3643, 3694), (3655, 3717), (3666, 3727),
    (3677, 3737), (3688, 3747), (3700, 3770), (3711, 3780), (3722, 3790), (3733, 3800),
    (3745, 3823), (3756, 3833), (3767, 3843), (3778, 3853), (3790, 3876), (4024, 4109),
    (4035, 4119), (4046, 4129), (4058, 4152), (4069, 4162), (4080, 4172), (4091, 4182),
    (4103, 4205), (4114, 4215), (4125, 4225), (4136, 4235), (4148, 4258), (4159, 4268),
    (4170, 4278), (4181, 4288), (4193, 4311), (4204, 4321), (4215, 4331), (4226, 4341),
    (4238, 4364), (4249, 4374), (4260, 4384), (4271, 4394), (4283, 4417), (4294, 4427),
    (4305, 4437), (4316, 4447), (4328, 4470), (4339, 4480), (4350, 4490), (4361, 4500),
    (4373, 4523), (4384, 4533), (4395, 4543), (4406, 4553), (4418, 4576), (4429, 4586),
    (4440, 4596), (4451, 4606), (4463, 4629), (4474, 4639), (4485, 4649), (4496, 4659),
    (4508, 4682), (4519, 4692), (4530, 4702), (4541, 4712), (4553, 4735), (4564, 4745),
    (4575, 4755), (4586, 4765), (4598, 4788), (4609, 4798), (4620, 4808), (4631, 4818),
    (4643, 4841), (4654, 4851), (4665, 4861), (4676, 4871), (4688, 4894), (4699, 4904),
    (4710, 4914), (4721, 4924), (4733, 4947), (4744, 4957), (4755, 4967), (4766, 4977),
    (4778, 5000), (4789, 5010), (4800, 5020), (4811, 5030), (4823, 5053), (4834, 5063),
    (4845, 5073), (4856, 5083), (4868, 5106), (4879, 5116), (4890, 5126), (4901, 5136),
    (4913, 5159), (4924, 5169), (4935, 5179), (4946, 5189), (4958, 5212), (4969, 5222),
    (4980, 5232), (4991, 5242), (5003, 5265), (5014, 5275), (5025, 5285), (5036, 5295),
    (5048, 5318), (5059, 5328), (5070, 5338), (5081, 5348), (5093, 5371), (5104, 5381),
    (5115, 5391), (5126, 5401), (5138, 5424), (5149, 5434), (5160, 5444), (5171, 5454),
    (5183, 5477), (5194, 5487), (5205, 5497), (5216, 5507), (5228, 5530), (5239, 5540),
    (5250, 5550), (5261, 5560), (5273, 5583), (5284, 5593), (5295, 5603), (5306, 5613),
    (5318, 5636), (5329, 5646), (5340, 5656), (5351, 5666), (5363, 5689), (5374, 5699),
    (5385, 5709), (5396, 5719), (5408, 5742), (5419, 5752), (5430, 5762), (5441, 5772),
    (5453, 5795), (5464, 5805), (5475, 5815), (5486, 5825), (5498, 5848), (5509, 5858),
    (5520, 5868), (5531, 5878), (5543, 5901), (5554, 5911)]

/-- The permutations: first statement, outputs' first value. -/
def vtPermData : List (ℕ × ℕ) :=
  [(2401, 2355), (2446, 2408), (2491, 2461), (2731, 2709), (2776, 2762), (2821, 2815),
    (2866, 2868), (3125, 3135), (3170, 3188), (3334, 3360), (3379, 3413), (3424, 3466),
    (3654, 3704), (3699, 3757), (3744, 3810), (3789, 3863), (4057, 4139), (4102, 4192),
    (4147, 4245), (4192, 4298), (4237, 4351), (4282, 4404), (4327, 4457), (4372, 4510),
    (4417, 4563), (4462, 4616), (4507, 4669), (4552, 4722), (4597, 4775), (4642, 4828),
    (4687, 4881), (4732, 4934), (4777, 4987), (4822, 5040), (4867, 5093), (4912, 5146),
    (4957, 5199), (5002, 5252), (5047, 5305), (5092, 5358), (5137, 5411), (5182, 5464),
    (5227, 5517), (5272, 5570), (5317, 5623), (5362, 5676), (5407, 5729), (5452, 5782),
    (5497, 5835), (5542, 5888)]

/-- The table sumcheck's sponge pointer, which the first permutation reads. -/
abbrev vtSp : ℕ := 2306

/-- The position of the first of its five reads. -/
abbrev vtCapAt : ℕ := 2396

/-- The first value read through it: cell `8` of its state. -/
abbrev vtCap0 : ℕ := 2350

/-- The zero of the padding run: the value slots every permutation reads. -/
abbrev vtZ : ℕ := 1202

/-- The last permutation's position. -/
abbrev vtLastAt : ℕ := 7118

/-- The last permutation's output run's first value: the public input's challenge. -/
abbrev vtLastOut : ℕ := 7473

/-- The position of the pointer to the last permutation's state. -/
abbrev vtPtrAt : ℕ := 7142

/-- The pointer to the last permutation's state, which the function returns. -/
abbrev vtPtr : ℕ := 7504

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

/-- The last permutation: the rate cells of the evaluations past the last fourth; the public input's challenge at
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
