/-
  LeanVM.Guest.B1.Tables.Vt.EvalsT

  The templates of `verify_tables`' table evaluations: the `N_COL_EVALS` words read, each copied,
  the permutations between them (the first on the table sumcheck's sponge, read through its pointer),
  the last, whose challenge is the public input's, after the tail run of the three evaluations it takes, and
  the pointer to its state the function returns. `scripts/b1c-vt/all.py` writes the data `vtEvalData`,
  `vtPermData`, `vtSp`, `vtCapAt`, `vtCap0`, `vtZ`, `vtTail`, `vtLastAt`, `vtLastOut`, `vtPtrAt` and `vtPtr`
  (`regen-guest.sh`, step `vt`).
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
the table sumcheck's sponge pointer `vtSp` (`vtCapT`). `vtLastT`: the permutation after the three
evaluations past the last fourth, the third's cells copied into the tail run `vtTail` (`vtTailT`);
its challenge is the public input's, and `vtPtrT` takes the address of its output run. Every
permutation's value slots read the padding run's zero `vtZ`. The data is written by
`scripts/b1c-vt/genevals.py`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The evaluations: first statement, value. -/
def vtEvalData : List (ℕ × ℕ) :=
  [(2464, 2437), (2475, 2447), (2486, 2457), (2497, 2467), (2514, 2495), (2525, 2505),
    (2536, 2515), (2547, 2525), (2559, 2548), (2570, 2558), (2581, 2568), (2592, 2578),
    (2604, 2601), (2615, 2611), (2626, 2621), (2840, 2834), (2852, 2857), (2863, 2867),
    (2874, 2877), (2885, 2887), (2897, 2910), (2908, 2920), (2919, 2930), (2930, 2940),
    (2942, 2963), (2953, 2973), (2964, 2983), (2975, 2993), (2987, 3016), (2998, 3026),
    (3231, 3258), (3242, 3268), (3254, 3291), (3265, 3301), (3276, 3311), (3287, 3321),
    (3299, 3344), (3310, 3354), (3444, 3487), (3455, 3497), (3467, 3520), (3478, 3530),
    (3489, 3540), (3500, 3550), (3512, 3573), (3523, 3583), (3534, 3593), (3545, 3603),
    (3557, 3626), (3568, 3636), (3579, 3646), (3590, 3656), (3602, 3679), (3832, 3908),
    (3843, 3918), (3854, 3928), (3866, 3951), (3877, 3961), (3888, 3971), (3899, 3981),
    (3911, 4004), (3922, 4014), (3933, 4024), (3944, 4034), (3956, 4057), (3967, 4067),
    (3978, 4077), (4222, 4320), (4234, 4343), (4245, 4353), (4256, 4363), (4267, 4373),
    (4279, 4396), (4290, 4406), (4301, 4416), (4312, 4426), (4324, 4449), (4335, 4459),
    (4346, 4469), (4357, 4479), (4369, 4502), (4380, 4512), (4391, 4522), (4402, 4532),
    (4414, 4555), (4425, 4565), (4436, 4575), (4447, 4585), (4459, 4608), (4470, 4618),
    (4481, 4628), (4492, 4638), (4504, 4661), (4515, 4671), (4526, 4681), (4537, 4691),
    (4549, 4714), (4560, 4724), (4571, 4734), (4582, 4744), (4594, 4767), (4605, 4777),
    (4616, 4787), (4627, 4797), (4639, 4820), (4650, 4830), (4661, 4840), (4672, 4850),
    (4684, 4873), (4695, 4883), (4706, 4893), (4717, 4903), (4729, 4926), (4740, 4936),
    (4751, 4946), (4762, 4956), (4774, 4979), (4785, 4989), (4796, 4999), (4807, 5009),
    (4819, 5032), (4830, 5042), (4841, 5052), (4852, 5062), (4864, 5085), (4875, 5095),
    (4886, 5105), (4897, 5115), (4909, 5138), (4920, 5148), (4931, 5158), (4942, 5168),
    (4954, 5191), (4965, 5201), (4976, 5211), (4987, 5221), (4999, 5244), (5010, 5254),
    (5021, 5264), (5032, 5274), (5044, 5297), (5055, 5307), (5066, 5317), (5077, 5327),
    (5089, 5350), (5100, 5360), (5111, 5370), (5122, 5380), (5134, 5403), (5145, 5413),
    (5156, 5423), (5167, 5433), (5179, 5456), (5190, 5466), (5201, 5476), (5212, 5486),
    (5224, 5509), (5235, 5519), (5246, 5529), (5257, 5539), (5269, 5562), (5280, 5572),
    (5291, 5582), (5302, 5592), (5314, 5615), (5325, 5625), (5336, 5635), (5347, 5645),
    (5359, 5668), (5370, 5678), (5381, 5688), (5392, 5698), (5404, 5721), (5415, 5731),
    (5426, 5741), (5437, 5751), (5449, 5774), (5460, 5784), (5471, 5794), (5482, 5804),
    (5494, 5827), (5505, 5837), (5516, 5847), (5527, 5857), (5539, 5880), (5550, 5890),
    (5561, 5900), (5572, 5910), (5584, 5933), (5595, 5943), (5606, 5953), (5617, 5963),
    (5629, 5986), (5640, 5996), (5651, 6006)]

/-- The permutations: first statement, outputs' first value. -/
def vtPermData : List (ℕ × ℕ) :=
  [(2513, 2482), (2558, 2535), (2603, 2588), (2851, 2844), (2896, 2897), (2941, 2950),
    (2986, 3003), (3253, 3278), (3298, 3331), (3466, 3507), (3511, 3560), (3556, 3613),
    (3601, 3666), (3865, 3938), (3910, 3991), (3955, 4044), (4233, 4330), (4278, 4383),
    (4323, 4436), (4368, 4489), (4413, 4542), (4458, 4595), (4503, 4648), (4548, 4701),
    (4593, 4754), (4638, 4807), (4683, 4860), (4728, 4913), (4773, 4966), (4818, 5019),
    (4863, 5072), (4908, 5125), (4953, 5178), (4998, 5231), (5043, 5284), (5088, 5337),
    (5133, 5390), (5178, 5443), (5223, 5496), (5268, 5549), (5313, 5602), (5358, 5655),
    (5403, 5708), (5448, 5761), (5493, 5814), (5538, 5867), (5583, 5920), (5628, 5973)]

/-- The table sumcheck's sponge pointer, which the first permutation reads. -/
abbrev vtSp : ℕ := 2433

/-- The position of the first of its five reads. -/
abbrev vtCapAt : ℕ := 2508

/-- The first value read through it: cell `8` of its state. -/
abbrev vtCap0 : ℕ := 2477

/-- The zero of the padding run: the value slots every permutation reads. -/
abbrev vtZ : ℕ := 1197

/-- The last permutation's tail run: the third evaluation's two cells copied, two zeros. -/
abbrev vtTail : ℕ := 7723

/-- The last permutation's position. -/
abbrev vtLastAt : ℕ := 7374

/-- The last permutation's output run's first value: the public input's challenge. -/
abbrev vtLastOut : ℕ := 7727

/-- The position of the pointer to the last permutation's state. -/
abbrev vtPtrAt : ℕ := 7398

/-- The pointer to the last permutation's state, which the function returns. -/
abbrev vtPtr : ℕ := 7758

/-- Evaluation `k`'s value, read by the recursors (`vtEvB_eq`). -/
def vtEvB (k : ℕ) : ℕ := (elemR vtEvalData k (0, 0)).2

theorem vtEvB_eq (k : ℕ) : vtEvB k = (vtEvalData.getD k (0, 0)).2 := by rw [vtEvB, elemR_getD]

/-- An evaluation's statements. -/
def vtEvalT (b off : ℕ) : List Stmt :=
  fsNextT (.n (val% «verify_tables» "cursor@5")) off b ⧺ [.atom (.copy (.n (b + 9)) (.n b))]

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

/-- The rate cells `fs_next` packs of the words read into `bs`: `b + 6`, `b + 8` each. -/
def vtCells (bs : List ℕ) : List V := bs.flatMap fun b ↦ [V.n (b + 6), .n (b + 8)]

/-- The rate cells of evaluations `k .. k + n - 1`. -/
def vtRate (k n : ℕ) : List V := vtCells ((List.range n).map fun i ↦ vtEvB (k + i))

/-- Permutation `j`'s statement. -/
def vtPermT (j : ℕ) : Stmt :=
  permA (rateIns 4 (vtRate (4 * j) 4) vtZ ++ vtStateIn j) (vRun (vtPermData.getD j (0, 0)).2 13) vtZ

/-- The last permutation's tail run: the third of its evaluations' cells, two zeros. -/
def vtTailT : List Stmt :=
  tail3T ((vtRate (4 * vtNPerm) vtNLast).getD 4 default) ((vtRate (4 * vtNPerm) vtNLast).getD 5 default)
    vtTail

/-- The last permutation: the last three evaluations' rate cells, the tail run's; the public
input's challenge at `vtLastOut`. -/
def vtLastT : Stmt :=
  permA (rateIns vtNLast (vtRate (4 * vtNPerm) vtNLast) vtTail ++ vtStateIn vtNPerm)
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

theorem vtTail_check : stmtsEqb vtTailT ((vtAt (vtLastAt - 4)).take 4) = true := by
  decide +kernel

theorem vtLast_check : stmtsEqb [vtLastT] ((vtAt vtLastAt).take 1) = true := by
  decide +kernel

theorem vtPtr_check : stmtsEqb [vtPtrT] ((vtAt vtPtrAt).take 1) = true := by
  decide +kernel

end
end LeanVM.Guest.B1.Tables
