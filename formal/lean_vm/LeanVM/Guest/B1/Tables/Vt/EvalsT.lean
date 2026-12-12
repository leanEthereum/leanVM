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
  [(2446, 2437), (2455, 2447), (2464, 2457), (2473, 2467), (2488, 2495), (2497, 2505),
    (2506, 2515), (2515, 2525), (2525, 2548), (2534, 2558), (2543, 2568), (2552, 2578),
    (2562, 2601), (2571, 2611), (2580, 2621), (2792, 2834), (2802, 2857), (2811, 2867),
    (2820, 2877), (2829, 2887), (2839, 2910), (2848, 2920), (2857, 2930), (2866, 2940),
    (2876, 2963), (2885, 2973), (2894, 2983), (2903, 2993), (2913, 3016), (2922, 3026),
    (3153, 3258), (3162, 3268), (3172, 3291), (3181, 3301), (3190, 3311), (3199, 3321),
    (3209, 3344), (3218, 3354), (3350, 3487), (3359, 3497), (3369, 3520), (3378, 3530),
    (3387, 3540), (3396, 3550), (3406, 3573), (3415, 3583), (3424, 3593), (3433, 3603),
    (3443, 3626), (3452, 3636), (3461, 3646), (3470, 3656), (3480, 3679), (3708, 3908),
    (3717, 3918), (3726, 3928), (3736, 3951), (3745, 3961), (3754, 3971), (3763, 3981),
    (3773, 4004), (3782, 4014), (3791, 4024), (3800, 4034), (3810, 4057), (3819, 4067),
    (3828, 4077), (4070, 4320), (4080, 4343), (4089, 4353), (4098, 4363), (4107, 4373),
    (4117, 4396), (4126, 4406), (4135, 4416), (4144, 4426), (4154, 4449), (4163, 4459),
    (4172, 4469), (4181, 4479), (4191, 4502), (4200, 4512), (4209, 4522), (4218, 4532),
    (4228, 4555), (4237, 4565), (4246, 4575), (4255, 4585), (4265, 4608), (4274, 4618),
    (4283, 4628), (4292, 4638), (4302, 4661), (4311, 4671), (4320, 4681), (4329, 4691),
    (4339, 4714), (4348, 4724), (4357, 4734), (4366, 4744), (4376, 4767), (4385, 4777),
    (4394, 4787), (4403, 4797), (4413, 4820), (4422, 4830), (4431, 4840), (4440, 4850),
    (4450, 4873), (4459, 4883), (4468, 4893), (4477, 4903), (4487, 4926), (4496, 4936),
    (4505, 4946), (4514, 4956), (4524, 4979), (4533, 4989), (4542, 4999), (4551, 5009),
    (4561, 5032), (4570, 5042), (4579, 5052), (4588, 5062), (4598, 5085), (4607, 5095),
    (4616, 5105), (4625, 5115), (4635, 5138), (4644, 5148), (4653, 5158), (4662, 5168),
    (4672, 5191), (4681, 5201), (4690, 5211), (4699, 5221), (4709, 5244), (4718, 5254),
    (4727, 5264), (4736, 5274), (4746, 5297), (4755, 5307), (4764, 5317), (4773, 5327),
    (4783, 5350), (4792, 5360), (4801, 5370), (4810, 5380), (4820, 5403), (4829, 5413),
    (4838, 5423), (4847, 5433), (4857, 5456), (4866, 5466), (4875, 5476), (4884, 5486),
    (4894, 5509), (4903, 5519), (4912, 5529), (4921, 5539), (4931, 5562), (4940, 5572),
    (4949, 5582), (4958, 5592), (4968, 5615), (4977, 5625), (4986, 5635), (4995, 5645),
    (5005, 5668), (5014, 5678), (5023, 5688), (5032, 5698), (5042, 5721), (5051, 5731),
    (5060, 5741), (5069, 5751), (5079, 5774), (5088, 5784), (5097, 5794), (5106, 5804),
    (5116, 5827), (5125, 5837), (5134, 5847), (5143, 5857), (5153, 5880), (5162, 5890),
    (5171, 5900), (5180, 5910), (5190, 5933), (5199, 5943), (5208, 5953), (5217, 5963),
    (5227, 5986), (5236, 5996), (5245, 6006)]

/-- The permutations: first statement, outputs' first value. -/
def vtPermData : List (ℕ × ℕ) :=
  [(2487, 2482), (2524, 2535), (2561, 2588), (2801, 2844), (2838, 2897), (2875, 2950),
    (2912, 3003), (3171, 3278), (3208, 3331), (3368, 3507), (3405, 3560), (3442, 3613),
    (3479, 3666), (3735, 3938), (3772, 3991), (3809, 4044), (4079, 4330), (4116, 4383),
    (4153, 4436), (4190, 4489), (4227, 4542), (4264, 4595), (4301, 4648), (4338, 4701),
    (4375, 4754), (4412, 4807), (4449, 4860), (4486, 4913), (4523, 4966), (4560, 5019),
    (4597, 5072), (4634, 5125), (4671, 5178), (4708, 5231), (4745, 5284), (4782, 5337),
    (4819, 5390), (4856, 5443), (4893, 5496), (4930, 5549), (4967, 5602), (5004, 5655),
    (5041, 5708), (5078, 5761), (5115, 5814), (5152, 5867), (5189, 5920), (5226, 5973)]

/-- The table sumcheck's sponge pointer, which the first permutation reads. -/
abbrev vtSp : ℕ := 2433

/-- The position of the first of its five reads. -/
abbrev vtCapAt : ℕ := 2482

/-- The first value read through it: cell `8` of its state. -/
abbrev vtCap0 : ℕ := 2477

/-- The zero of the padding run: the value slots every permutation reads. -/
abbrev vtZ : ℕ := 1197

/-- The last permutation's tail run: the third evaluation's two cells copied, two zeros. -/
abbrev vtTail : ℕ := 7723

/-- The last permutation's position. -/
abbrev vtLastAt : ℕ := 6966

/-- The last permutation's output run's first value: the public input's challenge. -/
abbrev vtLastOut : ℕ := 7727

/-- The position of the pointer to the last permutation's state. -/
abbrev vtPtrAt : ℕ := 6990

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
