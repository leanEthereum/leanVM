/-
  LeanVM.Guest.B1.Tables.Vt.EvalsT

  The templates of `verify_tables`' table evaluations: the `N_COL_EVALS` words read, each copied,
  the permutations between them (the first on the table sumcheck's sponge, read through its pointer),
  the last, whose challenge is the public input's, taking the four evaluations past the last fourth, and
  the pointer to its state the function returns. `scripts/b1c-vt/all.py` writes the data `vtEvalData`,
  `vtPermData`, `vtSp`, `vtCapAt`, `vtCap0`, `vtZ`, `vtLastAt`, `vtLastOut`, `vtPtrAt` and `vtPtr`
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
`cursor@2` (offset `k`, the words `col_eval_words` names), copied into `col_evals`.
`vtPermData[j]`: the permutation before evaluation `4(j + 1)`, its statement and its output run's
first value; its state cells `8 .. 12` are the previous one's outputs, the first's the five reads of
the table sumcheck's sponge pointer `vtSp` (`vtCapT`). `vtLastT`: the permutation after the four
evaluations past the last fourth; its challenge is the public input's, and `vtPtrT` takes the address
of its output run. Every
permutation's value slots read the padding run's zero `vtZ`. The data is written by
`scripts/b1c-vt/genevals.py`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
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
    (3425, 3479), (3436, 3489), (3447, 3499), (3458, 3509), (3470, 3532), (3692, 3753),
    (3703, 3763), (3714, 3773), (3726, 3796), (3737, 3806), (3748, 3816), (3759, 3826),
    (3771, 3849), (3782, 3859), (3793, 3869), (3804, 3879), (3816, 3902), (3827, 3912),
    (3838, 3922), (4072, 4155), (4084, 4178), (4095, 4188), (4106, 4198), (4117, 4208),
    (4129, 4231), (4140, 4241), (4151, 4251), (4162, 4261), (4174, 4284), (4185, 4294),
    (4196, 4304), (4207, 4314), (4219, 4337), (4230, 4347), (4241, 4357), (4252, 4367),
    (4264, 4390), (4275, 4400), (4286, 4410), (4297, 4420), (4309, 4443), (4320, 4453),
    (4331, 4463), (4342, 4473), (4354, 4496), (4365, 4506), (4376, 4516), (4387, 4526),
    (4399, 4549), (4410, 4559), (4421, 4569), (4432, 4579), (4444, 4602), (4455, 4612),
    (4466, 4622), (4477, 4632), (4489, 4655), (4500, 4665), (4511, 4675), (4522, 4685),
    (4534, 4708), (4545, 4718), (4556, 4728), (4567, 4738), (4579, 4761), (4590, 4771),
    (4601, 4781), (4612, 4791), (4624, 4814), (4635, 4824), (4646, 4834), (4657, 4844),
    (4669, 4867), (4680, 4877), (4691, 4887), (4702, 4897), (4714, 4920), (4725, 4930),
    (4736, 4940), (4747, 4950), (4759, 4973), (4770, 4983), (4781, 4993), (4792, 5003),
    (4804, 5026), (4815, 5036), (4826, 5046), (4837, 5056), (4849, 5079), (4860, 5089),
    (4871, 5099), (4882, 5109), (4894, 5132), (4905, 5142), (4916, 5152), (4927, 5162),
    (4939, 5185), (4950, 5195), (4961, 5205), (4972, 5215), (4984, 5238), (4995, 5248),
    (5006, 5258), (5017, 5268), (5029, 5291), (5040, 5301), (5051, 5311), (5062, 5321),
    (5074, 5344), (5085, 5354), (5096, 5364), (5107, 5374), (5119, 5397), (5130, 5407),
    (5141, 5417), (5152, 5427), (5164, 5450), (5175, 5460), (5186, 5470), (5197, 5480),
    (5209, 5503), (5220, 5513), (5231, 5523), (5242, 5533), (5254, 5556), (5265, 5566),
    (5276, 5576), (5287, 5586), (5299, 5609), (5310, 5619), (5321, 5629), (5332, 5639),
    (5344, 5662), (5355, 5672), (5366, 5682), (5377, 5692), (5389, 5715), (5400, 5725),
    (5411, 5735), (5422, 5745), (5434, 5768), (5445, 5778), (5456, 5788), (5467, 5798),
    (5479, 5821), (5490, 5831), (5501, 5841), (5512, 5851), (5524, 5874), (5535, 5884),
    (5546, 5894), (5557, 5904), (5569, 5927), (5580, 5937), (5591, 5947), (5602, 5957)]

/-- The permutations: first statement, outputs' first value. -/
def vtPermData : List (ℕ × ℕ) :=
  [(2401, 2355), (2446, 2408), (2491, 2461), (2731, 2709), (2776, 2762), (2821, 2815),
    (2866, 2868), (3125, 3135), (3170, 3188), (3334, 3360), (3379, 3413), (3424, 3466),
    (3469, 3519), (3725, 3783), (3770, 3836), (3815, 3889), (4083, 4165), (4128, 4218),
    (4173, 4271), (4218, 4324), (4263, 4377), (4308, 4430), (4353, 4483), (4398, 4536),
    (4443, 4589), (4488, 4642), (4533, 4695), (4578, 4748), (4623, 4801), (4668, 4854),
    (4713, 4907), (4758, 4960), (4803, 5013), (4848, 5066), (4893, 5119), (4938, 5172),
    (4983, 5225), (5028, 5278), (5073, 5331), (5118, 5384), (5163, 5437), (5208, 5490),
    (5253, 5543), (5298, 5596), (5343, 5649), (5388, 5702), (5433, 5755), (5478, 5808),
    (5523, 5861), (5568, 5914)]

/-- The table sumcheck's sponge pointer, which the first permutation reads. -/
abbrev vtSp : ℕ := 2306

/-- The position of the first of its five reads. -/
abbrev vtCapAt : ℕ := 2396

/-- The first value read through it: cell `8` of its state. -/
abbrev vtCap0 : ℕ := 2350

/-- The zero of the padding run: the value slots every permutation reads. -/
abbrev vtZ : ℕ := 1202

/-- The last permutation's position. -/
abbrev vtLastAt : ℕ := 7166

/-- The last permutation's output run's first value: the public input's challenge. -/
abbrev vtLastOut : ℕ := 7519

/-- The position of the pointer to the last permutation's state. -/
abbrev vtPtrAt : ℕ := 7190

/-- The pointer to the last permutation's state, which the function returns. -/
abbrev vtPtr : ℕ := 7550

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

/-- The evaluations past the last fourth, which the last permutation takes: four. -/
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

/-- The last permutation: the last four evaluations' rate cells; the public input's challenge at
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
