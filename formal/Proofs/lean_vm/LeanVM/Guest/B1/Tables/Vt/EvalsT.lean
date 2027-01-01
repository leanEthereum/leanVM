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
first value; its state cells `8 .. 11` are the previous one's outputs, the first's the four reads of
the table sumcheck's sponge pointer `vtSp` (`vtCapT`). `vtLastT`: the permutation after the
evaluations past the last fourth; its challenge is the public input's, and `vtPtrT` takes the address
of its output run. Every
missing rate cell reads the padding run's zero `vtZ`. The data is written by
`scripts/b1c-vt/genevals.py`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The evaluations: first statement, value. -/
def vtEvalData : List (ℕ × ℕ) :=
  [(2265, 2231), (2276, 2241), (2287, 2251), (2298, 2261), (2314, 2287), (2325, 2297),
    (2336, 2307), (2347, 2317), (2359, 2339), (2370, 2349), (2381, 2359), (2392, 2369),
    (2404, 2391), (2415, 2401), (2426, 2411), (2632, 2616), (2644, 2638), (2655, 2648),
    (2666, 2658), (2677, 2668), (2689, 2690), (2700, 2700), (2711, 2710), (2722, 2720),
    (2734, 2742), (2745, 2752), (2756, 2762), (2767, 2772), (2779, 2794), (2790, 2804),
    (3015, 3028), (3026, 3038), (3038, 3060), (3049, 3070), (3060, 3080), (3071, 3090),
    (3083, 3112), (3094, 3122), (3224, 3251), (3235, 3261), (3247, 3283), (3258, 3293),
    (3269, 3303), (3280, 3313), (3292, 3335), (3303, 3345), (3314, 3355), (3325, 3365),
    (3337, 3387), (3348, 3397), (3359, 3407), (3555, 3602), (3567, 3624), (3578, 3634),
    (3589, 3644), (3600, 3654), (3612, 3676), (3623, 3686), (3634, 3696), (3645, 3706),
    (3657, 3728), (3668, 3738), (3679, 3748), (3690, 3758), (3702, 3780), (3936, 4013),
    (3947, 4023), (3958, 4033), (3970, 4055), (3981, 4065), (3992, 4075), (4003, 4085),
    (4015, 4107), (4026, 4117), (4037, 4127), (4048, 4137), (4060, 4159), (4071, 4169),
    (4082, 4179), (4093, 4189), (4105, 4211), (4116, 4221), (4127, 4231), (4138, 4241),
    (4150, 4263), (4161, 4273), (4172, 4283), (4183, 4293), (4195, 4315), (4206, 4325),
    (4217, 4335), (4228, 4345), (4240, 4367), (4251, 4377), (4262, 4387), (4273, 4397),
    (4285, 4419), (4296, 4429), (4307, 4439), (4318, 4449), (4330, 4471), (4341, 4481),
    (4352, 4491), (4363, 4501), (4375, 4523), (4386, 4533), (4397, 4543), (4408, 4553),
    (4420, 4575), (4431, 4585), (4442, 4595), (4453, 4605), (4465, 4627), (4476, 4637),
    (4487, 4647), (4498, 4657), (4510, 4679), (4521, 4689), (4532, 4699), (4543, 4709),
    (4555, 4731), (4566, 4741), (4577, 4751), (4588, 4761), (4600, 4783), (4611, 4793),
    (4622, 4803), (4633, 4813), (4645, 4835), (4656, 4845), (4667, 4855), (4678, 4865),
    (4690, 4887), (4701, 4897), (4712, 4907), (4723, 4917), (4735, 4939), (4746, 4949),
    (4757, 4959), (4768, 4969), (4780, 4991), (4791, 5001), (4802, 5011), (4813, 5021),
    (4825, 5043), (4836, 5053), (4847, 5063), (4858, 5073), (4870, 5095), (4881, 5105),
    (4892, 5115), (4903, 5125), (4915, 5147), (4926, 5157), (4937, 5167), (4948, 5177),
    (4960, 5199), (4971, 5209), (4982, 5219), (4993, 5229), (5005, 5251), (5016, 5261),
    (5027, 5271), (5038, 5281), (5050, 5303), (5061, 5313), (5072, 5323), (5083, 5333),
    (5095, 5355), (5106, 5365), (5117, 5375), (5128, 5385), (5140, 5407), (5151, 5417),
    (5162, 5427), (5173, 5437), (5185, 5459), (5196, 5469), (5207, 5479), (5218, 5489),
    (5230, 5511), (5241, 5521), (5252, 5531), (5263, 5541), (5275, 5563), (5286, 5573),
    (5297, 5583), (5308, 5593), (5320, 5615), (5331, 5625), (5342, 5635), (5353, 5645),
    (5365, 5667), (5376, 5677), (5387, 5687), (5398, 5697), (5410, 5719), (5421, 5729),
    (5432, 5739), (5443, 5749), (5455, 5771), (5466, 5781), (5477, 5791), (5488, 5801),
    (5500, 5823), (5511, 5833), (5522, 5843), (5533, 5853), (5545, 5875), (5556, 5885),
    (5567, 5895), (5578, 5905), (5590, 5927), (5601, 5937), (5612, 5947), (5623, 5957),
    (5635, 5979), (5646, 5989), (5657, 5999), (5668, 6009), (5680, 6031), (5691, 6041),
    (5702, 6051), (5713, 6061), (5725, 6083), (5736, 6093), (5747, 6103), (5758, 6113),
    (5770, 6135), (5781, 6145), (5792, 6155), (5803, 6165), (5815, 6187), (5826, 6197),
    (5837, 6207), (5848, 6217), (5860, 6239), (5871, 6249), (5882, 6259), (5893, 6269),
    (5905, 6291), (5916, 6301), (5927, 6311), (5938, 6321), (5950, 6343), (5961, 6353),
    (5972, 6363), (5983, 6373), (5995, 6395), (6006, 6405), (6017, 6415), (6028, 6425)]

/-- The permutations: first statement, outputs' first value. -/
def vtPermData : List (ℕ × ℕ) :=
  [(2313, 2275), (2358, 2327), (2403, 2379), (2643, 2626), (2688, 2678), (2733, 2730),
    (2778, 2782), (3037, 3048), (3082, 3100), (3246, 3271), (3291, 3323), (3336, 3375),
    (3566, 3612), (3611, 3664), (3656, 3716), (3701, 3768), (3969, 4043), (4014, 4095),
    (4059, 4147), (4104, 4199), (4149, 4251), (4194, 4303), (4239, 4355), (4284, 4407),
    (4329, 4459), (4374, 4511), (4419, 4563), (4464, 4615), (4509, 4667), (4554, 4719),
    (4599, 4771), (4644, 4823), (4689, 4875), (4734, 4927), (4779, 4979), (4824, 5031),
    (4869, 5083), (4914, 5135), (4959, 5187), (5004, 5239), (5049, 5291), (5094, 5343),
    (5139, 5395), (5184, 5447), (5229, 5499), (5274, 5551), (5319, 5603), (5364, 5655),
    (5409, 5707), (5454, 5759), (5499, 5811), (5544, 5863), (5589, 5915), (5634, 5967),
    (5679, 6019), (5724, 6071), (5769, 6123), (5814, 6175), (5859, 6227), (5904, 6279),
    (5949, 6331), (5994, 6383)]

/-- The table sumcheck's sponge pointer, which the first permutation reads. -/
abbrev vtSp : ℕ := 2227

/-- The position of the first of its four reads. -/
abbrev vtCapAt : ℕ := 2309

/-- The first value read through it: cell `8` of its state. -/
abbrev vtCap0 : ℕ := 2271

/-- The zero of the padding run, which every missing rate cell reads. -/
abbrev vtZ : ℕ := 2188

/-- The last permutation's position. -/
abbrev vtLastAt : ℕ := 8903

/-- The last permutation's output run's first value: `keccak_claims`' challenge. -/
abbrev vtLastOut : ℕ := 9298

/-- The position of the pointer to the last permutation's state. -/
abbrev vtPtrAt : ℕ := 8907

/-- The pointer to the last permutation's state, which the function returns. -/
abbrev vtPtr : ℕ := 9313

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

/-- The four reads of the table sumcheck's sponge pointer: its state's cells `8 .. 11`. -/
def vtCapT : List Stmt := stLoadT (.n vtSp) vtCap0

/-- The state cells `8 .. 11` permutation `j` reads: the previous one's outputs, the first's the
pointer's reads. -/
def vtStateIn (j : ℕ) : List V :=
  vRun (if j = 0 then vtCap0 else (vtPermData.getD (j - 1) (0, 0)).2 + 8) 4

/-- The rate cells `fs_next` packs of the words read into `bs`: `b + 6`, `b + 8` each. -/
def vtCells (bs : List ℕ) : List V := bs.flatMap fun b ↦ [V.n (b + 6), .n (b + 8)]

/-- The rate cells of evaluations `k .. k + n - 1`. -/
def vtRate (k n : ℕ) : List V := vtCells ((List.range n).map fun i ↦ vtEvB (k + i))

/-- Permutation `j`'s statement. -/
def vtPermT (j : ℕ) : Stmt :=
  permA (rateIns 4 (vtRate (4 * j) 4) vtZ ++ vtStateIn j) (vRun (vtPermData.getD j (0, 0)).2 12)

/-- The last permutation: the rate cells of the evaluations past the last fourth; `keccak_claims`' challenge at
`vtLastOut`. -/
def vtLastT : Stmt :=
  permA (rateIns vtNLast (vtRate (4 * vtNPerm) vtNLast) vtZ ++ vtStateIn vtNPerm)
    (vRun vtLastOut 12)

/-- The address of the last permutation's output run, which the function returns. -/
def vtPtrT : Stmt := addrT vtPtr (vRun vtLastOut 12)

theorem vtEval_check : ∀ k < vtNEv,
    stmtsEqb (vtEvalT (vtEvalData.getD k (0, 0)).2 k)
      ((vtAt (vtEvalData.getD k (0, 0)).1).take (vtEvalT (vtEvalData.getD k (0, 0)).2 k).length) =
      true := by
  decide +kernel

theorem vtCap_check : stmtsEqb vtCapT ((vtAt vtCapAt).take 4) = true := by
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
