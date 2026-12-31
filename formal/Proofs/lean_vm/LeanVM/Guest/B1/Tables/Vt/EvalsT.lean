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
  [(2314, 2278), (2325, 2288), (2336, 2298), (2347, 2308), (2364, 2336), (2375, 2346),
    (2386, 2356), (2397, 2366), (2409, 2389), (2420, 2399), (2431, 2409), (2442, 2419),
    (2454, 2442), (2465, 2452), (2476, 2462), (2682, 2667), (2694, 2690), (2705, 2700),
    (2716, 2710), (2727, 2720), (2739, 2743), (2750, 2753), (2761, 2763), (2772, 2773),
    (2784, 2796), (2795, 2806), (2806, 2816), (2817, 2826), (2829, 2849), (2840, 2859),
    (3065, 3083), (3076, 3093), (3088, 3116), (3099, 3126), (3110, 3136), (3121, 3146),
    (3133, 3169), (3144, 3179), (3274, 3308), (3285, 3318), (3297, 3341), (3308, 3351),
    (3319, 3361), (3330, 3371), (3342, 3394), (3353, 3404), (3364, 3414), (3375, 3424),
    (3387, 3447), (3398, 3457), (3409, 3467), (3605, 3662), (3617, 3685), (3628, 3695),
    (3639, 3705), (3650, 3715), (3662, 3738), (3673, 3748), (3684, 3758), (3695, 3768),
    (3707, 3791), (3718, 3801), (3729, 3811), (3740, 3821), (3752, 3844), (3986, 4077),
    (3997, 4087), (4008, 4097), (4020, 4120), (4031, 4130), (4042, 4140), (4053, 4150),
    (4065, 4173), (4076, 4183), (4087, 4193), (4098, 4203), (4110, 4226), (4121, 4236),
    (4132, 4246), (4143, 4256), (4155, 4279), (4166, 4289), (4177, 4299), (4188, 4309),
    (4200, 4332), (4211, 4342), (4222, 4352), (4233, 4362), (4245, 4385), (4256, 4395),
    (4267, 4405), (4278, 4415), (4290, 4438), (4301, 4448), (4312, 4458), (4323, 4468),
    (4335, 4491), (4346, 4501), (4357, 4511), (4368, 4521), (4380, 4544), (4391, 4554),
    (4402, 4564), (4413, 4574), (4425, 4597), (4436, 4607), (4447, 4617), (4458, 4627),
    (4470, 4650), (4481, 4660), (4492, 4670), (4503, 4680), (4515, 4703), (4526, 4713),
    (4537, 4723), (4548, 4733), (4560, 4756), (4571, 4766), (4582, 4776), (4593, 4786),
    (4605, 4809), (4616, 4819), (4627, 4829), (4638, 4839), (4650, 4862), (4661, 4872),
    (4672, 4882), (4683, 4892), (4695, 4915), (4706, 4925), (4717, 4935), (4728, 4945),
    (4740, 4968), (4751, 4978), (4762, 4988), (4773, 4998), (4785, 5021), (4796, 5031),
    (4807, 5041), (4818, 5051), (4830, 5074), (4841, 5084), (4852, 5094), (4863, 5104),
    (4875, 5127), (4886, 5137), (4897, 5147), (4908, 5157), (4920, 5180), (4931, 5190),
    (4942, 5200), (4953, 5210), (4965, 5233), (4976, 5243), (4987, 5253), (4998, 5263),
    (5010, 5286), (5021, 5296), (5032, 5306), (5043, 5316), (5055, 5339), (5066, 5349),
    (5077, 5359), (5088, 5369), (5100, 5392), (5111, 5402), (5122, 5412), (5133, 5422),
    (5145, 5445), (5156, 5455), (5167, 5465), (5178, 5475), (5190, 5498), (5201, 5508),
    (5212, 5518), (5223, 5528), (5235, 5551), (5246, 5561), (5257, 5571), (5268, 5581),
    (5280, 5604), (5291, 5614), (5302, 5624), (5313, 5634), (5325, 5657), (5336, 5667),
    (5347, 5677), (5358, 5687), (5370, 5710), (5381, 5720), (5392, 5730), (5403, 5740),
    (5415, 5763), (5426, 5773), (5437, 5783), (5448, 5793), (5460, 5816), (5471, 5826),
    (5482, 5836), (5493, 5846), (5505, 5869), (5516, 5879), (5527, 5889), (5538, 5899),
    (5550, 5922), (5561, 5932), (5572, 5942), (5583, 5952), (5595, 5975), (5606, 5985),
    (5617, 5995), (5628, 6005), (5640, 6028), (5651, 6038), (5662, 6048), (5673, 6058),
    (5685, 6081), (5696, 6091), (5707, 6101), (5718, 6111), (5730, 6134), (5741, 6144),
    (5752, 6154), (5763, 6164), (5775, 6187), (5786, 6197), (5797, 6207), (5808, 6217),
    (5820, 6240), (5831, 6250), (5842, 6260), (5853, 6270), (5865, 6293), (5876, 6303),
    (5887, 6313), (5898, 6323), (5910, 6346), (5921, 6356), (5932, 6366), (5943, 6376),
    (5955, 6399), (5966, 6409), (5977, 6419), (5988, 6429), (6000, 6452), (6011, 6462),
    (6022, 6472), (6033, 6482), (6045, 6505), (6056, 6515), (6067, 6525), (6078, 6535),
    (6090, 6558), (6101, 6568), (6112, 6578)]

/-- The permutations: first statement, outputs' first value. -/
def vtPermData : List (ℕ × ℕ) :=
  [(2363, 2323), (2408, 2376), (2453, 2429), (2693, 2677), (2738, 2730), (2783, 2783),
    (2828, 2836), (3087, 3103), (3132, 3156), (3296, 3328), (3341, 3381), (3386, 3434),
    (3616, 3672), (3661, 3725), (3706, 3778), (3751, 3831), (4019, 4107), (4064, 4160),
    (4109, 4213), (4154, 4266), (4199, 4319), (4244, 4372), (4289, 4425), (4334, 4478),
    (4379, 4531), (4424, 4584), (4469, 4637), (4514, 4690), (4559, 4743), (4604, 4796),
    (4649, 4849), (4694, 4902), (4739, 4955), (4784, 5008), (4829, 5061), (4874, 5114),
    (4919, 5167), (4964, 5220), (5009, 5273), (5054, 5326), (5099, 5379), (5144, 5432),
    (5189, 5485), (5234, 5538), (5279, 5591), (5324, 5644), (5369, 5697), (5414, 5750),
    (5459, 5803), (5504, 5856), (5549, 5909), (5594, 5962), (5639, 6015), (5684, 6068),
    (5729, 6121), (5774, 6174), (5819, 6227), (5864, 6280), (5909, 6333), (5954, 6386),
    (5999, 6439), (6044, 6492), (6089, 6545)]

/-- The table sumcheck's sponge pointer, which the first permutation reads. -/
abbrev vtSp : ℕ := 2274

/-- The position of the first of its five reads. -/
abbrev vtCapAt : ℕ := 2358

/-- The first value read through it: cell `8` of its state. -/
abbrev vtCap0 : ℕ := 2318

/-- The zero of the padding run: the value slots every permutation reads. -/
abbrev vtZ : ℕ := 2233

/-- The last permutation's position. -/
abbrev vtLastAt : ℕ := 9100

/-- The last permutation's output run's first value: `keccak_claims`' challenge. -/
abbrev vtLastOut : ℕ := 9564

/-- The position of the pointer to the last permutation's state. -/
abbrev vtPtrAt : ℕ := 9104

/-- The pointer to the last permutation's state, which the function returns. -/
abbrev vtPtr : ℕ := 9580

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
