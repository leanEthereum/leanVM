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
`cursor@5` (offset `k`, the words `col_eval_words` names), copied into `col_evals`.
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
  [(2464, 2437), (2475, 2447), (2486, 2457), (2497, 2467), (2514, 2495), (2525, 2505),
    (2536, 2515), (2547, 2525), (2559, 2548), (2570, 2558), (2581, 2568), (2592, 2578),
    (2604, 2601), (2615, 2611), (2626, 2621), (2832, 2826), (2844, 2849), (2855, 2859),
    (2866, 2869), (2877, 2879), (2889, 2902), (2900, 2912), (2911, 2922), (2922, 2932),
    (2934, 2955), (2945, 2965), (2956, 2975), (2967, 2985), (2979, 3008), (2990, 3018),
    (3215, 3242), (3226, 3252), (3238, 3275), (3249, 3285), (3260, 3295), (3271, 3305),
    (3283, 3328), (3294, 3338), (3424, 3467), (3435, 3477), (3447, 3500), (3458, 3510),
    (3469, 3520), (3480, 3530), (3492, 3553), (3503, 3563), (3514, 3573), (3525, 3583),
    (3537, 3606), (3548, 3616), (3559, 3626), (3570, 3636), (3582, 3659), (3804, 3880),
    (3815, 3890), (3826, 3900), (3838, 3923), (3849, 3933), (3860, 3943), (3871, 3953),
    (3883, 3976), (3894, 3986), (3905, 3996), (3916, 4006), (3928, 4029), (3939, 4039),
    (3950, 4049), (4162, 4260), (4174, 4283), (4185, 4293), (4196, 4303), (4207, 4313),
    (4219, 4336), (4230, 4346), (4241, 4356), (4252, 4366), (4264, 4389), (4275, 4399),
    (4286, 4409), (4297, 4419), (4309, 4442), (4320, 4452), (4331, 4462), (4342, 4472),
    (4354, 4495), (4365, 4505), (4376, 4515), (4387, 4525), (4399, 4548), (4410, 4558),
    (4421, 4568), (4432, 4578), (4444, 4601), (4455, 4611), (4466, 4621), (4477, 4631),
    (4489, 4654), (4500, 4664), (4511, 4674), (4522, 4684), (4534, 4707), (4545, 4717),
    (4556, 4727), (4567, 4737), (4579, 4760), (4590, 4770), (4601, 4780), (4612, 4790),
    (4624, 4813), (4635, 4823), (4646, 4833), (4657, 4843), (4669, 4866), (4680, 4876),
    (4691, 4886), (4702, 4896), (4714, 4919), (4725, 4929), (4736, 4939), (4747, 4949),
    (4759, 4972), (4770, 4982), (4781, 4992), (4792, 5002), (4804, 5025), (4815, 5035),
    (4826, 5045), (4837, 5055), (4849, 5078), (4860, 5088), (4871, 5098), (4882, 5108),
    (4894, 5131), (4905, 5141), (4916, 5151), (4927, 5161), (4939, 5184), (4950, 5194),
    (4961, 5204), (4972, 5214), (4984, 5237), (4995, 5247), (5006, 5257), (5017, 5267),
    (5029, 5290), (5040, 5300), (5051, 5310), (5062, 5320), (5074, 5343), (5085, 5353),
    (5096, 5363), (5107, 5373), (5119, 5396), (5130, 5406), (5141, 5416), (5152, 5426),
    (5164, 5449), (5175, 5459), (5186, 5469), (5197, 5479), (5209, 5502), (5220, 5512),
    (5231, 5522), (5242, 5532), (5254, 5555), (5265, 5565), (5276, 5575), (5287, 5585),
    (5299, 5608), (5310, 5618), (5321, 5628), (5332, 5638), (5344, 5661), (5355, 5671),
    (5366, 5681), (5377, 5691), (5389, 5714), (5400, 5724), (5411, 5734), (5422, 5744),
    (5434, 5767), (5445, 5777), (5456, 5787), (5467, 5797), (5479, 5820), (5490, 5830),
    (5501, 5840), (5512, 5850), (5524, 5873), (5535, 5883), (5546, 5893), (5557, 5903),
    (5569, 5926), (5580, 5936), (5591, 5946), (5602, 5956), (5614, 5979), (5625, 5989),
    (5636, 5999), (5647, 6009), (5659, 6032), (5670, 6042), (5681, 6052), (5692, 6062)]

/-- The permutations: first statement, outputs' first value. -/
def vtPermData : List (ℕ × ℕ) :=
  [(2513, 2482), (2558, 2535), (2603, 2588), (2843, 2836), (2888, 2889), (2933, 2942),
    (2978, 2995), (3237, 3262), (3282, 3315), (3446, 3487), (3491, 3540), (3536, 3593),
    (3581, 3646), (3837, 3910), (3882, 3963), (3927, 4016), (4173, 4270), (4218, 4323),
    (4263, 4376), (4308, 4429), (4353, 4482), (4398, 4535), (4443, 4588), (4488, 4641),
    (4533, 4694), (4578, 4747), (4623, 4800), (4668, 4853), (4713, 4906), (4758, 4959),
    (4803, 5012), (4848, 5065), (4893, 5118), (4938, 5171), (4983, 5224), (5028, 5277),
    (5073, 5330), (5118, 5383), (5163, 5436), (5208, 5489), (5253, 5542), (5298, 5595),
    (5343, 5648), (5388, 5701), (5433, 5754), (5478, 5807), (5523, 5860), (5568, 5913),
    (5613, 5966), (5658, 6019)]

/-- The table sumcheck's sponge pointer, which the first permutation reads. -/
abbrev vtSp : ℕ := 2433

/-- The position of the first of its five reads. -/
abbrev vtCapAt : ℕ := 2508

/-- The first value read through it: cell `8` of its state. -/
abbrev vtCap0 : ℕ := 2477

/-- The zero of the padding run: the value slots every permutation reads. -/
abbrev vtZ : ℕ := 1197

/-- The last permutation's position. -/
abbrev vtLastAt : ℕ := 7256

/-- The last permutation's output run's first value: the public input's challenge. -/
abbrev vtLastOut : ℕ := 7624

/-- The position of the pointer to the last permutation's state. -/
abbrev vtPtrAt : ℕ := 7280

/-- The pointer to the last permutation's state, which the function returns. -/
abbrev vtPtr : ℕ := 7655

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
