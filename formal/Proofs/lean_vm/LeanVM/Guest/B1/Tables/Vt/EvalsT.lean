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
  [(2477, 2449), (2488, 2459), (2499, 2469), (2510, 2479), (2527, 2507), (2538, 2517),
    (2549, 2527), (2560, 2537), (2572, 2560), (2583, 2570), (2594, 2580), (2605, 2590),
    (2617, 2613), (2628, 2623), (2639, 2633), (2845, 2838), (2857, 2861), (2868, 2871),
    (2879, 2881), (2890, 2891), (2902, 2914), (2913, 2924), (2924, 2934), (2935, 2944),
    (2947, 2967), (2958, 2977), (2969, 2987), (2980, 2997), (2992, 3020), (3003, 3030),
    (3228, 3254), (3239, 3264), (3251, 3287), (3262, 3297), (3273, 3307), (3284, 3317),
    (3296, 3340), (3307, 3350), (3437, 3479), (3448, 3489), (3460, 3512), (3471, 3522),
    (3482, 3532), (3493, 3542), (3505, 3565), (3516, 3575), (3527, 3585), (3538, 3595),
    (3550, 3618), (3561, 3628), (3572, 3638), (3583, 3648), (3595, 3671), (3817, 3892),
    (3828, 3902), (3839, 3912), (3851, 3935), (3862, 3945), (3873, 3955), (3884, 3965),
    (3896, 3988), (3907, 3998), (3918, 4008), (3929, 4018), (3941, 4041), (3952, 4051),
    (3963, 4061), (4197, 4294), (4209, 4317), (4220, 4327), (4231, 4337), (4242, 4347),
    (4254, 4370), (4265, 4380), (4276, 4390), (4287, 4400), (4299, 4423), (4310, 4433),
    (4321, 4443), (4332, 4453), (4344, 4476), (4355, 4486), (4366, 4496), (4377, 4506),
    (4389, 4529), (4400, 4539), (4411, 4549), (4422, 4559), (4434, 4582), (4445, 4592),
    (4456, 4602), (4467, 4612), (4479, 4635), (4490, 4645), (4501, 4655), (4512, 4665),
    (4524, 4688), (4535, 4698), (4546, 4708), (4557, 4718), (4569, 4741), (4580, 4751),
    (4591, 4761), (4602, 4771), (4614, 4794), (4625, 4804), (4636, 4814), (4647, 4824),
    (4659, 4847), (4670, 4857), (4681, 4867), (4692, 4877), (4704, 4900), (4715, 4910),
    (4726, 4920), (4737, 4930), (4749, 4953), (4760, 4963), (4771, 4973), (4782, 4983),
    (4794, 5006), (4805, 5016), (4816, 5026), (4827, 5036), (4839, 5059), (4850, 5069),
    (4861, 5079), (4872, 5089), (4884, 5112), (4895, 5122), (4906, 5132), (4917, 5142),
    (4929, 5165), (4940, 5175), (4951, 5185), (4962, 5195), (4974, 5218), (4985, 5228),
    (4996, 5238), (5007, 5248), (5019, 5271), (5030, 5281), (5041, 5291), (5052, 5301),
    (5064, 5324), (5075, 5334), (5086, 5344), (5097, 5354), (5109, 5377), (5120, 5387),
    (5131, 5397), (5142, 5407), (5154, 5430), (5165, 5440), (5176, 5450), (5187, 5460),
    (5199, 5483), (5210, 5493), (5221, 5503), (5232, 5513), (5244, 5536), (5255, 5546),
    (5266, 5556), (5277, 5566), (5289, 5589), (5300, 5599), (5311, 5609), (5322, 5619),
    (5334, 5642), (5345, 5652), (5356, 5662), (5367, 5672), (5379, 5695), (5390, 5705),
    (5401, 5715), (5412, 5725), (5424, 5748), (5435, 5758), (5446, 5768), (5457, 5778),
    (5469, 5801), (5480, 5811), (5491, 5821), (5502, 5831), (5514, 5854), (5525, 5864),
    (5536, 5874), (5547, 5884), (5559, 5907), (5570, 5917), (5581, 5927), (5592, 5937),
    (5604, 5960), (5615, 5970), (5626, 5980), (5637, 5990), (5649, 6013), (5660, 6023),
    (5671, 6033), (5682, 6043), (5694, 6066), (5705, 6076), (5716, 6086), (5727, 6096)]

/-- The permutations: first statement, outputs' first value. -/
def vtPermData : List (ℕ × ℕ) :=
  [(2526, 2494), (2571, 2547), (2616, 2600), (2856, 2848), (2901, 2901), (2946, 2954),
    (2991, 3007), (3250, 3274), (3295, 3327), (3459, 3499), (3504, 3552), (3549, 3605),
    (3594, 3658), (3850, 3922), (3895, 3975), (3940, 4028), (4208, 4304), (4253, 4357),
    (4298, 4410), (4343, 4463), (4388, 4516), (4433, 4569), (4478, 4622), (4523, 4675),
    (4568, 4728), (4613, 4781), (4658, 4834), (4703, 4887), (4748, 4940), (4793, 4993),
    (4838, 5046), (4883, 5099), (4928, 5152), (4973, 5205), (5018, 5258), (5063, 5311),
    (5108, 5364), (5153, 5417), (5198, 5470), (5243, 5523), (5288, 5576), (5333, 5629),
    (5378, 5682), (5423, 5735), (5468, 5788), (5513, 5841), (5558, 5894), (5603, 5947),
    (5648, 6000), (5693, 6053)]

/-- The table sumcheck's sponge pointer, which the first permutation reads. -/
abbrev vtSp : ℕ := 2445

/-- The position of the first of its five reads. -/
abbrev vtCapAt : ℕ := 2521

/-- The first value read through it: cell `8` of its state. -/
abbrev vtCap0 : ℕ := 2489

/-- The zero of the padding run: the value slots every permutation reads. -/
abbrev vtZ : ℕ := 1203

/-- The last permutation's position. -/
abbrev vtLastAt : ℕ := 7291

/-- The last permutation's output run's first value: the public input's challenge. -/
abbrev vtLastOut : ℕ := 7658

/-- The position of the pointer to the last permutation's state. -/
abbrev vtPtrAt : ℕ := 7315

/-- The pointer to the last permutation's state, which the function returns. -/
abbrev vtPtr : ℕ := 7689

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
