module

public import ProverAsm.Bus.X64.Products.CH.Cuts
public import ProverAsm.Bus.X64.Products.R.Walks
public import ProverAsm.Bus.X64.Products.RL.Cuts
public meta import ProverAsm.Bus.X64.Products.CH.Cuts
public meta import ProverAsm.Bus.X64.Products.RL.Cuts
public meta import ProverAsm.Bus.X64.Products.R.Walks

/-!
# `gkr::prove_products_with`: `CH`'s walks and their edges

A walk from each cut of `CH` (`CH.stops`), and each leaf at a cut checked: the edges (`edgeOk2`)
under the ghosts the leaf gives the next cut (`srcσ`), the calls of `add_scalar` (`ps` written,
`CH.asLim`), of `duplex` (the low challenge at 1472, `CH.lowLim`; the high at 672), of
`malloc(48)` (RAX the new point's block, ghost 192) and of `free`. A nonempty round point is appended through
`RL`'s `.LBB384_1034` (8643: RBX the round point's block, R14 its length). A leaf at a panic's call
of a stop entry reaches it by `panic_site` (`Products/Stops`).
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

namespace CH

@[expose] public section

/-- The ranges `CH`'s leaves write: the local area, its return slot, `ps`, the new point's block. -/
def lims : List (Nat × Nat × Nat) := [(8, 0, 3072), (9, 0, 8), (own 0, 0, 288), (own 1, 0, 48)]

/-- `add_scalar(ps, x)`'s range: `ps`. -/
def asLim : List (Nat × Nat × Nat) := [(own 0, 0, 288)]

/-- The low challenge's `duplex`: its 24 bytes at 1472, the `FiatShamirState`. -/
def lowLim : List (Nat × Nat × Nat) := [(8, 1472, 1496), (own 0, 0, 240)]

/-- Into the fold loop: the turn `0` (`k = 2`), the challenges' forms in XMM0 to XMM5. -/
def σLh : List (Nat × Src) := [(198, .lit (.lit 2)), (199, .lit (.lit 0))] ++ vσ 202 [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5]

/-- The next turn: `k + 13`, `i + 1`. -/
def σTurn : List (Nat × Src) :=
  [(198, .lit (.bin .add .W64 (.var 198) (.lit 13))), (199, .lit (.bin .add .W64 (.var 199) (.lit 1)))]

def σLp1 : List (Nat × Src) := [(227, .reg .r8), (225, .reg .rsi), (226, .reg .r9)] ++ vσ 228 [.mm6] ++ vσ 230 [.mm8, .mm9, .mm11]
def σLmA : List (Nat × Src) := [(222, .reg .rdx)] ++ vσ 223 [.mm6] ++ vσ 218 [.mm15]
def σLp2 : List (Nat × Src) := vσ 236 [.mm7, .mm8, .mm9, .mm11]
def σLm : List (Nat × Src) := [(220, .reg .rdx), (221, .reg .r10)] ++ vσ 214 [.mm6, .mm7]
def σLp3 : List (Nat × Src) := vσ 244 [.mm7, .mm8, .mm9]

/-- Through the frees: R12 the point's length, R14 the layer, R15 the new point's block. -/
def frσ : List (Nat × Src) := [(153, .reg .r12), (152, .reg .r14), (151, .reg .r15)]

/-- Back at the layers' loop. -/
def σLp : List (Nat × Src) := [(150, .reg .rax), (151, .reg .r15), (152, .reg .r14), (153, .word 80)]

end

sym_walk wkCh := run code jumpTargets stops ch.i ch.S
sym_walk wkKid0 := run code jumpTargets stops (kid 0).i (kid 0).S
sym_walk wkKid1 := run code jumpTargets stops (kid 1).i (kid 1).S
sym_walk wkKid2 := run code jumpTargets stops (kid 2).i (kid 2).S
sym_walk wkAS2705 := run code jumpTargets stops (asRet 2705).i (asRet 2705).S
sym_walk wkAS2708 := run code jumpTargets stops (asRet 2708).i (asRet 2708).S
sym_walk wkAS2711 := run code jumpTargets stops (asRet 2711).i (asRet 2711).S
sym_walk wkAS2714 := run code jumpTargets stops (asRet 2714).i (asRet 2714).S
sym_walk wkAS2729 := run code jumpTargets stops (asRet 2729).i (asRet 2729).S
sym_walk wkAS2732 := run code jumpTargets stops (asRet 2732).i (asRet 2732).S
sym_walk wkAS2735 := run code jumpTargets stops (asRet 2735).i (asRet 2735).S
sym_walk wkAS2738 := run code jumpTargets stops (asRet 2738).i (asRet 2738).S
sym_walk wkAS2753 := run code jumpTargets stops (asRet 2753).i (asRet 2753).S
sym_walk wkAS2756 := run code jumpTargets stops (asRet 2756).i (asRet 2756).S
sym_walk wkAS2759 := run code jumpTargets stops (asRet 2759).i (asRet 2759).S
sym_walk wkAS2762 := run code jumpTargets stops (asRet 2762).i (asRet 2762).S
sym_walk wkDx1 := run code jumpTargets stops dx1.i dx1.S
sym_walk wkDl2 := run code jumpTargets stops dl2.i dl2.S
sym_walk wkDx2 := run code jumpTargets stops dx2.i dx2.S
sym_walk wkLh := run code jumpTargets stops lh.i lh.S
sym_walk wkLk := run code jumpTargets stops lk.i lk.S
sym_walk wkLp1 := run code jumpTargets stops lp1.i lp1.S
sym_walk wkLmA := run code jumpTargets stops lmA.i lmA.S
sym_walk wkLp2 := run code jumpTargets stops lp2.i lp2.S
sym_walk wkLm := run code jumpTargets stops lm.i lm.S
sym_walk wkLp3 := run code jumpTargets stops lp3.i lp3.S
sym_walk wkEx := run code jumpTargets stops ex.i ex.S
sym_walk wkMl := run code jumpTargets stops ml.i ml.S
sym_walk wkMk := run code jumpTargets stops mk.i mk.S
sym_walk wkFr := run code jumpTargets stops fr.i fr.S
sym_walk wkCh368 := run code jumpTargets stops ch368.i ch368.S
sym_walk wkCh369 := run code jumpTargets stops ch369.i ch369.S
sym_walk wkFR3037 := run code jumpTargets stops (freeRet 3037).i (freeRet 3037).S
sym_walk wkFR3042 := run code jumpTargets stops (freeRet 3042).i (freeRet 3042).S
sym_walk wkFR3047 := run code jumpTargets stops (freeRet 3047).i (freeRet 3047).S
sym_walk wkFR3052 := run code jumpTargets stops (freeRet 3052).i (freeRet 3052).S
sym_walk wkFR3057 := run code jumpTargets stops (freeRet 3057).i (freeRet 3057).S
sym_walk wkFR3062 := run code jumpTargets stops (freeRet 3062).i (freeRet 3062).S
sym_walk wkFR3067 := run code jumpTargets stops (freeRet 3067).i (freeRet 3067).S
sym_walk wkFR3072 := run code jumpTargets stops (freeRet 3072).i (freeRet 3072).S
sym_walk wkFR3077 := run code jumpTargets stops (freeRet 3077).i (freeRet 3077).S
sym_walk wkFR3082 := run code jumpTargets stops (freeRet 3082).i (freeRet 3082).S
sym_walk wkFR3087 := run code jumpTargets stops (freeRet 3087).i (freeRet 3087).S
sym_walk wkFR3093 := run code jumpTargets stops (freeRet 3093).i (freeRet 3093).S

public section

theorem okChKid0 : edgeOk2 (srcσ wkCh.S1 [(195, .reg .rax)]) ch (kid 0) 26 wkCh.S1 lims = true := by
  heavy_decide

theorem okAs2714Kid1 : edgeOk2 (srcσ wkAS2714.S1 [(196, .reg .rax)]) (asRet 2714) (kid 1) 26 wkAS2714.S1 lims = true := by
  heavy_decide

theorem okAs2738Kid2 : edgeOk2 (srcσ wkAS2738.S1 [(197, .reg .rax)]) (asRet 2738) (kid 2) 26 wkAS2738.S1 lims = true := by
  heavy_decide

theorem okDx1Dx2 : edgeOk2 (srcσ wkDx1.S1 []) dx1 dx2 26 wkDx1.S1 lims = true := by
  heavy_decide

theorem okDx2Lh : edgeOk2 (srcσ wkDx2.S0 σLh) dx2 lh 26 wkDx2.S0 lims = true := by
  heavy_decide

theorem okLhLk : edgeOk2 (srcσ wkLh.S1 [(200, .reg .rdi)]) lh lk 26 wkLh.S1 lims = true := by
  heavy_decide

theorem okLkLp1 : edgeOk2 (srcσ wkLk.S0 σLp1) lk lp1 27 wkLk.S0 lims = true := by
  heavy_decide

theorem okLp1LmA : edgeOk2 (srcσ wkLp1.S0 σLmA) lp1 lmA 27 wkLp1.S0 lims = true := by
  heavy_decide

theorem okLmALp2 : edgeOk2 (srcσ wkLmA.S0 σLp2) lmA lp2 26 wkLmA.S0 lims = true := by
  heavy_decide

theorem okLp2Lm : edgeOk2 (srcσ wkLp2.S0 σLm) lp2 lm 26 wkLp2.S0 lims = true := by
  heavy_decide

theorem okLmLp3 : edgeOk2 (srcσ wkLm.S0 σLp3) lm lp3 26 wkLm.S0 lims = true := by
  heavy_decide

theorem okLp3Lh : edgeOk2 (srcσ wkLp3.S0 σTurn) lp3 lh 26 wkLp3.S0 lims = true := by
  heavy_decide

theorem okLp3Ex : edgeOk2 (srcσ wkLp3.S0 []) lp3 ex 26 wkLp3.S0 lims = true := by
  heavy_decide

theorem okMlMk : edgeOk2 (srcσ wkMl.S1 []) ml mk 26 wkMl.S1 lims = true := by
  heavy_decide

theorem okMkFr : edgeOk2 (srcσ wkMk.S0 [(192, .reg .r15)]) mk fr 26 wkMk.S0 lims = true := by
  heavy_decide

theorem okFrCh368 : edgeOk2 (srcσ wkFr.S1 [(150, .word 2192), (151, .reg .r12)]) fr ch368 26 wkFr.S1 lims = true := by
  heavy_decide

theorem okFrCh369 : edgeOk2 (srcσ wkFr.S1 [(151, .reg .r12)]) fr ch369 26 wkFr.S1 lims = true := by
  heavy_decide

theorem okCh369Fr3037 : edgeOk2 (srcσ wkCh369.S0 frσ) ch369 (freeRet 3037) 26 wkCh369.S0 lims = true := by
  heavy_decide

theorem okFr3037Fr3042 : edgeOk2 (srcσ wkFR3037.S0 frσ) (freeRet 3037) (freeRet 3042) 26 wkFR3037.S0 lims = true := by
  heavy_decide

theorem okFr3042Fr3047 : edgeOk2 (srcσ wkFR3042.S0 frσ) (freeRet 3042) (freeRet 3047) 26 wkFR3042.S0 lims = true := by
  heavy_decide

theorem okFr3047Fr3052 : edgeOk2 (srcσ wkFR3047.S0 frσ) (freeRet 3047) (freeRet 3052) 26 wkFR3047.S0 lims = true := by
  heavy_decide

theorem okFr3052Fr3057 : edgeOk2 (srcσ wkFR3052.S0 frσ) (freeRet 3052) (freeRet 3057) 26 wkFR3052.S0 lims = true := by
  heavy_decide

theorem okFr3057Fr3062 : edgeOk2 (srcσ wkFR3057.S0 frσ) (freeRet 3057) (freeRet 3062) 26 wkFR3057.S0 lims = true := by
  heavy_decide

theorem okFr3062Fr3067 : edgeOk2 (srcσ wkFR3062.S0 frσ) (freeRet 3062) (freeRet 3067) 26 wkFR3062.S0 lims = true := by
  heavy_decide

theorem okFr3067Fr3072 : edgeOk2 (srcσ wkFR3067.S0 frσ) (freeRet 3067) (freeRet 3072) 26 wkFR3067.S0 lims = true := by
  heavy_decide

theorem okFr3072Fr3077 : edgeOk2 (srcσ wkFR3072.S0 frσ) (freeRet 3072) (freeRet 3077) 26 wkFR3072.S0 lims = true := by
  heavy_decide

theorem okFr3077Fr3082 : edgeOk2 (srcσ wkFR3077.S0 frσ) (freeRet 3077) (freeRet 3082) 26 wkFR3077.S0 lims = true := by
  heavy_decide

theorem okFr3082Fr3087 : edgeOk2 (srcσ wkFR3082.S0 frσ) (freeRet 3082) (freeRet 3087) 26 wkFR3082.S0 lims = true := by
  heavy_decide

theorem okFr3087Fr3093 : edgeOk2 (srcσ wkFR3087.S0 frσ) (freeRet 3087) (freeRet 3093) 26 wkFR3087.S0 lims = true := by
  heavy_decide

theorem okFr3093Lp : edgeOk2 (srcσ wkFR3093.S0 σLp) (freeRet 3093) lp 26 wkFR3093.S0 lims = true := by
  heavy_decide

theorem okFr3093Res : edgeOk2 (srcσ wkFR3093.S0 [(150, .reg .rax), (151, .reg .r15)]) (freeRet 3093) res 25 wkFR3093.S0 lims = true := by
  heavy_decide

theorem callKid0As2705 :
    callOk2 (srcσ wkKid0.S0 []) [] [] (kid 0) (asRet 2705) 26 wkKid0.S0 lims asLim [] = true := by
  heavy_decide

theorem callKid1As2729 :
    callOk2 (srcσ wkKid1.S0 []) [] [] (kid 1) (asRet 2729) 26 wkKid1.S0 lims asLim [] = true := by
  heavy_decide

theorem callKid2As2753 :
    callOk2 (srcσ wkKid2.S0 []) [] [] (kid 2) (asRet 2753) 26 wkKid2.S0 lims asLim [] = true := by
  heavy_decide

theorem callAs2705As2708 :
    callOk2 (srcσ wkAS2705.S0 []) [] [] (asRet 2705) (asRet 2708) 26 wkAS2705.S0 lims asLim [] = true := by
  heavy_decide

theorem callAs2708As2711 :
    callOk2 (srcσ wkAS2708.S0 []) [] [] (asRet 2708) (asRet 2711) 26 wkAS2708.S0 lims asLim [] = true := by
  heavy_decide

theorem callAs2711As2714 :
    callOk2 (srcσ wkAS2711.S0 []) [] [] (asRet 2711) (asRet 2714) 26 wkAS2711.S0 lims asLim [] = true := by
  heavy_decide

theorem callAs2729As2732 :
    callOk2 (srcσ wkAS2729.S0 []) [] [] (asRet 2729) (asRet 2732) 26 wkAS2729.S0 lims asLim [] = true := by
  heavy_decide

theorem callAs2732As2735 :
    callOk2 (srcσ wkAS2732.S0 []) [] [] (asRet 2732) (asRet 2735) 26 wkAS2732.S0 lims asLim [] = true := by
  heavy_decide

theorem callAs2735As2738 :
    callOk2 (srcσ wkAS2735.S0 []) [] [] (asRet 2735) (asRet 2738) 26 wkAS2735.S0 lims asLim [] = true := by
  heavy_decide

theorem callAs2753As2756 :
    callOk2 (srcσ wkAS2753.S0 []) [] [] (asRet 2753) (asRet 2756) 26 wkAS2753.S0 lims asLim [] = true := by
  heavy_decide

theorem callAs2756As2759 :
    callOk2 (srcσ wkAS2756.S0 []) [] [] (asRet 2756) (asRet 2759) 26 wkAS2756.S0 lims asLim [] = true := by
  heavy_decide

theorem callAs2759As2762 :
    callOk2 (srcσ wkAS2759.S0 []) [] [] (asRet 2759) (asRet 2762) 26 wkAS2759.S0 lims asLim [] = true := by
  heavy_decide

theorem callAs2762Dx1 :
    callOk2 (srcσ wkAS2762.S0 []) [] [] (asRet 2762) dx1 26 wkAS2762.S0 lims lowLim [] = true := by
  heavy_decide

theorem okAs2762Dl2 : edgeOk2 (srcσ wkAS2762.S1 []) (asRet 2762) dl2 26 wkAS2762.S1 lims = true := by
  heavy_decide

theorem okDx1Dl2 : edgeOk2 (srcσ wkDx1.S0 []) dx1 dl2 26 wkDx1.S0 lims = true := by heavy_decide

theorem callDl2Dx2 :
    callOk2 (srcσ wkDl2.S0 []) [] [] dl2 dx2 26 wkDl2.S0 lims R.duplexLim [] = true := by
  heavy_decide

theorem callExMl :
    callOk2 (srcσ wkEx.S0 []) [(.rax, 192)] [] ex ml 26 wkEx.S0 lims [] [] = true := by
  heavy_decide

theorem callMkFr :
    callOk2 (srcσ wkMk.S1 [(192, .reg .r15)]) [] [] mk fr 26 wkMk.S1 lims [] [] = true := by
  heavy_decide

theorem callCh368Ch369 :
    callOk2 (srcσ wkCh368.S0 []) [] [] ch368 ch369 26 wkCh368.S0 lims [] [] = true := by
  heavy_decide

theorem callCh369Fr3037 :
    callOk2 (srcσ wkCh369.S1 frσ) [] [] ch369 (freeRet 3037) 26 wkCh369.S1 lims [] [] = true := by
  heavy_decide

theorem callFr3037Fr3042 :
    callOk2 (srcσ wkFR3037.S1 frσ) [] [] (freeRet 3037) (freeRet 3042) 26 wkFR3037.S1 lims [] [] = true := by
  heavy_decide

theorem callFr3042Fr3047 :
    callOk2 (srcσ wkFR3042.S1 frσ) [] [] (freeRet 3042) (freeRet 3047) 26 wkFR3042.S1 lims [] [] = true := by
  heavy_decide

theorem callFr3047Fr3052 :
    callOk2 (srcσ wkFR3047.S1 frσ) [] [] (freeRet 3047) (freeRet 3052) 26 wkFR3047.S1 lims [] [] = true := by
  heavy_decide

theorem callFr3052Fr3057 :
    callOk2 (srcσ wkFR3052.S1 frσ) [] [] (freeRet 3052) (freeRet 3057) 26 wkFR3052.S1 lims [] [] = true := by
  heavy_decide

theorem callFr3057Fr3062 :
    callOk2 (srcσ wkFR3057.S1 frσ) [] [] (freeRet 3057) (freeRet 3062) 26 wkFR3057.S1 lims [] [] = true := by
  heavy_decide

theorem callFr3062Fr3067 :
    callOk2 (srcσ wkFR3062.S1 frσ) [] [] (freeRet 3062) (freeRet 3067) 26 wkFR3062.S1 lims [] [] = true := by
  heavy_decide

theorem callFr3067Fr3072 :
    callOk2 (srcσ wkFR3067.S1 frσ) [] [] (freeRet 3067) (freeRet 3072) 26 wkFR3067.S1 lims [] [] = true := by
  heavy_decide

theorem callFr3072Fr3077 :
    callOk2 (srcσ wkFR3072.S1 frσ) [] [] (freeRet 3072) (freeRet 3077) 26 wkFR3072.S1 lims [] [] = true := by
  heavy_decide

theorem callFr3077Fr3082 :
    callOk2 (srcσ wkFR3077.S1 frσ) [] [] (freeRet 3077) (freeRet 3082) 26 wkFR3077.S1 lims [] [] = true := by
  heavy_decide

theorem callFr3082Fr3087 :
    callOk2 (srcσ wkFR3082.S1 frσ) [] [] (freeRet 3082) (freeRet 3087) 26 wkFR3082.S1 lims [] [] = true := by
  heavy_decide

theorem callFr3087Fr3093 :
    callOk2 (srcσ wkFR3087.S1 frσ) [] [] (freeRet 3087) (freeRet 3093) 26 wkFR3087.S1 lims [] [] = true := by
  heavy_decide

/-- A nonempty round point: `RL`'s `.LBB384_1034`. -/
theorem okFrRv1034 :
    edgeOk2 (srcσ wkFr.S0 [(281, .reg .rbx), (282, .reg .r14)]) fr RL.rv1034 25 wkFr.S0 lims = true := by
  heavy_decide

end

end CH

end ProverAsm.Bus.X64.Products
