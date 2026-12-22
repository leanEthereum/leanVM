module

public import ProverAsm.Bus.X64.Products.R.Walks
public import ProverAsm.Bus.X64.Products.Q.Cuts
public meta import ProverAsm.Bus.X64.Products.R.Walks
public meta import ProverAsm.Bus.X64.Products.Q.Cuts

/-!
# `gkr::prove_products_with`: `BIN`'s walks and their edges

A walk from each cut of `BIN` (`BIN.stops`), and each leaf at a cut checked: the edges (`edgeOk2`)
under the ghosts the leaf gives the next cut (`srcσ`), the calls of `duplex` (`λ`, the six pushes'
and the challenge's, its 24 bytes at 672 the challenge's ghosts 178 to 180), of
`do_reserve_and_handle`, of `malloc(24)` (RAX the new point's block, ghost 181) and of `free`. An even layer
goes to `Q`'s `qs` (2039, from `BIN.hd` or `BIN.dl`: RBX the point's length, R14 the layer). A leaf
at a panic's call of a stop entry reaches it by `panic_site` (`Products/Stops`).
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

namespace BIN

@[expose] public section

/-- The `j`th push's cuts. -/
abbrev P (j : Nat) : Push := pushes.getD j ⟨0, 0, 0, 0, 0⟩

/-- A word of the local area at `o` as ghost `g`, for each `(g, o)`. -/
def words (l : List (Nat × Nat)) : List (Nat × Src) := l.map fun q => (q.1, .word q.2)

/-- The count of the scalars waiting (`232(ps)`). -/
def cntσ : List (Nat × Src) := [(144, .lit (R.ldp 232))]

/-- A push's head: the proof's length (`256(ps)`) and its end. -/
def hdσ : List (Nat × Src) := (R.pushσ 146).map fun q => (q.1, .lit q.2)

/-- The layer below's `Vec`s. -/
def belowσ : List (Nat × Src) := [(129, .lit (below 0)), (130, .lit (below 1)), (131, .lit (below 2))]

/-- A tree's nodes: RAX the left, RCX the right. -/
def nodeσ (t : Nat) : List (Nat × Src) := [(132 + 2 * t, .reg .rax), (133 + 2 * t, .reg .rcx)]

/-- Into the loop: the point empty (cap `0`, dangling pointer `8`, length `0`), R14 the layer. -/
def σBinLp : List (Nat × Src) := [(150, .lit (.lit 0)), (151, .lit (.lit 8)), (152, .reg .r14), (153, .lit (.lit 0))]

/-- Into the head from the loop's: R12 `24 layer - 8`, RBX the point's length. -/
def σLpHd : List (Nat × Src) := [(154, .reg .r12), (153, .reg .rbx)]

/-- Into the head after a binary layer: the point `vec![challenge]` (cap `1`), R14 the layer, RBX
the point's length, R12 `24 layer - 8`. -/
def σNxHd : List (Nat × Src) := [(150, .lit (.lit 1)), (152, .reg .r14), (153, .reg .rbx), (154, .reg .r12)]

/-- The result after the last binary layer: RAX, R15 the point's cap and pointer. -/
def σNxRes : List (Nat × Src) := [(150, .reg .rax), (151, .reg .r15)]

def σLbT0 : List (Nat × Src) := nodeσ 0 ++ [(155, .word 128)]

def σT0T1 : List (Nat × Src) :=
  nodeσ 1 ++ words [(160, 96), (161, 160), (162, 224), (165, 48)] ++ [(163, .reg .rbx), (164, .reg .r14)]

def σT1T2 : List (Nat × Src) :=
  nodeσ 2 ++ words [(166, 1440), (167, 56), (168, 40), (169, 336), (171, 464)] ++ [(170, .reg .r15)]

/-- Tree 2's nodes' lanes in the frame. -/
def wT2σ : List (Nat × Src) := words [(172, 384), (173, 392), (174, 304), (175, 352), (176, 360), (177, 512)]

def σT2Ln0 : List (Nat × Src) := cntσ ++ wT2σ

/-- The challenge at 672. -/
def σChl : List (Nat × Src) := words [(178, 672), (179, 680), (180, 688)]

/-- The challenge, `duplex`'s memory result. -/
def chlM : List (Nat × Nat × Nat) := [(8, 672, 178), (8, 680, 179), (8, 688, 180)]

/-- Into `Q`: RBX the point's length, R14 the layer. -/
def σQs : List (Nat × Src) := [(200, .reg .rbx), (201, .reg .r14)]

/-- After the new point: R15 its block, the layer below at 128. -/
def σNx : List (Nat × Src) := [(151, .reg .r15), (152, .word 128)]

end

sym_walk wkBin := run code jumpTargets BIN.stops Products.bin.i Products.bin.S
sym_walk wkLp := run code jumpTargets BIN.stops lp.i lp.S
sym_walk wkNx := run code jumpTargets BIN.stops nx.i nx.S
sym_walk wkHd := run code jumpTargets BIN.stops hd.i hd.S
sym_walk wkDl := run code jumpTargets BIN.stops dl.i dl.S
sym_walk wkLb := run code jumpTargets BIN.stops lb.i lb.S
sym_walk wkT0 := run code jumpTargets BIN.stops t0.i t0.S
sym_walk wkT1 := run code jumpTargets BIN.stops t1.i t1.S
sym_walk wkT2 := run code jumpTargets BIN.stops t2.i t2.S
sym_walk wkChl := run code jumpTargets BIN.stops chl.i chl.S
sym_walk wkMl := run code jumpTargets BIN.stops ml.i ml.S
sym_walk wkMk := run code jumpTargets BIN.stops mk.i mk.S
sym_walk wkFr := run code jumpTargets BIN.stops fr.i fr.S
sym_walk wkDx0 := run code jumpTargets BIN.stops (P 0).dxC.i (P 0).dxC.S
sym_walk wkLn0 := run code jumpTargets BIN.stops (P 0).lnC.i (P 0).lnC.S
sym_walk wkRv0 := run code jumpTargets BIN.stops (P 0).rvC.i (P 0).rvC.S
sym_walk wkPh0 := run code jumpTargets BIN.stops (P 0).hdC.i (P 0).hdC.S
sym_walk wkDx1 := run code jumpTargets BIN.stops (P 1).dxC.i (P 1).dxC.S
sym_walk wkLn1 := run code jumpTargets BIN.stops (P 1).lnC.i (P 1).lnC.S
sym_walk wkRv1 := run code jumpTargets BIN.stops (P 1).rvC.i (P 1).rvC.S
sym_walk wkPh1 := run code jumpTargets BIN.stops (P 1).hdC.i (P 1).hdC.S
sym_walk wkDx2 := run code jumpTargets BIN.stops (P 2).dxC.i (P 2).dxC.S
sym_walk wkLn2 := run code jumpTargets BIN.stops (P 2).lnC.i (P 2).lnC.S
sym_walk wkRv2 := run code jumpTargets BIN.stops (P 2).rvC.i (P 2).rvC.S
sym_walk wkPh2 := run code jumpTargets BIN.stops (P 2).hdC.i (P 2).hdC.S
sym_walk wkDx3 := run code jumpTargets BIN.stops (P 3).dxC.i (P 3).dxC.S
sym_walk wkLn3 := run code jumpTargets BIN.stops (P 3).lnC.i (P 3).lnC.S
sym_walk wkRv3 := run code jumpTargets BIN.stops (P 3).rvC.i (P 3).rvC.S
sym_walk wkPh3 := run code jumpTargets BIN.stops (P 3).hdC.i (P 3).hdC.S
sym_walk wkDx4 := run code jumpTargets BIN.stops (P 4).dxC.i (P 4).dxC.S
sym_walk wkLn4 := run code jumpTargets BIN.stops (P 4).lnC.i (P 4).lnC.S
sym_walk wkRv4 := run code jumpTargets BIN.stops (P 4).rvC.i (P 4).rvC.S
sym_walk wkPh4 := run code jumpTargets BIN.stops (P 4).hdC.i (P 4).hdC.S
sym_walk wkDx5 := run code jumpTargets BIN.stops (P 5).dxC.i (P 5).dxC.S
sym_walk wkLn5 := run code jumpTargets BIN.stops (P 5).lnC.i (P 5).lnC.S
sym_walk wkRv5 := run code jumpTargets BIN.stops (P 5).rvC.i (P 5).rvC.S
sym_walk wkPh5 := run code jumpTargets BIN.stops (P 5).hdC.i (P 5).hdC.S

public section

theorem okBinLp : edgeOk2 (srcσ wkBin.S0 σBinLp) Products.bin lp 25 wkBin.S0 R.lims = true := by
  heavy_decide

theorem okLpHd : edgeOk2 (srcσ wkLp.S0 σLpHd) lp hd 25 wkLp.S0 R.lims = true := by
  heavy_decide

theorem okNxHd : edgeOk2 (srcσ wkNx.S0 σNxHd) nx hd 25 wkNx.S0 R.lims = true := by
  heavy_decide

theorem okNxRes : edgeOk2 (srcσ wkNx.S0 σNxRes) nx res 24 wkNx.S0 R.lims = true := by
  heavy_decide

theorem okHdLb : edgeOk2 (srcσ wkHd.S1 belowσ) hd lb 25 wkHd.S1 R.lims = true := by
  heavy_decide

theorem okDlLb : edgeOk2 (srcσ wkDl.S0 belowσ) dl lb 25 wkDl.S0 R.lims = true := by
  heavy_decide

theorem okLbT0 : edgeOk2 (srcσ wkLb.S2 σLbT0) lb t0 28 wkLb.S2 R.lims = true := by
  heavy_decide

theorem okLbT0_2 : edgeOk2 (srcσ wkLb.S3 σLbT0) lb t0 28 wkLb.S3 R.lims = true := by
  heavy_decide

theorem okT0T1 : edgeOk2 (srcσ wkT0.S2 σT0T1) t0 t1 28 wkT0.S2 R.lims = true := by
  heavy_decide

theorem okT0T1_2 : edgeOk2 (srcσ wkT0.S3 σT0T1) t0 t1 28 wkT0.S3 R.lims = true := by
  heavy_decide

theorem okT1T2 : edgeOk2 (srcσ wkT1.S2 σT1T2) t1 t2 28 wkT1.S2 R.lims = true := by
  heavy_decide

theorem okT1T2_2 : edgeOk2 (srcσ wkT1.S3 σT1T2) t1 t2 28 wkT1.S3 R.lims = true := by
  heavy_decide

theorem okT2Ln0 : edgeOk2 (srcσ wkT2.S1 σT2Ln0) t2 (P 0).lnC 25 wkT2.S1 R.lims = true := by
  heavy_decide

theorem okDx0Ln0 : edgeOk2 (srcσ wkDx0.S0 cntσ) (P 0).dxC (P 0).lnC 25 wkDx0.S0 R.lims = true := by
  heavy_decide

theorem okLn0Hd0 : edgeOk2 (srcσ wkLn0.S2 hdσ) (P 0).lnC (P 0).hdC 25 wkLn0.S2 R.lims = true := by
  heavy_decide

theorem okRv0Hd0 : edgeOk2 (srcσ wkRv0.S0 hdσ) (P 0).rvC (P 0).hdC 25 wkRv0.S0 R.lims = true := by
  heavy_decide

theorem okDx1Ln1 : edgeOk2 (srcσ wkDx1.S0 cntσ) (P 1).dxC (P 1).lnC 25 wkDx1.S0 R.lims = true := by
  heavy_decide

theorem okLn1Hd1 : edgeOk2 (srcσ wkLn1.S2 hdσ) (P 1).lnC (P 1).hdC 25 wkLn1.S2 R.lims = true := by
  heavy_decide

theorem okRv1Hd1 : edgeOk2 (srcσ wkRv1.S0 hdσ) (P 1).rvC (P 1).hdC 25 wkRv1.S0 R.lims = true := by
  heavy_decide

theorem okDx2Ln2 : edgeOk2 (srcσ wkDx2.S0 cntσ) (P 2).dxC (P 2).lnC 25 wkDx2.S0 R.lims = true := by
  heavy_decide

theorem okLn2Hd2 : edgeOk2 (srcσ wkLn2.S2 hdσ) (P 2).lnC (P 2).hdC 25 wkLn2.S2 R.lims = true := by
  heavy_decide

theorem okRv2Hd2 : edgeOk2 (srcσ wkRv2.S0 hdσ) (P 2).rvC (P 2).hdC 25 wkRv2.S0 R.lims = true := by
  heavy_decide

theorem okDx3Ln3 : edgeOk2 (srcσ wkDx3.S0 cntσ) (P 3).dxC (P 3).lnC 25 wkDx3.S0 R.lims = true := by
  heavy_decide

theorem okLn3Hd3 : edgeOk2 (srcσ wkLn3.S2 hdσ) (P 3).lnC (P 3).hdC 25 wkLn3.S2 R.lims = true := by
  heavy_decide

theorem okRv3Hd3 : edgeOk2 (srcσ wkRv3.S0 hdσ) (P 3).rvC (P 3).hdC 25 wkRv3.S0 R.lims = true := by
  heavy_decide

theorem okDx4Ln4 : edgeOk2 (srcσ wkDx4.S0 cntσ) (P 4).dxC (P 4).lnC 25 wkDx4.S0 R.lims = true := by
  heavy_decide

theorem okLn4Hd4 : edgeOk2 (srcσ wkLn4.S2 hdσ) (P 4).lnC (P 4).hdC 25 wkLn4.S2 R.lims = true := by
  heavy_decide

theorem okRv4Hd4 : edgeOk2 (srcσ wkRv4.S0 hdσ) (P 4).rvC (P 4).hdC 25 wkRv4.S0 R.lims = true := by
  heavy_decide

theorem okDx5Ln5 : edgeOk2 (srcσ wkDx5.S0 cntσ) (P 5).dxC (P 5).lnC 25 wkDx5.S0 R.lims = true := by
  heavy_decide

theorem okLn5Hd5 : edgeOk2 (srcσ wkLn5.S2 hdσ) (P 5).lnC (P 5).hdC 25 wkLn5.S2 R.lims = true := by
  heavy_decide

theorem okRv5Hd5 : edgeOk2 (srcσ wkRv5.S0 hdσ) (P 5).rvC (P 5).hdC 25 wkRv5.S0 R.lims = true := by
  heavy_decide

theorem okHd0Ln1 : edgeOk2 (srcσ wkPh0.S1 cntσ) (P 0).hdC (P 1).lnC 25 wkPh0.S1 R.lims = true := by
  heavy_decide

theorem okHd1Ln2 : edgeOk2 (srcσ wkPh1.S1 cntσ) (P 1).hdC (P 2).lnC 25 wkPh1.S1 R.lims = true := by
  heavy_decide

theorem okHd2Ln3 : edgeOk2 (srcσ wkPh2.S1 cntσ) (P 2).hdC (P 3).lnC 25 wkPh2.S1 R.lims = true := by
  heavy_decide

theorem okHd3Ln4 : edgeOk2 (srcσ wkPh3.S1 cntσ) (P 3).hdC (P 4).lnC 25 wkPh3.S1 R.lims = true := by
  heavy_decide

theorem okHd4Ln5 : edgeOk2 (srcσ wkPh4.S1 cntσ) (P 4).hdC (P 5).lnC 25 wkPh4.S1 R.lims = true := by
  heavy_decide

theorem okHd5Chl : edgeOk2 (srcσ wkPh5.S1 σChl) (P 5).hdC chl 25 wkPh5.S1 R.lims = true := by
  heavy_decide

theorem okMlMk : edgeOk2 (srcσ wkMl.S1 []) ml mk 25 wkMl.S1 R.lims = true := by
  heavy_decide

theorem okMkNx : edgeOk2 (srcσ wkMk.S0 σNx) mk nx 25 wkMk.S0 R.lims = true := by
  heavy_decide

theorem okFrNx : edgeOk2 (srcσ wkFr.S0 σNx) fr nx 25 wkFr.S0 R.lims = true := by
  heavy_decide

theorem callHdDl :
    callOk2 (srcσ wkHd.S0 []) [] [] hd dl 25 wkHd.S0 R.lims R.duplexLim [] = true := by
  heavy_decide

theorem callT2Dx0 :
    callOk2 (srcσ wkT2.S2 wT2σ) [] [] t2 (P 0).dxC 25 wkT2.S2 R.lims R.duplexLim [] = true := by
  heavy_decide

theorem callLn0Rv0 :
    callOk2 (srcσ wkLn0.S1 []) [] [] (P 0).lnC (P 0).rvC 25 wkLn0.S1 R.lims R.reserveLim [] = true := by
  heavy_decide

theorem callLn1Rv1 :
    callOk2 (srcσ wkLn1.S1 []) [] [] (P 1).lnC (P 1).rvC 25 wkLn1.S1 R.lims R.reserveLim [] = true := by
  heavy_decide

theorem callLn2Rv2 :
    callOk2 (srcσ wkLn2.S1 []) [] [] (P 2).lnC (P 2).rvC 25 wkLn2.S1 R.lims R.reserveLim [] = true := by
  heavy_decide

theorem callLn3Rv3 :
    callOk2 (srcσ wkLn3.S1 []) [] [] (P 3).lnC (P 3).rvC 25 wkLn3.S1 R.lims R.reserveLim [] = true := by
  heavy_decide

theorem callLn4Rv4 :
    callOk2 (srcσ wkLn4.S1 []) [] [] (P 4).lnC (P 4).rvC 25 wkLn4.S1 R.lims R.reserveLim [] = true := by
  heavy_decide

theorem callLn5Rv5 :
    callOk2 (srcσ wkLn5.S1 []) [] [] (P 5).lnC (P 5).rvC 25 wkLn5.S1 R.lims R.reserveLim [] = true := by
  heavy_decide

theorem callHd0Dx1 :
    callOk2 (srcσ wkPh0.S2 []) [] [] (P 0).hdC (P 1).dxC 25 wkPh0.S2 R.lims R.duplexLim [] = true := by
  heavy_decide

theorem callHd1Dx2 :
    callOk2 (srcσ wkPh1.S2 []) [] [] (P 1).hdC (P 2).dxC 25 wkPh1.S2 R.lims R.duplexLim [] = true := by
  heavy_decide

theorem callHd2Dx3 :
    callOk2 (srcσ wkPh2.S2 []) [] [] (P 2).hdC (P 3).dxC 25 wkPh2.S2 R.lims R.duplexLim [] = true := by
  heavy_decide

theorem callHd3Dx4 :
    callOk2 (srcσ wkPh3.S2 []) [] [] (P 3).hdC (P 4).dxC 25 wkPh3.S2 R.lims R.duplexLim [] = true := by
  heavy_decide

theorem callHd4Dx5 :
    callOk2 (srcσ wkPh4.S2 []) [] [] (P 4).hdC (P 5).dxC 25 wkPh4.S2 R.lims R.duplexLim [] = true := by
  heavy_decide

theorem callHd5Chl :
    callOk2 (srcσ wkPh5.S0 []) [] chlM (P 5).hdC chl 25 wkPh5.S0 R.lims R.duplexLim [] = true := by
  heavy_decide

theorem callChlMl :
    callOk2 (srcσ wkChl.S0 []) [(.rax, 181)] [] chl ml 25 wkChl.S0 R.lims [] [] = true := by
  heavy_decide

theorem callMkFr :
    callOk2 (srcσ wkMk.S1 [(181, .reg .r15)]) [] [] mk fr 25 wkMk.S1 R.lims [] [] = true := by
  heavy_decide

/-- An even layer: `Q`. -/
theorem okHdQs : edgeOk2 (srcσ wkHd.S1 σQs) hd qs 24 wkHd.S1 R.lims = true := by
  heavy_decide

theorem okDlQs : edgeOk2 (srcσ wkDl.S0 σQs) dl qs 24 wkDl.S0 R.lims = true := by
  heavy_decide

end

end BIN

end ProverAsm.Bus.X64.Products
