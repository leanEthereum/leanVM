/-
  LeanVM.Guest.B1.KeccakGkr.VkCL

  `verify_keccak`'s layout on the honest data: its callees, its buffers, its frame runs, its oracle.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCI
public import LeanVM.Guest.B1.KeccakGkr.VkCJ
public import LeanVM.Guest.B1.KeccakGkr.VkCHon
public import LeanVM.Guest.B1.KeccakGkr.VkCW
public import LeanVM.Guest.B1.Common.DemandsO
public import LeanVM.Core.Value.Bits
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_keccak»

/-!
# The layout

For a `VkData` `D` (`vkData_of_run`), the caller's words at `curE`, `rhoE`, `wtsE`, `zvE`,
and `verify_keccak`'s frame at `fp` (its buffers from `fp + fs verify_keccak`), with its callees'
frame pointers `fps`, results `outs` and demands `dems`:

* `D.kids`: the fifteen calls of `vkCalls` as callees with demands (`KidO`): the twelve layers
  (layer `k` reads claim record `k` and writes record `k + 1`, both in the claims' buffer, its
  sponge the run of the segment's permutation for the first, the run the layer before returns for
  the others), the plain rounds over the pack (on the run of `gamma`'s permutation), the opening's
  loop (from the run those rounds return, its first record in the records' buffer) and the plain
  rounds over the slot (from the run the loop's last iteration keeps);
* `D.Bs`: their bounds;
* `D.own`: the three buffers' words (the opening's records, the claims' records, the instance's
  equality table), `vkSizes`;
* `D.Lret`, `D.Lfr`: the frame runs (the slices' last permutation's, returned; the segment's and
  `gamma`'s);
* `D.w`: the oracle of `vkσ`: the bits of `y = τ - 3`, the buffers' bases, the frame runs'
  addresses and the callees' returns.
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_keccak"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public noncomputable section

/-- An equality tree's levels: `eqKernel` of the first `t` coordinates, `t = 1 … n`. -/
def vkEqTab (rs : List E) (n : ℕ) : List E :=
  ((List.range n).map fun t ↦ eqKernel (rs.take (t + 1))).flatten

/-- The frame pointer a callee's prefix of frame pointers ends with. -/
def lastFp (pre : List ℕ) : ℕ := pre.getLastD 0

theorem lastFp_concat (ps : List ℕ) (p : ℕ) : lastFp (ps ++ [p]) = p := by
  simp [lastFp]

/-- The opening's records' buffer, `verify_keccak`'s first. -/
def vkB53 (fs : FnId → ℕ) (fp : ℕ) : ℕ := fp + fs fn_idx% «verify_keccak»

/-- Layer `k`'s buffers, from its frame pointer in `pre`. -/
def layBase (fs : FnId → ℕ) (pre : List ℕ) (k : ℕ) : ℕ := pre.getD k 0 + fs (layerName (firstOf k))

/-- Layer `k`'s sponge: the segment's permutation's run in the frame, or the run the layer before
returns. -/
def layerSp (cert : FnId → V → ℕ) (fp : ℕ) (pre : List ℕ) : ℕ → ℕ
  | 0 => fp + cert fn_idx% «verify_keccak» (.n v% "seg_run")
  | k + 1 => layRunAt cert (firstOf k) (pre.getD k 0)

/-- The address of the run the plain rounds over the pack return. -/
def tE4 (outs : List (List E × Main.Layout)) : ℕ := ((outs.getD 12 ([], [])).2.headD (0, [])).1

namespace VkData

variable (D : VkData) (fs : FnId → ℕ) (cert : FnId → V → ℕ)

/-! ## The data -/

/-- The claims' coordinates, `y = τ - 3`. -/
def ny : ℕ := D.τ - 3

/-- The opening loop's rounds, `m = τ - 4`. -/
def nm : ℕ := D.τ - 4

/-- Where layer `k` reads, past the cursor. -/
def lcur (k : ℕ) : ℕ := 1 + k * (83 + 2 * D.ny)

/-- The plain rounds over the pack: their state (`gamma`'s permutation), claim and messages. -/
def S4 : KeccakState := D.g.2.state

def v4 : E := D.L.1.value + D.g.1 * (D.committed + D.g.1 * D.inv)

def ms4 : List (E × E) := D.ms.take 4

def P4 : List E × E × Fs := plainRun D.ms4 D.v4 ⟨D.S4, []⟩

/-- The opening loop: its state, rounds, `eq(rho, z)` on the pack, its coordinates. -/
def S13 : KeccakState := D.P4.2.2.state

def rounds : List (E × E) := (D.ms.drop 4).take D.nm

def e0 : E := eqEval (D.inst.take 4) D.P4.1

def lps : List E := (D.layer 11).chs (firstOf 11)

def pts : List E := (D.inst ++ D.q.1).drop 4

def P13 : List E × E × Fs := plainRun D.rounds D.P4.2.1 ⟨D.S13, []⟩

/-- The plain rounds over the slot. -/
def S14 : KeccakState := D.P13.2.2.state

def ms6 : List (E × E) := D.ms.drop (4 + D.nm)

def P6 : List E × E × Fs := plainRun D.ms6 D.P13.2.1 ⟨D.S14, []⟩

/-! ## The frame and the buffers -/

/-- The buffers' sizes: the opening's records, the claims' records, the equality table. -/
def vkSizes : List ℕ := [5 * D.ny, 286, 30]

/-- The claims' records' buffer and the equality table's. -/
def b92 (fp : ℕ) : ℕ := vkB53 fs fp + 5 * D.ny

def b96 (fp : ℕ) : ℕ := D.b92 fs fp + 286

/-- Layer `k`'s next claim's record, pointing into its buffers. -/
def outWs (pre : List ℕ) (k : ℕ) : List E :=
  (D.layer k).outW (firstOf k) (ptr (layBase fs pre k)) (ptr (layBase fs pre k + (D.layer k).y + 44))
    (ptr (layBase fs pre k + (D.layer k).y + 33)) (ptr (layBase fs pre k + (D.layer k).y + 69))

/-- The first claim's record. -/
def cw0 (rhoE wtsE : ℕ) : List E :=
  [D.c0.value, sumE D.c0.mu, ptr (rhoE + 4), ptr wtsE, 0, 0] ++ D.c0.mu

/-- The claims' records. -/
def claims (rhoE wtsE : ℕ) (pre : List ℕ) : List E :=
  D.cw0 rhoE wtsE ++ (List.range 12).flatMap (D.outWs fs pre)

/-- **Where claim `k`'s record and buffers are.** -/
def CL (fp rhoE wtsE : ℕ) (pre : List ℕ) : ℕ → ClaimLay
  | 0 => ⟨D.b92 fs fp, D.cw0 rhoE wtsE, rhoE + 4, wtsE, D.cs, 0, [], 0⟩
  | k + 1 => ⟨D.b92 fs fp + 22 * (k + 1), D.outWs fs pre k, layBase fs pre k,
      layBase fs pre k + (D.layer k).y + 44,
      lanesOut ((D.layer k).locPt (firstOf k)) ((D.layer k).beta (firstOf k)).1,
      layBase fs pre k + (D.layer k).y + 33, (D.layer k).locPt (firstOf k),
      layBase fs pre k + (D.layer k).y + 69⟩

/-- The address of the run of the opening loop's final state, from its frame pointer in `pre`. -/
def tEnd (pre : List ℕ) : ℕ := olEnd fs cert D.nm 0 (pre.getD 13 0)

/-- The opening's first record. -/
def rec0 (curE : ℕ) (outs : List (List E × Main.Layout)) : List E :=
  [ptr (tE4 outs), ptr (curE + D.lcur 12 + 8), D.P4.2.1, 1, D.e0]

/-- **The buffers' words**: the opening's records (the first and the loop's demand), the claims'
records, the equality table of the instance's first four coordinates. -/
def own (curE rhoE wtsE : ℕ) (fps : List ℕ) (outs : List (List E × Main.Layout))
    (dems : List Main.Layout) : List (List E) :=
  [(D.rec0 curE outs ++ ((dems.getD 13 []).headD (0, [])).2).take (5 * D.ny),
    (D.claims fs rhoE wtsE fps).take 286, (vkEqTab (D.inst.take 4) 4).take 30]

/-! ## The callees -/

/-- **Layer `k`.** -/
def layKid (fp curE rhoE wtsE : ℕ) (st : E) (k : ℕ) : KidO where
  f := layerName (firstOf k)
  taken := true
  args pre := [ptr (layerSp cert fp pre k), (D.cells k).1, (D.cells k).2, ptr (curE + D.lcur k),
    gen ^ (D.layer k).y, gen ^ ((D.layer k).y / 8), gen ^ ((D.layer k).y % 8),
    ptr (D.CL fs fp rhoE wtsE pre k).bclaim, ptr (D.b92 fs fp + 22 * (k + 1)),
    keccakIota D.τ k (D.layer k).c, st]
  Lin pre _ _ := layerLin (D.layer k) (firstOf k) (D.CL fs fp rhoE wtsE pre.dropLast k)
    (layerSp cert fp pre.dropLast k) (curE + D.lcur k) (D.b92 fs fp + 22 * (k + 1))
    (lastFp pre + fs (layerName (firstOf k)))
  Out pre rets Lout Ldem := (rets = (D.layer k).rets (ptr (curE + D.lcur k))
      (ptr (layRunAt cert (firstOf k) (lastFp pre))) ∧
    ∃ rp : ℕ → E, Lout = layerBufs (D.layer k) (firstOf k) (ptr (curE + D.lcur k)) rp
      (lastFp pre + fs (layerName (firstOf k))) ++
      [(layRunAt cert (firstOf k) (lastFp pre), cellsList ((D.layer k).betaSt (firstOf k)))]) ∧
    Ldem = []

/-- **The plain rounds over the pack.** -/
def kid4 (fp curE zvE : ℕ) : KidO where
  f := plainName 4
  taken := true
  args _ := [ptr (fp + cert fn_idx% «verify_keccak» (.n v% "gamma_run")), ptr (curE + D.lcur 12), D.v4, ptr zvE]
  Lin _ _ _ := [(fp + cert fn_idx% «verify_keccak» (.n v% "gamma_run"), cellsList D.S4),
    (curE + D.lcur 12, D.ms4.flatMap fun m ↦ [m.1, m.2]), (zvE, D.P4.1)]
  Out _ rets Lout Ldem := RunOut D.P4.2.2.state [] [ptr (curE + D.lcur 12) * gen ^ (2 * 4), D.P4.2.1]
    rets Lout ∧ Ldem = []

/-- **The opening's loop.** -/
def kidL (fp curE rhoE zvE : ℕ) : KidO where
  f := fn_idx% «verify_keccak_loop0»
  taken := true
  args pre := [1, gen ^ D.rounds.length, ptr (vkB53 fs fp), ptr (zvE + 4),
    ptr (layBase fs pre 11), ptr (rhoE + 4)]
  Lin pre outs _ := olLin D.S13 D.rounds D.P4.2.1 D.e0 D.lps D.pts (tE4 outs) (vkB53 fs fp)
    (curE + D.lcur 12 + 8) (zvE + 4) (layBase fs pre.dropLast 11) (rhoE + 4)
  Out pre := OlOut fs cert D.S13 D.rounds D.P4.2.1 D.e0 D.lps D.pts (vkB53 fs fp)
    (curE + D.lcur 12 + 8) (lastFp pre)

/-- **The plain rounds over the slot.** -/
def kid6 (curE zvE : ℕ) : KidO where
  f := plainName 6
  taken := true
  args pre := [ptr (D.tEnd fs cert pre), ptr (curE + D.lcur 12 + 8 + 2 * D.nm), D.P13.2.1,
    ptr (zvE + D.τ)]
  Lin pre _ _ := [(D.tEnd fs cert pre.dropLast, cellsList D.S14),
    (curE + D.lcur 12 + 8 + 2 * D.nm, D.ms6.flatMap fun m ↦ [m.1, m.2]), (zvE + D.τ, D.P6.1)]
  Out _ rets Lout Ldem := RunOut D.P6.2.2.state []
    [ptr (curE + D.lcur 12 + 8 + 2 * D.nm) * gen ^ (2 * 6), D.P6.2.1] rets Lout ∧ Ldem = []

/-- **The fifteen callees**, in `vkCalls`' order. -/
def kids (curE rhoE wtsE zvE : ℕ) (st : E) (fp : ℕ) : List KidO :=
  (List.range 12).map (D.layKid fs cert fp curE rhoE wtsE st) ++
    [D.kid4 cert fp curE zvE, D.kidL fs cert fp curE rhoE zvE, D.kid6 fs cert curE zvE]

/-- **Their bounds**, the layers' loops' frames at most `KP` and `KR` words. -/
def Bs (KP KR : ℕ) : List ℕ :=
  layerWords fs 1 D.ny KP KR :: List.replicate 11 (layerWords fs 0 D.ny KP KR) ++
    [fs (plainName 4), (D.nm + 1) * fs fn_idx% «verify_keccak_loop0», fs (plainName 6)]

/-! ## The frame runs, the results -/

/-- The run returned: the slices' last permutation's. -/
def Lret (fp : ℕ) : Main.Layout :=
  [(fp + cert fn_idx% «verify_keccak» (.n (slP v% "slice" 15)), cellsList D.sF.perm)]

/-- The runs kept: the segment's permutation's (the first layer's sponge) and `gamma`'s (the plain
rounds' over the pack). -/
def Lfr (fp : ℕ) : Main.Layout :=
  [(fp + cert fn_idx% «verify_keccak» (.n v% "seg_run"), cellsList (D.layer 0).S),
    (fp + cert fn_idx% «verify_keccak» (.n v% "gamma_run"), cellsList D.S4)]

/-- The returns: the run's address, the cursor past the words read, the last state's challenge. -/
def rets (curE fp : ℕ) : List E :=
  [ptr (fp + cert fn_idx% «verify_keccak» (.n (slP v% "slice" 15))), ptr curE * gen ^ D.xs.length,
    challengeOf D.sF.perm]

/-! ## The oracle -/

/-- The calls' returned values: `(value, call, position)`. -/
def vkRetTab : List (ℕ × ℕ × ℕ) :=
  (List.range vkCalls.length).flatMap fun k ↦
    (List.range ((vkCalls.getD k default).2.2.2.length)).map fun j ↦
      (((vkCalls.getD k default).2.2.2.getD j (.n 0)).idx, k, j)

/-- **The oracle**: the bits of `y`, the buffers' bases, the frame runs' addresses, the callees'
returns. -/
def w (fp : ℕ) (outs : List (List E × Main.Layout)) (i : ℕ) : E :=
  if 14 ≤ i ∧ i < 19 then bitE (D.ny.testBit (i - 14))
  else if i = v% "rounds" then ptr (vkB53 fs fp)
  else if i = v% "claims" then ptr (D.b92 fs fp)
  else if i = v% "inst_tree" then ptr (D.b96 fs fp)
  else if i = step0I then ptr (fp + cert fn_idx% «verify_keccak» (.n v% "seg_run"))
  else if i = v% "fs0@13~4" then ptr (fp + cert fn_idx% «verify_keccak» (.n v% "gamma_run"))
  else if i = vkE + 6 then ptr (fp + cert fn_idx% «verify_keccak» (.n (slP v% "slice" 15)))
  else match vkRetTab.find? (fun r ↦ r.1 == i) with
    | some r => ((outs.getD r.2.1 ([], [])).1).getD r.2.2 0
    | none => 0

end VkData

end
end LeanVM.Guest.B1.VerifySub
