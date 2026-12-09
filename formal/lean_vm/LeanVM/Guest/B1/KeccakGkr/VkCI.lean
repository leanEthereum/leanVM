/-
  LeanVM.Guest.B1.KeccakGkr.VkCI

  `verify_keccak`'s callees, honestly: the twenty-four layers, the two plain rounds and the copy loop,
  each with what it reads where `verify_keccak` places it.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCH
public import LeanVM.Guest.B1.KeccakGkr.VkCLoop
public import LeanVM.Guest.B1.KeccakGkr.LayerCPlaced
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.KeccakGkr.PackChain
import LeanVM.Guest.B1.KeccakGkr.PackComplete
import LeanVM.Guest.Value.FieldBits
import Mathlib.Data.List.GetD

/-!
# The callees

For a `VkData` `D` with `D.Ok`, the caller's words `D.lin …` (the stream, the table's coordinates, the
output words, the inputs' point, the slices, the window tables) and the buffers' base `B`:

* `D.kids …`: the twenty-seven calls in order: the twenty-four layers (`layKid`), each reading its
  claim's record in `verify_keccak`'s claim records and writing the next one, which points into the
  layer's buffers (at `D.lsOf fs ps s`, from the calls' frame pointers `ps`); the plain rounds over
  the pack (`keccak_plain_rounds__L4`) and over the slot (`__L5`), writing the inputs' point; the
  copy loop, which copies the last claim's point out of the last layer's buffers into the inputs'
  point.
* `iMeaning`, `sMeaning`: the plain rounds' meanings on a memory holding the caller's words.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public noncomputable section

namespace VkData

variable (D : VkData)

/-- The caller's words. -/
def lin (curE chiE owE ipE slE tbE : ℕ) : Main.Layout :=
  [(curE, D.xs), (chiE, D.chis), (owE, D.outs), (ipE, D.point), (slE, D.slices), (tbE, winTabWords)]

/-- The cursor after the layers. -/
def cL (curE : ℕ) : E := ptr (curE + D.lcur 24)

/-- The pack's plain rounds' arguments and returns. -/
def iArgs (curE ipE tbE : ℕ) : List E := D.L.2.cap ++ [D.cL curE, D.L.1.value, ptr ipE, ptr tbE]
def iRets (curE : ℕ) : List E := D.I.2.2.cap ++ [D.cL curE * gen ^ (2 * 4), D.I.2.1]

/-- The slot's plain rounds' arguments and returns. -/
def sArgs (curE ipE tbE : ℕ) : List E :=
  D.I.2.2.cap ++ [D.cL curE * gen ^ (2 * 4), D.I.2.1, ptr ipE * gen ^ D.τ, ptr tbE]
def sRets (curE : ℕ) : List E := D.S.2.2.cap ++ [D.cL curE * gen ^ (2 * 4) * gen ^ (2 * 5), D.S.2.1]

/-- The layers' buffers' bases, from the calls' frame pointers. -/
def lsOf (fs : FnId → ℕ) (ps : List ℕ) (k : ℕ) : ℕ := ps.getD k 0 + fs (D.lname k)

/-- **Layer `s`'s call.** -/
def layKid (fs : FnId → ℕ) (B chiE curE tbE stE : ℕ) (s : ℕ) : KidG where
  f := D.lname s
  taken := true
  args := fun _ ↦ (D.layer s).cap ++ [ptr (curE + D.lcur s), gen ^ (D.layer s).y,
    gen ^ ((D.layer s).y / 8), gen ^ ((D.layer s).y % 8), ptr (B + 6 + 22 * s),
    ptr (B + 6 + 22 * (s + 1)), keccakIota s (D.layer s).c, ptr tbE, ptr stE]
  Lin := fun ps ↦ layerLin (D.layer s) (firstOf s) (D.CL B chiE (D.lsOf fs ps.dropLast) s) (curE + D.lcur s)
    (B + 6 + 22 * (s + 1)) tbE (ps.getLast?.getD 0 + fs (D.lname s))
  Out := fun ps rets Lout ↦ rets = (D.layer s).rets (ptr (curE + D.lcur s)) ∧
    Lout = layerBufs (D.layer s) (ptr (curE + D.lcur s)) (ps.getLast?.getD 0 + fs (D.lname s))

/-- **The calls.** -/
def kids (fs : FnId → ℕ) (B curE chiE owE ipE slE tbE stE : ℕ) : List KidG :=
  (List.range 24).map (D.layKid fs B chiE curE tbE stE) ++
  [⟨plainName 4, true, fun _ ↦ D.iArgs curE ipE tbE, fun _ ↦ D.lin curE chiE owE ipE slE tbE,
      fun _ ↦ Returns (D.iRets curE)⟩,
    ⟨plainName 5, true, fun _ ↦ D.sArgs curE ipE tbE, fun _ ↦ D.lin curE chiE owE ipE slE tbE,
      fun _ ↦ Returns (D.sRets curE)⟩,
    ⟨fn_idx% «verify_keccak_loop0», true, fun ps ↦ [1, gen ^ (D.τ - 4), ptr ipE * gen ^ 4,
        ptr (D.lsOf fs ps 23)],
      fun ps ↦ [(ipE, D.point), (D.lsOf fs ps.dropLast 23, (D.layer 23).chs)], fun _ ↦ Returns []⟩]

variable {D}

theorem kids_length (fs : FnId → ℕ) (B curE chiE owE ipE slE tbE stE : ℕ) :
    (D.kids fs B curE chiE owE ipE slE tbE stE).length = 27 := by
  simp [kids]

theorem cL_eq (curE : ℕ) : D.cL curE = ptr curE * gen ^ D.lcur 24 := (ptr_mul_gen _ _).symm

theorem ptr_mul_gen1 (b : ℕ) : ptr b * gen = ptr (b + 1) := by
  rw [← ptr_mul_gen, pow_one]

/-- The last claim's point is the last layer's pack challenges. -/
theorem L1_point (h : D.Ok) : D.L.1.point = (D.layer 23).chs := by
  rw [L_eq h, D.layer_succ h (by norm_num : 23 < 24)]
  rfl

/-- The inputs' point: the pack's coordinates, the last claim's point, the slot's. -/
theorem point_eq : D.point = D.I.1 ++ D.L.1.point ++ D.S.1 := rfl

/-- The pack's plain rounds, honestly. -/
theorem iMeaning (h : D.Ok) {rd : Reader} {curE chiE owE ipE slE tbE : ℕ}
    (hm : MemL rd (D.lin curE chiE owE ipE slE tbE)) :
    MeaningPlainRounds 4 rd (D.iArgs curE ipE tbE) (D.iRets curE) := by
  obtain ⟨-, hmI, -⟩ := xs_reads h (memL_entry hm (b := curE) (ws := D.xs) (by simp [lin]))
  have hpt := memL_entry hm (b := ipE) (ws := D.point) (by simp [lin])
  obtain ⟨a, b, c, d, e, hc⟩ := five_of_length (L_ok h).2
  rw [iArgs, hc]
  simp only [List.cons_append, List.nil_append, MeaningPlainRounds]
  refine ⟨D.mI, h.mI_len, hmI, ?_⟩
  rw [← hc, I_run h]
  refine ⟨(readsAt_append.1 (readsAt_append.1 hpt).1).1, by simp [iRets, cL]⟩

/-- The slot's plain rounds, honestly. -/
theorem sMeaning (h : D.Ok) {rd : Reader} {curE chiE owE ipE slE tbE : ℕ}
    (hm : MemL rd (D.lin curE chiE owE ipE slE tbE)) :
    MeaningPlainRounds 5 rd (D.sArgs curE ipE tbE) (D.sRets curE) := by
  obtain ⟨-, -, hmS, -⟩ := xs_reads h (memL_entry hm (b := curE) (ws := D.xs) (by simp [lin]))
  have hpt := memL_entry hm (b := ipE) (ws := D.point) (by simp [lin])
  obtain ⟨a, b, c, d, e, hc⟩ := five_of_length (I_ok h).2
  rw [sArgs, hc]
  simp only [List.cons_append, List.nil_append, MeaningPlainRounds]
  refine ⟨D.mS, h.mS_len, ?_, ?_⟩
  · rw [cL, ptr_mul_gen]; exact hmS
  rw [← hc, S_run h]
  refine ⟨?_, by simp [sRets]⟩
  have := (readsAt_append.1 hpt).2
  have hτ := h.τ_ge
  rw [List.length_append, I1_length h, L_point h, ptr_mul_gen,
    show ipE + (4 + (D.τ - 4)) = ipE + D.τ by omega] at this
  rwa [ptr_mul_gen]

end VkData

end
end LeanVM.Guest.B1.VerifySub
