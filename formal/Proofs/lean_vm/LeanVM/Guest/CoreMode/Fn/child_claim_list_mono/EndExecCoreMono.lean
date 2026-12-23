/-
  LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.EndExecCoreMono

  The core route's gap walk families at the honest instances, at each entry size: the frame loops
  (`cm`) and the last claims (`ml`), their ghost words their caller's entries table and bound, their
  reads in that table.
-/

module

public import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.ResMR
import LeanVM.Guest.ValRef
public import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono_last__L»
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.ResM
import LeanVM.Guest.CoreMode.Fam.ResA
import LeanVM.Guest.EndExecW
import LeanVM.Guest.CoreMode.CoreLink
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Guest.B1.Digest.Range
import Clean.Circuit.Explicit
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The gap walk's families, sound

The walk is compiled at each entry size (`W ∈ listFnsAll`, an entry `W.cells` cells), and a registry
entry names its size's functions (`cmK_spec`, `mlK_spec`).

`cm_inst`: at an honest instance of a frame loop (`cmK`), its header names its caller's frame `a`
(`MonoQ`), whose cells `2` and `5` hold the entries table and `limit = g^L`; with its ghost words
those two and the frame's address, each read of the family (`cmSub`) is a cell of the run
`entries · g^(C j + d)`, `C` the entry's cells, `j < L` (`cm_reads`). `ml_inst`: the same for the
last claims (`mlK`), their one ghost word the entries table, `L` their parameter `limit_g`
(`ml_read`). `cmGlF`, `mlGlF`: their linked cells hold.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.CoreMode (CFun CRes mlK mlSub GlF setG setG_eq ownG ownG_setG prodW vw capE rep_of
  rep_const idxC baseC valW_baseC)
open LeanVM.Guest.CoreMode.Own.child_claim_list_mono (cmEnt cmGap cmStride cmLoops)
open LeanVM.Guest.CoreMode.Own.child_claim_list_mono_last (mlEnt mlGap mlStride mlLinks)
open LeanVM.Guest.Value (gen_pow_eq_ofK gen_pow_inj)
open LeanVM.Guest.B1.Digest
    (ListFns listFnsAll listFns5 listFns3 listFns5_mem listFns3_mem forall_listFnsAll
  claimBig claimGroup)
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Prover.Exec

public section

/-- **A last claims' entry** in the `mlLoops` registry: a size's last claims at `k` entries left,
with the size's shape. -/
theorem mlK_spec {fn : Fn} {p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)} (h : mlK fn = some p) :
    ∃ W ∈ listFnsAll, ∃ k, p = (k, W.cells, mlEnt, mlGap, mlStride W.cells,
      valf% «child_claim_list_mono_last» "limit_g", mlLinks) ∧ 1 ≤ k ∧ k < 17 ∧
          W.monoLast.getD k 0 = fn.id := by
  have hm := CoreMode.lookup_memL h
  simp only [CoreMode.FnReg.mlLoops, CoreMode.Own.child_claim_list_mono_last.mlLoops,
      List.append_nil,
    List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq] at hm
  rcases hm with ⟨j, hj, he, rfl⟩ | ⟨j, hj, he, rfl⟩
  · exact ⟨listFns5, listFns5_mem, j + 1, rfl, by omega, by omega, he⟩
  · exact ⟨listFns3, listFns3_mem, j + 1, rfl, by omega, by omega, he⟩

/-- **A frame loop's entry** in the `cmLoops` registry: a size's loop of `G` entries a frame, with
the size's shape. -/
theorem cmK_spec {fn : Fn} {p : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ} (h : CoreMode.cmK fn = some p) :
    ∃ W ∈ listFnsAll, ∃ G, p = (G, W.cells, cmEnt, cmGap, cmStride W.cells, [2, 5]) ∧
      ((fn.id, G) = (W.monoLoop0, claimBig) ∨ (fn.id, G) = (W.monoLoop1, claimGroup)) := by
  have hm : (fn.id, p) ∈ cmLoops := by
    simpa only [CoreMode.FnReg.cmLoops, List.append_nil] using CoreMode.lookup_memL h
  simp only [cmLoops, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨hid, rfl⟩ | ⟨hid, rfl⟩ | ⟨hid, rfl⟩ | ⟨hid, rfl⟩
  · exact ⟨listFns5, listFns5_mem, _, rfl, Or.inl (by rw [hid]; rfl)⟩
  · exact ⟨listFns5, listFns5_mem, _, rfl, Or.inr (by rw [hid]; rfl)⟩
  · exact ⟨listFns3, listFns3_mem, _, rfl, Or.inl (by rw [hid]; rfl)⟩
  · exact ⟨listFns3, listFns3_mem, _, rfl, Or.inr (by rw [hid]; rfl)⟩

theorem prodW_gaps (w : ℕ → E) (g0 s C : ℕ) : ∀ n : ℕ,
    prodW w ((List.range n).map fun i ↦ (g0 + s * i, C)) =
      ((List.range n).map fun i ↦ w (g0 + s * i) ^ C).prod
  | 0 => by simp [prodW]
  | n + 1 => by
    have happ : ∀ (a b : List (ℕ × ℕ)), prodW w (a ++ b) = prodW w a * prodW w b := by
      intro a b
      induction a with
      | nil => simp [prodW]
      | cons x l ih => simp only [List.cons_append, prodW, ih, mul_assoc]
    rw [List.range_succ, List.map_append, happ, prodW_gaps w g0 s C n, List.map_append,
        List.prod_append]
    simp [prodW]

/-- **A gap walk's read is a cell of its run**: entry `jj < k`'s cell `d` at
`[e] · Π_{i ≤ jj} [g0 + s·i]^C · g^(C jj + d)` is the run's cell `j` from the ghost `M2`, `j` below
the bound `L`. -/
theorem gapSub {w : ℕ → E} {e g0 s k L C : ℕ} {M2 : E} {hi : CoreMode.CIdx}
    (hg : w CoreMode.GB = M2)
    (hhi : CoreMode.rep ((idxC hi).valW w) = some L)
    (hrd : ∀ jj < k, ∃ o < L, w e * ((List.range (jj + 1)).map fun i => w (g0 + s * i) ^ C).prod *
      gen ^ (C * jj) = M2 * gen ^ (C * o))
    {c : CoreMode.CCell} (hjj : c.off / C < k)
    (hcb : c.bases = (e, 1) :: (List.range (c.off / C + 1)).map fun i ↦ (g0 + s * i, C)) :
    CoreMode.RunSet w ⟨[(CoreMode.GB, 1)], c.off % C⟩ C (idxC (.num 0)) (idxC hi)
      (c.addrW w) := by
  obtain ⟨o, hoL, ho⟩ := hrd (c.off / C) hjj
  refine ⟨0, L, o, rep_const (by unfold capE; omega), hhi, Nat.zero_le _, hoL, ?_⟩
  unfold CoreMode.CCell.addrW CoreMode.CCell.valW
  rw [hcb, prodW, prodW_gaps, pow_one, prodW, prodW, pow_one, mul_one, hg]
  dsimp only
  have hx : gen ^ c.off = gen ^ (C * (c.off / C)) * gen ^ (c.off % C) := by
    rw [← pow_add]; exact congrArg _ (Nat.div_add_mod c.off C).symm
  rw [← gen_pow_eq_ofK, ← gen_pow_eq_ofK, ← gen_pow_eq_ofK]
  refine congrArg (fun x : E ↦ x.limb 0) ?_
  calc w e * ((List.range (c.off / C + 1)).map fun i ↦ w (g0 + s * i) ^ C).prod * gen ^ c.off
      = w e * ((List.range (c.off / C + 1)).map fun i ↦ w (g0 + s * i) ^ C).prod *
          gen ^ (C * (c.off / C)) * gen ^ (c.off % C) := by rw [hx]; ring
    _ = M2 * gen ^ (C * o) * gen ^ (c.off % C) := by rw [ho]
    _ = _ := by ring

theorem setG_ghost (σ : Val) (gw : List E) (j : ℕ) (hj : j < gw.length) :
    vw (setG σ gw) (CoreMode.GB + j) = gw.getD j 0 := by
  have h := congrArg (·[j]?)
      (ownG_setG (G := ({ ghosts := gw.length } : CoreMode.HSig)) (σ := σ) (gw := gw) rfl)
  simp only [CoreMode.ownG, List.getElem?_map, List.getElem?_range hj, Option.map_some] at h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using h

/-- The frame loops' gap values are values of their bodies, below the ghosts'. -/
private theorem cmGap_lt : ∀ W ∈ listFnsAll, cmGap + cmStride W.cells * 135 < CoreMode.GB :=
  forall_listFnsAll (by decide) (by decide)

/-- The last claims' gap values are values of their bodies, below the ghosts'. -/
private theorem mlGap_lt : ∀ W ∈ listFnsAll, mlGap + mlStride W.cells * 16 < CoreMode.GB :=
  forall_listFnsAll (by decide) (by decide)

/-- **A frame loop's family at an honest instance.** -/
theorem cm_inst {r : Ref} (hr : r.Ok) (hO : ∀ W ∈ listFnsAll, MonoOk W) {I : Inst}
    (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) {f : FnId} {σ : Val} {bufs : List ℕ}
    {kids : List Tree} (ht : I.t = .node f σ bufs kids) {fn : Fn}
    (hf : coreProgram.find? f = some fn) {p : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ}
    (hk : CoreMode.cmK fn = some p) :
    ∃ a, I.hdr.2 = ofK (addressOfIndex a) ∧ a + 5 < maxCells ∧ ∀ x, CoreMode.cmSub fn x = true →
      x.Holds (setG σ [refMem r.img (a + 2), refMem r.img (a + 5), ofK (Parameters.g ^ a)]) := by
  obtain ⟨W, hW, G, rfl, hG⟩ := cmK_spec hk
  rw [Program.id_of_find? hf] at hG
  have hGb : G ≤ 136 := by
    rcases hG with h | h <;> simp only [Prod.mk.injEq, claimBig, claimGroup] at h <;> omega
  obtain ⟨aP, L, hh2, ha5, hm5, hL, hG0, hrd⟩ := cm_reads hW hr (hO W hW) hI ht hf hG
  refine ⟨aP, hh2, ha5, fun x hx ↦ ?_⟩
  set gs := [refMem r.img (aP + 2), refMem r.img (aP + 5), ofK (Parameters.g ^ aP)]
  have hσ' : ∀ k < CoreMode.GB, vw (setG σ gs) k = σ (V.n k) := fun k hk ↦
    setG_eq (show (V.n k).idx < CoreMode.GB from hk)
  have hg0 : vw (setG σ gs) CoreMode.GB = refMem r.img (aP + 2) := setG_ghost σ gs 0 (by simp [gs])
  have hg1 : vw (setG σ gs) (CoreMode.GB + 1) = refMem r.img (aP + 5) :=
      setG_ghost σ gs 1 (by simp [gs])
  have hcap : L < capE := by unfold capE; omega
  have hlim : CoreMode.rep ((idxC (.val (CoreMode.GB + 1))).valW (vw (setG σ gs))) = some L := by
    simp only [idxC, valW_baseC]
    rw [hg1, hm5, gen_pow_eq_ofK]
    exact rep_of hcap
  have hb : ∀ i < G, cmGap + cmStride W.cells * i < CoreMode.GB := fun i hi ↦ by
    have := cmGap_lt W hW
    have := Nat.mul_le_mul_left (cmStride W.cells) (show i ≤ 135 by omega)
    omega
  have hrdw : ∀ jj < G, ∃ o < L, vw (setG σ gs) cmEnt * ((List.range (jj + 1)).map fun i =>
      vw (setG σ gs) (cmGap + cmStride W.cells * i) ^ W.cells).prod * gen ^ (W.cells * jj) =
        refMem r.img (aP + 2) * gen ^ (W.cells * o) := fun jj hjj ↦ by
    obtain ⟨o, ho, he⟩ := hrd jj hjj
    refine ⟨o, ho, ?_⟩
    have hp :
        ((List.range (jj + 1)).map fun i =>
          vw (setG σ gs) (cmGap + cmStride W.cells * i) ^ W.cells) =
        (List.range (jj + 1)).map fun i => σ (.n (cmGap + cmStride W.cells * i)) ^ W.cells :=
      List.map_congr_left fun i hi ↦ by rw [hσ' _ (hb i (by have := List.mem_range.mp hi; omega))]
    rw [hσ' _ (by decide), hp]
    exact he
  match x, hx with
  | .sub c q, hx =>
    simp only [CoreMode.cmSub, hk, Option.any_some, Bool.and_eq_true, Nat.blt_eq,
        decide_eq_true_eq] at hx
    obtain ⟨⟨hjj, rfl⟩, hcb⟩ := hx
    exact gapSub hg0 hlim hrdw hjj hcb
  | .lt a b, hx =>
    simp only [CoreMode.cmSub, hk, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
        decide_eq_true_eq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨o, hoL, -⟩ := hrd 0 hG0
    exact ⟨0, L, rep_const (by unfold capE; omega), hlim, by omega⟩
  | .nz _, hx | .subR _ _, hx | .under _ _, hx | .subP _ _, hx =>
    simp [CoreMode.cmSub] at hx

/-- **The last claims' family at an honest instance.** -/
theorem ml_inst {r : Ref} (hr : r.Ok) (hO : ∀ W ∈ listFnsAll, MonoOk W) {I : Inst}
    (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) {f : FnId} {σ : Val} {bufs : List ℕ}
    {kids : List Tree} (ht : I.t = .node f σ bufs kids) {fn : Fn}
    (hf : coreProgram.find? f = some fn) {p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)}
    (hk : mlK fn = some p) :
    (fn.params.length = 4 ∧ fn.params[3]? =
        some (.n (valf% «child_claim_list_mono_last» "limit_g"))) ∧
      ∃ a, I.hdr.2 = ofK (addressOfIndex a) ∧ a + 5 < maxCells ∧
        refMem r.img (a + 5) = σ (V.n (valf% «child_claim_list_mono_last» "limit_g")) ∧
        ∀ x, mlSub fn x = true → x.Holds (setG σ [refMem r.img (a + 2)]) := by
  obtain ⟨W, hW, k, rfl, hk1, hk17, hkn⟩ := mlK_spec hk
  have hfn : f = W.monoLast.getD k 0 := by rw [hkn, Program.id_of_find? hf]
  subst hfn
  obtain ⟨m, fn', hf', -, -, hlen, hp3⟩ := ml_link W hW k hk1 hk17
  obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
  obtain ⟨aP, L, hh2, ha5, hm5, hlim3, hL, hrd⟩ := ml_read hW hr (hO W hW) hI hk1 hk17 ht
  refine ⟨⟨hlen, hp3⟩, aP, hh2, ha5, by rw [hm5, hlim3], fun x hx ↦ ?_⟩
  set gs := [refMem r.img (aP + 2)]
  have hσ' : ∀ k < CoreMode.GB, vw (setG σ gs) k = σ (V.n k) := fun k hk ↦
    setG_eq (show (V.n k).idx < CoreMode.GB from hk)
  have hg0 : vw (setG σ gs) CoreMode.GB = refMem r.img (aP + 2) := setG_ghost σ gs 0 (by simp [gs])
  have hcap : L < capE := by unfold capE; omega
  have hlim : CoreMode.rep
      ((idxC (.val (valf% «child_claim_list_mono_last» "limit_g"))).valW (vw (setG σ gs))) =
      some L := by
    simp only [idxC, valW_baseC]
    rw [hσ' _ (by decide), hlim3, gen_pow_eq_ofK]
    exact rep_of hcap
  have hb : ∀ i < k, mlGap + mlStride W.cells * i < CoreMode.GB := fun i hi ↦ by
    have := mlGap_lt W hW
    have := Nat.mul_le_mul_left (mlStride W.cells) (show i ≤ 16 by omega)
    omega
  have hrdw : ∀ jj < k, ∃ o < L, vw (setG σ gs) mlEnt * ((List.range (jj + 1)).map fun i =>
      vw (setG σ gs) (mlGap + mlStride W.cells * i) ^ W.cells).prod * gen ^ (W.cells * jj) =
        refMem r.img (aP + 2) * gen ^ (W.cells * o) := fun jj hjj ↦ by
    obtain ⟨o, ho, he⟩ := hrd jj hjj
    refine ⟨o, ho, ?_⟩
    have hp :
        ((List.range (jj + 1)).map fun i =>
          vw (setG σ gs) (mlGap + mlStride W.cells * i) ^ W.cells) =
        (List.range (jj + 1)).map fun i => σ (.n (mlGap + mlStride W.cells * i)) ^ W.cells :=
      List.map_congr_left fun i hi ↦ by rw [hσ' _ (hb i (by have := List.mem_range.mp hi; omega))]
    rw [hσ' _ (by decide), hp]
    exact he
  match x, hx with
  | .sub c q, hx =>
    simp only [mlSub, hk, Option.any_some, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at hx
    obtain ⟨⟨hjj, rfl⟩, hcb⟩ := hx
    exact gapSub hg0 hlim hrdw hjj hcb
  | .lt _ _, hx | .nz _, hx | .subR _ _, hx | .under _ _, hx | .subP _ _, hx => simp [mlSub] at hx

/-- **A frame loop's linked cells** at its frame: the caller's cells `2` and `5` its first two ghost
words, the caller's frame its third. -/
theorem cmGlF {r : Ref} {Cf : CFun} {fp a : ℕ} {σ : Val} {p : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ}
    (hk : CoreMode.cmK Cf.fn = some p)
    (hgl : Cf.gl = CoreMode.loopGl Cf.fn.params.length p.2.2.2.2.2) (hgh : Cf.H.sig.ghosts = 3)
    (hRd : CoreMode.Rd r.img fp 1 = some (ofK (Parameters.g ^ a))) (ha5 : a + 5 < maxCells) :
    GlF r.img Cf.gl fp (Cf.fn.params.map (setG σ [refMem r.img (a + 2), refMem r.img (a + 5),
      ofK (Parameters.g ^ a)]) ++ ownG Cf.H.sig (setG σ [refMem r.img (a + 2), refMem r.img (a + 5),
      ofK (Parameters.g ^ a)])) := by
  obtain ⟨W, -, m, rfl, -⟩ := cmK_spec hk
  dsimp only at hgl
  rw [ownG_setG (by rw [hgh]; rfl), hgl]
  intro d b k hm
  simp only [CoreMode.loopGl, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton,
    Prod.mk.injEq] at hm
  set gs := [refMem r.img (a + 2), refMem r.img (a + 5), ofK (Parameters.g ^ a)]
  have hsl : ∀ j, CoreMode.slotW (Cf.fn.params.map (setG σ gs) ++ gs) (Cf.fn.params.length + j) =
      gs.getD j 0 :=
    fun j ↦ by simp [CoreMode.slotW, List.getD_eq_getElem?_getD, List.getElem?_append_right]
  rcases hm with ⟨j, hj, hjd⟩ | ⟨rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := hjd
    have hj' : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases hj' with rfl | rfl
    · refine ⟨a, hRd, by simp; omega, ?_⟩
      simp only [CoreMode.LinkW, List.getD_cons_zero, show (2 : ℕ) ≠ 0 by omega, ↓reduceIte]
      rw [hsl 0]
      simp [gs]
    · refine ⟨a, hRd, by simp; omega, ?_⟩
      simp only [CoreMode.LinkW, List.getD_cons_succ, List.getD_cons_zero, show (5 : ℕ) ≠
          0 by omega, ↓reduceIte]
      rw [hsl 1]
      simp [gs]
  · refine ⟨a, hRd, by omega, ?_⟩
    simp only [CoreMode.LinkW, ↓reduceIte, List.length_cons, List.length_nil]
    rw [hsl 2]
    simp [gs]

/-- **The last claims' linked cells** at their frame: the caller's cell `2` their ghost word, cell
`5` their parameter `limit_g`. -/
theorem mlGlF {r : Ref} {Cf : CFun} {fp a : ℕ} {σ : Val}
    {p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)}
    (hk : mlK Cf.fn = some p) (hgl : Cf.gl = p.2.2.2.2.2.2) (hgh : Cf.H.sig.ghosts = 1)
    (hpar : Cf.fn.params.length = 4 ∧ Cf.fn.params[3]? =
        some (.n (valf% «child_claim_list_mono_last» "limit_g")))
    (hRd : CoreMode.Rd r.img fp 1 = some (ofK (Parameters.g ^ a))) (h5 : a + 5 < maxCells)
    (hm5 : refMem r.img (a + 5) = σ (V.n (valf% «child_claim_list_mono_last» "limit_g"))) :
    GlF r.img Cf.gl fp (Cf.fn.params.map (setG σ [refMem r.img (a + 2)]) ++
      ownG Cf.H.sig (setG σ [refMem r.img (a + 2)])) := by
  obtain ⟨W, -, k, rfl, -⟩ := mlK_spec hk
  dsimp only [mlLinks] at hgl
  rw [ownG_setG (by rw [hgh]; rfl), hgl]
  obtain ⟨hlen, hp3⟩ := hpar
  intro d b k hm
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨a, hRd, by omega, ?_⟩
    simp [CoreMode.LinkW, CoreMode.slotW, List.getD_eq_getElem?_getD, hlen]
  · refine ⟨a, hRd, h5, ?_⟩
    simp only [CoreMode.LinkW, show (5 : ℕ) ≠ 0 by omega, ↓reduceIte, CoreMode.slotW, pow_zero]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hlen]),
        List.getElem?_map, hp3]
    simp only [Option.map_some, Option.getD_some]
    rw [hm5, setG_eq
        (show (V.n (valf% «child_claim_list_mono_last» "limit_g")).idx < CoreMode.GB by decide)]
    simp

end

end LeanVM.Guest.EndExec
