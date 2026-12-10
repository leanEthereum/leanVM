/-
  LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.ResMG

  `child_claim_list_mono`'s first frame's table reads in range at its honest instances (`CoreMode.mgFam`).
-/

module

public import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.Fam
public import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.ResM
public import LeanVM.Guest.CoreMode.Fam.PathDefs
public import LeanVM.Guest.CoreMode.Fam.FamDefs
public import LeanVM.Guest.EndExecCoreFn
public import LeanVM.Guest.B1.Digest.Interface
import LeanVM.Guest.CoreMode.Fam.Path
import LeanVM.Guest.CoreMode.Fam.ResA
import LeanVM.Guest.CoreMode.Fam.ResF
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Guest.EndExecW
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Guest.B1.Digest.MonoLoop
import LeanVM.Guest.ValRef
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Data.ValNames.child_claim_list_mono
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits

/-!
# The first frame's table reads

A first frame walks `G` hinted gaps from `region` (`mgFrameB`): each gap an address, the coverage slot `region·Π gaps`
times `g^G` stored in the chain's record `1`. The replay (`mono_inst`) puts that slot at `region·g^O`, `O ≤ e(limit_g)`,
so the gaps' exponents sum to `O - G`, and claim `jj`'s table offset `Σ_{i ≤ jj} e(gap_i) + jj` lies below `O`
(`mgFrame_lt`). `mgFam_inst`: the family `mgFam` at every honest instance.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- The value `d = c·g` among the atoms. -/
def mgMulOf (as : List Atom) (c g : V) : Option V :=
  as.findSome? fun
    | .mul d a b => if a = c ∧ b = g then some d else none
    | _ => none

/-- **A product's chain among the atoms**: from `c`, each of `gs` multiplied in (`mgMulOf`), the last value. -/
def mgMulChain (as : List Atom) : V → List V → Option V
  | c, [] => some c
  | c, g :: gs => (mgMulOf as c g).bind fun d ↦ mgMulChain as d gs

/-- A `DEREF` through `p` at offset `0` among the atoms, a load or a touch. -/
def mgLdOf (as : List Atom) (p : V) : Bool := as.any fun
  | .load _ p' 0 => decide (p' = p)
  | .touch _ p' => decide (p' = p)
  | _ => false

/-- A walk's gaps, the values `gap + S·i`, `i < G`. -/
def mgGaps (gap S G : ℕ) : List V := (List.range G).map fun i ↦ V.n (gap + S * i)

/-- **A first frame's walk among the atoms**: each gap dereferenced, the slot `reg·Π gaps` times the constant `cG`
stored in the chain's record `1` at its cell `KECCAK_STATE`. -/
def mgFrameB (as : List Atom) (reg chain gap S G : ℕ) (cG : E) : Bool :=
  (mgGaps gap S G).all (mgLdOf as) && match mgMulChain as (V.n reg) (mgGaps gap S G) with
    | some d => as.any fun
        | .mul p d' k => decide (d' = d) && decide (Res.constOf as k = some cG) && as.any fun
            | .load p' c o => decide (p' = p) && decide (c = V.n chain) &&
                Nat.beq o (B1.Digest.monoRec + B1.Digest.keccakState)
            | _ => false
        | _ => false
    | none => false

/-- `c = x + 1` among the atoms. -/
def addOne (as : List Atom) (c x : ℕ) : Bool := as.any fun
  | .add c' x' k => decide (c' = V.n c) && decide (x' = V.n x) && decide (Res.constOf as k = some 1)
  | _ => false

end

end LeanVM.Guest.CoreMode

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.CoreMode (CRes CCond LtF rep_of capE idxC vw condPath mgMulOf mgMulChain mgLdOf mgGaps mgFrameB addOne
  mgIdx mgWalks mgOff)
open LeanVM.Protocol.Verifier (gen)

public section

variable {rd : Reader} {σ : Val} {as : List Atom}

theorem mulOf_sound (hall : ∀ a ∈ as, a.Holds rd σ) {c g d : V} (h : mgMulOf as c g = some d) :
    σ d = σ c * σ g := by
  unfold mgMulOf at h
  obtain ⟨a, ha, hf⟩ := List.exists_of_findSome?_eq_some h
  cases a with
  | mul d' a' b' =>
    simp only at hf
    split at hf
    · rename_i hab
      obtain ⟨rfl, rfl⟩ := hab
      simp only [Option.some.injEq] at hf
      subst hf
      exact hall _ ha
    · cases hf
  | _ => simp at hf

theorem mulChain_sound (hall : ∀ a ∈ as, a.Holds rd σ) :
    ∀ {c : V} {gs : List V} {d : V}, mgMulChain as c gs = some d → σ d = σ c * (gs.map σ).prod
  | c, [], d, h => by
    simp only [mgMulChain, Option.some.injEq] at h
    subst h
    simp
  | c, g :: gs, d, h => by
    cases hm : mgMulOf as c g with
    | none => simp [mgMulChain, hm] at h
    | some d' =>
      simp only [mgMulChain, hm, Option.bind] at h
      rw [mulChain_sound hall h, mulOf_sound hall hm, List.map_cons, List.prod_cons, mul_assoc]

theorem mgProdW_gaps (w : ℕ → E) (gap S : ℕ) :
    ∀ l : List ℕ, CoreMode.prodW w (l.map fun i ↦ (gap + S * i, 1)) = (l.map fun i ↦ w (gap + S * i)).prod
  | [] => rfl
  | i :: l => by simp [CoreMode.prodW, mgProdW_gaps w gap S l]

/-- **A first frame's table offsets lie below the bound**: with its walk among atoms that hold (`mgFrameB`), the slot
it stores at `region·g^O`, `O ≤ L`, `limit = g^L`, claim `jj < G`'s offset is below `e(limit)`. -/
theorem mgFrame_lt (hm : B1.Digest.MemOk rd) (hall : ∀ a ∈ as, a.Holds rd σ) {reg chain gap S G : ℕ} {cG : E}
    (hcG : cG = gen ^ G) (hb : mgFrameB as reg chain gap S G cG = true) (hG : G < 2 ^ 20) {O L lim : ℕ}
    (hOL : O ≤ L) (hL : L < 2 ^ 33)
    (hrec : LoadHolds rd (σ (V.n chain)) (B1.Digest.monoRec + B1.Digest.keccakState) (σ (V.n reg) * gen ^ O))
    (hreg : σ (V.n reg) ≠ 0) (hlim : σ (V.n lim) = gen ^ L) :
    ∀ jj < G, LtF (vw σ) (idxC (mgIdx gap S jj)) (idxC (.val lim)) := by
  simp only [mgFrameB, mgGaps, Bool.and_eq_true, List.all_eq_true] at hb
  obtain ⟨hld, hch⟩ := hb
  -- the gaps' exponents
  have hex : ∀ i, ∃ x, i < G → x < 2 ^ 32 ∧ σ (V.n (gap + S * i)) = gen ^ x := fun i ↦ by
    by_cases hi : i < G
    · have hl := hld _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      simp only [mgLdOf, List.any_eq_true] at hl
      obtain ⟨a, ha, hla⟩ := hl
      cases a with
      | load d p off =>
        cases off with
        | zero =>
          simp only [decide_eq_true_eq] at hla
          subst hla
          obtain ⟨x, hx, he⟩ := B1.Digest.load_gpow hm (hall _ ha)
          exact ⟨x, fun _ ↦ ⟨hx, he⟩⟩
        | succ => simp at hla
      | touch t p =>
        simp only [decide_eq_true_eq] at hla
        subst hla
        obtain ⟨x, hx, he⟩ := B1.Digest.load_gpow hm (hall _ ha)
        exact ⟨x, fun _ ↦ ⟨hx, he⟩⟩
      | _ => simp at hla
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose e he using hex
  -- prefix products
  have hpre : ∀ n ≤ G, ((List.range n).map fun i ↦ σ (V.n (gap + S * i))).prod = gen ^ ((List.range n).map e).sum ∧
      ((List.range n).map e).sum ≤ n * 2 ^ 32 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨hx, hσ⟩ := he n (by omega)
      rw [List.range_succ, List.map_append, List.map_append, List.prod_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.sum_cons, List.sum_nil,
        add_zero]
      exact ⟨by rw [h1, hσ, ← pow_add], by rw [Nat.succ_mul]; omega⟩
  have hsucc : ∀ n, ((List.range (n + 1)).map e).sum = ((List.range n).map e).sum + e n := fun n ↦ by
    simp [List.range_succ]
  have hmono : ∀ n m, n ≤ m → ((List.range n).map e).sum ≤ ((List.range m).map e).sum := fun n m h ↦ by
    induction m, h using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => rw [hsucc]; omega
  -- the stored slot
  split at hch
  · rename_i d hd
    simp only [List.any_eq_true] at hch
    obtain ⟨a, ha, hma⟩ := hch
    cases a with
    | mul p d' k =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hma
      obtain ⟨⟨hdd, hk⟩, b, hb, hbm⟩ := hma
      cases b with
      | load p' c o =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at hbm
        obtain ⟨⟨hpp, hc⟩, ho⟩ := hbm
        have hσk : σ k = cG := hall _ (constOf_sound hk)
        have hmul : σ p = σ d' * σ k := hall _ ha
        have hld' : LoadHolds rd (σ c) o (σ p') := hall _ hb
        rw [hpp, hc, ho] at hld'
        have hd' := mulChain_sound hall hd
        rw [List.map_map] at hd'
        obtain ⟨hP, hPle⟩ := hpre G le_rfl
        have hcomp : (σ ∘ fun i ↦ V.n (gap + S * i)) = fun i ↦ σ (V.n (gap + S * i)) := rfl
        rw [hcomp, hP] at hd'
        have heq := B1.loadHolds_unique hld' hrec
        rw [hmul, hdd, hd', hσk, hcG, mul_assoc, ← pow_add] at heq
        have hO := Value.gen_pow_inj (by omega) (by omega) (mul_left_cancel₀ hreg heq)
        intro jj hjj
        obtain ⟨hPj, -⟩ := hpre (jj + 1) (by omega)
        have hle := hmono (jj + 1) G (by omega)
        have hlt : ((List.range (jj + 1)).map e).sum + jj < L := by omega
        have hcap : (2 : ℕ) ^ 33 < capE := by unfold capE; norm_num
        have hval : (idxC (mgIdx gap S jj)).valW (vw σ) =
            ofK (addressOfIndex (((List.range (jj + 1)).map e).sum + jj)) := by
          cases jj with
          | zero =>
            obtain ⟨-, h0⟩ := he 0 hjj
            simp only [mul_zero, add_zero] at h0
            change (CoreMode.baseC gap).valW (vw σ) = _
            rw [CoreMode.valW_baseC, show vw σ gap = σ (V.n gap) from rfl, h0, Value.gen_pow_eq_ofK]
            simp
          | succ j =>
            change (⟨(List.range (j + 1 + 1)).map fun i ↦ (gap + S * i, 1), j + 1⟩ : CoreMode.CCell).valW (vw σ) = _
            simp only [CoreMode.CCell.valW]
            rw [mgProdW_gaps]
            simp only [vw]
            rw [hPj, Value.gen_pow_eq_ofK, ← ofK_mul]
            congr 1
            simp only [addressOfIndex, ← pow_add]
        refine ⟨((List.range (jj + 1)).map e).sum + jj, L, ?_, ?_, hlt⟩
        · rw [hval]; exact rep_of (by omega)
        · simp only [idxC, CoreMode.valW_baseC, vw, hlim, Value.gen_pow_eq_ofK]
          exact rep_of (by omega)
      | _ => simp at hbm
    | _ => simp at hma
  · cases hch

/-- `c = x + 1` among atoms that hold, `c ≠ 0`: `x ≠ 1`. -/
theorem addOne_ne (hall : ∀ a ∈ as, a.Holds rd σ) {c x : ℕ} (h : addOne as c x = true) (hc : σ (V.n c) ≠ 0) :
    σ (V.n x) ≠ 1 := by
  simp only [addOne, List.any_eq_true] at h
  obtain ⟨a, ha, hm⟩ := h
  cases a with
  | add c' x' k =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨rfl, rfl⟩, hk⟩ := hm
    have hσk : σ k = 1 := hall _ (constOf_sound hk)
    have hadd : σ (V.n c) = σ (V.n x) + σ k := hall _ ha
    intro h1
    rw [hσk, h1] at hadd
    exact hc (by rw [hadd]; exact Value.e_add_eq_zero_iff.mpr rfl)
  | _ => simp at hm

/-- **Its first frame's walks in its body**: on each walk's branch, its walk among the atoms (`mgFrameB`, its step
constant `g^G`) and its branch's condition `c = x + 1`, `x` one of its counts. -/
theorem mgWalks_body : ∀ w ∈ mgWalks, ∃ q c x cG, condPath w.1 = some q ∧ CCond.nonzero c ∈ w.1 ∧
    (x = val% «child_claim_list_mono» "bigs" ∨ x = val% «child_claim_list_mono» "groups") ∧ cG = gen ^ w.2.1 ∧
    mgFrameB (Res.pathAtoms (fn% «child_claim_list_mono»).body q) (val% «child_claim_list_mono» "region")
      (val% «child_claim_list_mono» "chain") w.2.2.1 w.2.2.2 w.2.1 cG = true ∧
    addOne (Res.pathAtoms (fn% «child_claim_list_mono»).body q) c x = true := by
  simp only [mgWalks, List.mem_cons, List.not_mem_nil, or_false]
  rintro w (rfl | rfl)
  · exact ⟨_, val% «child_claim_list_mono» "s4#1", val% «child_claim_list_mono» "bigs", B1.Digest.cBig, rfl,
      by simp, Or.inl rfl, B1.Digest.cBig_eq, by decide +kernel, by decide +kernel⟩
  · exact ⟨_, val% «child_claim_list_mono» "s4.e.s0#1", val% «child_claim_list_mono» "groups", B1.Digest.cGroup,
      rfl, by simp, Or.inr rfl, B1.Digest.cGroup_eq, by decide +kernel, by decide +kernel⟩

/-- **`child_claim_list_mono`'s family holds** at an honest instance (`mgFam`): where a first frame's walk's conditions
hold, its offset `jj` below its claims is below `e(limit_g)` (`mgFrame_lt`, the replay's record `1`). -/
theorem mgFam_inst (hO : MonoOk) {r : Ref} (hr : r.Ok) {I : Inst}
    (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) {f : FnId} {σ : Val} {bufs : List ℕ}
    {kids : List Tree} (ht : I.t = .node f σ bufs kids) {fn : Fn} (hf : coreProgram.find? f = some fn) :
    ∀ x : CRes, CoreMode.mgFam fn x = true → x.Holds σ
  | .under cs (.lt a (.val L')), h => by
    intro hcs
    simp only [CoreMode.mgFam, Bool.and_eq_true, beq_iff_eq, Nat.beq_eq, List.any_eq_true,
      List.all_eq_true, decide_eq_true_eq, Nat.blt_eq] at h
    obtain ⟨⟨hid, rfl⟩, w, hw, ⟨hwc, hoff⟩, ha⟩ := h
    have hfm : f = fn_idx% «child_claim_list_mono» := by rw [← Program.id_of_find? hf, hid]
    subst hfm
    obtain rfl : fn = fn% «child_claim_list_mono» :=
      Option.some.inj (hf.symm.trans (coreProgram_find?_at (j := idx% «child_claim_list_mono») rfl))
    obtain ⟨q, c, x, cG, hq, hc, hx, hcG, hfb, hadd⟩ := mgWalks_body w hw
    have hcw : ∀ c' ∈ w.1, c'.Holds σ := fun c' hc' ↦ hcs c' (List.contains_iff_mem.mp (hwc c' hc'))
    -- the walk's branch: its atoms hold
    obtain ⟨args, rets, hv⟩ := inst_valid' hr hI ht
    obtain ⟨fn', hf', -, es, vs, hwk, -, hes, -⟩ := hv
    obtain rfl := Option.some.inj (hf.symm.trans hf')
    have hns : walk σ (fn% «child_claim_list_mono»).body ≠ .stuck := by rw [hwk]; simp
    have hall : ∀ a ∈ Res.pathAtoms (fn% «child_claim_list_mono»).body q, a.Holds r.img.read σ := fun a ha ↦ by
      have := Res.pathAtoms_evs _ _ hns (CoreMode.condPath_taken hq hcw) a ha
      rw [hwk] at this
      exact hes _ this
    have hx1 : σ (V.n x) ≠ 1 := addOne_ne hall hadd (hcw _ hc)
    -- the replay: record `1`
    obtain ⟨ch, aa, bb, L, hch, hA, hB, hL, hlim, hrec, hreg⟩ := mono_inst hO hr hI ht
    have hne : σ (.n (val% «child_claim_list_mono» "bigs")) ≠ 1 ∨ σ (.n (val% «child_claim_list_mono» "groups")) ≠ 1 := by
      rcases hx with rfl | rfl
      · exact .inl hx1
      · exact .inr hx1
    have h1 : 1 ≤ aa + bb := by
      rcases hne with h | h
      · have : aa ≠ 0 := by rintro rfl; exact h (by rw [hA, pow_zero])
        omega
      · have : bb ≠ 0 := by rintro rfl; exact h (by rw [hB, pow_zero])
        omega
    obtain ⟨O, hOL, hR, -⟩ := hrec 1 le_rfl h1
    rw [B1.Digest.monoRecAt, pow_one, B1.loadHolds_mul_gen_pow, ← hch] at hR
    have hreg0 := hreg (hne.elim (fun h ↦ Or.inl h) fun h ↦ Or.inr (Or.inl h))
    have hG : w.2.1 < 2 ^ 20 := by
      simp only [mgWalks, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> decide
    have := mgFrame_lt (rd := r.img.read) (ref_memOk hr) hall hcG hfb hG hOL hL hR hreg0 hlim (mgOff a) hoff
    rw [← ha] at this
    exact this
  | .under _ (.lt _ (.num _)), h | .under _ (.lt _ (.mono _)), h | .under _ (.nz _), h | .under _ (.sub _ _), h
  | .under _ (.subR _ _), h | .under _ (.under _ _), h | .under _ (.subP _ _), h | .lt _ _, h | .nz _, h
  | .sub _ _, h | .subR _ _, h | .subP _ _, h => by simp [CoreMode.mgFam] at h

end

end LeanVM.Guest.EndExec
