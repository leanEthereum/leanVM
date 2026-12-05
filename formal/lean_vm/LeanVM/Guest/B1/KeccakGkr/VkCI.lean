/-
  LeanVM.Guest.B1.KeccakGkr.VkCI

  `verify_keccak`'s callees, honestly: the copy loops, the openings' rounds, the twelve layers,
  each complete where `verify_keccak` places it.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCH
public import LeanVM.Guest.B1.KeccakGkr.LayerCPlaced
public import LeanVM.Guest.B1.KeccakGkr.PlainCompleteIn
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.KeccakGkr.CopyLoop
public import LeanVM.Guest.B1.KeccakGkr.RecIn
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_keccak_loop0»
import LeanVM.Guest.Data.ValNames.«verify_keccak_loop1»
import LeanVM.Guest.Data.ValNames.«verify_keccak_loop2»
import LeanVM.Guest.StmtsAppend

/-!
# The callees

For a `VkData` `D` with `D.Ok`, the caller's words `D.lin …` (the stream, the instance and
output coordinates, `z_vals`, the inputs' point, the slices) and the buffers' base `B`:

* `D.kids …`: the eighteen calls in order (`verify_keccak_loop0`, the twelve layers, the committed
  outputs' rounds, `verify_keccak_loop1`, the inputs' rounds, their opening's rounds,
  `verify_keccak_loop2`), each with its arguments, the caller's words it reads and what it returns;
  a layer's next claim's record sits in `verify_keccak`'s claim records, pointing into the layer's
  buffers, and the next layer reads them; `verify_keccak_loop2` copies the last claim's point out of
  the last layer's buffers.
-/

/-!
# The copy loops, completely

A copy loop from `x = 1` to `N = g^m` stores at `dst·g^j` the word at `src·g^j`, `j < m`. With
those words in memory (`hcp`) and both addresses in a region `R` at every counter (`hR`), the loop
runs loading from `R` (`copyLoop_relIn`): per iteration the valuation is written out
(`copyStepσ`), one tree per iteration, the next one its only callee.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.Lift
open LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-- An iteration's statements before its return. -/
def copyPre (name : FnId) : List Stmt := (copyLoopT name).dropLast

theorem copyLoopT_split (name : FnId) : copyLoopT name = copyPre name ⧺ [.ret []] := rfl

theorem copy_straight (name : FnId) : (copyPre name).all Stmt.straight = true := rfl

theorem copy_loads (name : FnId) :
    (copyPre name).filterMap Stmt.loadS = [(.n 4, 0), (.n 6, 0)] := rfl

theorem copy_calls (name : FnId) :
    (copyPre name).filterMap Stmt.callS = [(some (.n 9), name, [.n 11, .n 1, .n 2, .n 3], [])] :=
  rfl

/-- An iteration's valuation at `x`, copying `v`. -/
noncomputable def copyStepσ (x N dst src v : E) : Val :=
  B1.Val.ofArgs [x, N, dst, src, src * x, v, dst * x, word 2 0, x * word 2 0,
    x * word 2 0 + N, word 2 0, x * word 2 0]

/-- **One iteration on its loads' region**, the next one (if any) given. -/
theorem copyLoop_relIn_step {name : FnId} {fn : Fn} (hf : coreProgram.find? name = some fn)
    (hb : fn.body = copyLoopT name) (hpar : fn.params = [.n (val% «verify_keccak_loop0» «verify_keccak_loop1» «verify_keccak_loop2» "xt"), .n (val% «verify_keccak_loop0» «verify_keccak_loop1» «verify_keccak_loop2» "bound"), .n 2, .n 3])
    {rd : Reader} {R : ℕ → Prop} {dst src : E} {m k : ℕ} (hk : k < m)
    (hcp : ∃ v, LoadHolds rd (src * gen ^ k) 0 v ∧ LoadHolds rd (dst * gen ^ k) 0 v)
    (hR : InR R (src * gen ^ k) 0 ∧ InR R (dst * gen ^ k) 0)
    (hnext : k + 1 < m → coreProgram.RelIn rd R name [gen ^ (k + 1), gen ^ m, dst, src] []) :
    coreProgram.RelIn rd R name [gen ^ k, gen ^ m, dst, src] [] := by
  obtain ⟨v, hs, hd⟩ := hcp
  set σ := copyStepσ (gen ^ k) (gen ^ m) dst src v with hσ
  have hw : walk σ fn.body = .ret ((copyPre name).flatMap (slEvs σ)) [] := by
    rw [hb, copyLoopT_split]
    exact walk_straight σ [] _ (copy_straight name)
  have e2 : word 2 0 = gen := word_gen
  refine relIn_of_walk coreProgram_wf hf (by rw [hpar]; rfl) hw rfl
    (fun e he ↦ ?_) (fun A hA ↦ ?_) (fun c hc ht ↦ ?_)
  · simp only [copyPre, copyLoopT, List.dropLast, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, slEvs, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show σ (.n (val% «verify_keccak_loop0» «verify_keccak_loop1» «verify_keccak_loop2» "s0#0")) = σ (.n 3) * σ (.n (val% «verify_keccak_loop0» «verify_keccak_loop1» «verify_keccak_loop2» "xt")); rfl
    · show LoadHolds rd (σ (.n (val% «verify_keccak_loop0» «verify_keccak_loop1» «verify_keccak_loop2» "s0#0"))) 0 (σ (.n (val% «verify_keccak_loop0» «verify_keccak_loop1» «verify_keccak_loop2» "s0#1"))); exact hs
    · show σ (.n (val% «verify_keccak_loop0» «verify_keccak_loop1» «verify_keccak_loop2» "s0#2")) = σ (.n 2) * σ (.n (val% «verify_keccak_loop0» «verify_keccak_loop1» «verify_keccak_loop2» "xt")); rfl
    · show LoadHolds rd (σ (.n (val% «verify_keccak_loop0» «verify_keccak_loop1» «verify_keccak_loop2» "s0#2"))) 0 (σ (.n (val% «verify_keccak_loop0» «verify_keccak_loop1» «verify_keccak_loop2» "s0#1"))); exact hd
    · rfl
    · show σ (.n (val% «verify_keccak_loop0» «verify_keccak_loop1» «verify_keccak_loop2» "s2#1")) = σ (.n (val% «verify_keccak_loop0» «verify_keccak_loop1» «verify_keccak_loop2» "xt")) * σ (.n (val% «verify_keccak_loop0» «verify_keccak_loop1» «verify_keccak_loop2» "s2#0")); rfl
    · show σ (.n (val% «verify_keccak_loop0» «verify_keccak_loop1» «verify_keccak_loop2» "s2#2")) = σ (.n (val% «verify_keccak_loop0» «verify_keccak_loop1» «verify_keccak_loop2» "s2#1")) + σ (.n (val% «verify_keccak_loop0» «verify_keccak_loop1» «verify_keccak_loop2» "bound")); rfl
    · rfl
    · show σ (.n (val% «verify_keccak_loop0» «verify_keccak_loop1» «verify_keccak_loop2» "s2#4")) = σ (.n (val% «verify_keccak_loop0» «verify_keccak_loop1» «verify_keccak_loop2» "xt")) * σ (.n (val% «verify_keccak_loop0» «verify_keccak_loop1» «verify_keccak_loop2» "s2#3")); rfl
    · show IsInK (σ (.n (val% «verify_keccak_loop0» «verify_keccak_loop1» «verify_keccak_loop2» "s2#2")))
      show IsInK (gen ^ k * word 2 0 + gen ^ m)
      rw [e2, ← pow_succ]
      exact isInK_add (gen_pow_isInK _) (gen_pow_isInK _)
    · split <;> trivial
  · rw [loadAddrs_straight σ _ (copy_straight name), copy_loads] at hA
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl
    · exact hR.1
    · exact hR.2
  · rw [(straight_parts σ _ (copy_straight name)).2.2.2, copy_calls] at hc
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hc
    subst hc
    simp only [mkCall, decide_eq_true_eq] at ht
    have hk1 : k + 1 < m := by
      by_contra hge
      apply ht
      show gen ^ k * word 2 0 + gen ^ m = 0
      rw [e2, ← pow_succ, show k + 1 = m by omega]
      exact e_add_eq_zero_iff.mpr rfl
    show coreProgram.RelIn rd R name [gen ^ k * word 2 0, gen ^ m, dst, src] []
    rw [e2, ← pow_succ]
    exact hnext hk1

/-- **A copy loop runs on its loads' region** from `x = 1`, with `N = g^m`. -/
theorem copyLoop_relIn {name : FnId} {fn : Fn} (hf : coreProgram.find? name = some fn)
    (hb : fn.body = copyLoopT name) (hpar : fn.params = [.n (val% «verify_keccak_loop0» «verify_keccak_loop1» «verify_keccak_loop2» "xt"), .n (val% «verify_keccak_loop0» «verify_keccak_loop1» «verify_keccak_loop2» "bound"), .n 2, .n 3])
    {rd : Reader} {R : ℕ → Prop} {dst src : E} {m : ℕ}
    (hcp : ∀ j < m, ∃ v, LoadHolds rd (src * gen ^ j) 0 v ∧ LoadHolds rd (dst * gen ^ j) 0 v)
    (hR : ∀ j < m, InR R (src * gen ^ j) 0 ∧ InR R (dst * gen ^ j) 0) :
    IsInK (1 + gen ^ m) ∧
      (1 + gen ^ m ≠ 0 → coreProgram.RelIn rd R name [1, gen ^ m, dst, src] []) := by
  refine ⟨by rw [← pow_zero gen]; exact isInK_add (gen_pow_isInK _) (gen_pow_isInK _), fun hne ↦ ?_⟩
  have key : ∀ t k, k + 1 + t = m →
      coreProgram.RelIn rd R name [gen ^ k, gen ^ m, dst, src] [] := by
    intro t
    induction t with
    | zero =>
      intro k hk
      exact copyLoop_relIn_step hf hb hpar (by omega) (hcp k (by omega)) (hR k (by omega))
        (fun h ↦ absurd h (by omega))
    | succ t ih =>
      intro k hk
      exact copyLoop_relIn_step hf hb hpar (by omega) (hcp k (by omega)) (hR k (by omega))
        (fun _ ↦ ih (k + 1) (by omega))
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · exact absurd (e_add_eq_zero_iff.mpr (pow_zero gen).symm) hne
  · have := key (m - 1) 0 (by omega)
    rwa [pow_zero] at this

end
end LeanVM.Guest.B1.VerifySub

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.Lift
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public noncomputable section

/-- `verify_keccak`'s loadless callees. -/
def vkKidS : List FnId := [fn_idx% «verify_keccak_loop0», fn_idx% «verify_keccak_loop1»,
    fn_idx% «verify_keccak_loop2», fn_idx% «keccak_plain_rounds__L6_L0»,
  fn_idx% «keccak_plain_rounds__L4_L1»]

theorem vkKidS_pure : coreProgram.PureIn vkKidS := Tables.pureIn_of_pureInB (by decide +kernel)

theorem scalarCells_inj {x z : E} {t : ℕ} (h : Keccak.scalarCells x t = Keccak.scalarCells z t) :
    x = z := by
  simp only [Keccak.scalarCells, Prod.mk.injEq] at h
  exact h.1

namespace VkData

variable (D : VkData)

/-- The caller's words. -/
def lin (curE chiE olE zvE slE tbE : ℕ) : Main.Layout :=
  [(curE, D.xs), (chiE, D.chis), (olE, D.outs), (zvE, D.op), (zvE + qkeccakVarsCap, D.point),
    (slE, D.slices), (tbE, winTabWords)]

/-- The cursor after the layers. -/
def cL (curE : ℕ) : E := ptr (curE + D.lcur 12)

/-- The committed outputs' rounds' arguments and returns. -/
def oArgs (curE zvE tbE : ℕ) : List E :=
  D.L.2.cap ++ [0, 0, D.cL curE, D.committed, ptr zvE * gen ^ D.τ, ptr tbE]
def oRets (curE : ℕ) : List E := D.O.2.2.cap ++ [D.cL curE * gen ^ (2 * 6), D.O.2.1]

/-- The inputs' rounds' arguments and returns. -/
def iArgs (curE zvE tbE : ℕ) : List E :=
  D.O.2.2.cap ++ [(Keccak.scalarCells D.word dsObserve).1, (Keccak.scalarCells D.word dsObserve).2,
    D.cL curE * gen ^ (2 * 6) * gen, D.L.1.value, ptr zvE * gen ^ 39, ptr tbE]
def iRets (curE : ℕ) : List E := D.I.2.2.cap ++ [D.cL curE * gen ^ (2 * 6) * gen * gen ^ (2 * 4), D.I.2.1]

/-- The inputs' opening's rounds' arguments and returns. -/
def sArgs (curE zvE tbE : ℕ) : List E :=
  D.I.2.2.cap ++ [0, 0, D.cL curE * gen ^ (2 * 6) * gen * gen ^ (2 * 4), D.I.2.1,
    ptr zvE * gen ^ 39 * gen ^ D.τ, ptr tbE]
def sRets (curE : ℕ) : List E :=
  D.S.2.2.cap ++ [D.cL curE * gen ^ (2 * 6) * gen * gen ^ (2 * 4) * gen ^ (2 * 6), D.S.2.1]

/-- The rate cells layer `s` starts with: the committed word's for the first. -/
def cells (s : ℕ) : E × E := if s = 0 then Keccak.scalarCells D.committed dsObserve else (0, 0)

/-- The layers' buffers' bases, from the calls' frame pointers. -/
def lsOf (fs : FnId → ℕ) (ps : List ℕ) (k : ℕ) : ℕ := ps.getD (k + 1) 0 + fs (D.lname k)

/-- **Layer `s`'s call.** -/
def layKid (fs : FnId → ℕ) (B curE tbE stE : ℕ) (s : ℕ) : KidG where
  f := D.lname s
  taken := true
  args := fun _ ↦ (D.layer s).cap ++ [(D.cells s).1, (D.cells s).2, ptr (curE + D.lcur s),
    gen ^ (D.layer s).y, gen ^ ((D.layer s).y / 8), gen ^ ((D.layer s).y % 8),
    ptr (B + D.o201 + 22 * s), ptr (B + D.o201 + 22 * (s + 1)), keccakIota D.τ s (D.layer s).c,
    ptr tbE, ptr stE]
  Lin := fun ps ↦ layerLin (D.layer s) (firstOf s) (D.CL B (D.lsOf fs ps.dropLast) s) (curE + D.lcur s)
    (B + D.o201 + 22 * (s + 1)) tbE (ps.getLast?.getD 0 + fs (D.lname s))
  Out := fun ps rets Lout ↦ rets = (D.layer s).rets (firstOf s) (ptr (curE + D.lcur s)) ∧
    Lout = layerBufs (D.layer s) (firstOf s) (ptr (curE + D.lcur s))
      (ps.getLast?.getD 0 + fs (D.lname s))

/-- **The calls.** -/
def kids (fs : FnId → ℕ) (B curE chiE olE zvE slE tbE stE : ℕ) : List KidG :=
  [⟨fn_idx% «verify_keccak_loop0», true, fun _ ↦ [1, gen ^ (D.τ - 4), ptr B, ptr chiE * gen ^ 4],
      fun _ ↦ [(chiE, D.chis), (B, D.c0.point)], fun _ ↦ Returns []⟩] ++
  (List.range 12).map (D.layKid fs B curE tbE stE) ++
  [⟨plainName 0, true, fun _ ↦ D.oArgs curE zvE tbE, fun _ ↦ D.lin curE chiE olE zvE slE tbE,
      fun _ ↦ Returns (D.oRets curE)⟩,
    ⟨fn_idx% «verify_keccak_loop1», true, fun _ ↦ [1, gen ^ (D.τ - 4), ptr zvE * gen ^ 4, ptr B],
      fun _ ↦ [(zvE, D.op), (B, D.c0.point)], fun _ ↦ Returns []⟩,
    ⟨plainName 1, true, fun _ ↦ D.iArgs curE zvE tbE, fun _ ↦ D.lin curE chiE olE zvE slE tbE,
      fun _ ↦ Returns (D.iRets curE)⟩,
    ⟨plainName 0, true, fun _ ↦ D.sArgs curE zvE tbE, fun _ ↦ D.lin curE chiE olE zvE slE tbE,
      fun _ ↦ Returns (D.sRets curE)⟩,
    ⟨fn_idx% «verify_keccak_loop2», true, fun ps ↦ [1, gen ^ (D.τ - 4), ptr zvE * gen ^ 43,
        ptr (D.lsOf fs ps 11)],
      fun ps ↦ [(zvE + qkeccakVarsCap, D.point),
        (D.lsOf fs ps.dropLast 11, (D.layer 11).chs (firstOf 11))], fun _ ↦ Returns []⟩]

variable {D}

theorem inst_length (h : D.Ok) : D.inst.length = D.τ := by
  have := h.2.2.1; simp [inst]; omega

theorem inst_getD (h : D.Ok) {i : ℕ} (hi : i < D.τ) : D.inst.getD i 0 = D.chis.getD i 0 := by
  have := h.2.2.1
  simp [inst, List.getD_eq_getElem?_getD, hi]

theorem O1_length (h : D.Ok) : D.O.1.length = 6 := by
  rw [O, plainRun_length, h.2.2.2.2.2.2.1]

theorem I1_length (h : D.Ok) : D.I.1.length = 4 := by
  rw [I, plainRun_length, h.2.2.2.2.2.2.2.1]

theorem S1_length (h : D.Ok) : D.S.1.length = 6 := by
  rw [S, plainRun_length, h.2.2.2.2.2.2.2.2.1]

theorem L_point (h : D.Ok) : D.L.1.point.length = D.τ - 3 := by
  rw [L_eq h]; exact D.chain_point h le_rfl

theorem op_eq : D.op = D.inst ++ D.O.1 := rfl

theorem op_length (h : D.Ok) : D.op.length = D.τ + 6 := by
  rw [op_eq, List.length_append, inst_length h, O1_length h]

theorem point_length (h : D.Ok) : D.point.length = D.τ + 6 := by
  have := h.1
  simp only [point, List.length_append, I1_length h, List.length_take, L_point h, S1_length h]
  omega

theorem xs_length (h : D.Ok) : D.xs.length = D.lcur 12 + 97 := by
  obtain ⟨-, -, -, -, -, -, hmO, hmI, hmS, hsl, -, -⟩ := id h
  rw [xs_eq h]
  simp only [List.length_append, List.length_singleton, flatMap_pairs_length, hmO, hmI, hmS, hsl,
    flatMap_range_length _ (fun k hk ↦ ltXs_length h hk), lcur]

theorem c0_point_getD (h : D.Ok) {j : ℕ} (hj : j < D.τ - 4) :
    D.c0.point.getD j 0 = D.chis.getD (4 + j) 0 := by
  have hl := inst_length h
  simp only [c0, vkFirst]
  rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem?_getD, List.getElem?_drop,
    ← List.getD_eq_getElem?_getD, inst_getD h (by omega)]

theorem cL_eq (curE : ℕ) : D.cL curE = ptr curE * gen ^ D.lcur 12 := (ptr_mul_gen _ _).symm

end VkData

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **A copy loop, complete**, copying `m` words between two entries of the caller's words. -/
theorem loop_complete {name : FnId} {fn : Fn} (hf : coreProgram.find? name = some fn)
    (hb : fn.body = copyLoopT name) (hpar : fn.params = [.n 0, .n 1, .n 2, .n 3])
    (hS : name ∈ vkKidS) (κ : ℕ) {L : Main.Layout} {m : ℕ} (hm1 : 0 < m) (hm2 : m < ordG)
    {db sb dj sj : ℕ} {dw sw : List E} (hd : (db, dw) ∈ L) (hs : (sb, sw) ∈ L)
    (hdl : dj + m ≤ dw.length) (hsl : sj + m ≤ sw.length)
    (heq : ∀ j < m, dw.getD (dj + j) 0 = sw.getD (sj + j) 0) {dst src : E}
    (hdst : dst = ptr db * gen ^ dj) (hsrc : src = ptr sb * gen ^ sj) :
    CompleteAtD fs cert κ name L [1, gen ^ m, dst, src] (Returns []) := by
  refine completeAtD_of_relIn vkKidS_pure hS fun rd _ hmem ↦ ?_
  have hD := memL_entry hmem hd
  have hS' := memL_entry hmem hs
  subst hdst hsrc
  refine (copyLoop_relIn hf hb hpar (m := m) (fun j hj ↦ ⟨dw.getD (dj + j) 0, ?_, ?_⟩)
    (fun j hj ↦ ⟨?_, ?_⟩)).2 (gen_pow_ne_one hm1 hm2)
  · rw [mul_assoc, ← pow_add, loadHolds_mul_gen_pow, heq j hj, add_zero]
    exact ClaimLay.getD_load hS' (by omega)
  · rw [mul_assoc, ← pow_add, loadHolds_mul_gen_pow, add_zero]
    exact ClaimLay.getD_load hD (by omega)
  · rw [mul_assoc, ← pow_add]; exact inR_entry hs (by omega)
  · rw [mul_assoc, ← pow_add]; exact inR_entry hd (by omega)

namespace VkData

variable {D : VkData}

theorem ptr_mul_gen1 (b : ℕ) : ptr b * gen = ptr (b + 1) := by
  rw [← ptr_mul_gen, pow_one]

theorem L1_point (h : D.Ok) : D.L.1.point = (D.layer 11).chs (firstOf 11) := by
  rw [L_eq h, D.layer_succ h (by norm_num : 11 < 12)]
  rfl

/-- The committed outputs' rounds, honestly. -/
theorem oMeaning (h : D.Ok) {rd : Reader} {curE chiE olE zvE slE tbE : ℕ}
    (hm : MemL rd (D.lin curE chiE olE zvE slE tbE)) :
    MeaningPlainRounds (plainCount 0) 0 rd (D.oArgs curE zvE tbE) (D.oRets curE) := by
  obtain ⟨-, -, hmO, -⟩ := xs_reads h (memL_entry hm (b := curE) (ws := D.xs) (by simp [lin]))
  have hop := memL_entry hm (b := zvE) (ws := D.op) (by simp [lin])
  obtain ⟨a, b, c, d, e, hc⟩ := five_of_length (L_ok h).2
  rw [oArgs, hc]
  simp only [List.cons_append, List.nil_append, MeaningPlainRounds]
  refine ⟨D.mO, h.2.2.2.2.2.2.1, by rw [cL]; exact hmO, fun w _ ↦ ?_⟩
  rw [← hc, O_run h w]
  refine ⟨?_, by simp [oRets, plainCount]⟩
  rw [op_eq] at hop
  have := (readsAt_append.1 hop).2
  rwa [inst_length h] at this

/-- The inputs' rounds, honestly. -/
theorem iMeaning (h : D.Ok) {rd : Reader} {curE chiE olE zvE slE tbE : ℕ}
    (hm : MemL rd (D.lin curE chiE olE zvE slE tbE)) :
    MeaningPlainRounds (plainCount 1) 1 rd (D.iArgs curE zvE tbE) (D.iRets curE) := by
  obtain ⟨-, -, -, -, hmI, -⟩ := xs_reads h (memL_entry hm (b := curE) (ws := D.xs) (by simp [lin]))
  have hpt := memL_entry hm (b := zvE + qkeccakVarsCap) (ws := D.point) (by simp [lin])
  obtain ⟨a, b, c, d, e, hc⟩ := five_of_length (O_ok h).2
  rw [iArgs, hc]
  simp only [List.cons_append, List.nil_append, MeaningPlainRounds]
  refine ⟨D.mI, h.2.2.2.2.2.2.2.1, ?_, fun w hw ↦ ?_⟩
  · rw [cL, ptr_mul_gen, ptr_mul_gen1]; exact hmI
  have hw' : w = D.word := scalarCells_inj ((hw trivial).symm)
  subst hw'
  rw [← hc, I_run h]
  refine ⟨?_, by simp [iRets, plainCount]⟩
  rw [show ptr zvE * gen ^ 39 = ptr (zvE + qkeccakVarsCap) from ptr_mul_gen _ _]
  exact (readsAt_append.1 (readsAt_append.1 hpt).1).1

/-- The inputs' opening's rounds, honestly. -/
theorem sMeaning (h : D.Ok) {rd : Reader} {curE chiE olE zvE slE tbE : ℕ}
    (hm : MemL rd (D.lin curE chiE olE zvE slE tbE)) :
    MeaningPlainRounds (plainCount 0) 0 rd (D.sArgs curE zvE tbE) (D.sRets curE) := by
  obtain ⟨-, -, -, -, -, hmS, -⟩ := xs_reads h (memL_entry hm (b := curE) (ws := D.xs) (by simp [lin]))
  have hpt := memL_entry hm (b := zvE + qkeccakVarsCap) (ws := D.point) (by simp [lin])
  obtain ⟨a, b, c, d, e, hc⟩ := five_of_length (I_ok h).2
  rw [sArgs, hc]
  simp only [List.cons_append, List.nil_append, MeaningPlainRounds]
  refine ⟨D.mS, h.2.2.2.2.2.2.2.2.1, ?_, fun w _ ↦ ?_⟩
  · rw [cL, ptr_mul_gen, ptr_mul_gen1, ptr_mul_gen]; exact hmS
  rw [← hc, S_run h w]
  refine ⟨?_, by simp [sRets, plainCount]⟩
  have := (readsAt_append.1 hpt).2
  have hτ := h.1
  rw [List.length_append, I1_length h, List.length_take, L_point h,
    show min (D.τ - 4) (D.τ - 3) = D.τ - 4 by omega, ptr_mul_gen,
    show zvE + qkeccakVarsCap + (4 + (D.τ - 4)) = zvE + 39 + D.τ by simp; omega] at this
  rwa [ptr_mul_gen, ptr_mul_gen]

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

end VkData

end
end LeanVM.Guest.B1.VerifySub
