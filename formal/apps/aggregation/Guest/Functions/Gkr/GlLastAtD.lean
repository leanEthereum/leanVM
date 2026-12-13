/-
  Guest.Functions.Gkr.GlLastAtD

  `gkr_last_layers__L{r}_L{o}` complete and placed with demands: the last `r` radix-four layers.
-/

module

public import Guest.Functions.Gkr.GlsAtD
public import Guest.Functions.Gkr.GlsWords
import Guest.Functions.Common.Find
import Guest.Memory.GuestWf

/-!
# The last layers, placed

`gkr_last_layers__L{r}_L{o}` at `n_four = g^n`, `x_j = g^(4n)` calls the layers `4n .. 4n + r - 1`
(`gkKids`) one after the other and returns `0`. It loads nothing and keeps no run: its valuation is
its arguments, the chain's `g` and `x_j·g^p` (`gllσ`), and its results and demands are its
layers' (`GOut`).

* `gll_completeAtDem`: complete with the layers' demands, within its frame and the layers' words
  (`glHBs`).
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common.Parameters
open Common

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- `gkr_last_layers__L{r}_L{o}`'s honest valuation: its arguments, the chain's `g` and
`x_j·g^p`, its returned `0`. -/
def gllσ (args : List E) (X : E) (r : ℕ) : Val := fun v =>
  if v.idx < 9 then args.getD v.idx 0
  else if v.idx = 9 + 2 * (r - 1) then 0
  else if (v.idx - 9) % 2 = 0 then gen else X * gen ^ ((v.idx - 9) / 2 + 1)

/-- The last layers' kernel facts: not a loop, no load, no frame run, no branch. -/
noncomputable def gllChk (r o : ℕ) : Bool :=
  (coreProgram[glcLastIdx r o]?.any fun fn => !fn.loop && fn.id == glcLastN r o) &&
    (glcLastBody r o).dropLast.all noLoadIte &&
    ((glcLastBody r o).dropLast.filterMap Main.Stmt.addrS).isEmpty &&
    ((glcLastBody r o).dropLast.filterMap Stmt.loadS).isEmpty

theorem gll_chk : ∀ o < 2, ∀ r < 4, gllChk r o = true := by decide +kernel

theorem gkKids_rets {S : KeccakState} {xs : List E} {o : ℕ} (ho : o < 2) (eL eR eP ec et0 : ℕ)
    (gmu tabs stream : E) :
    ∀ (r j0 : ℕ) (pre : List ℕ) (po : List (List E × Main.Layout)) (pd : List Main.Layout) (fps : List ℕ)
      (outs : List (List E × Main.Layout)) (dems : List Main.Layout),
      OutsOk (atAllO pre po pd (gkKids S xs o eL eR eP ec et0 gmu tabs stream j0 r) fps outs dems) outs →
      fps.length = r → dems.length = r → ∀ x ∈ outs, x.1 = []
  | 0, _, _, _, _, _, outs, _, h, _, _ => by
    cases outs with
    | nil => simp
    | cons _ _ => simp [gkKids, atAllO, OutsOk] at h
  | r + 1, j0, pre, po, pd, p :: fps, o1 :: outs, d :: dems, h, h1, h3 => by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (gOut_one ho (h.1 rfl)).1
    · exact gkKids_rets ho eL eR eP ec et0 gmu tabs stream r (j0 + 1) _ _ _ fps outs dems h.2
        (by simpa using h1) (by simpa using h3) x hx
  | _ + 1, _, _, _, _, [], _, _, _, h1, _ => by simp at h1
  | _ + 1, _, _, _, _, _ :: _, [], _, _, _, _ => by simp
  | _ + 1, _, _, _, _, _ :: _, _ :: _, [], _, _, h3 => by simp at h3

/-- **`gkr_last_layers__L{r}_L{o}` is complete, placed, with its layers' demands**: at
`n_four = g^n`, `x_j = g^(4n)`, the layers `4n .. 4n + r - 1` on an accepting run of
`gkrPhase depth`, the first's sponge's run at `et`, it returns `0`, its layout and demand the
layers' (`GOut`). -/
theorem gll_completeAtDem (hfit : Lift.RunsFit fs cert)
    (hinj : ∀ f fn, coreProgram.find? f = some fn → ∀ p r rs p' r' rs', Atom.frameAddr p (r :: rs) ∈ Lift.blockAtoms fn.body → Atom.frameAddr p' (r' :: rs') ∈ Lift.blockAtoms fn.body → ∀ (k : ℕ) (hk : k < (r :: rs).length) (k' : ℕ) (hk' : k' < (r' :: rs').length), cert f r + k = cert f r' + k' → (r :: rs)[k] = (r' :: rs')[k'])
    (κ : ℕ) {depth : ℕ} (hd : depth ≤ 32)
    {S : KeccakState} {xs : List E} {rr : E × List E × List E} {sF : Fs}
    (hrun : RunsTo (gkrPhase depth) ⟨S, []⟩ xs rr sF) {r n : ℕ} (hr : r < 4)
    (hJ : 4 * n + r ≤ (depth - 1) / 2) (eL eR eP ec et : ℕ) (gmu tabs stream : E) :
    CompleteAtDem fs cert κ (glcLastN r (depth % 2))
      (fun _ => gkLinR S xs (depth % 2) eL eP ec et (4 * n) r)
      [ofK (addressOfIndex eL), ofK (addressOfIndex eR), ofK (addressOfIndex eP), gen ^ n, gen ^ (4 * n),
        gen ^ (2 - depth % 2), gmu, tabs, stream]
      (fun _ rets Lout Ldem => rets = [0] ∧ GOut S xs (depth % 2) (4 * n) r eL eR ec Lout Ldem)
      (fun _ _ => True) (fs (glcLastN r (depth % 2)) + (glHBs fs (depth % 2) (4 * n) r).sum) := by
  set o := depth % 2 with hodef
  have ho : o < 2 := Nat.mod_lt _ (by omega)
  obtain ⟨fn, hf, hps, hbody⟩ := glcFnCheck_sound ((glc_layers_check o ho).2.2 r hr)
  have hc := (gl_last_chk o ho).1 r hr
  simp only [glLastChk, Bool.and_eq_true] at hc
  obtain ⟨hsplit, hfl, hal, hcs, -⟩ := gwChk_sound hc.1
  have hnd := hc.2
  have hk := gll_chk o ho r hr
  simp only [gllChk, Bool.and_eq_true, List.isEmpty_iff] at hk
  obtain ⟨⟨⟨hloop, hnl⟩, hadd⟩, hlds⟩ := hk
  have hl : coreProgram.loop (glcLastN r o) = false := by
    cases hj : coreProgram[glcLastIdx r o]? with
    | none => rw [hj] at hloop; simp at hloop
    | some fn' =>
      rw [hj] at hloop
      simp only [Option.any_some, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at hloop
      rw [Program.loop_of_find? (coreProgram_find?_at hj hloop.2), hloop.1]
  set X : E := gen ^ (4 * n) with hX
  set args : List E := [ofK (addressOfIndex eL), ofK (addressOfIndex eR), ofK (addressOfIndex eP), gen ^ n,
    X, gen ^ (2 - o), gmu, tabs, stream] with hargs
  set σ := gllσ args X r with hσdef
  have hpar : fn.params.map σ = args := by rw [hps]; rfl
  have hval : ∀ i < 9, σ (.n i) = args.getD i 0 := fun i hi => by simp [hσdef, gllσ, hi]
  have hfin : σ (.n (9 + 2 * (r - 1))) = 0 := by simp [hσdef, gllσ]
  have hch : ∀ p, 1 ≤ p → p < r → σ (.n (9 + 2 * p - 2)) = gen ∧ σ (.n (9 + 2 * p - 1)) = X * gen ^ p := by
    intro p h1 h2
    refine ⟨?_, ?_⟩
    · simp only [hσdef, gllσ]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    · simp only [hσdef, gllσ]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      congr 2
      omega
  have hcalls : flatCalls (glcLastBody r o).dropLast σ = (List.range r).map fun p =>
      (⟨glLayerName p o, [.n 0, .n 1, .n 2, .n 3] ++
        [.n (glcXj 4 9 p), .n 5, .n 6, .n 7, .n 8], [], true⟩ : Call) := by
    rw [flatCalls, gw_callSF hnd, hcs, glcCalls, List.map_map]
    rfl
  have hholds : ∀ rd, Stmt.HoldsList (fun _ _ _ => True) rd σ (glcLastBody r o) False (fun rs => rs = [0]) := by
    intro rd
    unfold glcLastBody
    rw [holdsList_append]
    refine holds_glcChain (r := r) (C := fun _ _ _ => True) (hX := hval 4 (by omega)) hch
      (fun _ _ => trivial) ?_
    simp [Stmt.HoldsList, Stmt.Holds, Atom.Holds, hfin, word_zero]
  have hxj : ∀ p < r, σ (.n (glcXj 4 9 p)) = gen ^ (4 * n + p) := by
    intro p hp
    unfold glcXj
    split
    · rename_i h0; subst h0; rw [hval 4 (by omega)]; rfl
    · rw [(hch p (by omega) hp).2, hX, ← pow_add]
  refine (completeAt_flatDemO (fs := fs) (cert := cert) hf hl κ (fun _ => gkLinR S xs o eL eP ec et (4 * n) r)
    args (pre := (glcLastBody r o).dropLast) (vs := [.n (9 + 2 * (r - 1))]) (by rw [hbody]; exact hsplit) hfl hnl
    [] (fun _ _ => []) (fun _ _ => []) (fun _ _ => by simp [Within]) (fun _ _ => disj_nil)
    (fun _ => gkKids S xs o eL eR eP ec et gmu tabs stream (4 * n) r) (glHBs fs o (4 * n) r)
    (glHBs fs o (4 * n) r).sum (fun _ _ => True)
    (fun _ => gkKids_dem hfit hinj κ hd hrun eL eR eP ec et gmu tabs stream r (4 * n) hJ)
    (fun _ => le_of_eq (kidsOBound_gkKids eL eR eP ec et gmu tabs stream o r (4 * n)))
    (fun _ _ _ _ => []) (fun _ _ _ _ => .nil) (fun _ _ _ _ => [0]) (fun _ _ _ dems => dems.flatten)
    (fun _ rets Lout Ldem => rets = [0] ∧ GOut S xs o (4 * n) r eL eR ec Lout Ldem) (fun _ _ _ _ => True)
    ?_).mono (fun _ _ _ => trivial) (by simp)
  intro fp fps outs dems hl1 hl2 hl3 _ hok _
  rw [length_gkKids] at hl1 hl2 hl3
  obtain ⟨hG, hM, hR⟩ := gkKids_run ho eL eR eP ec et gmu tabs stream r (4 * n) [] [] [] fps outs dems
    hl1 hl2 hl3 hok
  refine ⟨⟨rfl, by simpa using hG⟩, fun rd _ _ _ hLin hDem hTO => ⟨fun q hq => ?_, hR _ _ fun i hi => ?_, σ, hpar,
    gw_dispOk hnd, by rw [hbody]; exact hholds rd, by rw [hal]; rfl, by rw [hal]; rfl,
    by rw [hadd]; simp, fun i hi => by obtain ⟨_, hq, _⟩ := hi; simp at hq, ?_, by rw [hlds]; simp, trivial⟩⟩
  · rcases List.mem_append.mp (hM q hq) with h | h
    · rcases List.mem_append.mp h with h | h
      · exact hLin q h
      · exact hDem q h
    · exact hTO q h
  · rw [regionL_append_eq] at hi
    exact Or.inl (hi.elim Or.inl fun h => Or.inr (Or.inl h))
  · rw [hcalls]
    refine gkKids_calls eL eR eP ec et gmu tabs stream r (4 * n) _ [] [] [] fps outs dems hl1 hl2 hl3
      (gkKids_rets ho eL eR eP ec et gmu tabs stream r (4 * n) [] [] [] fps outs dems hok hl1 hl3) fun p hp => ?_
    refine ⟨by rw [show (4 * n + p) % 4 = p by omega], rfl, rfl, ?_⟩
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, hxj p hp,
      hval 0 (by omega), hval 1 (by omega), hval 2 (by omega), hval 3 (by omega), hval 5 (by omega),
      hval 6 (by omega), hval 7 (by omega), hval 8 (by omega), show (4 * n + p) / 4 = n by omega]
    rfl

end
end LeanVM.Guest.Functions.Tables
