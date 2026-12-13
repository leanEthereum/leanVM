/-
  Guest.Functions.Gkr.GlsLoopAtD

  `gkr_layers__L{o}_loop0` complete and placed with demands: iteration `c` calls the radix-four
  layers `4c .. 4c + 3`.
-/

module

public import Guest.Functions.Gkr.GlLastAtD
import Guest.Functions.Common.Find
import Guest.Value.Bits
import Guest.Value.FieldBits

/-!
# The radix-four layers' loop, placed

Iteration `c` of `gkr_layers__L{o}_loop0` (`x_m = g^c`, the end `g^n`) calls the layers
`4c .. 4c + 3` (`gkKids`), then itself at `g^(c+1)` while `c + 1 < n`. It loads nothing and keeps
no run: its valuation is `glslσ`, its results and demands its layers' and the rest's (`GOut`).

* `glsl_LR`: the iterations from `c` on (`loop_stepDemO`), by induction on their number, within
  their frames and `glLW` words;
* `glsl_completeAtDem`: the loop entered at `1` below `g^n`.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common.Parameters
open Common

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- The loop's statements before its recursive call. -/
def glslPre (o : ℕ) : List Stmt :=
  [.atom (.mul (.n 9) (.n 0) (.n 0)), .atom (.mul (.n 10) (.n 9) (.n 9))] ++
    glcChain o [.n 2, .n 3, .n 4, .n 0] 10 11 4 ++
    [.atom (.const (.n 17) (word 2 0)), .atom (.mul (.n 18) (.n 0) (.n 17)), .atom (.add (.n 19) (.n 18) (.n 1)),
      .atom (.const (.n 20) (word 2 0)), .atom (.mul (.n 21) (.n 0) (.n 20))]

/-- The loop's recursive call. -/
def glslArgs : List V := [.n 21, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6, .n 7, .n 8]

theorem glsl_body (o : ℕ) : glcLsLBody o = glslPre o ++ [.callIf (.n 19) (glcLsLN o) glslArgs, .ret []] := by
  simp [glcLsLBody, glslPre, glslArgs]

/-- The loop's kernel facts: a loop, its statements flat, loading nothing, keeping no run, its
calls the four layers'. -/
noncomputable def glslLChk (o : ℕ) : Bool :=
  (coreProgram[glcLsLIdx o]?.any fun fn => fn.loop && fn.id == glcLsLN o) &&
    (glslPre o).all Stmt.flat && (glslPre o).all noLoadIte && (glslPre o).all gwNoDisp &&
    ((glslPre o).filterMap Main.Stmt.allocSz).isEmpty && ((glslPre o).filterMap Main.Stmt.addrS).isEmpty &&
    ((glslPre o).filterMap Stmt.loadS).isEmpty &&
    decide ((glslPre o).filterMap Main.Stmt.callS = glcCalls o [.n 2, .n 3, .n 4, .n 0] 10 11 4)

theorem glsl_chk : ∀ o < 2, glslLChk o = true := by decide +kernel

/-- Iteration `c`'s arguments. -/
noncomputable def glslA (o c n eL eR eP : ℕ) (gmu tabs stream : E) : List E :=
  [gen ^ c, gen ^ n, ofK (addressOfIndex eL), ofK (addressOfIndex eR), ofK (addressOfIndex eP),
    gen ^ (2 - o), gmu, tabs, stream]

/-- Iteration `c`'s honest valuation. -/
def glslσ (args : List E) (c n : ℕ) : Val := fun v =>
  if v.idx < 9 then args.getD v.idx 0
  else if v.idx = 9 then gen ^ (2 * c)
  else if v.idx = 10 then gen ^ (4 * c)
  else if v.idx < 17 then (if (v.idx - 11) % 2 = 0 then gen else gen ^ (4 * c) * gen ^ ((v.idx - 11) / 2 + 1))
  else if v.idx = 17 then gen
  else if v.idx = 18 then gen ^ (c + 1)
  else if v.idx = 19 then gen ^ (c + 1) + gen ^ n
  else if v.idx = 20 then gen
  else if v.idx = 21 then gen ^ (c + 1)
  else 0

theorem gen_pow_add_ne_zero {a b : ℕ} (ha : a < 2 ^ 64 - 1) (hb : b < 2 ^ 64 - 1) :
    gen ^ a + gen ^ b ≠ 0 ↔ a ≠ b := by
  rw [Ne, e_add_eq_zero_iff]
  exact ⟨fun h e => h (e ▸ rfl), fun h e => h (gen_pow_inj ha hb e)⟩

/-- The iterations' frames: `k` of them, the run's phantom frame. -/
def glLF (fs : FnId → ℕ) (o k : ℕ) : ℕ := k * fs (glcLsLN o) + fs (tailKey (glcLsLN o))

/-- **Iteration `c` on the rest**: `k + 1` iterations from `c`, the rest complete when entered. -/
theorem glsl_step (hfit : Lift.RunsFit fs cert)
    (hinj : ∀ f fn, coreProgram.find? f = some fn → ∀ p r rs p' r' rs', Atom.frameAddr p (r :: rs) ∈ Lift.blockAtoms fn.body → Atom.frameAddr p' (r' :: rs') ∈ Lift.blockAtoms fn.body → ∀ (k : ℕ) (hk : k < (r :: rs).length) (k' : ℕ) (hk' : k' < (r' :: rs').length), cert f r + k = cert f r' + k' → (r :: rs)[k] = (r' :: rs')[k'])
    (κ : ℕ) {depth : ℕ} (hd : depth ≤ 32)
    {S : KeccakState} {xs : List E} {rr : E × List E × List E} {sF : Fs}
    (hrun : RunsTo (gkrPhase depth) ⟨S, []⟩ xs rr sF) {n : ℕ} (hJ : 4 * n ≤ (depth - 1) / 2)
    (eL eR eP ec : ℕ) (gmu tabs stream : E) (k c et : ℕ) (hck : c + (k + 1) = n)
    (htail : 0 < k → ∀ et', CompleteAtLRDem fs cert κ (glcLsLN (depth % 2))
      (fun _ => gkLinR S xs (depth % 2) eL eP ec et' (4 * (c + 1)) (4 * k))
      (glslA (depth % 2) (c + 1) n eL eR eP gmu tabs stream)
      (fun _ rets Lout Ldem => rets = [] ∧ GOut S xs (depth % 2) (4 * (c + 1)) (4 * k) eL eR ec Lout Ldem)
      (fun _ _ => True) (glLF fs (depth % 2) k) (· ≤ glLW fs (depth % 2) (c + 1) k)) :
    CompleteAtLRDem fs cert κ (glcLsLN (depth % 2)) (fun _ => gkLinR S xs (depth % 2) eL eP ec et (4 * c) (4 * (k + 1)))
      (glslA (depth % 2) c n eL eR eP gmu tabs stream)
      (fun _ rets Lout Ldem => rets = [] ∧ GOut S xs (depth % 2) (4 * c) (4 * (k + 1)) eL eR ec Lout Ldem)
      (fun _ _ => True) (glLF fs (depth % 2) (k + 1)) (· ≤ glLW fs (depth % 2) c (k + 1)) := by
  set o := depth % 2 with hodef
  have ho : o < 2 := Nat.mod_lt _ (by omega)
  obtain ⟨fn, hf, hps, hbody⟩ := glcFnCheck_sound ((glc_layers_check o ho).2.1)
  have hk := glsl_chk o ho
  simp only [glslLChk, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨hloop, hfl⟩, hnl⟩, hnd⟩, hal⟩, hadd⟩, hlds⟩, hcs⟩ := hk
  have hl : coreProgram.loop (glcLsLN o) = true := by
    cases hj : coreProgram[glcLsLIdx o]? with
    | none => rw [hj] at hloop; simp at hloop
    | some fn' =>
      rw [hj] at hloop
      simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq] at hloop
      rw [Program.loop_of_find? (coreProgram_find?_at hj hloop.2), hloop.1]
  set args := glslA o c n eL eR eP gmu tabs stream with hargs
  set σ := glslσ args c n with hσdef
  set tk := decide (0 < k) with htk
  have hBeq : (fs (glcLsLN o) + if tk then glLF fs o k else fs (tailKey (glcLsLN o))) = glLF fs o (k + 1) := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp [htk, glLF]
    · simp only [htk, h0, decide_true, ↓reduceIte, glLF]; rw [Nat.succ_mul]; omega
  have hL := loop_stepDemO (fs := fs) (cert := cert) hf hl κ
    (fun _ => gkLinR S xs o eL eP ec et (4 * c) (4 * (k + 1))) args (pre := glslPre o) (c0 := .n 19)
    (args' := glslArgs) (vs := []) (by rw [hbody, glsl_body]) hfl hnl (fun _ _ => []) (fun _ _ => [])
    (fun _ _ => by simp [Within]) (fun _ _ => disj_nil)
    (fun _ => gkKids S xs o eL eR eP ec et gmu tabs stream (4 * c) 4) (glHBs fs o (4 * c) 4)
    (glHBs fs o (4 * c) 4).sum (fun _ _ => True)
    (fun _ => gkKids_dem hfit hinj κ hd hrun eL eR eP ec et gmu tabs stream 4 (4 * c) (by omega))
    (fun _ => le_of_eq (kidsOBound_gkKids eL eR eP ec et gmu tabs stream o 4 (4 * c))) tk
    (fun _ _ _ _ => glslA o (c + 1) n eL eR eP gmu tabs stream)
    (fun _ _ outs _ _ => gkLinR S xs o eL eP ec (prevT et outs) (4 * (c + 1)) (4 * k))
    (fun _ rets Lout Ldem => rets = [] ∧ GOut S xs o (4 * (c + 1)) (4 * k) eL eR ec Lout Ldem)
    (fun _ _ _ _ h => h.1) (glLF fs o k) (· ≤ glLW fs o (c + 1) k)
    (fun h _ _ outs _ => htail (by simpa [htk] using h) _) (· ≤ glLW fs o c (k + 1))
    (fun x h1 h2 y hy => by
      show _ ≤ fs (glcLsLN o) + (glHBs fs o (4 * c) 4).sum + glLW fs o (c + 1) k
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; have := h2 (by simp [htk]); simp only [glLW] at this ⊢; omega
      · have := h1 (by simp [htk, h0]); omega)
    (fun _ _ _ _ _ => []) (fun _ _ _ dems rest => dems.flatten ++ if tk then rest.2 else [])
    (fun _ rets Lout Ldem => rets = [] ∧ GOut S xs o (4 * c) (4 * (k + 1)) eL eR ec Lout Ldem)
    (fun _ _ _ _ => True) ?_
  · rw [hBeq] at hL
    exact hL.mono (fun _ _ _ => trivial) fun _ h => h
  -- the valuation
  have hval : ∀ i < 9, σ (.n i) = args.getD i 0 := fun i hi => by simp [hσdef, glslσ, hi]
  have s9 : σ (.n 9) = gen ^ (2 * c) := by simp [hσdef, glslσ]
  have s10 : σ (.n 10) = gen ^ (4 * c) := by simp [hσdef, glslσ]
  have sch : ∀ i, 11 ≤ i → i < 17 → σ (.n i) =
      if (i - 11) % 2 = 0 then gen else gen ^ (4 * c) * gen ^ ((i - 11) / 2 + 1) := fun i h1 h2 => by
    simp only [hσdef, glslσ]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have s17 : σ (.n 17) = gen := by simp [hσdef, glslσ]
  have s18 : σ (.n 18) = gen ^ (c + 1) := by simp [hσdef, glslσ]
  have s19 : σ (.n 19) = gen ^ (c + 1) + gen ^ n := by simp [hσdef, glslσ]
  have s20 : σ (.n 20) = gen := by simp [hσdef, glslσ]
  have s21 : σ (.n 21) = gen ^ (c + 1) := by simp [hσdef, glslσ]
  have s0 : σ (.n 0) = gen ^ c := hval 0 (by omega)
  have s1 : σ (.n 1) = gen ^ n := hval 1 (by omega)
  have hch : ∀ p, 1 ≤ p → p < 4 → σ (.n (11 + 2 * p - 2)) = gen ∧
      σ (.n (11 + 2 * p - 1)) = gen ^ (4 * c) * gen ^ p := fun p h1 h2 => by
    rw [sch _ (by omega) (by omega), sch _ (by omega) (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega)]
    exact ⟨rfl, by congr 2; omega⟩
  have hxj : ∀ p < 4, σ (.n (glcXj 10 11 p)) = gen ^ (4 * c + p) := by
    intro p hp
    unfold glcXj
    split
    · rename_i h0; subst h0; exact s10
    · rw [(hch p (by omega) hp).2, ← pow_add]
  have hpar : fn.params.map σ = args := by rw [hps]; rfl
  have hholds : ∀ rd, Stmt.HoldsList (fun _ _ _ => True) rd σ fn.body False (fun r => r = []) := by
    intro rd
    rw [hbody, glsl_body, glslPre, List.append_assoc, List.append_assoc, holdsList_append, holdsList_append]
    simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds]
    refine ⟨by rw [s9, s0, ← pow_add]; congr 1; omega, by rw [s10, s9, ← pow_add]; congr 1; omega,
      holds_glcChain (C := fun _ _ _ => True) (r := 4) s10 hch (fun _ _ => trivial) ?_⟩
    simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.cons_append, List.nil_append, List.map_nil]
    have hK : IsInK (σ (.n 19)) := by rw [s19]; exact isInK_add (gen_pow_isInK _) (gen_pow_isInK _)
    refine ⟨by rw [s17, word_gen], by rw [s18, s0, s17, pow_succ], by rw [s19, s18, s1],
      by rw [s20, word_gen], by rw [s21, s0, s20, pow_succ], hK, fun _ => trivial, ?_⟩
    simp
  have hcalls : flatCalls (glslPre o) σ = (List.range 4).map fun p =>
      (⟨glLayerName p o, [.n 2, .n 3, .n 4, .n 0] ++ [.n (glcXj 10 11 p), .n 5, .n 6, .n 7, .n 8], [], true⟩ :
        Call) := by
    rw [flatCalls, gw_callSF hnd, hcs, glcCalls, List.map_map]
    rfl
  have hc19 : σ (.n 19) ≠ 0 ↔ tk = true := by
    rw [s19, gen_pow_add_ne_zero (by omega) (by omega), htk, decide_eq_true_iff]
    omega
  intro fp fps outs dems rest hl1 hl2 hl3 hok _ hrest
  rw [length_gkKids] at hl1 hl2 hl3
  obtain ⟨hG, hM, hR⟩ := gkKids_run ho eL eR eP ec et gmu tabs stream 4 (4 * c) [] [] [] fps outs dems
    hl1 hl2 hl3 hok
  obtain ⟨hTO1, hSlot⟩ := gkKids_last ho eL eR eP ec et gmu tabs stream et 3 (4 * c) [] [] [] fps outs dems
    hok hl1 hl2 hl3
  set TO := takenOuts (atAllO [] [] [] (gkKids S xs o eL eR eP ec et gmu tabs stream (4 * c) 4) fps outs dems) outs
    with hTO
  have hLsplit : gkLinR S xs o eL eP ec et (4 * c) (4 * (k + 1)) =
      gkLinR S xs o eL eP ec et (4 * c) 4 ++ gkLinS S xs o eL eP ec (4 * c + 4) (4 * k) := by
    rw [show 4 * (k + 1) = 3 + 1 + 4 * k by omega, gkLinR_add]
  -- the rest's words: the last layer's slot and run, the later layers' rows and words
  have hLT : 0 < k → ∀ q ∈ gkLinR S xs o eL eP ec (prevT et outs) (4 * (c + 1)) (4 * k),
      q ∈ gkLinR S xs o eL eP ec et (4 * c) (4 * (k + 1)) ∨ q ∈ dems.flatten ∨ q ∈ TO := by
    intro hk0 q hq
    rw [show 4 * k = 0 + 1 + (4 * k - 1) by omega, gkLinR_add, gkLinR, gkLinS, List.append_nil,
      gkLin_split] at hq
    rw [hLsplit, show 4 * k = 4 * k - 1 + 1 by omega, gkLinS]
    have e1 : 4 * c + 3 + 1 = 4 * (c + 1) := by omega
    have e2 : gkNext S xs o (4 * c + 3) = (gkSl S xs o (4 * (c + 1) + 1 - o)).1.state := by
      rw [gkNext, show 4 * c + 3 + 2 - o = 4 * (c + 1) + 1 - o by omega]
    rw [e1] at hSlot
    rw [e2] at hTO1
    simp only [List.mem_cons, List.mem_append] at hq ⊢
    rw [show 4 * c + 4 = 4 * (c + 1) by omega, show 4 * (c + 1) + (0 + 1) = 4 * (c + 1) + 1 by omega]
    rcases hq with ((rfl | rfl | hq) | hq)
    · exact Or.inr (Or.inl hSlot)
    · exact Or.inr (Or.inr hTO1)
    · exact Or.inl (Or.inr (Or.inl hq))
    · exact Or.inl (Or.inr (Or.inr hq))
  refine ⟨⟨rfl, ?_⟩, fun rd _ _ hLin hDem hto hR1 => ⟨fun q hq => ?_, fun htk' => ?_, ?_, fun htk' i hi => ?_,
    σ, hpar, gw_dispOk hnd, hholds rd, hal, fun q hq => by rw [hadd] at hq; simp at hq,
    fun i hi => by obtain ⟨_, hq, _⟩ := hi; simp at hq, ?_, hc19, by simp [glslArgs, s21, s1, hval, glslA, hargs],
    fun q hq => by rw [hlds] at hq; simp at hq, trivial⟩⟩
  · -- the results
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      simpa [htk] using hG
    · obtain ⟨r, -, hGr⟩ := hrest (by simp [htk, h0])
      simp only [htk, h0, decide_true, ↓reduceIte, List.nil_append]
      rw [show 4 * (k + 1) = 4 + 4 * k by omega]
      exact gOut_append hG (by rw [show 4 * c + 4 = 4 * (c + 1) by omega]; exact hGr)
  · -- the layers' words
    rcases List.mem_append.mp (hM q hq) with h | h
    · rcases List.mem_append.mp h with h | h
      · exact hLin q (by rw [hLsplit]; exact List.mem_append_left _ h)
      · exact hDem q (List.mem_append_left _ h)
    · exact hto q h
  · -- the rest's words
    have hk0 : 0 < k := by simpa [htk] using htk'
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · rcases hLT hk0 q hq with h | h | h
      · exact hLin q h
      · exact hDem q (List.mem_append_left _ h)
      · exact hto q h
    · exact hDem q (List.mem_append_right _ (by simp only [htk', ↓reduceIte]; exact hq))
  · -- the layers' regions
    refine hR _ _ fun i hi => Or.inl ?_
    rw [regionL_append_eq] at hi
    rcases hi with hi | hi
    · exact Or.inl (regionL_sub (fun q hq => by rw [hLsplit]; exact List.mem_append_left _ hq) hi)
    · exact Or.inr (Or.inl (regionL_sub (fun q hq => List.mem_append_left _ hq) hi))
  · -- the rest's regions
    have hk0 : 0 < k := by simpa [htk] using htk'
    rw [regionL_append_eq] at hi
    rcases hi with ⟨q, hq, hqi⟩ | hi
    · rcases hLT hk0 q hq with h | h | h
      · exact Or.inl ⟨q, h, hqi⟩
      · exact Or.inr (Or.inl ⟨q, List.mem_append_left _ h, hqi⟩)
      · exact Or.inr (Or.inr (Or.inr (regionL_takenOuts ⟨q, h, hqi⟩)))
    · exact Or.inr (Or.inl (regionL_sub (fun q hq => List.mem_append_right _
        (by simp only [htk', ↓reduceIte]; exact hq)) hi))
  · -- the calls
    rw [hcalls]
    refine gkKids_calls eL eR eP ec et gmu tabs stream 4 (4 * c) _ [] [] [] fps outs dems hl1 hl2 hl3
      (gkKids_rets ho eL eR eP ec et gmu tabs stream 4 (4 * c) [] [] [] fps outs dems hok hl1 hl3) fun p hp => ?_
    refine ⟨by rw [show (4 * c + p) % 4 = p by omega], rfl, rfl, ?_⟩
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, hxj p hp,
      hval 2 (by omega), hval 3 (by omega), hval 4 (by omega), s0, hval 5 (by omega),
      hval 6 (by omega), hval 7 (by omega), hval 8 (by omega), show (4 * c + p) / 4 = c by omega]
    rfl

/-- **The iterations from `c` on, `k + 1` of them, complete with their layers' demands**: from
the sponge's run at `et`, nothing returned, their layout and demand their layers' (`GOut`). -/
theorem glsl_LR (hfit : Lift.RunsFit fs cert)
    (hinj : ∀ f fn, coreProgram.find? f = some fn → ∀ p r rs p' r' rs', Atom.frameAddr p (r :: rs) ∈ Lift.blockAtoms fn.body → Atom.frameAddr p' (r' :: rs') ∈ Lift.blockAtoms fn.body → ∀ (k : ℕ) (hk : k < (r :: rs).length) (k' : ℕ) (hk' : k' < (r' :: rs').length), cert f r + k = cert f r' + k' → (r :: rs)[k] = (r' :: rs')[k'])
    (κ : ℕ) {depth : ℕ} (hd : depth ≤ 32)
    {S : KeccakState} {xs : List E} {rr : E × List E × List E} {sF : Fs}
    (hrun : RunsTo (gkrPhase depth) ⟨S, []⟩ xs rr sF) {n : ℕ} (hJ : 4 * n ≤ (depth - 1) / 2)
    (eL eR eP ec : ℕ) (gmu tabs stream : E) :
    ∀ k c et, c + (k + 1) = n →
      CompleteAtLRDem fs cert κ (glcLsLN (depth % 2)) (fun _ => gkLinR S xs (depth % 2) eL eP ec et (4 * c) (4 * (k + 1)))
        (glslA (depth % 2) c n eL eR eP gmu tabs stream)
        (fun _ rets Lout Ldem => rets = [] ∧ GOut S xs (depth % 2) (4 * c) (4 * (k + 1)) eL eR ec Lout Ldem)
        (fun _ _ => True) (glLF fs (depth % 2) (k + 1)) (· ≤ glLW fs (depth % 2) c (k + 1)) := by
  intro k
  induction k with
  | zero =>
    exact fun c et hck => glsl_step hfit hinj κ hd hrun hJ eL eR eP ec gmu tabs stream 0 c et hck
      (fun h => absurd h (Nat.lt_irrefl 0))
  | succ k ih =>
    exact fun c et hck => glsl_step hfit hinj κ hd hrun hJ eL eR eP ec gmu tabs stream (k + 1) c et hck
      (fun _ et' => ih (c + 1) et' (by omega))

end
end LeanVM.Guest.Functions.Tables
