/-
  LeanVM.Compiler.Sound.Nodes

  The words of a placed call, loop step and dispatch, and what they give.
-/

module

public import LeanVM.Compiler.Sound.Means

/-!
# Placed calls

What the instructions around a call say of the callee's frame, and what a placed call gives with the callee's contract:
`call_node`, a `match` of calls `dispatch_node`, both through the frame their `callStores` write (`callStores_frame`,
`stored_callee`), and a loop helper's closing call `loopNext_node`.
-/

namespace LeanVM.Compiler

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core

@[expose] public section

section

variable {κ : ℕ} {Γ : Site κ} {fp : K}

/-! ## What the instructions of a frame's plumbing say -/

theorem holds_deref_read {p off o : ℕ} (h : Holds Γ.L fp (Γ.R (.deref p off o))) :
    Γ.L.read ((wd Γ.L fp p).limb 0 * addressOfIndex off) = Γ.L.read (fp * addressOfIndex o) := by
  obtain ⟨pw, v, hp, _, ho, hr⟩ := h
  rw [wd_of_read hp, ho]
  exact hr

/-- A `DEREF` of a cell whose word is known: the word it points at. -/
theorem holds_deref_word {p off o : ℕ} {w : E} (h : Holds Γ.L fp (Γ.R (.deref p off o)))
    (ho : wd Γ.L fp o = w) : Γ.L.read ((wd Γ.L fp p).limb 0 * addressOfIndex off) = some w :=
  ho ▸ (holds_deref h).2

/-- **The callee's frame holds its own frame pointer**, by the caller's store of the cell `nfp` of that
pointer through itself. -/
theorem holds_deref_self {nfp off : ℕ} (h : Holds Γ.L fp (Γ.R (.deref nfp off nfp))) :
    wd Γ.L ((wd Γ.L fp nfp).limb 0) off = ofK ((wd Γ.L fp nfp).limb 0) := by
  obtain ⟨hK, hr⟩ := holds_deref h
  rw [wd, hr, ← eq_ofK_limb hK]
  rfl

/-- A copy into the next frame: the cell there holds what this frame's cell does. -/
theorem holds_mulNext {a one c : ℕ} (h : Holds Γ.L fp (Γ.R (.mulNextFrame a one c)))
    (hone : wd Γ.L fp one = 1) :
    Γ.L.read (fp * addressOfIndex Γ.frame * addressOfIndex c) =
      Γ.L.read (fp * addressOfIndex a) := by
  obtain ⟨va, vb, ha, hb, hc⟩ := h
  have hb1 : vb = 1 := by rw [← wd_of_read hb]; exact hone
  rw [hb1, mul_one] at hc
  rw [ha, ← hc, mul_assoc, addressOfIndex, addressOfIndex, addressOfIndex, ← pow_add]

/-- A `SET` into the next frame: the cell there holds the word of the limbs. -/
theorem holds_setNext {c c0 c1 c2 : ℕ} (h : Holds Γ.L fp (Γ.R (.setNextFrame c c0 c1 c2))) :
    Γ.L.read (fp * addressOfIndex Γ.frame * addressOfIndex c) = some (Core.word c0 c1 c2) := by
  have h' : Γ.L.read (fp * addressOfIndex (Γ.frame + c)) = some (Core.word c0 c1 c2) := h
  rw [mul_assoc, addressOfIndex, addressOfIndex, ← pow_add]
  exact h'

/-- An argument of a loop helper's closing call (`nextArg`): the next frame's cell holds what this
frame's argument cell does, where the limbs a `SET` writes are that cell's word. -/
theorem holds_nextArg {a k one : ℕ} {consts : List (ℕ × ℕ × ℕ × ℕ)}
    (h : Holds Γ.L fp (Γ.R (nextArg one consts (a, k)))) (hone : wd Γ.L fp one = 1)
    (hc : ∀ x ∈ consts, x.1 = k → wd Γ.L fp a = Core.word x.2.1 x.2.2.1 x.2.2.2) :
    wd Γ.L (fp * addressOfIndex Γ.frame) (argBase + k) = wd Γ.L fp a := by
  unfold nextArg at h
  dsimp only at h
  cases hl : consts.lookup k with
  | some p =>
      obtain ⟨c0, c1, c2⟩ := p
      rw [hl] at h
      rw [hc (k, c0, c1, c2) (mem_of_lookup hl) rfl, wd, holds_setNext h]
      rfl
  | none =>
      rw [hl] at h
      rw [wd, wd]
      exact congrArg (fun o => Option.getD o 0) (holds_mulNext h hone)

theorem holds_set_entry {o : ℕ} {f : FnId} (hpow : Γ.l.PowOk) (hlt : Γ.ent f < 2 ^ 128)
    (h : Holds Γ.L fp (Γ.R (.set o (.entry f)))) :
    wd Γ.L fp o = ofK (addressOfIndex (Γ.ent f)) :=
  (wd_of_read h).trans (Γ.l.immediateWord_pow hpow hlt)

theorem holds_set_frame {o : ℕ} (hpow : Γ.l.PowOk) (hlt : Γ.frame < 2 ^ 128)
    (h : Holds Γ.L fp (Γ.R (.set o .frameSize))) :
    wd Γ.L fp o = ofK (addressOfIndex Γ.frame) :=
  (wd_of_read h).trans (Γ.l.immediateWord_pow hpow hlt)

/-- A table read at the selector `j`: the cell holds slot `first + j`. -/
theorem holds_slot {x first dst j : ℕ} (h : Holds Γ.L fp (Γ.R (.slot x first dst)))
    (hx : wd Γ.L fp x = ofK (addressOfIndex j)) :
    Γ.L.read (addressOfIndex (Γ.l.tablesBase + (first + j))) = some (wd Γ.L fp dst) := by
  have hread := (holds_deref (Γ := Γ) (p := x) (off := Γ.l.tablesBase + first) (o := dst) h).2
  have e : (ofK (addressOfIndex j)).limb 0 * addressOfIndex (Γ.l.tablesBase + first) =
      addressOfIndex (Γ.l.tablesBase + (first + j)) := by
    simp only [limb_ofK, Fin.val_zero, ↓reduceIte, addressOfIndex, ← pow_add]
    congr 1
    omega
  rwa [hx, e] at hread

/-- A jump, in the words of its cells. -/
theorem jumpAt_wd {oc od of : ℕ} {fall : Prop} {taken : E → E → Prop}
    (h : JumpAt Γ fp oc od of fall taken) :
    IsInK (wd Γ.L fp oc) ∧ IsInK (wd Γ.L fp of) ∧ (wd Γ.L fp oc = 0 → fall) ∧
      (wd Γ.L fp oc ≠ 0 → taken (wd Γ.L fp od) (wd Γ.L fp of)) := by
  obtain ⟨c, d, f, hc, hd, hf, hcK, _, hfK, h0, h1⟩ := h
  rw [wd_of_read hc, wd_of_read hd, wd_of_read hf]
  exact ⟨hcK, hfK, h0, h1⟩

/-- **The words a run of instructions writes into a frame**: from cell `o` of the frame at `fp'`, those of the cells of
`l`, each element's instruction giving its own. -/
theorem frameWords_of_seg {fp' : K} {o : ℕ} {l : List Cell} {f : Cell × ℕ → LOp} (h : SegHolds Γ fp (l.zipIdx.map f))
    (hf : ∀ k (hk : k < l.length), Holds Γ.L fp (Γ.R (f (l[k], k))) → wd Γ.L fp' (o + k) = wd Γ.L fp l[k]) :
    frameWords Γ.L fp' o l.length = l.map (wd Γ.L fp) := by
  refine List.ext_getElem (by simp [frameWords]) fun k _ hk => ?_
  rw [List.length_map] at hk
  simp only [frameWords, List.getElem_map, List.getElem_range]
  exact hf k hk (h _ (List.mem_map.mpr ⟨_, List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hk), rfl⟩))

/-- The words `DEREF`s of the cells of `l` through `p` put from cell `o` of the frame `p` points at: the caller's
stores of a call's arguments, and its reads of the returned words. -/
theorem frameWords_of_derefs {p o : ℕ} {l : List Cell}
    (h : SegHolds Γ fp (l.zipIdx.map fun (a, k) => LOp.deref p (o + k) a)) :
    frameWords Γ.L ((wd Γ.L fp p).limb 0) o l.length = l.map (wd Γ.L fp) :=
  frameWords_of_seg h fun _ _ hd => by
    rw [wd, wd]
    exact congrArg (fun o => Option.getD o 0) (holds_deref_read hd)

/-! ## Entering a callee -/

section

variable {ctx : Ctx} {C : CallRel} {U : FnId → List E → Prop} {slots : Array KVal} {B : ℕ}

/-- **A frame holding the argument words, its own frame pointer, the callee's entry and the return
registers**: the callee's contract gives its relation on those words and the continuation. -/
theorem enter_callee (env : PlaceEnv Γ fp ctx C U slots B) {f : FnId} {n r : ℕ}
    (hcal : isCallee ctx.sigs n r f = true) {fp' : K} {argsW : List E}
    (hargs : frameWords Γ.L fp' argBase n = argsW) (hself : wd Γ.L fp' selfFp = ofK fp')
    (hU : U f argsW) {ret : Option (Registers K)} {k : Prop} {d fw : E}
    (hd : d = ofK (addressOfIndex (Γ.ent f))) (hfw : fw.limb 0 = fp')
    (hret : retRegs Γ.L fp' = ret) (hcs : CallSem Γ f ret k d fw) :
    C f argsW (frameWords Γ.L fp' (argBase + n) r) ∧ k := by
  subst hfw hargs
  obtain ⟨hpost, hk⟩ := hcs hd (env.pre f n r _ hcal hself hU) hret
  exact ⟨env.post f n r _ hcal hpost, hk⟩

/-- **The frame a caller stores** (`callStores`), at the frame pointer of the cell `nfp`: it holds the words of the
argument cells, its own frame pointer, and as return registers the address the cell `back` holds and the caller's frame
pointer. -/
theorem callStores_frame {nfp back : Cell} {args : List Cell} {a : K} (h : SegHolds Γ fp (callStores nfp back args))
    (hself : wd Γ.L fp selfFp = ofK fp) (hback : wd Γ.L fp back = ofK a) :
    frameWords Γ.L ((wd Γ.L fp nfp).limb 0) argBase args.length = args.map (wd Γ.L fp) ∧
      wd Γ.L ((wd Γ.L fp nfp).limb 0) selfFp = ofK ((wd Γ.L fp nfp).limb 0) ∧
      retRegs Γ.L ((wd Γ.L fp nfp).limb 0) = some ⟨a, fp⟩ := by
  simp only [SegHolds, callStores, List.forall_mem_append, List.forall_mem_cons] at h
  obtain ⟨hargs, hown, h1, h0, -⟩ := h
  exact ⟨frameWords_of_derefs hargs, holds_deref_self hown,
    retRegs_of_ofK (holds_deref_word h0 hback) (holds_deref_word h1 hself)⟩

/-- **A jump into a callee whose frame the caller stored**, the cell `back` holding the address of instruction `q`: the
callee's relation holds on the argument words and the words read back after its return to `q`, and the code goes on. -/
theorem stored_callee (env : PlaceEnv Γ fp ctx C U slots B) {f : FnId} {nfp back : Cell} {args rets : List Cell}
    (hcal : isCallee ctx.sigs args.length rets.length f = true) (hst : SegHolds Γ fp (callStores nfp back args))
    (hself : wd Γ.L fp selfFp = ofK fp) {q : ℕ} (hback : wd Γ.L fp back = Γ.tgt q)
    (hU : U f (args.map (wd Γ.L fp))) {N : Prop} {d : E} (hd : d = ofK (addressOfIndex (Γ.ent f)))
    (hcs : CallSem Γ f (some ⟨addressOfIndex (Γ.pc0 + q), fp⟩) (SegHolds Γ fp (callRets nfp args.length rets) ∧ N) d
      (wd Γ.L fp nfp)) :
    C f (args.map (wd Γ.L fp)) (rets.map (wd Γ.L fp)) ∧ N := by
  obtain ⟨hargs, hown, hret⟩ := callStores_frame hst hself hback
  obtain ⟨hC, hrets, hN⟩ := enter_callee env hcal hargs hown hU hd rfl hret hcs
  rw [frameWords_of_derefs hrets] at hC
  exact ⟨hC, hN⟩

/-- **A call**: its condition is in `K`; at zero the code goes on, and at a nonzero condition, the callee's
precondition `U` holding of the argument words, the callee's relation holds on the argument and return words and the
code goes on after the returned words are read. -/
theorem call_node (env : PlaceEnv Γ fp ctx C U slots B) {hints : List LHint} {c : CallSite}
    {pos : ℕ} {N : Prop} {kj : E → E → Prop} {kretP : Prop} {khalt : E → E → Prop}
    (hB : pos + stmtSize (.call hints c) ≤ B)
    (hcal : isCallee ctx.sigs c.args.length c.rets.length c.callee = true) (hself : wd Γ.L fp selfFp = ofK fp)
    (hsem : PStmt.Sem Γ fp (.call hints c) pos N kj kretP khalt) :
    IsInK (wd Γ.L fp c.oc) ∧ (wd Γ.L fp c.oc = 0 → N) ∧
      (wd Γ.L fp c.oc ≠ 0 → U c.callee (c.args.map (wd Γ.L fp)) →
        C c.callee (c.args.map (wd Γ.L fp)) (c.rets.map (wd Γ.L fp)) ∧ N) := by
  simp only [PStmt.Sem] at hsem
  obtain ⟨hpre, hj⟩ := hsem
  obtain ⟨hK, -, hfall, htaken⟩ := jumpAt_wd hj
  refine ⟨hK, fun h0 => (hfall h0).2, fun hne hU => ?_⟩
  simp only [SegHolds, callPre, List.forall_mem_append, List.forall_mem_cons] at hpre
  obtain ⟨⟨hset, hback, -⟩, hst⟩ := hpre
  have hpc := env.pcLt
  simp only [stmtSize] at hB
  exact stored_callee env hcal hst hself (holds_set_local env.pow (by omega) hback) hU
    (holds_set_entry env.pow (env.entLt _ _ _ hcal) hset) (htaken hne)

/-- **A registered loop's closing call**: the next frame of the run, at `fp · g^S`, holds the
argument words and its own frame pointer, and returns where this frame does; an argument `SET` there
writes the word of its cell. -/
theorem loopNext_node (env : PlaceEnv Γ fp ctx C U slots B) {hints : List LHint} {callee : FnId}
    {nfp entry oc one : Cell} {args : List Cell} {consts : List (ℕ × ℕ × ℕ × ℕ)} {pos : ℕ} {N : Prop}
    {kj : E → E → Prop} {kretP : Prop} {khalt : E → E → Prop}
    (hcal : isCallee ctx.sigs args.length 0 callee = true) (hone : wd Γ.L fp one = 1)
    (hnfp : wd Γ.L fp nfp = ofK (fp * addressOfIndex Γ.frame))
    (hcs : (∀ x ∈ consts, ∀ hk : x.1 < args.length, wd Γ.L fp args[x.1] = Core.word x.2.1 x.2.2.1 x.2.2.2)
      ∨ ∀ g a, ¬ U g a)
    (hsem : PStmt.Sem Γ fp (.loopNext hints callee nfp entry oc one args consts) pos N kj kretP
      khalt) :
    IsInK (wd Γ.L fp oc) ∧ (wd Γ.L fp oc = 0 → N) ∧
      (wd Γ.L fp oc ≠ 0 → U callee (args.map (wd Γ.L fp)) →
        C callee (args.map (wd Γ.L fp)) [] ∧ kretP) := by
  simp only [PStmt.Sem] at hsem
  obtain ⟨hpre, hj⟩ := hsem
  obtain ⟨hK, -, hfall, htaken⟩ := jumpAt_wd hj
  refine ⟨hK, hfall, fun hne hU => ?_⟩
  replace hcs := hcs.resolve_right fun hno => hno _ _ hU
  simp only [SegHolds, loopPre, List.forall_mem_append, List.forall_mem_cons] at hpre
  obtain ⟨⟨⟨hset, -⟩, hcopies⟩, hm1, hm2, hm3, -⟩ := hpre
  have hlimb : (wd Γ.L fp nfp).limb 0 = fp * addressOfIndex Γ.frame := by rw [hnfp]; simp
  have hargs : frameWords Γ.L (fp * addressOfIndex Γ.frame) argBase args.length = args.map (wd Γ.L fp) :=
    frameWords_of_seg hcopies fun k hk h => holds_nextArg h hone fun x hx hxk => by
      subst hxk
      exact hcs x hx hk
  have hself : wd Γ.L (fp * addressOfIndex Γ.frame) selfFp = ofK (fp * addressOfIndex Γ.frame) := by
    rw [← hnfp, wd, wd]
    exact congrArg (fun o => Option.getD o 0) (holds_mulNext hm1 hone)
  have hret : retRegs Γ.L (fp * addressOfIndex Γ.frame) = retRegs Γ.L fp := by
    unfold retRegs
    rw [holds_mulNext hm2 hone, holds_mulNext hm3 hone]
  have hd := holds_set_entry env.pow (env.entLt _ _ _ hcal) hset
  have := enter_callee (r := 0) env hcal hargs hself hU hd hlimb hret (htaken hne)
  simpa [frameWords] using this

/-- **A fused `match` of calls**: at a selector in range, the table jump enters the callee the
selector names, on the shared frame. -/
theorem dispatch_node (env : PlaceEnv Γ fp ctx C U slots B) {hints : List LHint}
    {callees : List FnId} {nfp back x entry one : Cell} {first : ℕ} {args rets : List Cell}
    {pos : ℕ} {N : Prop} {kj : E → E → Prop} {kretP : Prop} {khalt : E → E → Prop}
    (hB : pos + (args.length + 6 + rets.length) ≤ B)
    (hcal : ∀ f ∈ callees, isCallee ctx.sigs args.length rets.length f = true)
    (hone : wd Γ.L fp one = 1) (hself : wd Γ.L fp selfFp = ofK fp) {j : ℕ} (hj : j < callees.length)
    (hx : wd Γ.L fp x = ofK (addressOfIndex j))
    (hslot : slots[first + j]? = some (.entry callees[j]))
    (hU : U callees[j] (args.map (wd Γ.L fp)))
    (hsem : PStmt.Sem Γ fp (.dispatch hints callees nfp back x entry one first args rets) pos N
      kj kretP khalt) :
    C callees[j] (args.map (wd Γ.L fp)) (rets.map (wd Γ.L fp)) ∧ N := by
  simp only [PStmt.Sem] at hsem
  obtain ⟨hpre, hjmp⟩ := hsem
  have hmem : callees[j] ∈ callees := List.getElem_mem hj
  have hgo := (jumpAt_wd hjmp).2.2.2 (by rw [hone]; exact one_ne_zero) callees[j] hmem
  simp only [SegHolds, dispatchPre, List.forall_mem_append, List.forall_mem_cons] at hpre
  obtain ⟨⟨⟨hback, -⟩, hst⟩, hsl, -⟩ := hpre
  have hpc := env.pcLt
  have hread := holds_slot hsl hx
  rw [env.jt (first + j) _ _ hslot rfl] at hread
  exact stored_callee env (hcal _ hmem) hst hself (holds_set_local env.pow (by omega) hback) hU
    ((Option.some.inj hread).symm.trans (Γ.l.immediateWord_pow env.pow (env.entLt _ _ _ (hcal _ hmem)))) hgo

end

end

section

variable {κ : ℕ} {Γ : Site κ} {fp : K} {F : VMap Loc} {ctx : Ctx} {C : CallRel}
  {U : FnId → List E → Prop} {slots : Array KVal} {B : ℕ}

/-- A conditional call, from what its node gives: where the condition is nonzero the node gives `k`, the code after the
call's return (`N`) or the frame's own return. -/
theorem callIf_finish {c : V} {f : FnId} {args : List V} {lc : Cell} {las : List Cell}
    {N k g next : Prop} {kret : List E → Prop}
    (hlc : wd Γ.L fp lc = valP Γ.L fp F c)
    (hlas : las.map (wd Γ.L fp) = args.map (valP Γ.L fp F))
    (hnode : IsInK (wd Γ.L fp lc) ∧ (wd Γ.L fp lc = 0 → N) ∧
      (wd Γ.L fp lc ≠ 0 → U f (las.map (wd Γ.L fp)) → C f (las.map (wd Γ.L fp)) [] ∧ k))
    (hG : Obl C U Γ.L.read (valP Γ.L fp F) (.callIf c f args) g) (hnext : N → g → next) (hk : k → g → next) :
    Stmt.Holds C Γ.L.read (valP Γ.L fp F) (.callIf c f args) next kret := by
  rw [hlc, hlas] at hnode
  obtain ⟨hK, hfall, htaken⟩ := hnode
  obtain ⟨hU, hg⟩ : (valP Γ.L fp F c ≠ 0 → U f (args.map (valP Γ.L fp F))) ∧
    ((valP Γ.L fp F c ≠ 0 → C f (args.map (valP Γ.L fp F)) []) → g) := hG hK
  by_cases h0 : valP Γ.L fp F c = 0
  · exact ⟨hK, fun hne => absurd h0 hne, hnext (hfall h0) (hg fun hne => absurd h0 hne)⟩
  · obtain ⟨hC, hk'⟩ := htaken h0 (hU h0)
    exact ⟨hK, fun _ => hC, hk hk' (hg fun _ => hC)⟩

/-- The limbs a loop helper's closing call writes into the next frame (`nextConsts`) are the
words of its argument cells, where its constant parameters hold their words. -/
theorem nextConsts_words {consts : List (ℕ × E)} {las : List Cell}
    (h : ∀ x ∈ consts, wd Γ.L fp (argBase + x.1) = x.2) :
    ∀ x ∈ nextConsts consts las, ∀ hk : x.1 < las.length,
      wd Γ.L fp las[x.1] = Core.word x.2.1 x.2.2.1 x.2.2.2 := by
  intro x hx hk
  obtain ⟨y, hy, hxy⟩ := List.mem_filterMap.mp hx
  by_cases hc : (las[y.1]? == some (argBase + y.1)) = true
  · simp only [hc, ↓reduceIte, Option.some.injEq] at hxy
    subst hxy
    have hl : las[y.1]? = some (argBase + y.1) := by simpa using hc
    have he : las[y.1]'hk = argBase + y.1 := by
      rw [List.getElem?_eq_getElem hk] at hl
      exact Option.some.inj hl
    dsimp only
    rw [he, h y hy, word_limbsOf]
  · simp [hc] at hxy

end

end
end LeanVM.Compiler
