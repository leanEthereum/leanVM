/-
  Guest.Emit.ShareKLink

  A compiled function's sharing facts (`BytecodeLevel.ShareOk`) from its pack's one-run check `emitOkK2CLS`.
-/

module

public import Guest.Emit.ShareKSound
import Guest.Emit.Complete.Final
public import Guest.BytecodeLevel.ShareWSound
public import Guest.BytecodeLevel.ShareOk
import Guest.BytecodeLevel.CplPath
import Guest.BytecodeLevel.Static
import Guest.TrieFacts
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Basic

/-!
# Sharing from the emitter's check

`shareOk_of_emitOkK2CLS`: a function whose pack decides `emitOkK2CLS` against its certificate and
plumbing data, at choices whose cells are the certificate's and whose frame is `fsN j`, has
`ShareOk j`. The sharing companion is read back from the paired walk (`walkLH_map`); the emitter's
final state has no failure (`finalOk`), so `path_of_walkK` gives the path from the start where the
fixed cells hold their constants (`inv_base`), and `stat_of_walkK` each value's checks. The lists,
the cells apart and the runs come from `staticsK` (`apart_of_lists`).
-/

namespace LeanVM.Guest.Emit.ShareK

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Exec LeanVM.Guest.Check
open LeanVM.Guest.Memory LeanVM.Guest.BytecodeLevel

@[expose] public section

/-- `vk` is `ShareW.valOk` when the cells it tests first are the frame pointers' and the temporaries'. -/
theorem vk_valOk {q : SQ} {u : V} {c : ℕ} (hb : q.bad = Nat.lor q.F.fpg q.F.tc) (h : vk q u c = true) :
    ShareW.valOk q.F u c = true := by
  have hbad : bitN q.bad c = (bitN q.F.fpg c || bitN q.F.tc c) := by
    rw [hb, bitN_eq, bitN_eq, bitN_eq, show Nat.lor q.F.fpg q.F.tc = q.F.fpg ||| q.F.tc from rfl, Nat.testBit_lor]
  have hin : inFr q c = (Nat.blt c q.F.fs || ShareW.memN c q.F.nx) := by
    unfold inFr; cases Nat.blt c q.F.fs <;> rfl
  revert h
  unfold vk ShareW.valOk
  rw [hbad, hin]
  cases ShareW.vnOk u <;> cases (Nat.blt c q.F.fs || ShareW.memN c q.F.nx) <;> cases bitN q.F.fpg c <;>
    cases bitN q.F.tc c <;> cases listedT q.F.tt u c <;> decide

/-- An entry of `statCst`: a fixed cell with that constant. -/
theorem statCst_mem {P : BytecodeLevel.Plumb} {c a b : ℕ} (h : getF (statCst P) c = some (a, b)) : (c, PC.k a b) ∈ P.stat := by
  have key : ∀ (l : List (ℕ × PC)) (t : Trie (ℕ × ℕ)), getF (l.foldl (fun t q ↦ match q.2 with
      | .k a b => setF (a, b) envDepth t q.1
      | .fpg _ => t) t) c = some (a, b) → (c, PC.k a b) ∈ l ∨ getF t c = some (a, b) := fun l ↦ by
    induction l with
    | nil => exact fun _ h ↦ Or.inr h
    | cons p l ih =>
      intro t h
      rcases ih _ h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · obtain ⟨o, pc⟩ := p
        cases pc with
        | k a' b' =>
          rcases Check.getF_setF h with ⟨rfl, e⟩ | h
          · cases e; exact Or.inl List.mem_cons_self
          · exact Or.inr h
        | fpg _ => exact Or.inr h
  rcases key _ _ h with h | h
  · exact h
  · simp [getF_eq, Trie.get] at h

/-- `allK` is `List.all`. -/
theorem allK_eq (f : ℕ → Bool) : ∀ l : List ℕ, allK f l = l.all f
  | [] => rfl
  | c :: l => by
    show Bool.rec false (allK f l) (f c) = (f c && l.all f)
    rw [allK_eq f l]; cases f c <;> rfl

/-- **The start**: the fixed cells with a constant claimed, holding it. -/
theorem inv_base {cf : Core.Fn} {A : Choices} {P : BytecodeLevel.Plumb} {cl' : ℕ → ℕ} {lkc : ℕ} {cl : Core.V → ℕ}
    {rd : Reader} {σ : Val} {st : St} (hav : st.sc.avail = .nil) :
    Inv (sqOf cf A P cl' lkc) cl rd σ (st, base (sqOf cf A P cl' lkc)) (ShareW.psi0 P)
      (fun c ↦ ∃ a b, (c, PC.k a b) ∈ P.stat) where
  vn i hi := by
    rw [show (base (sqOf cf A P cl' lkc)).vn = 0 from rfl, ShareW.bitT_zero] at hi; cases hi
  pend c := fun ⟨a, b, hm⟩ ↦ by
    show bitN (Nat.shiftLeft (statKOf P) 64) (Nat.add c 64) = true
    rw [bitN_eq, show Nat.shiftLeft (statKOf P) 64 = statKOf P <<< 64 from rfl, Nat.testBit_shiftLeft]
    simp only [ge_iff_le, Nat.add_eq, Nat.le_add_left, decide_true, Nat.add_sub_cancel, Bool.true_and]
    exact mem_bitsOf (List.mem_filterMap.mpr ⟨(c, PC.k a b), hm, rfl⟩)
  stat c a b h := ⟨⟨a, b, statCst_mem h⟩, by
    show ShareW.psi0 P c = _
    unfold ShareW.psi0
    rw [show getF (statCst P) c = some (a, b) from h]⟩
  av c e he := by rw [hav] at he; simp [getF_eq, Trie.get] at he
  lk d l hl' := by simp [base, getF_eq, Trie.get] at hl'

/-- The cells apart, from the lists, no value in a call site's or a table target's cell, and in
`main` every value's cell below `mc`. -/
theorem apart_of_lists {j : ℕ} {main : Bool} {mc : ℕ} (hm : Nat.beq j 1 = main) (hmc : main = true → Data.mainCells = mc)
    (h : apartOkL (certOf j) (plumbOf j) main mc = true)
    (hsites : ∀ c ∈ BytecodeLevel.siteCells (plumbOf j), c ∉ (certOf j).locs)
    (harms : ∀ a ∈ (plumbOf j).arms, a.2.1 ∉ (certOf j).locs)
    (hmain : main = true → ∀ c ∈ (certOf j).locs, c < mc) : Apart j := by
  unfold apartOkL at h
  simp only [natSeq_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, h4⟩, h5⟩, h6⟩, h8⟩, h7⟩ := h
  have tc : ∀ p ∈ (plumbOf j).tmps, (tmpCells (plumbOf j)).testBit p.2 = true := fun p hp ↦
    mem_bitsOf (List.mem_map_of_mem hp)
  have rc : ∀ p ∈ (plumbOf j).runs, (bitsOf ((plumbOf j).runs.map Prod.snd)).testBit p.2 = true :=
    fun p hp ↦ mem_bitsOf (List.mem_map_of_mem hp)
  have stc : ∀ q ∈ (plumbOf j).stat, (bitsOf ((plumbOf j).stat.map Prod.fst)).testBit q.1 = true :=
    fun q hq ↦ mem_bitsOf (List.mem_map_of_mem hq)
  have scc : ∀ c ∈ BytecodeLevel.siteCells (plumbOf j), (bitsOf (BytecodeLevel.siteCells (plumbOf j))).testBit c = true :=
    fun c hc ↦ mem_bitsOf hc
  have acc : ∀ a ∈ (plumbOf j).arms, (bitsOf ((plumbOf j).arms.map fun a ↦ a.2.1)).testBit a.2.1 = true :=
    fun a ha ↦ mem_bitsOf (List.mem_map_of_mem (f := fun a : ℕ × ℕ × ℕ ↦ a.2.1) ha)
  refine ⟨fun q hq p hp he ↦ ?_, fun c hc ↦ ?_, fun a ha ↦ ?_, (bitsNodup_spec _ _ h4).1,
    (bitsNodup_spec _ _ h5).1, (bitsNodup_spec _ _ h6).1, fun p hp ↦ ?_, fun hj ↦ ?_⟩
  · have := apart_spec ha (stc q hq)
    rw [← he, tc p hp] at this; cases this
  · have hs := apart_spec hb (scc c hc)
    simp only [testBit_lor', Bool.or_eq_false_iff] at hs
    obtain ⟨⟨ht, hr⟩, hst⟩ := hs
    refine ⟨fun p hp he ↦ ?_, fun p hp he ↦ ?_, fun q hq he ↦ ?_, hsites c hc⟩
    · rw [← he, tc p hp] at ht; cases ht
    · rw [← he, rc p hp] at hr; cases hr
    · rw [← he, stc q hq] at hst; cases hst
  · have hs := apart_spec hc (acc a ha)
    simp only [testBit_lor', Bool.or_eq_false_iff] at hs
    obtain ⟨⟨⟨ht, hr⟩, hst⟩, hsc⟩ := hs
    refine ⟨fun p hp he ↦ ?_, fun p hp he ↦ ?_, fun q hq he ↦ ?_, harms a ha, fun hl ↦ ?_⟩
    · rw [← he, tc p hp] at ht; cases ht
    · rw [← he, rc p hp] at hr; cases hr
    · rw [← he, stc q hq] at hst; cases hst
    · rw [scc _ hl] at hsc; cases hsc
  · simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, nbeq_iff, beq_iff_eq] at h8
    obtain ⟨q, hq, h1, h2⟩ := h8 p hp
    rw [← h1, ← h2]; exact hq
  · subst hj
    have hmain : main = true := by rw [← hm]; rfl
    subst hmain
    rw [← hmc rfl] at h7 hmain
    simp only [Bool.cond_true, Nat.blt_eq] at h7
    have hlt : ∀ c, (Nat.lor (Nat.lor (Nat.lor (tmpCells (plumbOf 1)) (bitsOf ((plumbOf 1).runs.map Prod.snd)))
        (bitsOf ((plumbOf 1).stat.map Prod.fst))) (Nat.lor (bitsOf (BytecodeLevel.siteCells (plumbOf 1)))
          (bitsOf ((plumbOf 1).arms.map fun a ↦ a.2.1)))).testBit c = true → c < Data.mainCells :=
      fun c hc ↦ lt_of_testBit_lt h7 hc
    refine ⟨fun p hp ↦ hlt _ ?_, fun p hp ↦ hlt _ ?_, fun q hq ↦ hlt _ ?_,
      fun c hc ↦ hmain rfl c hc, fun c hc ↦ hlt _ ?_, fun a ha ↦ hlt _ ?_⟩
    · exact testBit_lor_l (testBit_lor_l (testBit_lor_l (tc p hp)))
    · exact testBit_lor_l (testBit_lor_l (testBit_lor_r (rc p hp)))
    · exact testBit_lor_l (testBit_lor_r (stc q hq))
    · exact testBit_lor_r (testBit_lor_l (scc c hc))
    · exact testBit_lor_r (testBit_lor_r (acc a ha))

/-- **A function's sharing facts from its pack's check**, over a certificate `C` with the function's
cells and entry environment. -/
theorem shareOk_of_emitOkK2CLS {j : ℕ} {X : Ctx} {jt : Trie ℕ} {A : Choices} {code : List OffsetInstruction}
    {fresh : Bool} {C : Cert} {ss : List Sig} {acs : List (ℕ × List (List ℕ))} {selfs : List (FnId × List ℕ)}
    {cl : Core.V → ℕ} {ck : Bool} {main : Bool} {mc lkc : ℕ} (hl : A.locs = (certOf j).locs) (hfs : A.fs = fsN j)
    (henv : C.facts.env = (certOf j).facts.env) (hm : Nat.beq j 1 = main)
    (hmc : main = true → Data.mainCells = mc)
    (h : emitOkK2CLS X jt (coreOf j) A code fresh C ss (plumbOf j) acs selfs cl ck main mc lkc = true)
    (hck : ck = true → CellsOk cl A.locs) :
    ShareOk j := by
  unfold emitOkK2CLS at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hlast, -⟩, hT⟩, hs0⟩, ⟨⟨⟨⟨hpar, ⟨⟨⟨hfo, -⟩, hsok⟩, -⟩⟩, -⟩, -⟩, -⟩⟩ := h
  have ht := tailArgs_of_lastOkC hlast
  have hs : staticsK (certOf j) (plumbOf j) A.fs main mc (certOf j).locs = true := by
    have e : staticsK C (plumbOf j) A.fs main mc A.locs = staticsK (certOf j) (plumbOf j) A.fs main mc (certOf j).locs := by
      unfold staticsK apartOkL; rw [henv, hl]
    rw [← e]; exact hs0
  /- the cells -/
  obtain ⟨hn, -, hcT⟩ := hck hT
  have hcl : ∀ v, cl v = cellJ j v := fun v ↦ by rw [hcT, cellOf_mkT_eq hn, hl]; rfl
  set sq := sqOf (coreOf j) A (plumbOf j) (fun i ↦ cl ⟨[], 0, i⟩) lkc with hsq
  set F := sq.F with hF
  have hFcl : ∀ v : V, F.cl v.idx = cellJ j v := fun v ↦ hcl ⟨[], 0, v.idx⟩
  /- the sharing companion's walk, read back from the paired walk -/
  set np := (coreOf j).params.length
  set st0 := init np X.main A.fp0 A.sites with hst0
  set H1 := CplK.hooks X cl np (CplK.qOf (coreOf j) A (plumbOf j) selfs acs)
  set c1 := CplK.c0Of (coreOf j) A X (CplK.qOf (coreOf j) A (plumbOf j) selfs acs)
  have hW1 := walkCutsH_fst (H1.prod (hooks sq cl)) X cl A.fs np (coreOf j).body 0 X.cuts true (st0, c1, c0Of sq cl (coreOf j))
  generalize walkCutsH (H1.prod (hooks sq cl)) X cl A.fs np (coreOf j).body 0 X.cuts true
    (st0, c1, c0Of sq cl (coreOf j)) = W at hfo hsok hW1
  have hR : walkLH (hooks sq cl) X cl A.fs np (coreOf j).body (st0, c0Of sq cl (coreOf j)) = (W.1.1, W.1.2.2) := by
    have := walkLH_map (Hooks.hom_snd H1 (hooks sq cl)) X cl A.fs np (coreOf j).body (st0, c1, c0Of sq cl (coreOf j))
    rw [hW1]; exact this.symm
  have hok : (walkLH (hooks sq cl) X cl A.fs np (coreOf j).body (st0, c0Of sq cl (coreOf j))).2.ok = true := by
    rw [hR]; exact hsok
  have hg : Grows (walkLH (hooks sq cl) X cl A.fs np (coreOf j).body (st0, c0Of sq cl (coreOf j))).1 W.1.1 := by
    rw [hR]; exact Grows.refl _
  have hnf : NoFail W.1.1 := by
    simp only [finalOk, Bool.and_eq_true] at hfo
    obtain ⟨⟨hlock, -⟩, -⟩ := hfo
    rw [lockstepK_eq, revK_eq, List.append_nil] at hlock
    intro w hw
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hw)
    obtain ⟨ins, -, hok⟩ := lockstep_get hlock (List.getElem?_eq_some_iff.mpr ⟨hi, he⟩)
    cases ins <;> simp [instrOk] at hok
  /- the function's lists -/
  rw [hfs] at hs
  simp only [staticsK, natSeq_eq, Bool.and_eq_true, allK_eq] at hs
  obtain ⟨⟨hlists, hapart⟩, hall⟩ := hs
  have hfree : ∀ c, c ∈ BytecodeLevel.siteCells (plumbOf j) ++ (plumbOf j).arms.map (fun a ↦ a.2.1) → c ∉ (certOf j).locs :=
    fun c hc hl' ↦ by
      have := (List.all_eq_true.mp hall c hl')
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      rw [bitN_eq, mem_bitsOf hc] at this
      cases this.1
  have hap : Apart j := apart_of_lists hm hmc hapart (fun c hc ↦ hfree c (List.mem_append_left _ hc))
    (fun a ha ↦ hfree _ (List.mem_append_right _ (List.mem_map_of_mem ha))) fun hmn c hc ↦ by
      have := List.all_eq_true.mp hall c hc
      rw [hmn] at this
      simp only [Bool.and_eq_true, Bool.cond_true, Nat.blt_eq] at this
      exact this.2
  have hlists' := hlists
  simp only [listsOk, Exec.Trie.seq_eq, natSeq_eq, Bool.and_eq_true, List.all_eq_true] at hlists'
  obtain ⟨⟨⟨⟨⟨-, htl⟩, hrl⟩, hrt⟩, -⟩, -⟩ := hlists'
  obtain ⟨htIn, htFun⟩ := pairsOk_spec htl
  obtain ⟨hrIn, hrFun⟩ := pairsOk_spec hrl
  /- every value, temporary and atom the walk meets -/
  have HS := stat_of_walkK X A.fs np hnf hok hg
  have hnx : F.nx = nextCells (certOf j).locs (fsN j) (tailArgs (coreOf j)) := by
    simp only [hF, hsq, sqOf, ShareW.fx, nextCells, ht, hfs]
    exact List.filterMap_congr fun p _ ↦ by rw [show cl ⟨[], 0, p.1.idx⟩ = _ from hFcl p.1]; rfl
  have hval : ∀ v, ShareW.valOk F v (F.cl v.idx) = true →
      v = V.n v.idx ∧ (cellJ j v < fsN j ∨ cellJ j v ∈ nextCells (certOf j).locs (fsN j) (tailArgs (coreOf j))) ∧
      bitN (fpgCells (plumbOf j)) (cellJ j v) = false ∧
      (bitN (tmpCells (plumbOf j)) (cellJ j v) = false ∨ (v.idx, cellJ j v) ∈ (plumbOf j).tmps) := fun v hv ↦ by
    simp only [ShareW.valOk, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hv
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hv
    rw [hFcl] at h2 h3 h4
    refine ⟨ShareW.vn_of_ok h1, ?_, h3, ?_⟩
    · rcases h2 with h2 | h2
      · exact .inl (hfs ▸ h2)
      · exact .inr (hnx ▸ ShareW.memN_spec h2)
    · rcases h4 with h4 | h4
      · exact .inl h4
      · exact .inr (listedT_spec h4).2
  /- a temporary's cell: listed, so in the frame and no fixed cell's -/
  have htmp : ∀ t ∈ Stmt.tmpsList (coreOf j).body, t = V.n t.idx ∧ (t.idx, cellJ j t) ∈ (plumbOf j).tmps := fun t ht' ↦ by
    have := listedT_spec (HS.2.1 t ht')
    rw [hFcl] at this; exact this
  refine ⟨fun hw he ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_, ⟨htmp, htIn, htFun, fun p r rs ha k hk ↦ ?_,
    hrIn, hrFun, fun p hp q hq he ↦ ?_⟩, hap, hlists⟩
  · obtain ⟨Ψ, h1, h2⟩ := path_of_walkK X A.fs np hnf (inv_base rfl) hok hg hw he
    refine ⟨Ψ, fun v hv h2' ↦ by rw [← hcl] at h2' ⊢; exact h1 v hv h2', fun o a b hm' ↦ ?_⟩
    rw [h2 o ⟨a, b, hm'⟩]
    simp only [ShareW.psi0, ShareW.statCst_of hlists hm']
  · simp only [List.mem_append] at hv
    rcases hv with hv | hv
    · have hk := HS.1 v (List.mem_append.mpr hv)
      have hu := vk_plain hk
      refine hval v (vk_valOk rfl ?_)
      rw [show F.cl v.idx = cl v from by rw [hu]; rfl]
      exact hk
    · obtain ⟨e, hc⟩ := htmp v hv
      refine ⟨e, .inl (htIn _ hc).2, ?_, .inr hc⟩
      cases hb : bitN (fpgCells (plumbOf j)) (cellJ j v)
      · rfl
      · rw [bitN_eq, fpgCells, testBit_bitsOf, List.mem_filterMap] at hb
        obtain ⟨q, hq, hqe⟩ := hb
        have hq1 : q.1 = cellJ j v := by
          revert hqe; cases q.2 <;> simp
        exact absurd hq1.symm (hap.statTmp q hq _ hc)
  · have := List.all_eq_true.mp hpar v hv
    rw [Nat.blt_eq, hcl, hfs] at this
    exact this
  · have hl' := HS.2.2 _ ha
    simp only [ShareW.listedA] at hl'
    obtain ⟨e, hc, hm'⟩ := ShareW.runOk_spec hl' k hk
    rw [Nat.zero_add] at hc hm'
    rw [hFcl, hFcl] at hc
    rw [hFcl] at hm'
    exact ⟨e, hc, hm'⟩
  · have := hrt p hp
    simp only [Bool.not_eq_true', bitN_eq, tmpCells] at this
    have hin : (bitsOf ((plumbOf j).tmps.map Prod.snd)).testBit p.2 = true :=
      (testBit_bitsOf _ _).mpr (List.mem_map.mpr ⟨q, hq, he⟩)
    rw [this] at hin; cases hin

end
end LeanVM.Guest.Emit.ShareK
