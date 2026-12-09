/-
  LeanVM.Guest.B1.Opening.QueriesPlacedP3

  `opening_first` and `opening_queries`, placed with their pops (`RelAtInP`), from their callees'.
-/

module

public import LeanVM.Guest.B1.Opening.QueriesPlacedP
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.B1.Opening.QueriesPlaced5
import LeanVM.Guest.Value.Bits

/-!
# `opening_first` and `opening_queries`, placed with their pops

* `oqFirst_relAtInP`: `opening_first` on the first opened position, its row's frame after its
  own, its run its claimed data (the loop's first iteration reads it);
* `oqMain0_relAtInP`: `opening_queries` deeper: its frame, its links (their first word `0`), then
  its loop, which loads from the region and the links;
* `oqMain1_relAtInP`: at level 0: before the loop, `opening_first` when `odd_g = g`, the loop's
  links then `links·g`, and its region `opening_first`'s run too.

Each by a tree every node of which satisfies a node predicate `Qn` (`RelAtInPE`): `opening_first`'s from `OqQ`,
the function's from `Qn` at every valuation.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader} {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- The branch's word `g^odd + 1` is `0` exactly at `odd = 0`. -/
theorem gen_pow_add_one {odd : ℕ} (h : odd ≤ 1) : gen ^ odd + 1 = 0 ↔ odd = 0 := by
  constructor
  · intro h0
    by_contra hne
    obtain rfl : odd = 1 := by omega
    have h1 : gen ^ 1 = gen ^ 0 := by rw [pow_zero]; exact e_add_eq_zero_iff.mp h0
    exact absurd (gen_pow_inj (by norm_num) (by norm_num) h1) (by decide)
  · rintro rfl; rw [pow_zero]; exact e_add_self 1

/-! ## Callees in sequence -/

theorem kidsFromInPE_nil {σ : Val} {Qn : FnId → Val → Prop} {R Dacc Dend : ℕ → Prop} {b : ℕ}
    (h : ∀ i, Dend i → Dacc i) : KidsFromInPE coreProgram fs cert rd σ Qn R Dacc [] [] b 0 Dend := ⟨rfl, h⟩

theorem kidsFromInPE_cons {σ : Val} {Qn : FnId → Val → Prop} {R Dacc Dend Rk Dk : ℕ → Prop} {c : Call}
    {cs : List Call} {p : List Pop} {pss : List (List Pop)} {b m n' : ℕ} (hR : ∀ i, Rk i → R i ∨ Dacc i)
    (hc : if c.taken then
        RelAtInPE coreProgram fs cert rd Qn Rk Dk b m c.f (c.args.map σ) (c.rets.map σ) p
      else m = fs (tailKey c.f) ∧ p = [])
    (hrest : KidsFromInPE coreProgram fs cert rd σ Qn R (fun i ↦ Dacc i ∨ (c.taken = true ∧ Dk i)) cs
      pss (b + m) n' Dend) :
    KidsFromInPE coreProgram fs cert rd σ Qn R Dacc (c :: cs) (p :: pss) b (m + n') Dend :=
  ⟨m, n', Rk, Dk, rfl, hR, hc, hrest⟩

/-! ## `opening_first` -/

/-- **`opening_first`, placed, with its pops**: on the first opened position, its slot, its row
(`l0RowPop`) and its path's siblings; its row's frame after its own. Its run, at its frame's cell
of the leaf's digest, is its claimed data. -/
theorem oqFirst_relAtInP (hP : coreProgram.Wf) (fs : FnId → ℕ) (cert : FnId → V → ℕ) {s : Oq}
    (hb1 : s.base = 1) (hf6 : s.folds = 6) (hpd : s.pd = 6 * oqNpw s) (hpd24 : s.pd ≤ 24)
    {first : FnId} {ff : Fn} (hff : coreProgram.find? first = some ff)
    (hpf : ff.params = oqFirstParams) (hbf : ff.body = oqFirstT s level0RowFns)
    (hlf : coreProgram.loop first = false) {Qn : FnId → Val → Prop} {name loop : FnId}
    (hQ : OqQ Qn s name loop first) {κ : ℕ} (hl : LowDef κ rd) (hκ : 8 ≤ κ) {n cd : ℕ}
    (hn : n ≤ 2 ^ κ) (hcd : cd ≤ 8) {R : ℕ → Prop} {fp z : ℕ} (hz : z < l0Zeros)
    {links queries coefs tabs cap flags : E} {rounds : List FoldRound} {slot tie : ℕ} {w pw : QW}
    {prev bp : E}
    (H : PosOk rd R s cd n queries tabs cap flags links 0 rounds slot tie w pw
      (ofK (Parameters.addressOfIndex (fp + cert first (.n 15)))) prev bp)
    (hrl : rounds.length = s.folds) (hrow : w.2.1.length = 64)
    (hzr : w.2.1.take z = List.replicate z 0) (hR : RoundsAt rd coefs rounds)
    (hRc : ∀ l < 12, InR R coefs l) :
    RelAtInPE coreProgram fs cert rd Qn R (runCells cert first fp (.n 15) (4 * s.pd + oqNpw s + 3)) fp
      (fs first + fs (level0RowFns.getD z 1)) first
      [cap, flags, coefs, queries, links, tabs, gen ^ (n - 1), gen ^ z] []
      ([("merkle_slots", [gen ^ slot, gen ^ tie])] ++ [l0RowPop z w.2.1] ++
        oqSibsE s.pd w.2.2) := by
  set ra := ofK (Parameters.addressOfIndex (fp + cert first (.n 15))) with hra
  set Own := runCells cert first fp (.n 15) (4 * s.pd + oqNpw s + 3) with hOwn
  have hlen : level0RowFns.length = 32 := rfl
  have hz' : z < level0RowFns.length := by rw [hlen]; exact hz
  obtain ⟨σ, hσ⟩ : ∃ σ : Val, ∀ v : V, σ v = oqFirstF
      [cap, flags, coefs, queries, links, tabs, gen ^ (n - 1), gen ^ z]
      (slotV rd queries n slot tie)
      [(digestHalves (merkleLeafDigest w.2.1)).1, (digestHalves (merkleLeafDigest w.2.1)).2]
      (posWV rd s cd tabs cap flags tie w pw ra prev bp) v.idx := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨hpar, hrun, hcalls, hal, hald, haddrs, hruns, hraσ, hcargs, hcrets, hat⟩ :=
    oqFirst_run (row := level0RowFns) hpd hpd24 hl hκ hn hcd hz' (by rw [hlen]; norm_num) H
      (Own := Own) (fun off ho ↦ inR_runCells ho) [l0RowPop z w.2.1] hσ
  have hw : walk σ ff.body = .ret (oqFirstEv s level0RowFns[z]! σ) [] := by
    rw [hbf, oqFirstT_eq]; exact hrun.ret []
  have h6 : rounds.length = 6 := hrl.trans hf6
  have hfold : qwFold s.base rounds w = foldRowE (lanesOf 1 w.2.1) (eOfNat w.1) rounds := by
    rw [qwFold, hb1, foldRow_eq]; rfl
  have hownD : ∀ bufs i, Own i →
      ownData cert fp (fp + fs first) first bufs (oqFirstEv s level0RowFns[z]! σ) i :=
    fun _ i hi ↦ Or.inr ⟨_, by rw [hruns]; exact List.mem_singleton_self _, hi.1, hi.2⟩
  have h := relAtInPE_of_walk (P := coreProgram) (fs := fs) (cert := cert) (σ := σ) (rd := rd) (Q := Qn) hP
    (R := R) (D := Own) (Dk := fun _ ↦ False) (fp := fp) (N := fs (level0RowFns.getD z 1))
    (pss := [[l0RowPop z w.2.1]]) hff (Or.inl hlf) (hpf ▸ hpar) hw rfl hrun.holds
    (by rw [hald, hal]; rfl)
    (fun q hq ↦ by
      rw [haddrs, List.mem_singleton] at hq
      subst hq
      exact hraσ)
    (by
      rw [hcalls, hal, List.sum_nil, Nat.add_zero]
      refine kidsFromInPE_one (fun i hi ↦ hi) rfl ?_
      show RelAtInPE coreProgram fs cert rd Qn _ (fun _ ↦ False) _ _ level0RowFns[z]! _ _ _
      rw [hcargs, hcrets, getElem!_eq_getD hz']
      exact l0Row_relAtInP (fs := fs) (cert := cert) hl.free_eq hP l0RunOk hz (l0Fns_all z hz) hrow hzr hR
        h6 (fun off ho ↦ (hRc off ho).mono fun i hi ↦ Or.inl hi) (x := eOfNat w.1)
        (by rw [loadHolds_mul_gen_pow, Nat.add_zero]; exact H.pos)
        (by rw [loadHolds_mul_gen_pow, Nat.add_comm, ← hfold]; exact H.fold)
        (fun off ho ↦ by
          have h : InR R queries (slot + off) := by
            rcases ho with rfl | rfl
            · exact H.rq _ (Or.inl rfl)
            · rw [Nat.add_comm]; exact H.rq _ (Or.inr (Or.inr (Or.inr rfl)))
          exact (inR_mul_gen h).mono fun i hi ↦ Or.inl hi) (fun τ ↦ hQ.row z hz τ _) _)
    (fun A hA ↦ by
      obtain ⟨p, off, ⟨i, hi, hRi⟩, rfl⟩ := hrun.loads A hA
      exact ⟨i, hi, hRi.elim (fun h ↦ Or.inr (Or.inl h)) fun h ↦ Or.inl (hownD _ i h)⟩)
    (fun i hi ↦ Or.inl (hownD _ i hi)) hrun.pops
    (hQ.first hb1 rd σ ff _ _ _ hff hw hrun.holds rfl H.sibs_len hat)
  rw [hal, List.sum_nil, Nat.add_zero] at h
  exact h

/-! ## `opening_queries`, deeper -/

section Parts

variable {σ : Val} {Q : E → ℕ → Prop}

/-- The parts of `opening_queries`' events deeper: a block, the links' `HeapBuf`, a block, the
loop's call. -/
theorem oqMain0_parts {B1 B2 : List Stmt} (hB1 : BlockOkQ rd σ Q B1) (hB2 : BlockOkQ rd σ Q B2)
    (d sz c : V) (f : FnId) (args : List V) :
    let es := (B1.flatMap (fmEvs σ) ++ ([Ev.atom (.hint (.allocDyn d sz))] ++
      B2.flatMap (fmEvs σ))) ++ [Ev.inK c, if σ c = 0 then .skip f args else .call f args []]
    allocs σ es = [logG (σ sz)] ∧ allocDsts es = [d] ∧ addrs es = [] ∧ runs es = [] ∧
      calls es = [⟨f, args, [], decide (σ c ≠ 0)⟩] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [allocs, List.filterMap_append, block_part (plainF_alloc σ) hB1,
      block_part (plainF_alloc σ) hB2,
      filterMap_callIf (F := Ev.alloc? σ) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    rfl
  · simp only [allocDsts, List.filterMap_append, block_part plainF_allocDst hB1,
      block_part plainF_allocDst hB2,
      filterMap_callIf (F := Ev.allocDst?) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    rfl
  · simp only [addrs, List.filterMap_append, block_part plainF_addr hB1,
      block_part plainF_addr hB2,
      filterMap_callIf (F := Ev.addr?) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    rfl
  · simp only [runs, List.filterMap_append, block_part plainF_run hB1, block_part plainF_run hB2,
      filterMap_callIf (F := Ev.run?) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    rfl
  · rw [calls_append', calls_callIf]
    simp only [calls, List.filterMap_append, block_part plainF_call hB1,
      block_part plainF_call hB2]
    rfl

/-- The parts of `opening_queries`' events at level 0: a block, the links' `HeapBuf`, a block,
the branch's events `eb` (no `HeapBuf`, no run), a block, the loop's call. -/
theorem oqMain1_parts {B1 B2 B3 : List Stmt} (hB1 : BlockOkQ rd σ Q B1)
    (hB2 : BlockOkQ rd σ Q B2) (hB3 : BlockOkQ rd σ Q B3) (d sz c cb : V) (f : FnId)
    (args : List V) {eb : List Ev} (hal : allocs σ eb = []) (hald : allocDsts eb = [])
    (haddr : addrs eb = []) (hruns : runs eb = []) :
    let es := (B1.flatMap (fmEvs σ) ++ ([Ev.atom (.hint (.allocDyn d sz))] ++
      (B2.flatMap (fmEvs σ) ++ ((Ev.inK cb :: eb) ++ B3.flatMap (fmEvs σ))))) ++
      [Ev.inK c, if σ c = 0 then .skip f args else .call f args []]
    allocs σ es = [logG (σ sz)] ∧ allocDsts es = [d] ∧ addrs es = [] ∧ runs es = [] ∧
      calls es = calls eb ++ [⟨f, args, [], decide (σ c ≠ 0)⟩] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [allocs, List.filterMap_append, List.filterMap_cons_none (rfl : Ev.alloc? σ (.inK cb) = none),
      block_part (plainF_alloc σ) hB1, block_part (plainF_alloc σ) hB2,
      block_part (plainF_alloc σ) hB3, show eb.filterMap (Ev.alloc? σ) = [] from hal,
      filterMap_callIf (F := Ev.alloc? σ) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    rfl
  · simp only [allocDsts, List.filterMap_append,
      List.filterMap_cons_none (rfl : Ev.allocDst? (.inK cb) = none),
      block_part plainF_allocDst hB1, block_part plainF_allocDst hB2,
      block_part plainF_allocDst hB3, show eb.filterMap Ev.allocDst? = [] from hald,
      filterMap_callIf (F := Ev.allocDst?) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    rfl
  · simp only [addrs, List.filterMap_append,
      List.filterMap_cons_none (rfl : Ev.addr? (.inK cb) = none), block_part plainF_addr hB1,
      block_part plainF_addr hB2, block_part plainF_addr hB3,
      show eb.filterMap Ev.addr? = [] from haddr,
      filterMap_callIf (F := Ev.addr?) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    rfl
  · simp only [runs, List.filterMap_append,
      List.filterMap_cons_none (rfl : Ev.run? (.inK cb) = none), block_part plainF_run hB1,
      block_part plainF_run hB2, block_part plainF_run hB3,
      show eb.filterMap Ev.run? = [] from hruns,
      filterMap_callIf (F := Ev.run?) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    rfl
  · rw [calls_append', calls_callIf]
    simp only [calls, List.filterMap_append,
      List.filterMap_cons_none (rfl : Ev.call? (.inK cb) = none), block_part plainF_call hB1,
      block_part plainF_call hB2, block_part plainF_call hB3]
    simp [Ev.call?]

end Parts

/-- The links' words are the function's own data. -/
theorem ownData_links {f : FnId} {fp b sz : ℕ} {es : List Ev} {i : ℕ}
    (h : b ≤ i ∧ i < b + sz) : ownData cert fp b f [sz] es i :=
  Or.inl ⟨(sz, b), by simp [bases], h.1, h.2⟩

/-- **`opening_queries` deeper, placed, with its pops**: its frame, its links of `N + 2` words,
their first `0`, then its loop, entered when `N ≠ 0`, which loads from the region and the links
and pops `kl`. -/
theorem oqMain0_relAtInP (hP : coreProgram.Wf) (fs : FnId → ℕ) (cert : FnId → V → ℕ) {s : Oq}
    (hb0 : s.base ≠ 1) {name loop first : FnId} {fm : Fn}
    (hfm : coreProgram.find? name = some fm) (hpm : fm.params = oqMainParams)
    (hbm : fm.body = oqMainT s first loop) (hlm : coreProgram.loop name = false)
    {Qn : FnId → Val → Prop} (hqm : ∀ σ, Qn name σ)
    {R Rl : ℕ → Prop} {fp N nl : ℕ} (hN : N + 2 < ordG)
    {cap flags coefs queries tabs oddG nLast zeros : E} {kl : List Pop}
    (hlink0 : LoadHolds rd (ofK (Parameters.addressOfIndex (fp + fs name))) 0 0)
    (hRl : ∀ i, Rl i → R i ∨ (fp + fs name ≤ i ∧ i < fp + fs name + (N + 2)))
    (hloop : if N ≠ 0 then
      RelAtInPE coreProgram fs cert rd Qn Rl (fun _ ↦ False)
        (fp + fs name + (N + 2)) nl loop
        [1, gen ^ N, ofK (Parameters.addressOfIndex (fp + fs name)), queries, nLast, zeros, coefs,
          tabs, cap, flags] [] kl
      else nl = fs (tailKey loop) ∧ kl = []) :
    RelAtInPE coreProgram fs cert rd Qn R (fun _ ↦ False) fp (fs name + (N + 2) + nl) name
      [cap, flags, coefs, queries, tabs, gen ^ N, oddG, nLast, zeros] [] kl := by
  set lk := ofK (Parameters.addressOfIndex (fp + fs name)) with hlk
  set Links : ℕ → Prop := fun i ↦ fp + fs name ≤ i ∧ i < fp + fs name + (N + 2) with hLinks
  set σ : Val := Val.ofArgs [cap, flags, coefs, queries, tabs, gen ^ N, oddG, nLast, zeros,
    word 4 0, gen ^ N * word 4 0, lk, word 0 0, word 1 0, word 1 0 + gen ^ N, word 1 0] with hσ
  set B1 : List Stmt :=
    [.atom (.const (.n 9) (word 4 0)), .atom (.mul (.n 10) (.n oqMN) (.n 9))] with hB1d
  set B2 : List Stmt := [.atom (.const (.n 12) (word 0 0)), .atom (.load (.n 12) (.n 11) 0),
    .atom (.const (.n 13) (word 1 0)), .atom (.add (.n 14) (.n 13) (.n oqMN)),
    .atom (.const (.n 15) (word 1 0))] with hB2d
  have hK15 : oqMK s = 15 := by rw [oqMK, ite_neg' hb0]
  have hLL : oqMLoopLinks s = 11 := by rw [oqMLoopLinks, ite_neg' hb0]
  have hbody : fm.body = (B1 ++ ([.atom (.hint (.allocDyn (.n 11) (.n 10)))] ++ B2) ++
      [.callIf (.n 14) loop (oqMCallArgs s 15)]) ++ [.ret []] := by
    rw [hbm, oqMainT, oqMainA, ite_neg' hb0, hK15]; rfl
  set Q := InR fun i ↦ R i ∨ Links i with hQ
  have hB1 : BlockOkQ rd σ Q B1 :=
    blockOkQ_of_quiet rfl fun a ha ↦ by
      simp only [hB1d, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
      rcases ha with rfl | rfl <;> rfl
  have hB2 : BlockOkQ rd σ Q B2 :=
    blockOkQ_cons.mpr ⟨atomOkQ_of_quiet rfl rfl, blockOkQ_cons.mpr
      ⟨atomOkQ_load (by show LoadHolds rd lk 0 (word 0 0); rw [word_zero]; exact hlink0)
        ((inR_ofK (R := Links) (b := fp + fs name) (off := 0) ⟨by omega, by omega⟩).mono
          fun _ ↦ Or.inr),
      blockOkQ_cons.mpr ⟨atomOkQ_of_quiet rfl rfl, blockOkQ_cons.mpr ⟨atomOkQ_of_quiet rfl rfl,
        blockOkQ_cons.mpr ⟨atomOkQ_of_quiet rfl rfl, blockOkQ_nil⟩⟩⟩⟩⟩
  have hK : IsInK (σ (.n 14)) := by
    show IsInK (word 1 0 + gen ^ N)
    rw [word_one]
    exact isInK_add (by simpa using gen_pow_isInK 0) (gen_pow_isInK N)
  have full := (((Run.block hB1).append ((Run.atom (Q := Q) (rd := rd) (σ := σ)
    (a := .hint (.allocDyn (.n 11) (.n 10))) trivial (fun _ _ _ e ↦ by cases e)).append
    (Run.block hB2))).congr rfl rfl rfl (rfl : _ = ([] : List Pop))).append
    (Run.callIf hK loop (oqMCallArgs s 15) kl)
  have hw := full.ret []
  rw [← hbody] at hw
  obtain ⟨eal, eald, eaddr, -, ecalls⟩ := oqMain0_parts hB1 hB2 (.n 11) (.n 10) (.n 14) loop
    (oqMCallArgs s 15)
  have hs10 : logG (σ (.n 10)) = N + 2 := by
    show logG (gen ^ N * word 4 0) = _
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, word_two_pow (by norm_num), ← pow_add,
      logG_gen_pow (by omega)]
  have hs14 : σ (.n 14) = 1 + gen ^ N := by
    show word 1 0 + gen ^ N = _
    rw [word_one]
  have htk := one_add_gen_pow (N := N) (by omega)
  rw [hs10] at eal
  have hargs : (oqMCallArgs s 15).map σ = [1, gen ^ N, lk, queries, nLast, zeros, coefs, tabs,
      cap, flags] := by
    simp only [oqMCallArgs, hLL, List.map_cons, List.map_nil]
    show [word 1 0, _, _, _, _, _, _, _, _, _] = _
    rw [word_one]
    rfl
  have h := relAtInPE_of_walk (P := coreProgram) (fs := fs) (cert := cert) (σ := σ) (rd := rd) (Q := Qn) hP
    (R := R) (D := fun _ ↦ False) (Dk := fun _ ↦ False) (fp := fp) (N := nl + 0)
    (pss := [] ++ [kl]) (args := [cap, flags, coefs, queries, tabs, gen ^ N, oddG, nLast, zeros])
    hfm (Or.inl hlm) (by rw [hpm]; rfl) hw rfl full.holds
    (by rw [eald, eal]; rfl) (fun q hq ↦ by rw [eaddr] at hq; cases hq) ?_ ?_
    (fun _ h ↦ h.elim) full.pops (hqm σ)
  · rw [eal] at h
    simpa using h
  · rw [ecalls, eal]
    refine kidsFromInPE_cons (Rk := Rl) (Dk := fun _ ↦ False)
      (fun i hi ↦ Or.inl ((hRl i hi).elim Or.inl fun h ↦ Or.inr (ownData_links h))) ?_
      (kidsFromInPE_nil fun _ h ↦ h.elim)
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero, List.map_nil]
    by_cases hN0 : N ≠ 0
    · rw [ite_pos' hN0] at hloop
      simp only [decide_eq_true (show σ (.n 14) ≠ 0 by rw [hs14]; exact htk.mpr hN0), ↓reduceIte,
        hargs]
      exact hloop
    · rw [ite_neg' hN0] at hloop
      simp only [decide_eq_false (show ¬ σ (.n 14) ≠ 0 by
        rw [hs14]; exact fun h ↦ hN0 (htk.mp h)), Bool.false_eq_true, ↓reduceIte]
      exact hloop
  · intro A hA
    obtain ⟨p, off, ⟨i, hi, hRi⟩, rfl⟩ := full.loads A hA
    rw [eal]
    exact ⟨i, hi, hRi.elim (fun h ↦ Or.inr (Or.inl h)) fun h ↦ Or.inl (ownData_links h)⟩

/-! ## `opening_queries`, level 0 -/

/-- **`opening_queries` at level 0, placed, with its pops**: its frame, its links of `2N + 2`
words, their first `0`; `opening_first` when `odd_g = g` (`odd = 1`), loading from the region and
the links, its claimed data `Df`; then its loop from `links·g^odd`, entered when `N ≠ 0`, which
loads from those and `Df`. -/
theorem oqMain1_relAtInP (hP : coreProgram.Wf) (fs : FnId → ℕ) (cert : FnId → V → ℕ) {s : Oq}
    (hb1 : s.base = 1) {name loop first : FnId} {fm : Fn}
    (hfm : coreProgram.find? name = some fm) (hpm : fm.params = oqMainParams)
    (hbm : fm.body = oqMainT s first loop) (hlm : coreProgram.loop name = false)
    {Qn : FnId → Val → Prop} (hqm : ∀ σ, Qn name σ) {R Rf Rl Df : ℕ → Prop} {fp N nl nf odd : ℕ} (hodd : odd ≤ 1)
    (hN : 2 * N + 2 < ordG)
    {cap flags coefs queries tabs nLast zeros : E} {kf kl : List Pop}
    (hlink0 : LoadHolds rd (ofK (Parameters.addressOfIndex (fp + fs name))) 0 0)
    (hRf : ∀ i, Rf i → R i ∨ (fp + fs name ≤ i ∧ i < fp + fs name + (2 * N + 2)))
    (hfirst : odd = 1 → RelAtInPE coreProgram fs cert rd Qn Rf Df
      (fp + fs name + (2 * N + 2)) nf first
      [cap, flags, coefs, queries, ofK (Parameters.addressOfIndex (fp + fs name)), tabs, nLast,
        zeros] [] kf)
    (hRl : ∀ i, Rl i →
      R i ∨ (fp + fs name ≤ i ∧ i < fp + fs name + (2 * N + 2)) ∨ (odd = 1 ∧ Df i))
    (hloop : if N ≠ 0 then
      RelAtInPE coreProgram fs cert rd Qn Rl
        (fun _ ↦ False) (fp + fs name + (2 * N + 2) + odd * nf) nl loop
        [1, gen ^ N, ofK (Parameters.addressOfIndex (fp + fs name)) * gen ^ odd, queries, nLast,
          zeros, coefs, tabs, cap, flags] [] kl
      else nl = fs (tailKey loop) ∧ kl = []) :
    RelAtInPE coreProgram fs cert rd Qn R (fun _ ↦ False) fp
      (fs name + (2 * N + 2) + (odd * nf + nl)) name
      [cap, flags, coefs, queries, tabs, gen ^ N, gen ^ odd, nLast, zeros] []
      ((if odd = 1 then kf else []) ++ kl) := by
  set lk := ofK (Parameters.addressOfIndex (fp + fs name)) with hlk
  set Links : ℕ → Prop := fun i ↦ fp + fs name ≤ i ∧ i < fp + fs name + (2 * N + 2) with hLinks
  set σ : Val := Val.ofArgs [cap, flags, coefs, queries, tabs, gen ^ N, gen ^ odd, nLast, zeros,
    gen ^ N * gen ^ N, word 2 0, gen ^ N * gen ^ N * word 2 0, word 2 0,
    gen ^ N * gen ^ N * word 2 0 * word 2 0, lk, word 0 0, word 1 0, gen ^ odd + word 1 0,
    word 2 0, lk * gen ^ odd, word 1 0, word 1 0 + gen ^ N, word 1 0] with hσ
  set B1 : List Stmt := [.atom (.mul (.n 9) (.n oqMN) (.n oqMN)),
    .atom (.const (.n 10) (word 2 0)), .atom (.mul (.n 11) (.n 9) (.n 10)),
    .atom (.const (.n 12) (word 2 0)), .atom (.mul (.n 13) (.n 11) (.n 12))] with hB1d
  set B2 : List Stmt := [.atom (.const (.n 15) (word 0 0)), .atom (.load (.n 15) (.n 14) 0),
    .atom (.const (.n 16) (word 1 0)), .atom (.add (.n 17) (.n oqMOdd) (.n 16))] with hB2d
  set B4 : List Stmt := [.atom (.const (.n 18) (word 2 0)),
    .atom (.assertEq (.n oqMOdd) (.n 18))] with hB4d
  set fargs : List V := [.n oqMCap, .n oqMFlags, .n oqMCoefs, .n oqMQueries, .n 14, .n oqMTabs,
    .n oqMNLast, .n oqMZeros] with hfargs
  set B3 : List Stmt := [.atom (.mul (.n 19) (.n 14) (.n oqMOdd)),
    .atom (.const (.n 20) (word 1 0)), .atom (.add (.n 21) (.n 20) (.n oqMN)),
    .atom (.const (.n 22) (word 1 0))] with hB3d
  have hK22 : oqMK s = 22 := by rw [oqMK, ite_pos' hb1]
  have hLL : oqMLoopLinks s = 19 := by rw [oqMLoopLinks, ite_pos' hb1]
  have hbody : fm.body = (B1 ++ ([.atom (.hint (.allocDyn (.n 14) (.n 13)))] ++ (B2 ++
      ([.ite (.n 17) [] (B4 ++ [.call first fargs []])] ++ B3))) ++
      [.callIf (.n 21) loop (oqMCallArgs s 22)]) ++ [.ret []] := by
    rw [hbm, oqMainT, oqMainA, ite_pos' hb1, hK22]; rfl
  set Q := InR fun i ↦ R i ∨ Links i with hQ
  have hB1 : BlockOkQ rd σ Q B1 :=
    blockOkQ_of_quiet rfl fun a ha ↦ by
      simp only [hB1d, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hB2 : BlockOkQ rd σ Q B2 :=
    blockOkQ_cons.mpr ⟨atomOkQ_of_quiet rfl rfl, blockOkQ_cons.mpr
      ⟨atomOkQ_load (by show LoadHolds rd lk 0 (word 0 0); rw [word_zero]; exact hlink0)
        ((inR_ofK (R := Links) (b := fp + fs name) (off := 0) ⟨by omega, by omega⟩).mono
          fun _ ↦ Or.inr),
      blockOkQ_cons.mpr ⟨atomOkQ_of_quiet rfl rfl, blockOkQ_cons.mpr ⟨atomOkQ_of_quiet rfl rfl,
        blockOkQ_nil⟩⟩⟩⟩
  have hB3 : BlockOkQ rd σ Q B3 :=
    blockOkQ_of_quiet rfl fun a ha ↦ by
      simp only [hB3d, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> rfl
  have hs17 : σ (.n 17) = gen ^ odd + 1 := by
    show gen ^ odd + word 1 0 = _
    rw [word_one]
  have hs21 : σ (.n 21) = 1 + gen ^ N := by
    show word 1 0 + gen ^ N = _
    rw [word_one]
  have hK17 : IsInK (σ (.n 17)) := by
    rw [hs17]; exact isInK_add (gen_pow_isInK odd) (by simpa using gen_pow_isInK 0)
  have hK21 : IsInK (σ (.n 21)) := by
    rw [hs21]; exact isInK_add (by simpa using gen_pow_isInK 0) (gen_pow_isInK N)
  have htk := one_add_gen_pow (N := N) (by omega)
  have hlargs : (oqMCallArgs s 22).map σ = [1, gen ^ N, lk * gen ^ odd, queries, nLast, zeros,
      coefs, tabs, cap, flags] := by
    simp only [oqMCallArgs, hLL, List.map_cons, List.map_nil]
    show [word 1 0, _, _, _, _, _, _, _, _, _] = _
    rw [word_one]
    rfl
  -- the loop's call, placed after `m0` words of earlier callees
  have hloopK : ∀ (R' Dacc : ℕ → Prop) (m0 : ℕ), odd * nf = m0 →
      (∀ i, R i ∨ Links i ∨ (odd = 1 ∧ Df i) → R' i ∨ Dacc i) →
      KidsFromInPE coreProgram fs cert rd σ Qn R' Dacc
        [⟨loop, oqMCallArgs s 22, [], decide (σ (.n 21) ≠ 0)⟩] [kl]
        (fp + fs name + (2 * N + 2) + m0) (nl + 0) (fun _ ↦ False) := by
    intro R' Dacc m0 hm0 hR'
    refine kidsFromInPE_cons (Rk := Rl) (Dk := fun _ ↦ False)
      (fun i hi ↦ hR' i (hRl i hi)) ?_ (kidsFromInPE_nil fun _ h ↦ h.elim)
    rw [← hm0]
    by_cases hN0 : N ≠ 0
    · rw [ite_pos' hN0] at hloop
      simp only [decide_eq_true (show σ (.n 21) ≠ 0 by rw [hs21]; exact htk.mpr hN0), ↓reduceIte,
        hlargs, List.map_nil]
      exact hloop
    · rw [ite_neg' hN0] at hloop
      simp only [decide_eq_false (show ¬ σ (.n 21) ≠ 0 by
        rw [hs21]; exact fun h ↦ hN0 (htk.mp h)), Bool.false_eq_true, ↓reduceIte]
      exact hloop
  -- the branch
  obtain ⟨eb, kb, hbr, hbal, hbald, hbaddr, hbruns, hkids⟩ : ∃ (eb : List Ev)
      (kb : List (List Pop)),
      Run rd σ Q (if σ (.n 17) = 0 then [] else B4 ++ [.call first fargs []]) eb kb
        (if odd = 1 then kf else []) ∧ allocs σ eb = [] ∧ allocDsts eb = [] ∧ addrs eb = [] ∧
        runs eb = [] ∧ ∀ R' : ℕ → Prop, (∀ i, R i ∨ Links i → R' i) →
          KidsFromInPE coreProgram fs cert rd σ Qn R' (fun _ ↦ False)
            (calls eb ++ [⟨loop, oqMCallArgs s 22, [], decide (σ (.n 21) ≠ 0)⟩]) (kb ++ [kl])
            (fp + fs name + (2 * N + 2)) (odd * nf + (nl + 0)) (fun _ ↦ False) := by
    rcases Nat.eq_zero_or_pos odd with rfl | hpos
    · have h0 : σ (.n 17) = 0 := by rw [hs17]; exact (gen_pow_add_one (by omega)).mpr rfl
      refine ⟨[], [], by rw [ite_pos' h0]; exact Run.nil, rfl, rfl, rfl, rfl, fun R' hR' ↦ ?_⟩
      have := hloopK R' (fun _ ↦ False) 0 (by omega) fun i hi ↦
        Or.inl (hR' i (hi.elim Or.inl fun h ↦ h.elim Or.inr fun h ↦ absurd h.1 (by omega)))
      simpa [calls] using this
    · obtain rfl : odd = 1 := by omega
      have h1 : σ (.n 17) ≠ 0 := by
        rw [hs17]; exact fun h ↦ absurd ((gen_pow_add_one (by omega)).mp h) (by omega)
      have hB4 : BlockOkQ rd σ Q B4 :=
        blockOkQ_cons.mpr ⟨atomOkQ_of_quiet rfl rfl, blockOkQ_cons.mpr
          ⟨atomOkQ_of_quiet (by
            show gen ^ 1 + word 2 0 = 0
            rw [pow_one, word_gen]; exact e_add_self _) rfl, blockOkQ_nil⟩⟩
      refine ⟨_, _, by
        rw [ite_neg' h1]
        exact ((Run.block hB4).append (Run.call first fargs [] kf)).congr rfl rfl rfl rfl,
        ?_, ?_, ?_, ?_, fun R' hR' ↦ ?_⟩
      · rw [allocs, List.filterMap_append, block_part (plainF_alloc σ) hB4]; rfl
      · rw [allocDsts, List.filterMap_append, block_part plainF_allocDst hB4]; rfl
      · rw [addrs, List.filterMap_append, block_part plainF_addr hB4]; rfl
      · rw [runs, List.filterMap_append, block_part plainF_run hB4]; rfl
      · have ec : calls (B4.flatMap (fmEvs σ) ++ [Ev.call first fargs []]) =
            [⟨first, fargs, [], true⟩] := by
          rw [calls_append', block_calls hB4]; rfl
        rw [ec, Nat.one_mul]
        have hf : if (⟨first, fargs, [], true⟩ : Call).taken then
            RelAtInPE coreProgram fs cert rd Qn Rf Df (fp + fs name + (2 * N + 2))
              nf first (fargs.map σ) (([] : List V).map σ) kf
            else nf = fs (tailKey first) ∧ kf = [] := by
          rw [ite_pos' rfl]; exact hfirst rfl
        refine kidsFromInPE_cons (fun i hi ↦ Or.inl (hR' i (hRf i hi))) hf ?_
        have := hloopK R' (fun i ↦ False ∨ ((⟨first, fargs, [], true⟩ : Call).taken = true ∧ Df i))
          nf (by omega) fun i hi ↦ hi.elim (fun h ↦ Or.inl (hR' i (Or.inl h))) fun h ↦
            h.elim (fun h ↦ Or.inl (hR' i (Or.inr h))) fun h ↦ Or.inr (Or.inr ⟨rfl, h.2⟩)
        simpa using this
  have full := ((((Run.block hB1).append ((Run.atom (Q := Q) (rd := rd) (σ := σ)
    (a := .hint (.allocDyn (.n 14) (.n 13))) trivial (fun _ _ _ e ↦ by cases e)).append
    ((Run.block hB2).append ((Run.ite hK17 hbr).append (Run.block hB3))))).congr rfl rfl
    (by simp : _ = kb) (by simp [blockPops, stmtPops, Atom.pops, Hint.pops, hB1d, hB2d, hB3d] :
      _ = (if odd = 1 then kf else [])))).append (Run.callIf hK21 loop (oqMCallArgs s 22) kl)
  have hw := full.ret []
  rw [← hbody] at hw
  obtain ⟨eal, eald, eaddr, -, ecalls⟩ := oqMain1_parts hB1 hB2 hB3 (.n 14) (.n 13) (.n 21)
    (.n 17) loop (oqMCallArgs s 22) hbal hbald hbaddr hbruns
  have hs13 : logG (σ (.n 13)) = 2 * N + 2 := by
    show logG (gen ^ N * gen ^ N * word 2 0 * word 2 0) = _
    rw [word_gen, ← pow_add, ← pow_succ, ← pow_succ,
      logG_gen_pow (lt_of_le_of_lt (by omega) hN)]
    omega
  rw [hs13] at eal
  have h := relAtInPE_of_walk (P := coreProgram) (fs := fs) (cert := cert) (σ := σ) (rd := rd) (Q := Qn) hP
    (R := R) (D := fun _ ↦ False) (Dk := fun _ ↦ False) (fp := fp) (N := odd * nf + (nl + 0))
    (pss := kb ++ [kl]) (args := [cap, flags, coefs, queries, tabs, gen ^ N, gen ^ odd, nLast, zeros])
    hfm (Or.inl hlm) (by rw [hpm]; rfl) hw rfl full.holds
    (by rw [eald, eal]; rfl) (fun q hq ↦ by rw [eaddr] at hq; cases hq) ?_ ?_
    (fun _ h ↦ h.elim) full.pops (hqm σ)
  · rw [eal] at h
    simpa using h
  · rw [ecalls, eal]
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
    have := hkids _ fun i hi ↦ hi.elim Or.inl fun h ↦
      Or.inr (ownData_links (cert := cert) (f := name) (fp := fp)
        (es := (B1.flatMap (fmEvs σ) ++ ([Ev.atom (.hint (.allocDyn (.n 14) (.n 13)))] ++
          (B2.flatMap (fmEvs σ) ++ ((Ev.inK (.n 17) :: eb) ++ B3.flatMap (fmEvs σ))))) ++
          [Ev.inK (.n 21), if σ (.n 21) = 0 then .skip loop (oqMCallArgs s 22)
            else .call loop (oqMCallArgs s 22) []]) h)
    simpa using this
  · intro A hA
    obtain ⟨p, off, ⟨i, hi, hRi⟩, rfl⟩ := full.loads A hA
    rw [eal]
    exact ⟨i, hi, hRi.elim (fun h ↦ Or.inr (Or.inl h)) fun h ↦ Or.inl (ownData_links h)⟩

end
end LeanVM.Guest.B1
