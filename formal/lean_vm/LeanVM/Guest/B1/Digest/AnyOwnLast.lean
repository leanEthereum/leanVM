/-
  LeanVM.Guest.B1.Digest.AnyOwnLast

  A last claims' node of the walk by hinted indices: its token accesses and spec decoration. It reads the record its
  state pointer names, unless fresh.
-/

module

public import LeanVM.Guest.B1.Digest.AnyOwnKinds

/-!
# The walk's last claims' tokens

`child_claim_list_last__L{k}_L{f}` on `[st, g^e, g^r, marks, last_g]`: continuing (`f = 0`), its one token access
reads the token of the record at `st` (offset `FS_TOKEN`) and its chain continues the state there; fresh (`f = 1`),
it reads none. `anyLast_own`: popping the indices of claims `S ..< S + k`, its accesses and, on every heap giving that
cell the state after the whole blocks `pre`, its decoration.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **A last claims' function's tokens** (`lastOwnOk` with any number of parameters): its one token load reads the
token its chain continues, at offset `FS_TOKEN` from its first parameter, fresh exactly when its chain is; its kinds
(`tb B`) as `KNode.of_paths` and the decoration's clauses need them. -/
noncomputable def anyLastOwnOk (fn : Fn) (m B : ℕ) (fresh : Bool) : Bool :=
  match atomsRet fn.body, fn.params with
  | some (as, vs), p0 :: _ =>
    let s := lastSpec fn m
    let l := as.map Stmt.atom
    decide (s.init.isNone = fresh) &&
      decide (sItems (tb B) [] l = match s.init with | some t => [.ld false t p0 fsToken] | none => []) &&
      decide (tokLoads (tb B) l = match s.init with | some t => [(t, p0, fsToken)] | none => []) &&
      s.spOk && noTokCopy (tb B) l && fn.params.all (fun v => !tb B v) && vs.all (fun v => !tb B v) &&
      (pathsKeep fn.body [([], s)]).all (fun v => !tb B v && !(Stmt.tmpsList fn.body).contains v) &&
      (pathsToks [([], s)]).all (tb B) &&
      (pathsK fn.body).all (fun p => p.1.all fun c => !tb B c.1 && !(Stmt.tmpsList fn.body).contains c.1)
  | _, _ => false

theorem ccaLast_ownOk : (List.range claimGroup).all (fun k => (List.range 2).all fun f =>
    anyLastOwnOk (ccaLastFn k f) (claimCells * k) (anyLastBits k f) (f == 1)) = true := by
  decide +kernel

theorem ccaLast_not_free : ∀ k < claimGroup, ∀ f < 2, ccaLastIdx k f + 1 ∉ freeFns := by
  decide +kernel

/-- **A last claims' node of the walk by hinted indices**: on `[st, g^e, g^r, marks, last_g]` popping the indices of
claims `S ..< S + k` of a child's list on the memory and returning the digest of `pre` and their cells (`pre` empty
when fresh), its accesses read the token at `st`'s record unless fresh, and every heap giving that cell the state
after `pre` decorates it. -/
theorem anyLast_own {tk : FnId → V → Bool} (hK : AnyKinds tk) {k f : ℕ} (hk : k < claimGroup) (hf : f < 2)
    {rdm : Reader} {t : Tree} {st mk lg : E} {eP rg Lr N S : ℕ} {o : ℕ → ℕ} {cells : List E} {mks : ℕ → E}
    {pre : List UInt8} (hpre : pre.length % rate = 0) (hfr : f = 1 → pre = []) (hn : t.name = ccaLastIdx k f + 1)
    (hv : t.Valid coreProgram rdm [st, gen ^ eP, gen ^ rg, mk, lg]
      (digestCells (keccak256 (pre ++ cellsBytes (cellsOf cells S k)))))
    (hpo : t.pops coreProgram rdm = idxPops o S k) (hmem : ChildMem rdm rg eP Lr N o cells mks)
    (hSk : S + k ≤ N) :
    t.accs coreProgram tk = (if f = 1 then [] else [(false, st.limb 0 * addressOfIndex fsToken)]) ∧
      ∀ H : K → KeccakState, (f = 0 → H (st.limb 0 * addressOfIndex fsToken) =
        absorbChunks (pre.length / rate) zeroState pre) → ∃ d, ∀ ins outs, t.KSpec coreProgram tk H d ins outs := by
  have hok := List.all_eq_true.mp (List.all_eq_true.mp ccaLast_ownOk k (List.mem_range.mpr hk)) f
    (List.mem_range.mpr hf)
  have hlo := List.all_eq_true.mp (List.all_eq_true.mp ccaLast_loadsOk k (List.mem_range.mpr hk)) f
    (List.mem_range.mpr hf)
  have hfam := ccaLast_famOk
  simp only [lastFamOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hfam
  have hlast := hfam.2 k hk f hf
  have htk : ∀ v, tk (ccaLastIdx k f + 1) v = tb (anyLastBits k f) v := hK.2.2.2.2.2.2 k hk f hf
  obtain ⟨as, vs, has⟩ : ∃ as vs, atomsRet (ccaLastFn k f).body = some (as, vs) := by
    unfold anyLastOwnOk at hok
    split at hok
    · exact ⟨_, _, by assumption⟩
    · exact absurd hok (by simp)
  obtain ⟨p0, ps, hpar⟩ : ∃ p0 ps, (ccaLastFn k f).params = p0 :: ps := by
    unfold anyLastOwnOk at hok
    split at hok
    · exact ⟨_, _, by assumption⟩
    · exact absurd hok (by simp)
  unfold anyLastOwnOk at hok
  rw [has, hpar] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, and_assoc] at hok
  obtain ⟨hfresh, hsi, htl, hsp, hcp, hpa, hvs, hkp, htks, hgd⟩ := hok
  have hbody : (ccaLastFn k f).body = as.map Stmt.atom ++ [.ret vs] := atomsRet_eq has
  have hstruct : ∀ σ, walk σ (ccaLastFn k f).body = .ret ((as.map Stmt.atom).flatMap (flEvs σ)) vs := fun σ => by
    rw [atoms_flEvs, hbody, vp_walk_atoms]
    simp [walk, walk1, Out.seq, Out.pre]
  have hfind := ccaLast_find (f := f) hk
  have hfree : ccaLastIdx k f + 1 ∉ freeFns := ccaLast_not_free k hk f hf
  cases t with
  | phantom => exact hv.elim
  | node g σ bufs ks =>
    simp only [Tree.name] at hn
    subst g
    have hv1 := hv
    obtain ⟨fn', hf', hp, es, vs', hw, hr', hes, hkv⟩ := hv
    rw [hfind, Option.some.injEq] at hf'
    subst hf'
    have hw0 := hw
    rw [hstruct σ, Out.ret.injEq] at hw0
    obtain ⟨rfl, rfl⟩ := hw0
    rw [atoms_flEvs, vp_calls_atoms] at hkv
    obtain rfl : ks = [] := by
      cases ks with
      | nil => rfl
      | cons _ _ => exact hkv.elim
    have hp0 : σ p0 = st := by
      rw [hpar, List.map_cons] at hp
      exact (List.cons.inj hp).1
    have hat : ∀ a ∈ as, a.Holds rdm σ := fun a ha =>
      hes (.atom a) (by rw [atoms_flEvs]; exact List.mem_map_of_mem ha)
    have hw' : walk σ (ccaLastFn k f).body = .ret (as.map Ev.atom) vs := by rw [hstruct σ, atoms_flEvs]
    have hpops : (as.flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ)) = idxPops o S k := by
      rw [← flatMap_atom_pops, ← hpo, Tree.pops_node hfind hw', ← vp_evPops_atoms,
        ← splice_nil_of_calls _ (vp_calls_atoms as)]
      rfl
    have hvals : (ccaLastSpec k f).vals σ = cellsOf cells S k := anyLast_vals hlo has hat hp hpops hmem hSk
    set S0 := absorbChunks (pre.length / rate) zeroState pre with hS0
    have hn' : pre.length = rate * (pre.length / rate) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hpre)).symm
    have hinit0 : (ccaLastSpec k f).init = none → S0 = zeroState := fun h => by
      have : f = 1 := by
        have := hfresh; rw [h] at this; simp at this
        rcases (by omega : f = 0 ∨ f = 1) with rfl | rfl
        · simp at this
        · rfl
      rw [hS0, hfr this]; rfl
    set sp := (ccaLastSpec k f).spOf σ S0
    have hspS : (ccaLastSpec k f).Sp sp σ S0 := ChainSpec.sp_spOf hsp σ hinit0
    have htk' : tk (ccaLastIdx k f + 1) = tb (anyLastBits k f) := funext htk
    have hknode : KNode coreProgram tk (ccaLastIdx k f + 1) σ sp [] := by
      simp only [lastOk, Bool.and_eq_true] at hlast
      refine KNode.of_paths hfind hfree hlast.1.1 hlast.1.2 (fun v hv => ?_) (fun p hp c hc => ?_)
        (fun v hv => by rw [htk]; exact htks v hv) (hstruct σ) fun gs hgs _ _ _ _ _ => ?_
      · refine ⟨by rw [htk]; exact (hkp v hv).1, ?_⟩
        simp only [Program.temps, hfind]; exact (hkp v hv).2
      · rw [← pathsK_eq] at hp
        refine ⟨by rw [htk]; exact (hgd p hp c hc).1, ?_⟩
        simp only [Program.temps, hfind]; exact (hgd p hp c hc).2
      · rw [List.mem_singleton] at hgs
        subst hgs
        refine ⟨S0, hspS, fun hfin => ChainSpec.lastOut_of_digest hfin hlast.2 (by simp [lastSpec, hashSpec]) hn' ?_⟩
        rw [hr', hvals]
    have hacc : (Memory.Tree.node (ccaLastIdx k f + 1) σ bufs []).accs coreProgram tk =
        if f = 1 then [] else [(false, st.limb 0 * addressOfIndex fsToken)] := by
      rw [accs_node hfind (hstruct σ), hpar, evAccs_flat _ _ _ (all_atom_sFlat as)]
      have hnil : (p0 :: ps).filter (tk (ccaLastIdx k f + 1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro v hv
        simp [htk, hpa v hv]
      rw [hnil, htk', hsi]
      cases hi : (ccaLastSpec k f).init with
      | none =>
        have : f = 1 := by
          have := hfresh; rw [hi] at this; simp at this
          rcases (by omega : f = 0 ∨ f = 1) with rfl | rfl
          · simp at this
          · rfl
        simp [this, realize]
      | some t0 =>
        have : f = 0 := by
          have := hfresh; rw [hi] at this; simp at this
          rcases (by omega : f = 0 ∨ f = 1) with rfl | rfl
          · rfl
          · simp at this
        simp only [this, realize, ldAddr, hp0]
        rfl
    refine ⟨hacc, fun H hH => ⟨.node sp [] [], fun ins outs => ?_⟩⟩
    rw [Tree.KSpec]
    refine ⟨hknode, ccaLastFn k f, (as.map Stmt.atom).flatMap (flEvs σ), vs, hfind, hstruct σ,
      fun i p hp' ht => ?_, fun i p hp' ht => ?_, fun x y hx ht => ?_, fun x p off hx ht => ?_,
      by rw [atoms_flEvs, vp_calls_atoms]; trivial⟩
    · rw [hpar] at hp'
      rw [htk, hpa p (List.mem_of_getElem? hp')] at ht; cases ht
    · rw [htk, hvs p (List.mem_of_getElem? hp')] at ht; cases ht
    · have := List.all_eq_true.mp hcp _ (atom_mem_flat (all_atom_sFlat as) hx)
      rw [htk] at ht
      revert this; simp [ht]
    · rw [htk] at ht
      have hm := mem_tokLoads (atom_mem_flat (all_atom_sFlat as) hx) ht
      rw [htl] at hm
      cases hi : (ccaLastSpec k f).init with
      | none => rw [hi] at hm; simp at hm
      | some t0 =>
        rw [hi] at hm
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, rfl⟩ := hm
        have hf0 : f = 0 := by
          have := hfresh; rw [hi] at this; simp at this
          rcases (by omega : f = 0 ∨ f = 1) with rfl | rfl
          · rfl
          · simp at this
        rw [hspS.1 _ hi, hp0, hH hf0]

end

end LeanVM.Guest.B1.Digest
