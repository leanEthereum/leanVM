/-
  LeanVM.Guest.B1.VerifySub.SubKO

  `verify_sub` complete on an honest child by a node exact at every node, decorated on its token accesses and covered
  by owners, given its callees with token values so.
-/

module

public import LeanVM.Guest.B1.VerifySub.CompleteBTE
public import LeanVM.Guest.B1.VerifySub.SubKSpec
public import LeanVM.Guest.B1.VerifySub.SubKPlain
public import LeanVM.Guest.B1.Common.KSlot
public import LeanVM.Guest.B1.Common.MonoP
public import LeanVM.Guest.Memory.RetokWin
public import LeanVM.Guest.B1.Fs.SqueezePointKNode
public import LeanVM.Guest.B1.Fs.MessageKNodeC
import LeanVM.Guest.B1.Whir.WhKinds
import LeanVM.Guest.B1.Common.PathKeccak
import LeanVM.Guest.B1.Exact.GPower
import LeanVM.Guest.B1.Bits.BusGrindPlacedE
import LeanVM.Guest.B1.Bits.Log2PlacedAll
import LeanVM.Guest.Budget.BoundedE
import LeanVM.Guest.Exact.Kids
import LeanVM.Guest.B1.VerifySub.CompleteB
import LeanVM.Guest.B1.VerifySub.H.KidsB
import LeanVM.Guest.B1.VerifySub.H.Vt
import LeanVM.Guest.B1.VerifySub.H.Runs
import LeanVM.Guest.B1.Ring.CompleteB
import LeanVM.Guest.B1.VerifySub.Body
import LeanVM.Guest.Data.ValNames.«verify_sub»

/-!
# `verify_sub`, decorated

`verify_sub` takes and returns no token. Its three chains run from the seed, the bus grind's permutation and the
sponge `verify_keccak` leaves; its callees with token values continue them: `squeeze_point_from` from the first chain's
end (`S.oodSt`) to the out-of-domain sponge (`S.sZ`), `opening_message` from there to the bus grind's permutation,
`verify_bus_gkr` from the second chain's end (`S.s3`) to the tables' start (`S.H.S`), `verify_tables` to their end
(`S.H.S'`), `verify_shift` to the shift's end (`S.sSh`), `verify_keccak` to the third chain's start, `open_stacked` from
the third chain's end (`S.s7.perm`). `ChildSegs.vsIO`: those states, by call; `ChildSegs.vsD`: the states of the tokens
the callees return off the chains.

`ChildSegs.vs_ko`: a valid placed node of `verify_sub` on the honest valuation, whose entered callees are `KSlot` at
their states of `vsIO`, is `Main.KO` (`Tree.KSpecAcc.nodeIO` on `vs_knodeSp`'s decoration, the callees' token cells
apart by `accs_kids_pairwise_win`). `VsKidK`: a callee with token values on every honest child, exact and `KSlot`
at its states. `vs_kidsDepBPRK`: `vs_kidsDepBPRE` with every callee `KSlot` at its states (the plain ones by
`vs_kslot_plain`, `squeeze_point_from` and `opening_message` by their decorated nodes). `verify_sub_completeBTGK`:
`verify_sub_completeBTGE`'s tree, also `Main.KO`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory LeanVM.Guest.EndExec

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## The states -/

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **The states `verify_sub`'s callees are decorated at**, by call: their token parameters' and returns'. -/
noncomputable def vsIO : List ((ℕ → KeccakState) → (ℕ → KeccakState) → Prop) :=
  [fun _ _ => True, fun _ _ => True, fun _ _ => True, fun _ _ => True, fun _ _ => True,
    fun ins outs => ins 0 = S.oodSt ∧ outs 0 = S.sZ.state,
    fun ins outs => ins 0 = S.sZ.state ∧ outs 2 = S.busSt,
    fun _ _ => True,
    fun ins outs => ins 0 = S.s3.state ∧ outs 0 = S.H.S,
    fun ins outs => ins 0 = S.H.S ∧ outs 0 = S.H.S',
    fun ins outs => ins 0 = S.H.S' ∧ outs 0 = S.sSh.state,
    fun ins outs => ins 0 = S.sSh.state ∧ outs 0 = S.s6.perm,
    fun _ _ => True,
    fun ins _ => ins 1 = S.s7.perm,
    fun _ _ => True]

/-- **The states of the tokens `verify_sub`'s callees return off its chains**: `squeeze_point_from`'s (`273`),
`verify_bus_gkr`'s (`341`), `verify_tables`' (`383`), `verify_shift`'s (`398`). -/
noncomputable def vsD : V → KeccakState := fun v =>
  if v = .n 273 then S.sZ.state else if v = .n 341 then S.H.S else if v = .n 383 then S.H.S' else S.sSh.state

end ChildSegs

/-! ## The chains' ends -/

theorem permChainEnd_mem {σ : Val} : ∀ {S : KeccakState} {ps : List PermSpec} {p : PermSpec},
    ps.getLast? = some p → (p.t', permChainEnd σ S ps) ∈ chainStates σ S ps
  | _, [], _, h => by simp at h
  | S, [q], p, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    simp [chainStates, permChainEnd]
  | S, q :: r :: rs, p, h => by
    rw [List.getLast?_cons_cons] at h
    rw [chainStates, permChainEnd]
    exact List.mem_cons_of_mem _ (permChainEnd_mem h)

/-- **`chainsSpOf` at a chain's last token** is the state the chain ends at. -/
theorem chainsSpOf_end {σ : Val} {S : ℕ → KeccakState} {cs : List (List PermSpec)} (dflt : V → KeccakState)
    (hnd : ((List.range cs.length).flatMap fun k => chainToks (cs.getD k [])).Nodup) {k : ℕ} (hk : k < cs.length)
    {v : V} (hl : (cs.getD k []).getLast?.map PermSpec.t' = some v) :
    chainsSpOf σ S cs dflt v = permChainEnd σ (S k) (cs.getD k []) := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hl
  have hm : (p.t', permChainEnd σ (S k) (cs.getD k [])) ∈ chainsAssoc σ S cs :=
    List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_append_right _ (permChainEnd_mem hp)⟩
  have hnd' : ((chainsAssoc σ S cs).map Prod.fst).Nodup := by rw [chainsAssoc_keys]; exact hnd
  simp only [chainsSpOf, lookup_of_mem_nodup hnd' hm, Option.getD_some]

theorem vs_chainLasts : (vsChains.getD 0 []).getLast?.map PermSpec.t' = some (.n 217) ∧
    (vsChains.getD 1 []).getLast?.map PermSpec.t' = some (.n 338) ∧
    (vsChains.getD 2 []).getLast?.map PermSpec.t' = some (.n 1044) := by decide +kernel

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **`verify_sub`'s decoration at its chains' ends**: the out-of-domain grind's permutation, the bus's last squeeze,
the batching challenge's squeeze. -/
theorem vs_spEnds (hbl : bytecode.length = 2 ^ 23) {b sqE outE : ℕ} {outs : List (List E × Main.Layout)}
    {rd : Reader} (hB : Main.MemL rd (bufL b (vsSizes) S.ownW))
    (h11 : (outs.getD 11 ([], [])).1.getD 1 0 = ptr (S.cK (bases b (vsSizes))) * gen ^ S.xsKk.length)
    (D : V → KeccakState) :
    S.vsSp (vsσ rd (vsW S.kw (bases b (vsSizes)) outs) (vsArgs iv c sqE outE)) D (.n 217) = S.oodSt ∧
      S.vsSp (vsσ rd (vsW S.kw (bases b (vsSizes)) outs) (vsArgs iv c sqE outE)) D (.n 338) = S.s3.state ∧
      S.vsSp (vsσ rd (vsW S.kw (bases b (vsSizes)) outs) (vsArgs iv c sqE outE)) D (.n 1044) = S.s7.perm := by
  obtain ⟨-, -, he0, eR⟩ := S.vs_chainsDataE hbl b sqE outE hB h11
  have hlen : vsChains.length = 3 := by rw [vs_chains]; rfl
  obtain ⟨l0, l1, l2⟩ := vs_chainLasts
  have g1 : vsChains.getD 1 [] = (List.range 16).map vsSq1 := by rw [vs_chains]; rfl
  have g2 : vsChains.getD 2 [] = vsRing0 :: (List.range 16).map vsSq2 := by rw [vs_chains]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [vsSp, chainsSpOf_end D vs_toks_nodup (by omega) l0, show vsChains.getD 0 [] = vsChain0 by rw [vs_chains]; rfl]
    exact he0
  · rw [vsSp, chainsSpOf_end D vs_toks_nodup (by omega) l1, g1, permChainEnd_squeezesMap vsSq1 (fun _ => rfl) 15,
      ChildSegs.vsSq, squeezeN_succ_snd 15, show S.vsS 1 = S.busSt from rfl, ← (S.bus_inv hbl).2.2.2]
  · rw [vsSp, chainsSpOf_end D vs_toks_nodup (by omega) l2, g2, permChainEnd, eR,
      permChainEnd_squeezesMap vsSq2 (fun _ => rfl) 15, ChildSegs.vsSq, squeezeN_succ_snd 15,
      ← S.ring_inv.2.2.2.1, squeeze_snd]

end ChildSegs

/-! ## The node -/

/-- Callees' trees satisfying their predicates, through a fact of each entered call and its tree. -/
theorem kidsT_zip_of {G : Call → Tree → Prop} : ∀ {cs : List Call} {Ts : List (Tree → Prop)} {ks : List Tree},
    KidsT cs Ts ks → List.Forall₂ (fun c T => ∀ k, c.taken = true → T k → G c k) cs Ts →
    ∀ c k, (c, k) ∈ cs.zip ks → c.taken = true → G c k
  | c :: cs, T :: Ts, k :: ks, ⟨h1, h2⟩, .cons hg hgs, c', k', hm, ht => by
    rcases List.mem_cons.mp hm with e | hm
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact hg _ ht (h1 ht)
    · exact kidsT_zip_of h2 hgs c' k' hm ht
  | [], _, _, _, _, _, _, hm, _ => by simp at hm
  | _ :: _, _, [], _, _, _, _, hm, _ => by simp at hm
  | _ :: _, [], _ :: _, _, h, _, _, _, _ => nomatch h

/-- An atom of `verify_sub` that copies or loads no token. -/
noncomputable def vsNoTokB (a : Atom) : Bool :=
  match a with
  | .copy x _ => !guestTk fn_idx% «verify_sub» x
  | .load x _ _ => !guestTk fn_idx% «verify_sub» x
  | _ => true

theorem vs_noTokAtoms : Stmt.atomsAll vsNoTokB (fn% «verify_sub»).body = true := by decide +kernel

theorem vs_params_noTok : ∀ p ∈ (fn% «verify_sub»).params, guestTk fn_idx% «verify_sub» p = false := by
  decide +kernel

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **A valid placed node of `verify_sub` on the honest valuation is decorated on its token accesses and covered**,
its entered callees `KSlot` at their states (`vsIO`), its words past its block at most the order of `g`. -/
theorem vs_ko (hbl : bytecode.length = 2 ^ 23) {b sqE outE : ℕ} {outs : List (List E × Main.Layout)}
    {rd : Reader} (hB : Main.MemL rd (bufL b (vsSizes) S.ownW))
    (h11 : (outs.getD 11 ([], [])).1.getD 1 0 = ptr (S.cK (bases b (vsSizes))) * gen ^ S.xsKk.length) {σ : Val}
    (hσ : σ = vsσ rd (vsW S.kw (bases b (vsSizes)) outs) (vsArgs iv c sqE outE)) (hdo : ∀ s ∈ vsCPre, DispOk σ s)
    {bufs : List ℕ} {ks : List Tree} {args rets : List E} {p : ℕ × ℕ}
    (hv : (Memory.Tree.node fn_idx% «verify_sub» σ bufs ks).Valid coreProgram rd args rets)
    (hb : (Memory.Tree.node fn_idx% «verify_sub» σ bufs ks).BufsOk coreProgram)
    (hp : (Memory.Tree.node fn_idx% «verify_sub» σ bufs ks).Placed coreProgram fs cert p)
    (hpb : p.1 + (Memory.Tree.node fn_idx% «verify_sub» σ bufs ks).block fs coreProgram.loop ≤ p.2)
    (htot : (Memory.Tree.node fn_idx% «verify_sub» σ bufs ks).total fs ≤
      2 ^ 64 - 1 + (Memory.Tree.node fn_idx% «verify_sub» σ bufs ks).block fs coreProgram.loop)
    (hK : KidsT (flatCalls vsCPre σ) (S.vsIO.map KSlot) ks) :
    Main.KO (Memory.Tree.node fn_idx% «verify_sub» σ bufs ks) := by
  obtain ⟨hkn, -, -, h279, h404, hoff⟩ := S.vs_knodeSp hbl (sqE := sqE) (outE := outE) hB h11 S.vsD
  obtain ⟨h217, h338, h1044⟩ := S.vs_spEnds hbl (sqE := sqE) (outE := outE) hB h11 S.vsD
  rw [← hσ] at hkn h279 h404 hoff h217 h338 h1044
  set sp := S.vsSp σ S.vsD with hsp
  have h279' : sp (.n 279) = S.busSt := h279
  have h404' : sp (.n 404) = S.s6.perm := h404
  have h273 : sp (.n 273) = S.sZ.state := (hoff _ (by simp)).trans (by simp [vsD])
  have h341 : sp (.n 341) = S.H.S := (hoff _ (by simp)).trans (by simp [vsD])
  have h383 : sp (.n 383) = S.H.S' := (hoff _ (by simp)).trans (by simp [vsD])
  have h398 : sp (.n 398) = S.sSh.state := (hoff _ (by simp)).trans (by simp [vsD])
  -- each entered callee at its states
  have hG : ∀ c k, (c, k) ∈ (flatCalls vsCPre σ).zip ks → c.taken = true →
      k.KSpecAcc coreProgram guestTk (spAt sp c.args) (spAt sp c.rets) ∧ k.TokCover coreProgram guestTk := by
    refine kidsT_zip_of hK ?_
    rw [flatCalls, vs_calls]
    simp only [vsCallSkL, vsResolve, List.map_cons, List.map_nil, Main.mkCall, vsIO, List.forall₂_cons,
      List.Forall₂.nil, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact fun k _ h => ⟨h.acc (by simp [spAt, vsNs, h217, h273, h279', h338, h341, h383, h398, h404', h1044]),
        h.2⟩
  -- the walk
  have hw0 : walk σ (fn% «verify_sub»).body = .ret (vsCPre.flatMap (flEvs σ)) [] := by
    rw [vs_body, vsT_splitPre]; exact walk_flat σ [] vsCPre vs_cflat hdo
  have hcalls : calls (vsCPre.flatMap (flEvs σ)) = flatCalls vsCPre σ := (flat_parts σ vsCPre vs_cflat).2.2.2.1
  have hpath : ∀ fn es vs, coreProgram.find? fn_idx% «verify_sub» = some fn → walk σ fn.body = .ret es vs →
      fn = fn% «verify_sub» ∧ es = vsCPre.flatMap (flEvs σ) ∧ vs = [] := by
    intro fn es vs hf hw
    rw [find_vs, Option.some.injEq] at hf
    subst hf
    rw [hw0] at hw
    obtain ⟨rfl, rfl⟩ := Out.ret.inj hw
    exact ⟨rfl, rfl, rfl⟩
  have hatoms : ∀ a, Ev.atom a ∈ vsCPre.flatMap (flEvs σ) → vsNoTokB a = true := by
    have h := walk_atomsAll (σ := σ) vs_noTokAtoms
    rw [hw0] at h
    exact h
  have hld : ∀ x p off, Ev.atom (.load x p off) ∈ vsCPre.flatMap (flEvs σ) →
      guestTk fn_idx% «verify_sub» x = false := fun x p off h => by
    simpa [vsNoTokB] using hatoms _ h
  have hcp : ∀ x y, Ev.atom (.copy x y) ∈ vsCPre.flatMap (flEvs σ) →
      guestTk fn_idx% «verify_sub» x = false := fun x y h => by
    simpa [vsNoTokB] using hatoms _ h
  -- the callees covered, owners, apart
  obtain ⟨fn0, hf0, -, es0, vs0, hw0', -, -, hkv⟩ := id hv
  obtain ⟨rfl, rfl, rfl⟩ := hpath fn0 es0 vs0 hf0 hw0'
  rw [hcalls] at hkv
  have hkc : ∀ k ∈ ks, k.TokCover coreProgram guestTk := by
    intro k hk
    obtain ⟨c, hc⟩ := kidsValid_zip_mem hkv hk
    by_cases ht : c.taken = true
    · exact (hG c k hc ht).2
    · obtain ⟨g, σ', rfl⟩ := kidsValid_zip_phantom hkv hc ht
      rw [Tree.TokCover]; trivial
  have hown := kids_tokOwn_win hv hb hp hpb htot hkc
  have hdis := accs_kids_pairwise_win hp hb hpb htot fun k hk a ha => (hown k hk).1 a ha
  obtain ⟨Hp, hs, hd⟩ := Tree.KSpecAcc.nodeIO hv hkn (fun _ _ => True) (fun fn es vs hf hw => by
    obtain ⟨rfl, rfl, rfl⟩ := hpath fn es vs hf hw
    refine ⟨fun _ _ _ => ⟨fun i q hq ht => ?_, fun i q hq => by simp at hq⟩,
      (fun x y hxy ht => by rw [hcp x y hxy] at ht; cases ht), fun x q off hx => hld x q off hx,
      fun c k hz ht => by rw [hcalls] at hz; exact (hG c k hz ht).1⟩
    rw [vs_params_noTok q (List.mem_of_getElem? hq)] at ht
    cases ht) hdis
  refine ⟨⟨Hp, hs, fun H hH => let ⟨d, hd'⟩ := hd H hH; ⟨d, fun ins outs => hd' ins outs trivial⟩⟩,
    Tree.TokCover.nodeNoLoad hv fun fn es vs hf hw => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := hpath fn es vs hf hw
  exact ⟨hld, fun c k hz ht => by rw [hcalls] at hz; exact (hG c k hz ht).2⟩

/-! ## The callees -/

/-- **`opening_message__L1_L1`'s message ends at the bus grind's permutation**, from the out-of-domain sponge. -/
theorem omState_bus : omState S.sZ.state [S.oodV] (some S.busN) = S.busSt := by
  rw [omState, busSt, S.ood_inv.2.2.2, ← fs_eta S.sZ_pend]
  rfl

/-- **`squeeze_point_from` on the honest child by its decorated node**: `spf_kid`'s callee, exact, `KSlot` from the
first chain's end to the out-of-domain sponge. -/
theorem spf_kidK (κ : ℕ) (W : VsWordsOs fs) (bs : List ℕ) (t t' : E) :
    CompleteAtDTBR fs cert κ (squeezeNames.getD (S.μs - 20) 0) [(vb bs 6, S.oodZ)]
      [t, challengeOf S.oodSt, ptr (vb bs 6)] (Returns [t'])
      (fun rd tr => (True ∧ tr.Every (ExactAt coreProgram rd)) ∧
        KSlot (fun ins outs => ins 0 = S.oodSt ∧ outs 0 = S.sZ.state) tr) (armMax W.Kst squeezeNames) := by
  have hμ1 : 20 ≤ S.μs := S.hmu20
  have hμ2 : S.μs ≤ 30 := S.hmu30
  have hm := squeezeName_mem hμ1 hμ2
  have e := squeezeName_eq hμ1 hμ2
  have hn := spf_mem hμ1 hμ2
  have hT : TotalLe coreProgram fs (spfName S.μs) fun _ ↦ W.Kst (squeezeNames.getD (S.μs - 20) 0) := by
    rw [← e]; exact W.hst _ (List.mem_append_left _ (List.mem_append_right _ hm))
  have hx : ExactFreeG (spfName S.μs) := e ▸ squeeze_exactFree _ hm
  have hl : spfName S.μs ∈ vsLeafFns := e ▸ List.mem_append_left _ hm
  rw [e]
  refine ((spf_kidBK (cert := cert) hn κ hT S.oodSt t t' (challengeOf S.oodSt) (ptr (vb bs 6))
    (Lin := [(vb bs 6, S.oodZ)]) fun rd _ hL => hL (_, _) List.mem_cons_self).toR.andEvery
    (everyOn_exactOk (.free hx))).monoV (le_armMax W.Kst hm) fun rd tr rets hv ⟨⟨htr, hD⟩, hE⟩ => ?_
  refine ⟨⟨trivial, hE⟩, ⟨fun _ => none, fun _ h => by simp at h, fun H _ => ⟨.node (spfSp S.μs S.oodSt) [] [],
    fun ins outs hio => ?_⟩⟩, vs_cover_leaf hv hl (by rw [htr]; rfl)⟩
  rw [htr]
  exact spf_kspec hn (spf_kinds _ hn) hD hio.1 hio.2

/-- **`opening_message__L1_L1` on the honest child by its decorated node**: `om_kid`'s callee, exact, `KSlot` from
the out-of-domain sponge to the bus grind's permutation. -/
theorem om_kidK (κ : ℕ) (W : VsWordsOs fs) (bs : List ℕ) (t t' : E) :
    CompleteAtDTBR fs cert κ fn_idx% «opening_message__L1_L1»
      [(vb bs 1 + 11, [S.oodV, S.busN]), (vb bs 7, [S.oodV])] [t, ptr (vb bs 1) * gen ^ 11, ptr (vb bs 7)]
      (Returns [challengeOf S.busSt, powCell S.busSt, t', ptr (cG bs)])
      (fun rd tr => (True ∧ tr.Every (ExactAt coreProgram rd)) ∧
        KSlot (fun ins outs => ins 0 = S.sZ.state ∧ outs 2 = S.busSt) tr)
      (W.Kst fn_idx% «opening_message__L1_L1») := by
  have hp : ((1, 1) : ℕ × ℕ) ∈ omDeployed := by simp [omDeployed]
  have e2 : ptr (vb bs 1) * gen ^ 11 * gen ^ (((1, 1) : ℕ × ℕ).1 + 1) = ptr (cG bs) := by
    rw [mul_assoc, ← pow_add]; exact ofK_addr_mul_gen_pow _ _
  have hT : TotalLe coreProgram fs (omName (1, 1)) fun _ ↦ W.Kst fn_idx% «opening_message__L1_L1» := by
    rw [omName_11]; exact W.hst _ mem_stOm
  have h := om_kidBK (cert := cert) hp rfl κ hT S.sZ.state [S.oodV] S.busN t t' (ptr (vb bs 1) * gen ^ 11)
    (ptr (vb bs 7)) rfl (Lin := [(vb bs 1 + 11, [S.oodV, S.busN]), (vb bs 7, [S.oodV])]) fun rd _ hL =>
      ⟨by rw [ofK_addr_mul_gen_pow]; exact hL (_, _) List.mem_cons_self,
        hL (_, _) (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  have hk : omName (1, 1) ∈ vsLeafFns := by rw [omName_11]; simp [vsLeafFns]
  have hx : ExactFreeG (omName (1, 1)) := by rw [omName_11]; exact om_exactFree
  rw [← omName_11]
  refine (((h.toR.monoOut fun r L ho => ⟨by rw [ho.1, omState_bus, e2], ho.2⟩).andEvery
    (everyOn_exactOk (.free hx))).monoV le_rfl fun rd tr rets hv ⟨⟨σ, htr, hD⟩, hE⟩ => ?_)
  refine ⟨⟨trivial, hE⟩, ⟨fun _ => none, fun _ h => by simp at h, fun H _ =>
    ⟨.node (omSp 1 S.sZ.state [S.oodV] S.busN) [] [], fun ins outs hio => ?_⟩⟩, vs_cover_leaf hv hk (by rw [htr]; rfl)⟩
  rw [htr]
  exact om_kspec hp (om_kinds _ hp) hD hio.1 (by rw [hio.2, omState_bus])

end ChildSegs

/-- **`verify_sub`'s callee at position `j`, of `f`, on every honest child within `B` words**, by trees exact at every
node and decorated at their states (`vsIO`). -/
def VsKidK (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ j : ℕ) (f : FnId) (B : ℕ) : Prop :=
  ∀ {bytecode : List K}, bytecode.length = 2 ^ 23 → ∀ {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (bs : List ℕ) (sqE : ℕ) (tk : ℕ → E) (Q : VsKidSlots) (pv : List (List E × Main.Layout)),
    CompleteAtDTBR fs cert κ f ((S.kids bs sqE tk Q).getD j noKid pv).Lin
      ((S.kids bs sqE tk Q).getD j noKid pv).args ((S.kids bs sqE tk Q).getD j noKid pv).Out
      (fun rd t => t.Every (ExactAt coreProgram rd) ∧ KSlot (S.vsIO.getD j fun _ _ => True) t) B

/-- **`verify_sub`'s callees' predicates, each tree also `KSlot` at its states `IOs`.** -/
noncomputable def vsPsRK (W : VsWordsOs fs) (Pcp Pvt Pos : Reader → Tree → Prop)
    (IOs : List ((ℕ → KeccakState) → (ℕ → KeccakState) → Prop)) : List (Reader → Tree → Prop) :=
  List.zipWith (fun P IO rd t => P rd t ∧ KSlot IO t) (vsPsRE W Pcp Pvt Pos) IOs

/-- Named predicates with `KSlot`s give the `KSlot`s and the predicates. -/
theorem namedP_zipK {rd : Reader} : ∀ (ns : List FnId) (Bs : List ℕ) (Ps : List (Reader → Tree → Prop))
    (IOs : List ((ℕ → KeccakState) → (ℕ → KeccakState) → Prop)),
    ns.length = Bs.length → ns.length = Ps.length → Ps.length = IOs.length →
    List.Forall₂ (fun T T' => ∀ t, T t → T' t)
      (namedP fs ns Bs ((List.zipWith (fun P IO rd t => P rd t ∧ KSlot IO t) Ps IOs).map (· rd)))
      (IOs.map KSlot) ∧
    List.Forall₂ (fun T T' => ∀ t, T t → T' t)
      (namedP fs ns Bs ((List.zipWith (fun P IO rd t => P rd t ∧ KSlot IO t) Ps IOs).map (· rd)))
      (namedP fs ns Bs (Ps.map (· rd)))
  | [], [], [], [], _, _, _ => ⟨.nil, .nil⟩
  | _ :: ns, _ :: Bs, _ :: Ps, _ :: IOs, h1, h2, h3 => by
    obtain ⟨ih1, ih2⟩ := namedP_zipK ns Bs Ps IOs (by simpa using h1) (by simpa using h2) (by simpa using h3)
    exact ⟨.cons (fun _ ht => ht.2.2) ih1, .cons (fun _ ht => ⟨ht.1, ht.2.1⟩) ih2⟩
  | [], _ :: _, _, _, h1, _, _ => by simp at h1
  | [], [], _ :: _, _, _, h2, _ => by simp at h2
  | [], [], [], _ :: _, _, _, h3 => by simp at h3
  | _ :: _, [], _, _, h1, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, _, h2, _ => by simp at h2
  | _ :: _, _ :: _, _ :: _, [], _, _, h3 => by simp at h3

/-- A plain callee's completeness, its trees also `KSlot` at any states. -/
theorem plainK {k : ℕ} {f : FnId} {Lin : Main.Layout} {args : List E} {Out : List E → Main.Layout → Prop}
    {T : Reader → Tree → Prop} {B : ℕ} (h : CompleteAtDTBR fs cert k f Lin args Out T B) (hf : f ∈ vsPlainFns) :
    CompleteAtDTBR fs cert k f Lin args Out (fun rd t => T rd t ∧ KSlot (fun _ _ => True) t) B :=
  h.andValid fun _ _ _ hn hv => vs_kslot_plain hv hf hn _

/-- **`verify_sub`'s callees on an honest child, each within its bound by a tree of its predicate, exact and `KSlot`
at its states**, given `verify_bus_gkr`'s, `verify_tables`', `verify_shift`'s, `verify_keccak`'s and
`open_stacked`'s so. -/
theorem vs_kidsDepBPRK {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) {iv : Digest256}
    {c : Child} (S : ChildSegs bytecode iv c) {κ : ℕ} (hκ : 16 ≤ κ) (W : VsWordsOs fs) {Bvk : ℕ}
    (hvbg : VsKidK fs cert κ 8 fn_idx% «verify_bus_gkr» (Tables.vbgMax fs W.vbg))
    (hvsh : VsKidK fs cert κ 10 fn_idx% «verify_shift» W.Bsh) (hvk : VsKidK fs cert κ 11 fn_idx% «verify_keccak» Bvk)
    (bs : List ℕ) (sqE : ℕ) (tk : ℕ → E) {Pcp Pvt Pos : Reader → Tree → Prop}
    (hcp : CompleteAtDTBR fs cert κ fn_idx% «certify_placement» (Tables.cpLin S.logMem S.hs (vb bs 4) sqE)
      [ptr (vb bs 4), ptr sqE] (Tables.cpOut S.logMem S.hs) Pcp (fs fn_idx% «certify_placement» + Tables.cpSizes.sum))
    (hvt : ∀ pv, CompleteAtDTBR fs cert κ fn_idx% «verify_tables» ((S.honQ bs sqE tk).vt pv).Lin
      ((S.honQ bs sqE tk).vt pv).args ((S.honQ bs sqE tk).vt pv).Out
      (fun rd t ↦ (((∀ op, Budget.WeighsLe coreProgram (W.ωv op) (vtWB W.toVsWords op) t) ∧ Pvt rd t) ∧
        t.Every (ExactAt coreProgram rd)) ∧ KSlot (fun ins outs => ins 0 = S.H.S ∧ outs 0 = S.H.S') t)
      (Tables.vtMax fs W.vt))
    (hos : ∀ pv, CompleteAtDTBR fs cert κ (Whir.openName S.μs) ((S.honQ bs sqE tk).os pv).Lin
      ((S.honQ bs sqE tk).os pv).args ((S.honQ bs sqE tk).os pv).Out
      (fun rd t => (Pos rd t ∧ t.Every (ExactAt coreProgram rd)) ∧ KSlot (fun ins _ => ins 1 = S.s7.perm) t)
      (osBosAt fs W.Bnd S.μs))
    (hterm : ∀ pv, ((S.honQ bs sqE tk).term pv).taken = true →
      CompleteAtDTBR fs cert κ ((S.honQ bs sqE tk).term pv).f
        ((S.honQ bs sqE tk).term pv).Lin ((S.honQ bs sqE tk).term pv).args
        ((S.honQ bs sqE tk).term pv).Out
        (fun rd t ↦ (∀ op, Budget.WeighsLe coreProgram (W.ωv op) (termWB W.toVsWords op) t) ∧
          t.Every (ExactAt coreProgram rd))
        (termBound fs W.Beqc W.K15 W.Bcs W.Brs)) :
    KidsDepBPR fs cert κ (S.kids bs sqE tk (S.honQ bs sqE tk)) (vsBsAt W Bvk S.μs S.rate)
      (vsPsRK W Pcp Pvt Pos S.vsIO) := by
  refine kidsDepBPR_of _ _ _ (by rw [ChildSegs.kids_length]; rfl) (by rw [ChildSegs.kids_length]; rfl)
    fun j hj pv ↦ ?_
  have hj15 : j < 15 := by simpa [ChildSegs.kids_length] using hj
  have hμ1 := S.hmu20
  have hμ2 := S.hmu30
  have hd := S.d_bounds hbl
  have hst := S.stackTotal_le hbl
  have hgp : ExactOk fn_idx% «g_power_of_word» := gpw_exactOk
  interval_cases j <;> simp only [vsBsAt, vsBsWith, List.getD_cons_succ, List.getD_cons_zero]
  · exact ⟨fun _ ↦ plainK (f := fn_idx% «g_power_of_word»)
      ((vs_gpw_completeAtB κ [] (by have := S.hr4; omega) W.hg).toDTB.toR.andEvery (everyOn_exactOk hgp))
      (by simp [vsPlainFns]), fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ plainK (f := fn_idx% «g_power_of_word»)
      ((vs_gpw_completeAtB κ [] (by have := S.h30; omega) W.hg).toDTB.toR.andEvery (everyOn_exactOk hgp))
      (by simp [vsPlainFns]), fun h ↦ by cases h⟩
  · refine ⟨fun _ ↦ plainK (f := fn_idx% «log2_ceil_in_the_exponent__L0_L34»)
      ((log2_L0_completeAtBE κ (by omega) S.pushT sqE ?_ ?_).mono le_rfl fun _ _ h => ⟨trivial, h⟩)
      (by simp [vsPlainFns]), fun h ↦ by cases h⟩
    · have := log2Ceil_le_iff.mp (show log2Ceil S.pushT ≤ 31 by have := S.d_eq hbl; omega)
      calc S.pushT ≤ 2 ^ 31 := this
        _ < 2 ^ 34 := by norm_num
    · show max 0 (log2Ceil S.pushT) < 34; have := S.d_eq hbl; omega
  · exact ⟨fun _ ↦ plainK (f := fn_idx% «certify_placement») (hcp.andEvery (everyOn_exactOk (.free cp_exactFree)))
      (by simp [vsPlainFns]), fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ plainK (f := fn_idx% «log2_ceil_in_the_exponent__L16_L34»)
      ((log2_L16_completeAtBE κ (by omega) _ sqE (lt_of_le_of_lt hst (by norm_num))
      (by have : log2Ceil (Tables.stackTotal S.kappas) ≤ 30 := log2Ceil_le_iff.mpr hst; omega)).mono
      le_rfl fun _ _ h => ⟨trivial, h⟩) (by simp [vsPlainFns]), fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ (S.spf_kidK κ W bs (tk 0) (tk 0)).monoOut fun r L h ↦ by rw [h.1]; rfl, fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ (S.om_kidK κ W bs _ 0).monoOut fun r L h ↦ by rw [h.1]; exact ⟨rfl, rfl, rfl, rfl⟩,
      fun h ↦ by cases h⟩
  · refine ⟨fun _ ↦ plainK (f := busGrindNames.getD (S.d - 20) 0) (S.busGrind_kidE hbl (by omega) sqE)
      (List.mem_append_right _ ?_), fun h ↦ by cases h⟩
    rw [List.getD_eq_getElem _ _ (by simp [busGrindNames]; omega)]
    exact List.getElem_mem _
  · exact ⟨fun _ ↦ (hvbg hbl S bs sqE tk _ pv).mono le_rfl fun _ _ h => ⟨⟨trivial, h.1⟩, h.2⟩, fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ hvt pv, fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ (hvsh hbl S bs sqE tk _ pv).mono le_rfl fun _ _ h => ⟨⟨trivial, h.1⟩, h.2⟩, fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ (hvk hbl S bs sqE tk _ pv).mono le_rfl fun _ _ h => ⟨⟨trivial, h.1⟩, h.2⟩, fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ plainK (f := fn_idx% «ring_switch_target») (((rst_completeAtB κ (S.slices_length hbl)
      S.rchs_length W.hl14).monoOut
      fun r L h ↦ by rw [h.1]; exact (congrArg (fun x => [x]) S.ring_inv.2.2.1).symm).toDTB.toR.andEvery
      (everyOn_exactOk (.free rst_exactFree))) (by simp [vsPlainFns]), fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ hos pv, fun h ↦ by cases h⟩
  · have hpt : fn_idx% «check_opening_terminal» ∈ vsPlainFns := by simp [vsPlainFns]
    refine ⟨fun ht ↦ plainK (f := fn_idx% «check_opening_terminal») (hterm pv ht) hpt, fun _ ↦ ?_⟩
    show fs (tailKey fn_idx% «check_opening_terminal») ≤ termBound fs W.Beqc W.K15 W.Bcs W.Brs
    have := W.htl fn_idx% «check_opening_terminal»
    unfold termBound
    omega

/-! ## `verify_sub` -/

/-- **`verify_sub` is complete on an honest child within its own bound, exact at every node, decorated on its token
accesses and covered by owners**: `verify_sub_completeBTGE` with every callee with token values `KSlot` at its states,
`verify_sub`'s bound below the order of `g`. -/
theorem verify_sub_completeBTGK {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) (W : VsWordsOs fs) {Bvk κ : ℕ}
    (hκ : 16 ≤ κ) (hvbg : VsKidK fs cert κ 8 fn_idx% «verify_bus_gkr» (Tables.vbgMax fs W.vbg))
    (hvsh : VsKidK fs cert κ 10 fn_idx% «verify_shift» W.Bsh) (hvk : VsKidK fs cert κ 11 fn_idx% «verify_keccak» Bvk)
    {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c) (sqE outE : ℕ) (Lin : Main.Layout)
    (hst : (Coverage.childStream bytecode iv c).length ≤ Coverage.childStreamCap)
    (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) (hout : (outE, BytecodeClaim.toWords c.freshClaim) ∈ Lin)
    {Pcp Pvt Pos : Reader → Tree → Prop}
    (hcp : ∀ e1 e2, CompleteAtDTBR fs cert κ fn_idx% «certify_placement» (Tables.cpLin S.logMem S.hs e1 e2)
      [ptr e1, ptr e2] (Tables.cpOut S.logMem S.hs) Pcp (fs fn_idx% «certify_placement» + Tables.cpSizes.sum))
    (hvt : ∀ bs pv, CompleteAtDTBR fs cert κ fn_idx% «verify_tables» ((S.honQ bs sqE S.tkH).vt pv).Lin
      ((S.honQ bs sqE S.tkH).vt pv).args ((S.honQ bs sqE S.tkH).vt pv).Out
      (fun rd t ↦ (((∀ op, Budget.WeighsLe coreProgram (W.ωv op) (vtWB W.toVsWords op) t) ∧ Pvt rd t) ∧
        t.Every (ExactAt coreProgram rd)) ∧ KSlot (fun ins outs => ins 0 = S.H.S ∧ outs 0 = S.H.S') t)
      (Tables.vtMax fs W.vt))
    (hos : ∀ bs pv, CompleteAtDTBR fs cert κ (Whir.openName S.μs) ((S.honQ bs sqE S.tkH).os pv).Lin
      ((S.honQ bs sqE S.tkH).os pv).args ((S.honQ bs sqE S.tkH).os pv).Out
      (fun rd t => (Pos rd t ∧ t.Every (ExactAt coreProgram rd)) ∧ KSlot (fun ins _ => ins 1 = S.s7.perm) t)
      (osBosAt fs W.Bnd S.μs))
    (hPos : ∀ rd t, Pos rd t → OsWithin fs W.Bnd (S.μs - Whir.minOpenLog) t)
    (hterm : ∀ bs pv, ((S.honQ bs sqE S.tkH).term pv).taken = true →
      CompleteAtDTBR fs cert κ ((S.honQ bs sqE S.tkH).term pv).f
        ((S.honQ bs sqE S.tkH).term pv).Lin ((S.honQ bs sqE S.tkH).term pv).args
        ((S.honQ bs sqE S.tkH).term pv).Out
        (fun rd t ↦ (∀ op, Budget.WeighsLe coreProgram (W.ωv op) (termWB W.toVsWords op) t) ∧
          t.Every (ExactAt coreProgram rd))
        (termBound fs W.Beqc W.K15 W.Bcs W.Brs))
    (hB : vsBoundAt W Bvk S.μs S.rate ≤ 2 ^ 64 - 1) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_sub» Lin (vsArgs iv c sqE outE) (Returns [])
      (fun rd t ↦ ((vsTsAny fs W Bvk S.μs S.rate t ∧ ∃ σ ks, t = .node fn_idx% «verify_sub» σ (vsSizes) ks ∧
        vsQn S sqE outE rd σ ∧ ∀ k ∈ ks, (∃ a r, k.Valid coreProgram rd a r) → VsKidQ Pcp Pvt Pos rd k) ∧
        t.Every (ExactAt coreProgram rd)) ∧ Main.KO t)
      (vsBoundAt W Bvk S.μs S.rate) := by
  have hd := S.d_bounds hbl
  obtain ⟨hkr, hkm, hσ⟩ := vs_obligations hbl S fs (κ := κ) (by omega) hexp hout (vs_callsMatch hbl S hexp)
  have h := completeAt_flatDepRBPR (fs := fs) (cert := cert) find_vs vs_not_loop κ Lin _ []
    (vs_body.trans vsT_splitPre) vs_cflat vs_caddrs vs_notIte (vsSizes) (fun _ ↦ S.ownW)
    (fun _ ↦ S.ownW_fits hbl hst)
    (fun fp ↦ S.kids (bases (fp + fs fn_idx% «verify_sub») (vsSizes)) sqE S.tkH
      (S.honQ (bases (fp + fs fn_idx% «verify_sub») (vsSizes)) sqE S.tkH))
    (vsNames S.μs S.rate (S.d - 20)) (vsBsAt W Bvk S.μs S.rate) (vsPsRK W Pcp Pvt Pos S.vsIO)
    (fun rd σ ↦ (vsQn S sqE outE rd σ ∧
      allocs σ ((Memory.Tree.node fn_idx% «verify_sub» σ [] []).events coreProgram) = vsSizes ∧
      ∀ a ∈ vsSPg1 ++ vsSPg2, a.Exact rd σ) ∧ ∀ s ∈ vsCPre, DispOk σ s)
    (fun _ ↦ vs_names S _ sqE S.tkH)
    (fun fp ↦ vs_kidsDepBPRK hbl S hκ W hvbg hvsh hvk _ sqE S.tkH (hcp _ _) (hvt _) (hos _) (hterm _))
    hkr hkm fun fp outs hlen ho rd hlow hB hL hLo =>
      let ⟨σ, e, h⟩ := hσ fp outs hlen ho rd hlow hB hL hLo
      ⟨σ, ⟨⟨⟨_, outs, e, hB, (vs_outs S _ sqE S.tkH _ outs (by rw [hlen]; rfl) (S.honQ_vt hbl _ sqE S.tkH) ho).o11⟩,
        vs_allocs_events h.2.1 h.2.2.2.1, by
        obtain ⟨D⟩ := vs_sig hbl S _ sqE outE hexp hout (vs_outs S _ sqE S.tkH _ outs (by rw [hlen]; rfl)
          (S.honQ_vt hbl _ sqE S.tkH) ho)
          (by omega) hlow hB hL
        rw [e]
        exact vs_sites_exactD D⟩, h.2.1⟩, h⟩
  have hl : (vsNames S.μs S.rate (S.d - 20)).length = (vsBsAt W Bvk S.μs S.rate).length ∧
      (vsNames S.μs S.rate (S.d - 20)).length = (vsPsRE W Pcp Pvt Pos).length ∧
      (vsPsRE W Pcp Pvt Pos).length = S.vsIO.length :=
    ⟨by simp [vsNames, vsBsAt, vsBsWith], by simp [vsNames, vsPsRE, vsPsR], by simp [vsPsRE, vsPsR, ChildSegs.vsIO]⟩
  refine CompleteAtDTBR.monoP (h.mono (B' := vsBoundAt W Bvk S.μs S.rate)
    (by simp only [vsSizes, List.sum_cons, List.sum_nil, vsBoundAt, vsOwnBufs, ChildSegs.μs]; omega)
    fun _ _ h => h) fun rd fp t rets _ _ hv hbo hp htot _ ⟨hF0, hn⟩ ↦ ?_
  obtain ⟨hK1, hK2⟩ := namedP_zipK (fs := fs) (rd := rd) _ _ _ _ hl.1 hl.2.1 hl.2.2
  obtain ⟨σ, bufs, ks, rfl, hQ, hdo⟩ := hn
  refine ⟨vs_nodeE hbl W S hPos hv hbo (flatShape_mono hF0 hK2) ⟨σ, bufs, ks, rfl, hQ⟩, ?_⟩
  obtain ⟨b, outs, hσe, hBm, h11⟩ := hQ.1
  obtain ⟨σ', bufs', ks', e, hw⟩ := hF0
  cases e
  obtain ⟨fn, hf, -, es, vs, hwk, -, -, -⟩ := id hv
  have hK := (hw fn es vs hf hwk).2
  rw [calls_of_walk_flat find_vs (vs_body.trans vsT_splitPre) vs_cflat hdo fn es vs hf hwk] at hK
  exact S.vs_ko hbl hBm h11 hσe hdo hv hbo hp (le_refl _) (by omega) (kidsT_mono' _ _ _ _ hK1 hK)

end
end LeanVM.Guest.B1.VerifySub
