/-
  LeanVM.Guest.EndExecCore

  `ExecGaps.core` on the tracks' invariant: each frame of a function on the core route, at each
  state of its run, is an honest instance of it, whose valuation is the core route's honest one.
-/

module

public import LeanVM.Guest.EndExecEntry
public import LeanVM.Guest.CoreMode.Fam.Kid
import LeanVM.Guest.CoreMode.WalkS
public import LeanVM.Guest.CoreMode.SelNest
import LeanVM.Guest.Bridge.JumpCells
public import LeanVM.Guest.Bridge.JumpCells.All
public import LeanVM.Guest.Bridge.ProgAlKeys
public import LeanVM.Guest.EndExecChain
public import LeanVM.Guest.EndExecCoreSt
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Gen.FnSound
public import LeanVM.Guest.EndExecCoreFn
public import LeanVM.Guest.EndExecCoreLk
public import LeanVM.Guest.CoreMode.Fam.ResA
import LeanVM.Guest.EndExecCoreLink
import LeanVM.Guest.EndExecCoreRes
import LeanVM.Guest.CoreMode.Fam.ResF
import LeanVM.Guest.EndExecW
import LeanVM.Guest.Bridge.FrameMap
import LeanVM.Guest.ExecDecodable
import LeanVM.Guest.CoreMode.PairCallIf
import LeanVM.Guest.CoreMode.CoreLink
import LeanVM.Guest.Bridge.JumpCellsSound
import LeanVM.Guest.Mode.SoundOp
import LeanVM.Guest.B2C.B2Final
import LeanVM.Guest.B2C.Chained
import LeanVM.Guest.B2C.CplAll
import LeanVM.Guest.SoundFacts
import LeanVM.Guest.B2C.FnIdx
import LeanVM.Guest.B2C.Table
import LeanVM.Guest.Checked.PowTree
import LeanVM.Guest.SoundBase
import LeanVM.Guest.Bytecode
import Clean.Circuit.Explicit
import LeanVM.Guest.CoreMode.HeapCRun

/-!
# The core route's honest frames

`coreHonAll_X`: for core data of the deployed guest at a function's entry (`CfOk`), at each state
of the tracks' invariant at an offset of the function, the top frame of the tree track (`trackAt_X`)
is an honest instance (`RefOk.frames`) of the function at that entry (the alignment's function there,
`res_of_top`'s argument; entries distinct, `fnOf_entry_inj`), a node of a valid tree, so its path's
events hold (`insts_good`); its frame holds each value the path names at its certificate cell
(`FrameHolds.val`), which are the alignment context's cells (`locAt_ofData`) for its pointers, and
`2 + k` for its parameters (`honB`); its heap certificate's residuals, of families (`resOk`), hold at its
valuation (`resOk_inst`).
-/

/-!
## The residual families, sound, the functions' own among them

`expQ_all`, `dimQ_all`, `expVQ_all`: the listed exponent, dimension and value facts at every honest instance, each
proved by its function (`FnReg.expFacts_ok`, …). `resQ_inst`: the `expQ` and `dim` families from them. `st_inst`: a
stream-cursor loop's reads past its cursor, from its function's `StLoopOk` (`FnReg.stLoops_ok`). `resOk_inst`,
`resOk_instG`: every residual of a heap certificate whose residuals are of families (`CoreMode.resOk`): the generic
families' (`resFam_inst`, `resQ_inst`, `rcPts_inst`, `rcTab_inst`), the function's own (`FnReg.fams_ok`,
`FnReg.gwFams_ok`), and the ghost families' as given. A function with a linked stream (`CoreMode.lkK`) has its
ghost words its own parameter words, then the word its link names, from its family's soundness (`FnReg.lkFams_ok`,
`lkF_of`); any other function's linked streams' obligations are its callees' (`lkF_of`) or none (`CfOk.lkNone`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.CoreMode (CFun CRes CIdx ResF LtF rep_of capE resFam resOk idxC baseC vw stK stSub setG)
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Prover.Exec

public section

variable {r : Ref}

/-- **The listed exponent facts at every honest instance** (`FnReg.expFacts_ok`). -/
theorem expQ_all (hr : r.Ok) : ∀ J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, ExpQ r J := by
  intro J hJ f σ bufs kids hJt fn hf c hc hcf v hv
  subst hcf
  exact CoreMode.FnReg.expFacts_ok c hc hr J hJ σ bufs kids hJt fn hf v hv

/-- **The listed dimension facts at every honest instance** (`FnReg.dimFacts_ok`). -/
theorem dimQ_all (hr : r.Ok) : ∀ J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, DimQ r J := by
  intro J hJ f σ bufs kids hJt fn hf c hc hcf vk vb hvk hvb
  subst hcf
  exact CoreMode.FnReg.dimFacts_ok c hc hr J hJ σ bufs kids hJt fn hf vk vb hvk hvb

/-- **The listed values' facts at every honest instance** (`FnReg.expVals_ok`). -/
theorem expVQ_all (hr : r.Ok) : ∀ J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, ExpVQ J := by
  intro J hJ f σ bufs kids hJt c hc hcf
  subst hcf
  exact CoreMode.FnReg.expVals_ok c hc hr J hJ σ bufs kids hJt

/-- **The `expQ` and `dim` families hold at an honest instance**: the listed facts, each its function's own. -/
theorem resQ_inst (hr : r.Ok) {I : Inst} (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T)
    {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node f σ bufs kids) {fn : Fn}
    (hf : coreProgram.find? f = some fn) {x : CRes} (h : CoreMode.resQ fn x = true) : x.Holds σ := by
  obtain ⟨args, rets, fn', hf', -, es, vs, hw, -, hh, -⟩ := inst_valid' hr hI ht
  obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
  have hall : ∀ a ∈ Res.topAtoms fn.body, a.Holds r.img.read σ := fun a ha ↦ hh _ (topAtoms_on_path hw ha)
  exact resQ_sound (expVQ_all hr I hI) (expQ_all hr I hI) (dimQ_all hr I hI) ht hf hall x h

/-- **The stream-cursor family at an honest instance**: its header names its caller's frame `a`, its reads past its
cursor lie in the stream at the caller's cell `D`, its ghost words that stream and the frame's address (`StLoopOk`, its
function's own). -/
theorem st_inst (hr : r.Ok) {I : Inst} (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T)
    {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node f σ bufs kids) {fn : Fn}
    (hf : coreProgram.find? f = some fn) {D v S : ℕ} (hk : stK fn = some (D, v, S)) :
    ∃ a, I.hdr.2 = ofK (addressOfIndex a) ∧ a + D < maxCells ∧
      ∀ x, stSub fn x = true → x.Holds (setG σ [refMem r.img (a + D), ofK (Parameters.g ^ a)]) := by
  have hname : fn.id = f := Program.id_of_find? hf
  obtain ⟨-, hv, hst⟩ := CoreMode.FnReg.stLoops_ok _ (CoreMode.lookup_memL hk)
  rw [hname] at hst
  obtain ⟨a, q, hhd, ha, hcur, hroom⟩ := hst hr I hI σ bufs kids ht fn hf
  exact ⟨a, hhd, ha, stSub_holds hk hv hcur hroom⟩

/-- **A stream-cursor loop's caller's cell is not its header's** (`StLoopOk`). -/
theorem stK_D {fn : Fn} {D v S : ℕ} (hk : stK fn = some (D, v, S)) : D ≠ 0 :=
  (CoreMode.FnReg.stLoops_ok _ (CoreMode.lookup_memL hk)).1

/-- **A function's own family holds** at an honest instance (`FnReg.fams_ok`). -/
theorem ownFam_inst (hr : r.Ok) {I : Inst} (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T)
    {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node f σ bufs kids) {fn : Fn}
    (hf : coreProgram.find? f = some fn) {x : CRes} (h : CoreMode.ownFam fn x = true) : x.Holds σ := by
  obtain ⟨p, hp, hx⟩ := List.any_eq_true.mp h
  obtain ⟨hp, hn⟩ := List.mem_filter.mp hp
  have hn' : p.1 = f := (beq_iff_eq.mp hn) ▸ Program.id_of_find? hf
  subst hn'
  exact CoreMode.FnReg.fams_ok p hp hr I hI σ bufs kids ht fn hf x hx

/-- **A function's own family over its own parameter words holds** at a valuation agreeing below `GB` with an honest
instance's, its ghosts those words (`FnReg.gwFams_ok`). -/
theorem gwFam_inst (hr : r.Ok) {I : Inst} (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T)
    {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node f σ bufs kids) {fn : Fn}
    (hf : coreProgram.find? f = some fn) {σ' : Val} (hag : ∀ v : V, v.idx < CoreMode.GB → σ' v = σ v)
    (hng : CoreMode.ngB fn = true) {G : CoreMode.HSig} (hgw : CoreMode.GwR r.img G σ') {x : CRes}
    (h : CoreMode.gwFam fn G.gw x = true) : x.Holds σ' := by
  simp only [CoreMode.gwFam, Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  obtain ⟨p, hp, hx⟩ := List.any_eq_true.mp h
  obtain ⟨hp, hn⟩ := List.mem_filter.mp hp
  have hn' : p.1 = f := (beq_iff_eq.mp hn) ▸ Program.id_of_find? hf
  subst hn'
  exact CoreMode.FnReg.gwFams_ok p hp hr I hI σ bufs kids ht fn hf σ' hag hng G hgw x hx

/-- **The residuals of a heap certificate of families hold** at an honest instance of its function, in
a frame holding its parameters whose entry runs' exponent cells are powers of `g`. -/
theorem resOk_inst (hr : r.Ok) {I : Inst} (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T)
    {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node f σ bufs kids) {Cf : CFun}
    (hf : coreProgram.find? f = some Cf.fn) (h : resOk Cf = true) (hml : CoreMode.mlK Cf.fn = none)
    (hst : CoreMode.stK Cf.fn = none) (hcm : CoreMode.cmK Cf.fn = none) (hvg : CoreMode.vgK Cf.fn = none)
    (hlk : CoreMode.lkK Cf.fn = none) (hgw : Cf.H.sig.gw = []) {fp : ℕ}
    (hpar : ∀ k < Cf.fn.params.length, CoreMode.Rd r.img fp (2 + k) = some (σ (V.n k)))
    (hx : CoreMode.ExpW r.img Cf.xc fp) : ResF Cf.H σ := fun x hx' ↦ by
  have := List.all_eq_true.mp h x hx'
  simp only [CoreMode.resFamG, Bool.or_eq_true, Bool.and_eq_true] at this
  rcases this with (((((⟨((((hf' | hq) | hrc) | htb) | hown), -⟩ | hm) | hs) | hc) | he) | hv) | hl
  · exact resFam_inst hr hI ht hf hx hpar x hf'
  · exact resQ_inst hr hI ht hf hq
  · exact rcPts_inst hr hI ht hf hrc
  · exact rcTab_inst hr hI ht hf x htb
  · exact ownFam_inst hr hI ht hf hown
  · cases x <;> simp [CoreMode.mlSub, hml] at hm
  · cases x <;> simp [CoreMode.stSub, hst] at hs
  · rw [CoreMode.cmSub_none hcm] at hc; cases hc
  · rw [hgw, CoreMode.gwFam_nil] at he; cases he
  · rw [CoreMode.vgSub_none hvg] at hv; cases hv
  · rw [CoreMode.lkSub_none hlk] at hl; cases hl

/-- **The residuals of a heap certificate of families hold** at a valuation `σ'` agreeing below `GB` with an honest
instance's, given its ghost families' (`mlSub`, `stSub`, `cmSub`, `gwFam`, `vgSub`, `lkSub`): the others name no
ghost (`CRes.holds_congr`). -/
theorem resOk_instG (hr : r.Ok) {I : Inst} (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T)
    {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node f σ bufs kids) {Cf : CFun}
    (hf : coreProgram.find? f = some Cf.fn) (h : resOk Cf = true) {fp : ℕ}
    (hpar : ∀ k < Cf.fn.params.length, CoreMode.Rd r.img fp (2 + k) = some (σ (V.n k)))
    (hx : CoreMode.ExpW r.img Cf.xc fp) {σ' : Val}
    (hag : ∀ m < CoreMode.GB, σ' (V.n m) = σ (V.n m)) (hml : ∀ x, CoreMode.mlSub Cf.fn x = true → x.Holds σ')
    (hst : ∀ x, CoreMode.stSub Cf.fn x = true → x.Holds σ')
    (hcm : ∀ x, CoreMode.cmSub Cf.fn x = true → x.Holds σ')
    (hvx : ∀ x, CoreMode.gwFam Cf.fn Cf.H.sig.gw x = true → x.Holds σ')
    (hvg : ∀ x, CoreMode.vgSub Cf.fn x = true → x.Holds σ')
    (hlx : ∀ x, CoreMode.lkSub Cf.fn Cf.H.sig.gw.length x = true → x.Holds σ') :
    ResF Cf.H σ' := fun x hx' ↦ by
  have := List.all_eq_true.mp h x hx'
  simp only [CoreMode.resFamG, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at this
  rcases this with (((((⟨((((hf' | hq) | hrc) | htb) | hown), hv⟩ | hm) | hs) | hc) | he) | hvs) | hls
  · exact (CoreMode.CRes.holds_congr fun m hm ↦ hag m (hv m hm)).mpr (resFam_inst hr hI ht hf hx hpar x hf')
  · exact (CoreMode.CRes.holds_congr fun m hm ↦ hag m (hv m hm)).mpr (resQ_inst hr hI ht hf hq)
  · exact (CoreMode.CRes.holds_congr fun m hm ↦ hag m (hv m hm)).mpr (rcPts_inst hr hI ht hf hrc)
  · exact (CoreMode.CRes.holds_congr fun m hm ↦ hag m (hv m hm)).mpr (rcTab_inst hr hI ht hf x htb)
  · exact (CoreMode.CRes.holds_congr fun m hm ↦ hag m (hv m hm)).mpr (ownFam_inst hr hI ht hf hown)
  · exact hml x hm
  · exact hst x hs
  · exact hcm x hc
  · exact hvx x he
  · exact hvg x hvs
  · exact hlx x hls

end

end LeanVM.Guest.EndExec

/-!
## A loop's tail call, of the honest tree

`tailF_of`: for function `j`'s frame `fp` holding what its check reads (`FrameHolds`), whose path's
last call is entered, and a `JUMP` of its code through a next-frame cell `q` (`nextAt`, a fixed cell or one
past the frame): `j` is a loop, the last call's frame is right after this one, which cell `q` holds
(`Bridge.next_read`); its header is this frame's and its arguments are the call's
(`FrameHolds.kid`). `jump_of_fetch`: a small `JUMP` fetched at an offset of a guest function is its
instruction there.
-/

namespace LeanVM.Guest.Bridge

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B2C
open LeanVM.Guest.Check (getF)

public section

/-- **A loop's tail call**, of a frame holding what its check reads: its next frame `fp + fsN j`. -/
theorem tailF_of {κ : ℕ} {L : MemoryImage κ} {j fp : ℕ} {σ : Val} {es : List Ev} {vs : List V} {kfps : List ℕ}
    {hdr : E × E} (hj1 : 1 ≤ j) (hj2 : j < nFns) (hF : FrameHolds L j fp σ es vs kfps hdr)
    (hw : walk σ (coreOf j).body = .ret es vs) {i : ℕ} {c : Call} (hc : (calls es)[i]? = some c)
    (hi : i + 1 = (calls es).length) {off oc od q : ℕ} (hcode : (fnOf j).code[off]? = some (.jump oc od q))
    (hnx : (ctxOf j).nextAt q = true) :
    CoreMode.Rd L fp q = some (ofK (Parameters.g ^ (fp + fsN j))) ∧
      CoreMode.Rd L (fp + fsN j) 0 = CoreMode.Rd L fp 0 ∧ CoreMode.Rd L (fp + fsN j) 1 = CoreMode.Rd L fp 1 ∧
      ∀ k (hk : k < c.args.length), CoreMode.Rd L (fp + fsN j) (2 + k) = some (σ c.args[k]) := by
  have hrd : ∀ x o, CoreMode.Rd L x o = cellAt L x o := fun x o ↦ by
    simp [CoreMode.Rd, cellAt, addressOfIndex, pow_add]
  have hd := JumpCells.jcData_all j hj1 (by have : nFns = fn_count% := rfl; omega)
  obtain ⟨hl, -, kfp, hkfp, hkv, hread⟩ := next_read hj1 hj2 hd hF hw hc hi hcode hnx
  obtain ⟨hk0, hk1, hka, -⟩ := hF.kid i c kfp hc hkfp
  have hkh : kidHdr j fp hdr es i = hdr := by
    unfold kidHdr
    rw [hc]
    dsimp only
    rw [ite_eq_left ⟨hl, hi⟩]
  rw [← hkv]
  refine ⟨?_, ?_, ?_, fun k hk ↦ ?_⟩
  · rw [hrd, cellAt, hread]
  · rw [hrd, hrd, cellAt, cellAt, hk0, hkh, hF.hdr0]
  · rw [hrd, hrd, cellAt, cellAt, hk1, hkh, hF.hdr1]
  · rw [hrd, cellAt, ← hka k hk]

/-- **A small `JUMP` fetched at an offset of a guest function** is its instruction there. -/
theorem jump_of_fetch {f : CompiledFunction} (hf : f ∈ Data.functions) {off oc od q : ℕ}
    (hoff : off < f.code.length) (hoc : oc < 2 ^ 28) (hod : od < 2 ^ 28) (hq : q < 2 ^ 28)
    (h : guestProgram.fetch (addressOfIndex (f.entryPc + off)) =
      some (OffsetInstruction.jump oc od q).toLeanIsaInstruction) :
    f.code[off]? = some (.jump oc od q) := by
  have hget := List.getElem?_eq_getElem hoff
  have hfe := (Exec.guest_fetches hf off _ hget).1
  rw [h, Option.some.injEq] at hfe
  have hsm : Mode.offSmall f.code[off] = true := by
    have := List.all_eq_true.mp Mode.functions_offSmall f hf
    have hm : f.code[off] ∈ f.chunks.flatten := List.getElem_mem hoff
    obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hm
    exact List.all_eq_true.mp (List.all_eq_true.mp this l hl) _ hx
  rw [hget, Option.some.injEq]
  generalize f.code[off] = ins at hfe hsm
  cases ins with
  | jump a b c =>
    simp only [OffsetInstruction.toLeanIsaInstruction, LeanIsaInstruction.jump.injEq] at hfe
    simp only [Mode.offSmall, Bool.and_eq_true, decide_eq_true_eq] at hsm
    obtain ⟨h1, h2, h3⟩ := hfe
    have e : ∀ x y : ℕ, x < 2 ^ 28 → y < 2 ^ 28 → addressOfIndex x = addressOfIndex y → x = y :=
      fun x y hx hy hxy ↦ Prover.Exec.gpow_inj (by omega) (by omega) hxy
    rw [e _ _ hoc hsm.1.1 h1, e _ _ hod hsm.1.2 h2, e _ _ hq hsm.2 h3]
  | _ => simp [OffsetInstruction.toLeanIsaInstruction] at hfe

end

end LeanVM.Guest.Bridge

namespace LeanVM.Guest.Bridge

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

public section

section Walk

variable {σ : Val}

/-- **`selGo`'s top-level selectors**: on a path that returns, the selector `x` of each top-level `match` is at its
cell, a parameter or used by an atom seen before it or on the path. -/
theorem selGo_selM {j : ℕ} {ps : List V} {B : List Stmt} {σ : Val} : ∀ (seen : List Atom) (ss : List Stmt) {es : List Ev} {vs : List V},
    CoreMode.selGo j ps B seen ss = true → ss.all CoreMode.topOk = true → walk σ ss = .ret es vs →
    ∀ x arms, Stmt.match_ x arms ∈ ss →
      CoreMode.cellB j x = true ∧ (x ∈ ps ∨ ∃ a, (a ∈ seen ∨ Ev.atom a ∈ es) ∧ x ∈ Memory.atomUses a)
  | _, [], _, _, _, _, _, _, _, hm => absurd hm List.not_mem_nil
  | seen, .atom b :: ss, es, vs, h, ht, hw, x, arms, hm => by
    simp only [CoreMode.selGo, CoreMode.selGoK] at h
    simp only [List.all_cons, Bool.and_eq_true] at ht
    rw [walk_atom_cons] at hw
    obtain ⟨es', hw', rfl⟩ := pre_eq_ret hw
    rcases List.mem_cons.mp hm with h' | hm
    · cases h'
    obtain ⟨hc, hr⟩ := selGo_selM (b :: seen) ss h ht.2 hw' x arms hm
    refine ⟨hc, hr.imp id fun ⟨a, ha, hu⟩ ↦ ⟨a, ?_, hu⟩⟩
    rcases ha with ha | ha
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inr (by simp)
      · exact Or.inl ha
    · exact Or.inr (by simp [ha])
  | seen, .match_ y arms' :: ss, es, vs, h, ht, hw, x, arms, hm => by
    simp only [CoreMode.selGo, CoreMode.selGoK, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem,
      decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨⟨hc, hsel⟩, -⟩, h⟩ := h
    simp only [List.all_cons, Bool.and_eq_true] at ht
    rcases List.mem_cons.mp hm with h' | hm
    · cases h'
      exact ⟨hc, hsel.imp id fun ⟨a, ha, hu⟩ ↦ ⟨a, Or.inl ha, hu⟩⟩
    · rw [walk] at hw
      rcases seq_eq_ret hw with ⟨es1, es2, -, h2, rfl⟩ | h1
      · obtain ⟨hc', hr⟩ := selGo_selM seen ss h ht.2 h2 x arms hm
        exact ⟨hc', hr.imp id fun ⟨a, ha, hu⟩ ↦ ⟨a, ha.imp id (List.mem_append_right _), hu⟩⟩
      · exact absurd h1 (CoreMode.walk1_noRetP _ (CoreMode.noRet_of_topOk ht.1) _ _)
  | seen, .ite c z n :: ss, es, vs, h, ht, hw, x, arms, hm => by
    simp only [CoreMode.selGo, CoreMode.selGoK, Bool.and_eq_true] at h
    obtain ⟨-, h⟩ := h
    simp only [List.all_cons, Bool.and_eq_true] at ht
    rcases List.mem_cons.mp hm with h' | hm
    · cases h'
    · rw [walk] at hw
      rcases seq_eq_ret hw with ⟨es1, es2, -, h2, rfl⟩ | h1
      · obtain ⟨hc', hr⟩ := selGo_selM seen ss h ht.2 h2 x arms hm
        exact ⟨hc', hr.imp id fun ⟨a, ha, hu⟩ ↦ ⟨a, ha.imp id (List.mem_append_right _), hu⟩⟩
      · exact absurd h1 (CoreMode.walk1_noRetP _ (CoreMode.noRet_of_topOk ht.1) _ _)
  | seen, .ret vs' :: ss, es, vs, h, ht, hw, x, arms, hm => by
    simp only [CoreMode.selGo, CoreMode.selGoK, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with h' | hm
    · cases h'
    · exact (CoreMode.noMatch_mem h.1 (mem_stmtsOf hm)).elim
  | seen, .call f args rets :: ss, es, vs, h, ht, hw, x, arms, hm => by
    simp only [CoreMode.selGo, CoreMode.selGoK] at h
    simp only [List.all_cons, Bool.and_eq_true] at ht
    rw [walk_call_cons] at hw
    obtain ⟨es', hw', rfl⟩ := pre_eq_ret hw
    rcases List.mem_cons.mp hm with h' | hm
    · cases h'
    obtain ⟨hc, hr⟩ := selGo_selM seen ss h ht.2 hw' x arms hm
    exact ⟨hc, hr.imp id fun ⟨a, ha, hu⟩ ↦ ⟨a, ha.imp id (fun h ↦ by simp [h]), hu⟩⟩
  | seen, .callIf c f args :: ss, es, vs, h, ht, hw, x, arms, hm => by
    simp only [CoreMode.selGo, CoreMode.selGoK] at h
    simp only [List.all_cons, Bool.and_eq_true] at ht
    rw [walk_callIf_cons] at hw
    obtain ⟨es', hw', rfl⟩ := pre_eq_ret hw
    rcases List.mem_cons.mp hm with h' | hm
    · cases h'
    obtain ⟨hc, hr⟩ := selGo_selM seen ss h ht.2 hw' x arms hm
    exact ⟨hc, hr.imp id fun ⟨a, ha, hu⟩ ↦ ⟨a, ha.imp id (fun h ↦ by simp [h]), hu⟩⟩
  | seen, .dispatch y fs' args' rets' :: ss, es, vs, h, ht, hw, x, arms, hm => by
    simp only [CoreMode.selGo, CoreMode.selGoK, Bool.and_eq_true] at h
    simp only [List.all_cons, Bool.and_eq_true] at ht
    rcases List.mem_cons.mp hm with h' | hm
    · cases h'
    obtain ⟨f, -, es', rfl, hw'⟩ := CoreMode.walk_dispatch_ret hw
    obtain ⟨hc, hr⟩ := selGo_selM seen ss h.2 ht.2 hw' x arms hm
    exact ⟨hc, hr.imp id fun ⟨a, ha, hu⟩ ↦ ⟨a, ha.imp id (fun h ↦ by simp [h]), hu⟩⟩

/-- **`selGo`'s dispatches' selectors**: on a path that returns, the selector `x` of each `dispatch` of the body is
at its cell, a parameter or used by an atom seen before it or on the path. -/
theorem selGo_selD {j : ℕ} {ps : List V} {B : List Stmt} {σ : Val} : ∀ (seen : List Atom) (ss : List Stmt) {es : List Ev} {vs : List V},
    CoreMode.selGo j ps B seen ss = true → ss.all CoreMode.topOk = true → walk σ ss = .ret es vs →
    ∀ x fs args rets, Stmt.dispatch x fs args rets ∈ stmtsOf ss →
      CoreMode.cellB j x = true ∧ (x ∈ ps ∨ ∃ a, (a ∈ seen ∨ Ev.atom a ∈ es) ∧ x ∈ Memory.atomUses a)
  | _, [], _, _, _, _, _, _, _, _, _, hm => by simp [stmtsOf] at hm
  | seen, s :: ss, es, vs, h, ht, hw, x, fs, args, rets, hm => by
    simp only [List.all_cons, Bool.and_eq_true] at ht
    rw [stmtsOf, List.mem_cons, List.mem_append] at hm
    -- a nested dispatch: in a branch, on a parameter at its cell (`nestSel`); none in a `match` (`topOk`)
    have hsub : Stmt.dispatch x fs args rets ∈ stmtsSub s → CoreMode.cellB j x = true ∧ x ∈ ps := fun hs ↦ by
      have h1 := ht.1
      cases s with
      | ret _ | call _ _ _ | dispatch _ _ _ _ | atom _ | callIf _ _ _ => simp [stmtsSub] at hs
      | ite c z n =>
        simp only [CoreMode.selGo, CoreMode.selGoK, Bool.and_eq_true] at h
        have h2 := List.all_eq_true.mp h.1.2.2 _ (by rwa [stmtsSub] at hs)
        simpa [CoreMode.dspP, List.contains_iff_mem] using h2
      | match_ y arms =>
        simpa [CoreMode.isDsp] using CoreMode.noDsp_of_topOk h1 (fun _ _ _ he ↦ by cases he) _ hs
    rcases hm with hm | hm | hm
    · -- the head
      subst hm
      simp only [CoreMode.selGo, CoreMode.selGoK, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq,
        List.any_eq_true] at h
      obtain ⟨⟨hc, hsel⟩, -⟩ := h
      rcases hsel with hp | ⟨a, ha, hu⟩
      · exact ⟨hc, Or.inl hp⟩
      · exact ⟨hc, Or.inr ⟨a, Or.inl ha, hu⟩⟩
    · obtain ⟨hc, hp⟩ := hsub hm
      exact ⟨hc, Or.inl hp⟩
    · -- the tail
      cases s with
      | atom b =>
        simp only [CoreMode.selGo, CoreMode.selGoK] at h
        rw [walk_atom_cons] at hw
        obtain ⟨es', hw', rfl⟩ := pre_eq_ret hw
        obtain ⟨hc, hr⟩ := selGo_selD (b :: seen) ss h ht.2 hw' x fs args rets hm
        refine ⟨hc, hr.imp id fun ⟨a, ha, hu⟩ ↦ ⟨a, ?_, hu⟩⟩
        rcases ha with ha | ha
        · rcases List.mem_cons.mp ha with rfl | ha
          · exact Or.inr (by simp)
          · exact Or.inl ha
        · exact Or.inr (by simp [ha])
      | ret _ =>
        simp only [CoreMode.selGo, CoreMode.selGoK, Bool.and_eq_true] at h
        have := List.all_eq_true.mp h.2 _ hm
        simp [CoreMode.notDsp] at this
      | match_ _ _ | ite _ _ _ =>
        simp only [CoreMode.selGo, CoreMode.selGoK, Bool.and_eq_true] at h
        rw [walk] at hw
        rcases seq_eq_ret hw with ⟨es1, es2, -, h2, rfl⟩ | h1
        · obtain ⟨hc, hr⟩ := selGo_selD seen ss h.2 ht.2 h2 x fs args rets hm
          exact ⟨hc, hr.imp id fun ⟨a, ha, hu⟩ ↦ ⟨a, ha.imp id (List.mem_append_right _), hu⟩⟩
        · exact absurd h1 (CoreMode.walk1_noRetP _ (CoreMode.noRet_of_topOk ht.1) _ _)
      | call f a r =>
        simp only [CoreMode.selGo, CoreMode.selGoK] at h
        rw [walk_call_cons] at hw
        obtain ⟨es', hw', rfl⟩ := pre_eq_ret hw
        obtain ⟨hc, hr⟩ := selGo_selD seen ss h ht.2 hw' x fs args rets hm
        exact ⟨hc, hr.imp id fun ⟨a, ha, hu⟩ ↦ ⟨a, ha.imp id (fun h ↦ by simp [h]), hu⟩⟩
      | callIf c f a =>
        simp only [CoreMode.selGo, CoreMode.selGoK] at h
        rw [walk_callIf_cons] at hw
        obtain ⟨es', hw', rfl⟩ := pre_eq_ret hw
        obtain ⟨hc, hr⟩ := selGo_selD seen ss h ht.2 hw' x fs args rets hm
        exact ⟨hc, hr.imp id fun ⟨a, ha, hu⟩ ↦ ⟨a, ha.imp id (fun h ↦ by simp [h]), hu⟩⟩
      | dispatch y fs' args' rets' =>
        simp only [CoreMode.selGo, CoreMode.selGoK, Bool.and_eq_true] at h
        obtain ⟨f, -, es', rfl, hw'⟩ := CoreMode.walk_dispatch_ret hw
        obtain ⟨hc, hr⟩ := selGo_selD seen ss h.2 ht.2 hw' x fs args rets hm
        exact ⟨hc, hr.imp id fun ⟨a, ha, hu⟩ ↦ ⟨a, ha.imp id (fun h ↦ by simp [h]), hu⟩⟩

/-- **A reached `match`'s selector**: at a cursor of the body from which the path's events are its last ones, a
`match`'s selector is at its cell, a parameter or used by an atom on the path (`selGo_selM` at the top level,
`sel_nested`, used by an atom, in a top-level `ite`'s branch; `selGo` leaves none elsewhere). -/
theorem selGo_reach {j : ℕ} {σ : Val} {body : List Stmt} {ps : List V}
    (hsel : CoreMode.selGo j ps body [] body = true) (htop : body.all CoreMode.topOk = true)
    {zs : Zip} {x : V} {arms : List (List Stmt)} {ss : List Stmt} {pre es : List Ev} {vs : List V}
    (hz : ZOk body zs) (hc : zs.cur = .match_ x arms :: ss) (hw : walk σ body = .ret (pre ++ es) vs)
    (hp : walk σ zs.pos = .ret es vs) :
    CoreMode.cellB j x = true ∧ (x ∈ ps ∨ ∃ a, Ev.atom a ∈ pre ++ es ∧ x ∈ Memory.atomUses a) := by
  rcases CoreMode.zok_cases hz hc with hm | ⟨t, c, u, hu, Q, hsub, hB, hpos⟩ | ⟨u, hu, w, hw', hs⟩
  · obtain ⟨hcl, hr⟩ := selGo_selM [] body hsel htop hw x arms hm
    exact ⟨hcl, hr.imp id fun ⟨a, ha, hua⟩ ↦ ⟨a, ha.resolve_left List.not_mem_nil, hua⟩⟩
  · cases u with
    | ite c0 z n =>
      obtain ⟨hcl, hr⟩ := CoreMode.sel_nested hsel htop hw hB hsub rfl (hpos ▸ hp)
      exact ⟨hcl, Or.inr hr⟩
    | match_ y as =>
      refine (CoreMode.selGo_arms hsel y as hu x arms (subBlock_sub (s := .match_ y as) (c := c) ?_)).elim
      rw [hsub]; simp
    | atom _ | call _ _ _ | callIf _ _ _ | dispatch _ _ _ _ | ret _ =>
      have : (Q ++ Stmt.match_ x arms :: ss).length = 0 := by rw [← hsub]; rfl
      simp at this
  · exact (CoreMode.selGo_deep hsel u hu w hw' x arms hs).elim

end Walk

end

end LeanVM.Guest.Bridge

namespace LeanVM.Guest.Bridge

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B2C
open LeanVM.Guest.Check (getF getF_eq)

public section

/-- **A chained `match`'s target cell, on the arm the path takes**: each chain's arms jump through one
cell (`chainOneB`), and a path takes one of them (`walk_takes`). -/
theorem chain_taken {j : ℕ} {σ : Val} {es : List Ev} {vs : List V} (hj1 : 0 < j) (hj2 : j < nFns)
    (hw : walk σ (coreOf j).body = .ret es vs) {ch : ℕ × ℕ × List ℕ × ℕ × ℕ} (hch : ch ∈ (plumbOf j).chains)
    {t : ℕ} (ht : t ∈ ch.2.2.1) : ∃ k, ch.2.2.1[k]? = some t ∧ σ (V.n ch.2.1) = ofK (addressOfIndex k) := by
  have hc := (Chained.chainOk_all _ hj1 hj2).1
  simp only [chainFn, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨-, hm⟩ := hc.2 ch hch
  split at hm
  · rename_i x arms y arms' hp _
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at hm
    obtain ⟨⟨⟨hx, -⟩, hlen⟩, -⟩ := hm
    subst hx
    obtain ⟨k, hk, hσ⟩ :=
      EndExec.walk_takes (cplOk_all _ hj1 hj2).last hw hp
    have hkt : k < ch.2.2.1.length := hlen ▸ hk
    refine ⟨k, ?_, hσ⟩
    have hone := List.all_eq_true.mp EndExec.chainOneB_true _ (List.mem_range.mpr hj2)
    have hch' := List.all_eq_true.mp (List.all_eq_true.mp hone ch hch)
    rw [List.getElem?_eq_getElem hkt, beq_iff_eq.mp (hch' _ (List.getElem_mem hkt)), beq_iff_eq.mp (hch' t ht)]
  · cases hm

/-- **What a frame's jumps read**, for function `j` (`main`'s frame `0`) at frame `fp` holding what its
check reads (`FrameHolds`), the jump table in memory: `jumpCells_of`'s fixed cells, conditions and table
targets, a chained `match`'s on the arm the path takes, at any state of the frame. -/
theorem jumpF_of {κ : ℕ} {L : MemoryImage κ} {j fp : ℕ} {σ : Val} {es : List Ev} {vs : List V} {kfps : List ℕ}
    {hdr : E × E} (hj1 : 0 < j) (hroot : j = 1 → fp = 0) (hj2 : j < nFns)
    (hlocs : (certOf j).locs.all (fun c ↦ Nat.blt c (2 ^ cellBits)) = true)
    (hF : FrameHolds L j fp σ es vs kfps hdr) (hwc : walk σ (coreOf j).body = .ret es vs)
    (hjt : Check.JTHolds glob L) (htab : End.JumpTables L)
    (hsel : ∀ x arms rest pre es' vs', HeadIn (coreOf j).body (.match_ x arms) rest →
      walk σ (coreOf j).body = .ret (pre ++ es') vs' → walk σ (.match_ x arms :: rest) = .ret es' vs' →
      CoreMode.Rd L fp ((ctxOf j).locAt x.idx) = some (σ x))
    (hdsel : ∀ x fs args rets, Stmt.dispatch x fs args rets ∈ stmtsOf (coreOf j).body →
      CoreMode.Rd L fp ((ctxOf j).locAt x.idx) = some (σ x)) :
    CoreMode.JumpF L (ctxOf j) (coreOf j).body fp σ := by
  have hrd : ∀ o, CoreMode.Rd L fp o = cellAt L fp o := fun o ↦ by
    simp [CoreMode.Rd, cellAt, addressOfIndex, pow_add]
  have hd := JumpCells.jcData_all j (by omega) (by have : nFns = fn_count% := rfl; omega)
  unfold jcData jcDataD at hd
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hstat, harms⟩, -⟩, -⟩, hextra⟩, hblock⟩, -⟩, -⟩, -⟩ := hd
  have hcont := (End.staticOk_of (by omega) hj2).cont
  have hstatB : ∀ {o : ℕ} {w : PC}, (o, w) ∈ (plumbOf j).stat →
      cellAt L fp o = some (w.word fp) ∧ (∀ a b d, w = .k a b d → a < 2 ^ 64 ∧ b < 2 ^ 64 ∧ d < 2 ^ 64) := by
    intro o w hm
    have hb := List.all_eq_true.mp hstat _ hm
    simp only [cellIn, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hb
    refine ⟨hF.stat _ hm hb.1.1 hb.1.2, fun a b d hw' ↦ ?_⟩
    subst hw'
    simpa only [Bool.and_eq_true, Nat.blt_eq, and_assoc] using hb.2
  refine ⟨?zero, ?nz, ?self, ?pcw, ?cond, ?arm, hsel, fun _ _ _ x fs args rets hm ↦ hdsel x fs args rets hm⟩
  case zero =>
    intro o hz
    rw [hrd]
    unfold AlignCtx.zeroAt at hz
    split at hz
    · rename_i k0 k1 k2 hso
      simp only [Bool.and_eq_true, Nat.beq_eq] at hz
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hz
      rw [(hstatB (statOf_ofData hso)).1]
      simp [PC.word, imm_zero]
    · cases hz
  case nz =>
    intro o hz
    rw [hrd]
    unfold AlignCtx.nzAt at hz
    split at hz
    · rename_i k0 k1 k2 hso
      obtain ⟨hr, hk⟩ := hstatB (statOf_ofData hso)
      obtain ⟨ha, hb, hc⟩ := hk k0 k1 k2 rfl
      refine ⟨_, hr, Mode.imm_ne_zero ha hb hc fun ⟨h0, h1, h2⟩ ↦ ?_⟩
      subst h0 h1 h2
      simp at hz
    · cases hz
  case self =>
    intro o hz
    rw [hrd]
    unfold AlignCtx.selfAt at hz
    split at hz
    · rename_i hso
      rw [(hstatB (statOf_ofData hso)).1]
      simp [PC.word, addressOfIndex]
    · rename_i hso
      have h1 : j = 1 := by simpa [ctxOf, AlignCtx.ofData] using hz
      rw [(hstatB (statOf_ofData hso)).1, hroot h1]
      simp only [PC.word]
      rw [(imm_of_ofBits rfl).trans LeanVM.Parameters.ofK_one]
      simp
    · cases hz
  case pcw =>
    intro o t hz
    rw [hrd]
    unfold AlignCtx.pcAt at hz
    split at hz
    · rename_i k0 hso
      rw [(hstatB (statOf_ofData hso)).1]
      simp only [PC.word]
      rw [imm_of_ofBits (Exec.PowTree.find_ok (Exec.PowTree.ok_of_okW Checked.powTree_ok) hz)]
    · cases hz
  case cond =>
    intro es' vs' hw' c hc
    rw [hwc, Out.ret.injEq] at hw'
    obtain ⟨rfl, rfl⟩ := hw'
    rw [hrd]
    have hcc : c ∈ condsOf (coreOf j).body := walk_inK _ (by rw [hwc, evsOf_ret]; exact hc)
    have hco := blockB_conds _ _ hblock c hcc
    unfold condOk at hco
    simp only [Bool.and_eq_true, Nat.blt_eq] at hco
    obtain ⟨hidx, hxc⟩ := hco
    split at hxc
    · rename_i x hxs
      have hloc := cellW_spec hcont hxs
      simp only [cellIn, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hxc
      have hval := hF.val c (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨_, hc, by simp [Ev.uses]⟩))) (by rw [cellJ, hloc]; exact hxc.1)
        (by rw [cellJ, hloc]; exact hxc.2)
      have hxn : (extraOf j).lookup c.idx = none := by
        cases hl : (extraOf j).lookup c.idx with
        | none => rfl
        | some c' =>
          have hm := mem_of_lookupN hl
          have := List.all_eq_true.mp hextra _ hm
          split at this
          · rename_i y hy
            rw [cellW_spec hcont hy] at hloc
            simp only [Nat.blt_eq] at this
            omega
          · cases this
      have hla : (ctxOf j).locAt c.idx = (certOf j).locs.getD c.idx 0 := locAt_ofData hlocs hxn hidx
      rw [hla]
      exact hval
    · cases hxc
  case arm =>
    intro x arms hmem od a ha hax k t hσk ht'
    have hnum : x = V.n x.idx := numbered_eq (blockB_sels _ _ hblock _ hmem x arms rfl)
    have hσx : σ (V.n a.1) = ofK (addressOfIndex k) := by rw [hax, ← hnum]; simpa [addressOfIndex] using hσk
    have hglob : glob.jt.get (a.2 + k) = some t := by
      change Data.jtTrie.get (a.2 + k) = some t
      rw [← getF_eq]; exact ht'
    obtain ⟨hf, hlt⟩ := tbl_slot hjt htab hglob
    have hword := tbl_armWord hσx hf hlt
    have hmem' := arms_ofData ha
    have hb := List.all_eq_true.mp harms _ hmem'
    simp only [cellIn, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hb
    unfold armsOf at hmem'
    rcases List.mem_append.mp hmem' with hmem' | hmem'
    · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hmem'
      simp only [Prod.mk.injEq] at hqe
      obtain ⟨rfl, rfl⟩ := hqe
      rw [hrd, cellAt, hF.arm q hq hb.1 hb.2, hword]
    · obtain ⟨ch, hch, hm⟩ := List.mem_flatMap.mp hmem'
      obtain ⟨t', ht'', hqe⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at hqe
      obtain ⟨rfl, rfl⟩ := hqe
      obtain ⟨k', hk', hσk'⟩ := chain_taken hj1 hj2 hwc hch ht''
      obtain ⟨-, -, -, -, hrd'⟩ := hF.chain ch hch k' t' hk' hσk'
      rw [hrd, cellAt, hrd' hb.1 hb.2, hword]

end

end LeanVM.Guest.Bridge

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B2C (idxOf entryOf FrameHolds plumbOf fsN fn_of_idx cellJ namedOf)
open LeanVM.Guest.Bridge (FnAl ProgAl AtPc Ent entOf alOf)
open LeanVM.Prover.Exec

public section

theorem ptrOf_uses {a : Atom} {p : V} (h : CoreMode.ptrOf a = some p) : p ∈ Memory.atomUses a := by
  cases a with
  | load d p' off => cases h; simp [Memory.atomUses]
  | hint hh =>
    simp only [CoreMode.ptrOf, Option.map_eq_some_iff] at h
    obtain ⟨⟨p', off, len⟩, hd, rfl⟩ := h
    cases hh with
    | witness s d => cases d <;> simp_all [CoreMode.hintHeap, Memory.atomUses, Memory.hintUses, Memory.destUses]
    | bits v st nb d => cases d <;> simp_all [CoreMode.hintHeap, Memory.atomUses, Memory.hintUses, Memory.destUses]
    | bitsExp v nb d => cases d <;> simp_all [CoreMode.hintHeap, Memory.atomUses, Memory.hintUses, Memory.destUses]
    | digitsExp v nb nd db st sc d =>
      cases d <;> simp_all [CoreMode.hintHeap, Memory.atomUses, Memory.hintUses, Memory.destUses]
    | windowsExp v st w c d => cases d <;> simp_all [CoreMode.hintHeap, Memory.atomUses, Memory.hintUses, Memory.destUses]
    | _ => simp [CoreMode.hintHeap] at hd
  | _ => cases h

/-- **A callee a context names by entry** is a compiled function entered there. -/
theorem ctxOf_ent {j t : ℕ} {g : FnId} (h : (Bridge.ctxOf j).entOk t g = true) :
    ∃ c, B2C.idxOf g = some c ∧ (Bridge.ctxOf c).entry = t := by
  simp only [Bridge.ctxOf, Bridge.AlignCtx.ofData, Bridge.AlignCtx.entOk] at h
  split at h
  · rename_i g' hg
    have hgg : g' = g := Nat.eq_of_beq_eq_true h
    subst hgg
    have hm := Bridge.getF_trieOf hg
    simp only [Bridge.entsOf, List.map_map, List.mem_map, Function.comp_apply, Prod.mk.injEq] at hm
    obtain ⟨c, hc, rfl, rfl⟩ := hm
    obtain ⟨h1, h2⟩ := Bridge.calleesOf_mem hc
    exact ⟨c, B2C.idxOf_coreOf h1 h2, rfl⟩
  · cases h

/-- **The core route's frames are honest**, on the tracks' invariant. -/
theorem coreHonAll_X {Ks : List Mode.Cert} {Km : Mode.Cert} {E0 : Mode.Env} {A : FnId → FnAl}
    {Y : Ref → St → Prop} (certs : ModeCerts Ks Km E0) (hKs : ∀ K ∈ Ks, K.F.entry ≠ 0)
    (hP : ProgAl guestProgram coreProgram A) (hmain : entOf A fn_idx% «main» = End.mainEntry) (hJ : JumpCellsAt A)
    (hL : AlLayout A) (hAX : ∀ f j, B2C.idxOf f = some j → (A f).X = Bridge.ctxOf j)
    (hLk : ∀ L ∈ Res.anyLinks, LinkOk L) :
    CoreHonAll Ks (XOf Y) := by
  intro r hr K hK Cf hCf hent s i hon' hi hpc
  obtain ⟨f, hf, hcode, hentry, -⟩ := certs.fn K hK
  have hif : i < f.instructionCount := by
    rw [← CompiledFunction.length_code (CompiledFunction.wellChunked_of_mem hf), ← hcode]; exact hi
  have hge : proLen ≤ s.steps := by
    rcases hon'.1.1 with ⟨hlt, hpcs, -⟩ | ⟨hge, -⟩
    · have := consecutive_entry functions_consecutive _ f0_mem f hf (by rw [f0_entry']; omega)
        (by rw [f0_entry']; show f.entryPc < 0 + proLen; omega)
      rw [f0_entry'] at this
      exact absurd (hentry.trans this) (hKs K hK)
    · exact hge
  have hpcf := guest_pc_lt hf hif
  obtain ⟨done, e0, st, htr⟩ := trackAt_X hP hmain hJ hL hr hon' hge (by omega)
  obtain ⟨e, st', hst, hE, hfp, hat⟩ := htr.top
  obtain ⟨rd, hH, hXh⟩ := hr.honest
  obtain ⟨hI, j, bufs, kids, vs, hj, hIt, hfn, hw, hF⟩ :=
    htr.frames hr.name hH hXh.covers e (by rw [hst]; exact List.mem_cons_self)
  -- the frame's function is `K`'s
  have hentK : entryOf e.I.t.name = K.F.entry := by
    obtain ⟨off, hpcoff, p, hal, -⟩ := hat
    obtain ⟨cf, hcf, hcent, hcentry, hlen⟩ := hL _ _ hE.find
    obtain ⟨ins, hins⟩ := hP.code_at hE.find hal
    have hoff : off < cf.instructionCount := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hins).1 hlen
    rw [hcent] at hpcoff
    have heq : cf.entryPc = f.entryPc := by
      rcases le_total cf.entryPc f.entryPc with h1 | h1
      · exact (consecutive_entry functions_consecutive cf hcf f hf h1 (by omega)).symm
      · exact consecutive_entry functions_consecutive f hf cf hcf h1 (by omega)
    rw [hcentry, heq, hentry]
  -- it is `Cf`'s function
  have hCfO : CoreMode.CfOk Cf := hCf
  obtain ⟨j0, hj0, he0, hc0, -, hx0, hb0, hsm0, -⟩ := hCf
  obtain ⟨-, -, -, -, -, -, -, -, -, hjn⟩ := fn_of_idx hj
  have hjj : j = j0 := fnOf_entry_inj hjn hj0 (by rw [← B2C.entryOf_of hj, hentK, ← hent, he0])
  subst hjj
  rw [hc0] at hfn
  -- the honest valuation
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hb0
  obtain ⟨⟨⟨hb0, hres0⟩, hgl0⟩, hfa0⟩ := hb0
  simp only [CoreMode.honB, CoreMode.honAt, CoreMode.stmtsAll_eq, Bool.and_eq_true, List.all_eq_true] at hb0
  obtain ⟨⟨⟨⟨⟨⟨⟨hlocs, hbody⟩, hptr⟩, hpar⟩, hcells⟩, hrc⟩, hj1⟩, hselB⟩ := hb0
  have hfpL : e.I.fp = s.fp := hfp
  -- `main`'s instance is the root, in frame `0`
  have hroot : j = 1 → s.fp = 0 := fun h1 ↦ by
    rw [← hfpL]
    rcases Bridge.insts_main_or _ _ _ hH.valid e.I hI with ⟨h0, -⟩ | h0
    · exact h0
    · exact absurd ((B2C.idx_one_iff hj).mp h1) h0
  have hXA : (A e.I.t.name).X = Cf.X := by rw [hAX _ _ hj, hx0]
  have hJC : Bridge.JumpCells r.img A e s.pc := hJ r hr _ _ _ _ _ (by rw [← hst]; exact htr)
  have hparF : ∀ k < Cf.fn.params.length, CoreMode.Rd r.img s.fp (2 + k) = some (e.σ (V.n k)) := by
    -- a parameter at its cell
    intro k hk
    have hc := hcells k (List.mem_range.mpr hk)
    simp only [Nat.beq_eq, CoreMode.FnV.of_fs] at hc
    have hfs : 2 + k < fsN j := of_decide_eq_true hc.2
    have hpe := CoreMode.paramsN_eq _ 0 hpar
    have hnamed : V.n k ∈ namedOf (coreOf j).params (e.pre ++ e.es) vs := by
      simp only [namedOf, List.mem_append]
      refine Or.inl (Or.inl ?_)
      rw [hc0, hpe]
      simpa using hk
    have := hF.val (V.n k) hnamed (by omega) (by omega)
    rw [hc.1] at this
    rw [← hfpL]
    simpa [CoreMode.Rd, addressOfIndex, pow_add] using this
  have hfind : coreProgram.find? e.I.t.name = some Cf.fn := by rw [hfn]; exact hE.find
  have hpN : Cf.fn.params = (List.range Cf.fn.params.length).map V.n := by
    rw [List.range_eq_range']; exact CoreMode.paramsN_eq _ 0 hpar
  suffices hB : CoreMode.HonB r.img Cf s.fp e.σ by
    -- its semantic contracts' obligations, at a valuation agreeing with the instance's below `GB`
    have hsemOf : ∀ σ' : Val, (∀ v : V, v.idx < CoreMode.GB → σ' v = e.σ v) →
        (∀ vs, CoreMode.vgK Cf.fn = some vs → Cf.H.sig.ghosts = vs.length ∧
          ∀ j v, vs[j]? = some v → σ' (.n (CoreMode.GB + j)) = e.σ (.n v)) →
        CoreMode.HonB r.img Cf s.fp σ' → CoreMode.SemF Cf r.img.read σ' := fun σ' hag hvg hB' ↦ by
      cases hsf : CoreMode.FnReg.semFns.lookup Cf.fn.id with
      | some x =>
        obtain ⟨hxpre, hxpost, hfa, hreq⟩ := hCfO.semX hsf
        exact CoreMode.FnReg.semFns_ok _ (CoreMode.lookup_memL hsf) hr e.I hI e.σ bufs kids
          (by rw [Program.id_of_find? hfind]; exact hIt) Cf (by rw [Program.id_of_find? hfind]; exact hfind) hsm0 hxpre hxpost hfa
          (by simpa [Program.id_of_find? hfind] using hreq) σ'
          hag hvg
          (by rw [hfpL]; exact hB')
      | none =>
        obtain ⟨h1, h2, h3, h4⟩ := hCfO.semNone hsf
        exact CoreMode.semF_none h1 h2 h3 h4
    -- the walk of a valuation with ghost words is the instance's
    have hWg : ∀ gw : List E, CoreMode.ngB Cf.fn = true →
        walk (CoreMode.setG e.σ gw) Cf.fn.body = walk e.σ Cf.fn.body := fun gw hng ↦
      Memory.walk_congr _ fun v hv ↦
        CoreMode.setG_eq ((CoreMode.ngB_spec hng).1.2 v (List.mem_append_left _ hv))
    cases hlk : CoreMode.lkK Cf.fn with
    | some L =>
      -- a linked stream: its ghost words its own parameter words, then the word its link names
      have hgl1 : CoreMode.lkGl Cf = true := by
        simpa only [CoreMode.glOk, hlk, Option.isSome_some, Bool.cond_true] using hgl0
      obtain ⟨L', hL', hLlt, hxp, hpreR, hgle, hgh, hix, hlt, hng, hfam, hvk, hck, hsk, hmk⟩ := lkGl_spec hgl1
      obtain rfl : L' = L := Option.some.inj (hL'.symm.trans hlk)
      obtain ⟨fam, hlf⟩ := Option.isSome_iff_exists.mp hfam
      have hlf' : CoreMode.FnReg.lkFams.lookup Cf.fn.id = some fam := hlf
      obtain ⟨M, hcons, hnone, hall⟩ := CoreMode.FnReg.lkFams_ok _ (CoreMode.lookup_memL hlf') hr e.I hI e.σ bufs
        kids (by rw [Program.id_of_find? hfind]; exact hIt) Cf (by rw [Program.id_of_find? hfind]; exact hfind) hsm0
        hF.hdr1
      have hag : ∀ v : V, v.idx < CoreMode.GB → CoreMode.setG e.σ
          ((Cf.H.sig.gw.map fun x ↦ (r.img.read (x.1.addrW (CoreMode.vw e.σ))).getD 0) ++ [M]) v = e.σ v :=
        fun v hv ↦ CoreMode.setG_eq hv
      have hgwR : CoreMode.GwR r.img Cf.H.sig (CoreMode.setG e.σ
          ((Cf.H.sig.gw.map fun x ↦ (r.img.read (x.1.addrW (CoreMode.vw e.σ))).getD 0) ++ [M])) :=
        CoreMode.gwR_setG_app (by rw [hgh]; rfl) hix hlt
      -- the last ghost word, the word the link names
      have hM : CoreMode.vw (CoreMode.setG e.σ
          ((Cf.H.sig.gw.map fun x ↦ (r.img.read (x.1.addrW (CoreMode.vw e.σ))).getD 0) ++ [M]))
          (CoreMode.GB + Cf.H.sig.gw.length) = M := by
        have hO := CoreMode.ownG_setG (G := Cf.H.sig) (σ := e.σ)
          (gw := (Cf.H.sig.gw.map fun x ↦ (r.img.read (x.1.addrW (CoreMode.vw e.σ))).getD 0) ++ [M])
          (by rw [List.length_append, List.length_map, hgh]; rfl)
        have h2 := congrArg (·[Cf.H.sig.gw.length]?) hO
        simp only [CoreMode.ownG, List.getElem?_map,
          List.getElem?_range (show Cf.H.sig.gw.length < Cf.H.sig.ghosts by omega), Option.map_some] at h2
        rw [List.getElem?_append_right (by simp), List.length_map, Nat.sub_self, List.getElem?_cons_zero] at h2
        exact Option.some.inj h2
      have hB' := CoreMode.honB_setG
        (gw := (Cf.H.sig.gw.map fun x ↦ (r.img.read (x.1.addrW (CoreMode.vw e.σ))).getD 0) ++ [M]) hB hng
      -- its semantic contracts' obligations, but for the linked stream's run
      have hS' : CoreMode.SemF Cf.semV r.img.read (CoreMode.setG e.σ
          ((Cf.H.sig.gw.map fun x ↦ (r.img.read (x.1.addrW (CoreMode.vw e.σ))).getD 0) ++ [M])) := by
        cases hsf : CoreMode.FnReg.semFns.lookup Cf.fn.id with
        | some x =>
          obtain ⟨hxpre, hxpost, hfa, hreq⟩ := hCfO.semX hsf
          have hfa' : (Cf.semV.fn.loop || !CoreMode.faTail Cf.semV || CoreMode.faNeed Cf.semV) = true := hfa
          have hreq' : ∀ q ∈ CoreMode.FnReg.semReqOf Cf.fn.id, q ∈ Cf.semV.H.sig.preR := hreq
          exact CoreMode.FnReg.semFns_ok _ (CoreMode.lookup_memL hsf) hr e.I hI e.σ bufs kids
            (by rw [Program.id_of_find? hfind]; exact hIt) Cf.semV
            (by rw [Program.id_of_find? hfind]; exact hfind) hsm0
            (fun q hq ↦ hxpre q (List.mem_filter.mp hq).1) hxpost hfa'
            (by simpa [Program.id_of_find? hfind] using hreq') _ hag
            (fun vs h ↦ by
              have h' : CoreMode.vgK Cf.fn = some vs := h
              rw [hvk] at h'
              cases h')
            (by rw [hfpL]; exact hB'.semV)
        | none =>
          obtain ⟨h1, h2, h3, h4⟩ := hCfO.semNone hsf
          exact (CoreMode.semF_none h1 h2 h3 h4).semV
      refine ⟨CoreMode.setG e.σ
          ((Cf.H.sig.gw.map fun x ↦ (r.img.read (x.1.addrW (CoreMode.vw e.σ))).getD 0) ++ [M]), hB',
        fun hxw ↦ ?_, (fun d b k h ↦ by rw [hgle] at h; cases h), hgwR, hS', ?_⟩
      · exact resOk_instG hr hI hIt hfind hres0 hparF hxw (fun m hm ↦ hag (.n m) hm)
          (fun x hx ↦ by cases x <;> simp [CoreMode.mlSub, hmk] at hx)
          (fun x hx ↦ by cases x <;> simp [CoreMode.stSub, hsk] at hx)
          (fun x hx ↦ by rw [CoreMode.cmSub_none hck] at hx; cases hx)
          (fun x hx ↦ gwFam_inst hr hI hIt hfind hag hng hgwR hx)
          (fun x hx ↦ by rw [CoreMode.vgSub_none hvk] at hx; cases hx)
          (fun x hx ↦ by
            simp only [CoreMode.lkSub, CoreMode.lkFam, hlf', Option.any_some, Bool.and_eq_true] at hx
            exact (hall _ hag).1 _ (Nat.le_add_right _ _) hM x hx.2)
      · rw [← hfpL]
        refine lkF_of hsm0 hcons hnone (fun q hq hb ↦ .inr ⟨L, hlk, hxp q hq hb⟩) (fun L1 hL1 ↦ ?_)
          fun hself ↦ (hall _ hag).2 (hWg _ hng) (by rw [hfpL]; exact hB') hself
        obtain rfl : L1 = L := Option.some.inj (hL1.symm.trans hlk)
        exact ⟨hLlt, hpreR, hgh, hM⟩
    | none =>
    have hgl0 : CoreMode.glOk1 Cf = true := by
      simpa only [CoreMode.glOk, hlk, Option.isSome_none, Bool.cond_false] using hgl0
    -- no residual of a linked stream's family
    have hlkS : ∀ {σ' : Val} x, CoreMode.lkSub Cf.fn Cf.H.sig.gw.length x = true → x.Holds σ' := fun x hx ↦ by
      rw [CoreMode.lkSub_none hlk] at hx; cases hx
    -- its linked streams' obligations: its callees', from its family, or none
    have hlkOf : ∀ σ' : Val, (∀ v : V, v.idx < CoreMode.GB → σ' v = e.σ v) →
        walk σ' Cf.fn.body = walk e.σ Cf.fn.body → CoreMode.HonB r.img Cf s.fp σ' →
        CoreMode.SemF Cf r.img.read σ' → CoreMode.LkF r.img Cf s.fp σ' := fun σ' hag hW hB' hS' ↦ by
      cases hlf : CoreMode.FnReg.lkFams.lookup Cf.fn.id with
      | none =>
        obtain ⟨h1, h2⟩ := hCfO.lkNone hlf
        exact CoreMode.lkF_none hS'.xpre h1 h2
      | some fam =>
        obtain ⟨M, hcons, hnone, hall⟩ := CoreMode.FnReg.lkFams_ok _ (CoreMode.lookup_memL hlf) hr e.I hI e.σ bufs
          kids (by rw [Program.id_of_find? hfind]; exact hIt) Cf (by rw [Program.id_of_find? hfind]; exact hfind)
          hsm0 hF.hdr1
        rw [← hfpL]
        exact lkF_of hsm0 hcons hnone (fun q hq _ ↦ .inl (hS'.xpre q hq))
          (fun L1 hL1 ↦ by rw [hlk] at hL1; cases hL1)
          fun hself ↦ (hall σ' hag).2 hW (by rw [hfpL]; exact hB') hself
    cases hvk : CoreMode.vgK Cf.fn with
    | some vs =>
      -- its ghost words values of its own body
      have hgl1 := hgl0
      simp only [CoreMode.glOk1, hvk, Option.isSome_some, Bool.cond_true, CoreMode.vgGl, Option.any_some,
        Bool.and_eq_true, Nat.beq_eq, List.isEmpty_iff, List.all_eq_true, Nat.blt_eq,
        Option.isNone_iff_eq_none] at hgl1
      obtain ⟨⟨⟨⟨⟨⟨⟨hgh, hlt⟩, hgle⟩, hng⟩, hml⟩, hst⟩, hcm⟩, hgw0⟩ := hgl1
      have hσg : ∀ j v, vs[j]? = some v →
          CoreMode.setG e.σ (vs.map fun v ↦ e.σ (.n v)) (.n (CoreMode.GB + j)) = e.σ (.n v) := fun j v hv ↦ by
        have hO := CoreMode.ownG_setG (G := Cf.H.sig) (σ := e.σ) (gw := vs.map fun v ↦ e.σ (.n v))
          (by rw [List.length_map, hgh])
        have hj : j < Cf.H.sig.ghosts := by rw [hgh]; exact (List.getElem?_eq_some_iff.mp hv).1
        have h2 := congrArg (·[j]?) hO
        simp only [CoreMode.ownG, List.getElem?_map, List.getElem?_range hj, Option.map_some, hv] at h2
        exact Option.some.inj h2
      have hag : ∀ v : V, v.idx < CoreMode.GB → CoreMode.setG e.σ (vs.map fun v ↦ e.σ (.n v)) v = e.σ v :=
        fun v hv ↦ CoreMode.setG_eq hv
      refine ⟨CoreMode.setG e.σ (vs.map fun v ↦ e.σ (.n v)), CoreMode.honB_setG hB hng, fun hxw ↦ ?_,
        (fun d b k h ↦ by rw [hgle] at h; cases h), (fun c j hc ↦ by rw [hgw0] at hc; cases hc),
        (hsemOf _ hag (fun vs' h ↦ by rw [hvk, Option.some.injEq] at h; subst h; exact ⟨hgh, hσg⟩)
          (CoreMode.honB_setG hB hng)).semV,
        hlkOf _ hag (hWg _ hng) (CoreMode.honB_setG hB hng)
          (hsemOf _ hag (fun vs' h ↦ by rw [hvk, Option.some.injEq] at h; subst h; exact ⟨hgh, hσg⟩)
            (CoreMode.honB_setG hB hng))⟩
      exact resOk_instG hr hI hIt hfind hres0 hparF hxw (fun m hm ↦ hag (.n m) hm)
        (fun x hx ↦ by cases x <;> simp [CoreMode.mlSub, hml] at hx)
        (fun x hx ↦ by cases x <;> simp [CoreMode.stSub, hst] at hx)
        (fun x hx ↦ by rw [CoreMode.cmSub_none hcm] at hx; cases hx)
        (fun x hx ↦ by rw [hgw0, CoreMode.gwFam_nil] at hx; cases hx)
        (CoreMode.vgSub_holds fun vs' h j v hv ↦ by
          rw [hvk, Option.some.injEq] at h
          subst h
          rw [hσg j v hv, hag (.n v) (hlt v (List.mem_of_getElem? hv))]) hlkS
    | none =>
    have hvn : ∀ (σ' : Val) vs, CoreMode.vgK Cf.fn = some vs → Cf.H.sig.ghosts = vs.length ∧
        ∀ j v, vs[j]? = some v → σ' (.n (CoreMode.GB + j)) = e.σ (.n v) := fun _ vs h ↦ by rw [hvk] at h; cases h
    have hgl0 : CoreMode.glOk0 Cf = true := by
      simpa only [CoreMode.glOk1, hvk, Option.isSome_none, Bool.cond_false] using hgl0
    cases hck : CoreMode.cmK Cf.fn with
    | some m =>
      -- a frame loop of the gap walk: its ghost words its caller's entries, bound and frame
      have hgl1 := hgl0
      simp only [CoreMode.glOk0, hck, Option.isSome_some, Bool.cond_true, CoreMode.cmGl, Option.any_some,
        Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at hgl1
      obtain ⟨⟨⟨hglv, hgh⟩, hng⟩, hgw0⟩ := hgl1
      obtain ⟨gw, hsub, hglF⟩ := CoreMode.FnReg.cmLoops_ok _ (CoreMode.lookup_memL hck) hr _ hI e.σ bufs kids
        (by rw [Program.id_of_find? hfind]; exact hIt) _ (by rw [Program.id_of_find? hfind]; exact hfind) hck hF.hdr1
      refine ⟨CoreMode.setG e.σ gw, CoreMode.honB_setG hB hng, fun hxw ↦ ?_, ?_,
        (fun c j hc ↦ by rw [List.isEmpty_iff.mp hgw0] at hc; cases hc),
        (hsemOf _ (fun v hv ↦ CoreMode.setG_eq hv) (hvn _) (CoreMode.honB_setG hB hng)).semV,
          hlkOf _ (fun v hv ↦ CoreMode.setG_eq hv) (hWg _ hng) (CoreMode.honB_setG hB hng)
            (hsemOf _ (fun v hv ↦ CoreMode.setG_eq hv) (hvn _) (CoreMode.honB_setG hB hng))⟩
      · exact resOk_instG hr hI hIt hfind hres0 hparF hxw
          (fun m hm ↦ CoreMode.setG_eq (show (V.n m).idx < CoreMode.GB from hm))
          (fun x hx ↦ by cases x <;> simp [CoreMode.mlSub, cmK_mlK hck] at hx)
          (fun x hx ↦ by cases x <;> simp [CoreMode.stSub, cmK_stK hck] at hx) hsub
          (fun x hx ↦ by rw [List.isEmpty_iff.mp hgw0, CoreMode.gwFam_nil] at hx; cases hx)
          (fun x hx ↦ by rw [CoreMode.vgSub_none hvk] at hx; cases hx) hlkS
      · rw [← hfpL]
        exact hglF Cf rfl hglv hgh
    | none =>
    cases hsk : CoreMode.stK Cf.fn with
    | some p =>
      -- a stream-cursor loop: its ghost words its caller's stream and frame
      obtain ⟨D, v, S⟩ := p
      have hgl1 := hgl0
      simp only [CoreMode.glOk0, hck, hsk, Option.isSome_none, Bool.cond_false, Option.isSome_some, Bool.cond_true,
        CoreMode.stGl, Option.any_some,
        Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at hgl1
      obtain ⟨⟨⟨hglv, hgh⟩, hng⟩, hgw0⟩ := hgl1
      have hmk := stK_mlK hsk
      obtain ⟨a, ha, haD, hsub⟩ := st_inst hr hI hIt hfind hsk
      have hD0 : D ≠ 0 := stK_D hsk
      refine ⟨CoreMode.setG e.σ [refMem r.img (a + D), ofK (Parameters.g ^ a)], CoreMode.honB_setG hB hng,
        fun hxw ↦ ?_, ?_, (fun c j hc ↦ by rw [List.isEmpty_iff.mp hgw0] at hc; cases hc),
        (hsemOf _ (fun v hv ↦ CoreMode.setG_eq hv) (hvn _) (CoreMode.honB_setG hB hng)).semV,
          hlkOf _ (fun v hv ↦ CoreMode.setG_eq hv) (hWg _ hng) (CoreMode.honB_setG hB hng)
            (hsemOf _ (fun v hv ↦ CoreMode.setG_eq hv) (hvn _) (CoreMode.honB_setG hB hng))⟩
      · exact resOk_instG hr hI hIt hfind hres0 hparF hxw
          (fun m hm ↦ CoreMode.setG_eq (show (V.n m).idx < CoreMode.GB from hm))
          (fun x hx ↦ by cases x <;> simp [CoreMode.mlSub, hmk] at hx) hsub
          (fun x hx ↦ by rw [CoreMode.cmSub_none hck] at hx; cases hx)
          (fun x hx ↦ by rw [List.isEmpty_iff.mp hgw0, CoreMode.gwFam_nil] at hx; cases hx)
          (fun x hx ↦ by rw [CoreMode.vgSub_none hvk] at hx; cases hx) hlkS
      · rw [← hfpL]
        exact stGlF hglv hgh hD0 (rd_hdr hF.hdr1 ha) haD
    | none =>
    cases hmk : CoreMode.mlK Cf.fn with
    | none =>
      have hgl1 := hgl0
      simp only [CoreMode.glOk0, hck, hsk, hmk, Option.isSome_none, Bool.cond_false] at hgl1
      rcases Bool.or_eq_true_iff.mp hgl1 with hgl1 | hal
      · rcases Bool.or_eq_true_iff.mp hgl1 with hgl1 | hgl1
        · -- no ghost: its residuals and linked cells at its valuation
          rw [Bool.and_eq_true, Bool.and_eq_true] at hgl1
          obtain ⟨⟨hgl1, -⟩, hgw0⟩ := hgl1
          refine ⟨e.σ, hB, fun hxw ↦ ?_, ?_, fun c j hc ↦ ?_, (hsemOf _ (fun _ _ ↦ rfl) (hvn _) hB).semV,
            hlkOf _ (fun _ _ ↦ rfl) rfl hB (hsemOf _ (fun _ _ ↦ rfl) (hvn _) hB)⟩
          · exact resOk_inst hr hI hIt hfind hres0 hmk hsk hck hvk hlk (List.isEmpty_iff.mp hgw0) hparF hxw
          · rw [← hfpL]
            exact glF_inst hr hI hIt hfind hpN hLk hgl1 hF.hdr1 _
          · rw [List.isEmpty_iff.mp hgw0] at hc; cases hc
        · -- its ghost words its own parameter words
          rw [Bool.and_eq_true] at hgl1
          obtain ⟨hgle, hgs⟩ := hgl1
          have hng : CoreMode.ngB Cf.fn = true := by
            simp only [CoreMode.gwSlots, Bool.and_eq_true] at hgs; exact hgs.2
          refine ⟨CoreMode.setG e.σ (Cf.H.sig.gw.map fun x ↦ (r.img.read (x.1.addrW (CoreMode.vw e.σ))).getD 0),
            CoreMode.honB_setG hB hng, fun hxw ↦ ?_, fun d b k h ↦ ?_, CoreMode.gwR_setG hgs,
            (hsemOf _ (fun v hv ↦ CoreMode.setG_eq hv) (hvn _) (CoreMode.honB_setG hB hng)).semV,
          hlkOf _ (fun v hv ↦ CoreMode.setG_eq hv) (hWg _ hng) (CoreMode.honB_setG hB hng)
            (hsemOf _ (fun v hv ↦ CoreMode.setG_eq hv) (hvn _) (CoreMode.honB_setG hB hng))⟩
          · exact resOk_instG hr hI hIt hfind hres0 hparF hxw
              (fun m hm ↦ CoreMode.setG_eq (show (V.n m).idx < CoreMode.GB from hm))
              (fun x hx ↦ by cases x <;> simp [CoreMode.mlSub, hmk] at hx)
              (fun x hx ↦ by cases x <;> simp [CoreMode.stSub, hsk] at hx)
              (fun x hx ↦ by rw [CoreMode.cmSub_none hck] at hx; cases hx)
              (fun x hx ↦ gwFam_inst hr hI hIt hfind (fun v hv ↦ CoreMode.setG_eq hv) hng (CoreMode.gwR_setG hgs) hx)
              (fun x hx ↦ by rw [CoreMode.vgSub_none hvk] at hx; cases hx) hlkS
          · rw [List.isEmpty_iff.mp hgle] at h; cases h
      · -- a loop callee of a link of `anyLinks`: its ghost word its caller's frame address
        simp only [CoreMode.alGl, Bool.and_eq_true, Nat.beq_eq] at hal
        obtain ⟨⟨⟨hany, hgh⟩, hng⟩, hgw0⟩ := hal
        have hnp : Cf.fn.params.length < CoreMode.GB := (CoreMode.ngB_spec hng).1.1
        obtain ⟨a, hglF⟩ := alGlF_inst hr hI hIt hfind hpN hLk hany hF.hdr1 hgh hnp
        refine ⟨CoreMode.setG e.σ [ofK (Parameters.g ^ a)], CoreMode.honB_setG hB hng, fun hxw ↦ ?_, ?_,
          (fun c j hc ↦ by rw [List.isEmpty_iff.mp hgw0] at hc; cases hc),
          (hsemOf _ (fun v hv ↦ CoreMode.setG_eq hv) (hvn _) (CoreMode.honB_setG hB hng)).semV,
          hlkOf _ (fun v hv ↦ CoreMode.setG_eq hv) (hWg _ hng) (CoreMode.honB_setG hB hng)
            (hsemOf _ (fun v hv ↦ CoreMode.setG_eq hv) (hvn _) (CoreMode.honB_setG hB hng))⟩
        · exact resOk_instG hr hI hIt hfind hres0 hparF hxw
            (fun m hm ↦ CoreMode.setG_eq (show (V.n m).idx < CoreMode.GB from hm))
            (fun x hx ↦ by cases x <;> simp [CoreMode.mlSub, hmk] at hx)
            (fun x hx ↦ by cases x <;> simp [CoreMode.stSub, hsk] at hx)
            (fun x hx ↦ by rw [CoreMode.cmSub_none hck] at hx; cases hx)
            (fun x hx ↦ by rw [List.isEmpty_iff.mp hgw0, CoreMode.gwFam_nil] at hx; cases hx)
            (fun x hx ↦ by rw [CoreMode.vgSub_none hvk] at hx; cases hx) hlkS
        · rw [← hfpL]
          exact hglF
    | some k =>
      -- the ghost family: its ghost word the caller's entries table
      have hgl1 := hgl0
      simp only [CoreMode.glOk0, hck, hsk, hmk, Option.isSome_none, Option.isSome_some, Bool.cond_false,
        Bool.cond_true, CoreMode.mlGl, Option.any_some, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at hgl1
      obtain ⟨⟨⟨hglv, hgh⟩, hng⟩, hgw0⟩ := hgl1
      obtain ⟨gw, hsub, hglF⟩ := CoreMode.FnReg.mlLoops_ok _ (CoreMode.lookup_memL hmk) hr _ hI e.σ bufs kids
        (by rw [Program.id_of_find? hfind]; exact hIt) _ (by rw [Program.id_of_find? hfind]; exact hfind) hmk hF.hdr1
      refine ⟨CoreMode.setG e.σ gw, CoreMode.honB_setG hB hng, fun hxw ↦ ?_, ?_,
        (fun c j hc ↦ by rw [List.isEmpty_iff.mp hgw0] at hc; cases hc),
        (hsemOf _ (fun v hv ↦ CoreMode.setG_eq hv) (hvn _) (CoreMode.honB_setG hB hng)).semV,
          hlkOf _ (fun v hv ↦ CoreMode.setG_eq hv) (hWg _ hng) (CoreMode.honB_setG hB hng)
            (hsemOf _ (fun v hv ↦ CoreMode.setG_eq hv) (hvn _) (CoreMode.honB_setG hB hng))⟩
      · exact resOk_instG hr hI hIt hfind hres0 hparF hxw
          (fun m hm ↦ CoreMode.setG_eq (show (V.n m).idx < CoreMode.GB from hm)) hsub
          (fun x hx ↦ by cases x <;> simp [CoreMode.stSub, hsk] at hx)
          (fun x hx ↦ by rw [CoreMode.cmSub_none hck] at hx; cases hx)
          (fun x hx ↦ by rw [List.isEmpty_iff.mp hgw0, CoreMode.gwFam_nil] at hx; cases hx)
          (fun x hx ↦ by rw [CoreMode.vgSub_none hvk] at hx; cases hx) hlkS
      · rw [← hfpL]
        exact hglF Cf rfl hglv hgh
  refine ⟨⟨e.pre ++ e.es, vs, rd, by rw [hfn]; exact hw, ?_⟩, fun es0 vs0 hw0 a p hl hpa ↦ ?_,
    fun hneed es0 vs0 hw0 p r0 rs hl ↦ ?_, hparF,
    fun es0 vs0 hw0 v hv ↦ ?_, fun es0 vs0 hw0 k hk ↦ ?_, fun es0 vs0 hw0 i0 c q s0 hc htk hs0 ↦ ?_,
    fun es0 vs0 hw0 i0 c q s0 hc htk hs0 htg0 t hte ↦ ?_, ?_,
    fun es0 vs0 hw0 e0 he0 ↦ ?_, fun es0 vs0 hw0 i0 c hc hi0 off oc od q hoff hoc hod hq hfetch hnx ↦ ?_,
    fun hmX ↦ hroot ?_⟩
  · -- the events hold: the instance is a node of the valid tree
    rcases insts_good (P := coreProgram) (rd := rd) _ _ _ hH.valid e.I hI with ⟨args, rets, hv⟩ | ⟨f', σ', hph⟩
    · rw [hIt] at hv
      obtain ⟨fn', hfind, -, es', vs', hw', -, hh', -⟩ := hv
      rw [hE.find, Option.some.injEq] at hfind
      subst hfind
      rw [hw, Memory.Out.ret.injEq] at hw'
      obtain ⟨rfl, -⟩ := hw'
      exact hh'
    · rw [hIt] at hph; cases hph
  · -- a pointer at its cell
    rw [hfn, hw, Memory.Out.ret.injEq] at hw0
    obtain ⟨rfl, rfl⟩ := hw0
    have hmem := Bridge.walk_atomS (σ := e.σ) Cf.fn.body (by rw [hfn, hw]; exact hl)
    have hc := hptr _ hmem
    simp only [CoreMode.ptrCellAt, CoreMode.valCell, hpa, Bool.and_eq_true,
      Option.isNone_iff_eq_none, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hx, hidx⟩, h2⟩, h3⟩ := hc
    have hloc : Cf.X.locAt p.idx = cellJ j p := by
      rw [← hx0]
      exact Bridge.locAt_ofData (List.all_eq_true.mpr hlocs) hx hidx
    have hnamed : p ∈ namedOf (coreOf j).params (e.pre ++ e.es) vs := by
      unfold namedOf
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨_, hl, by simpa [Ev.uses] using ptrOf_uses hpa⟩))
    have := hF.val p hnamed h2 h3
    rw [hloc, ← hfpL]
    simpa [CoreMode.Rd, addressOfIndex, pow_add] using this
  · -- a frame run's pointer, its first value's cell's address
    rw [hfn, hw, Memory.Out.ret.injEq] at hw0
    obtain ⟨rfl, rfl⟩ := hw0
    have hmem := Bridge.walk_atomS (σ := e.σ) Cf.fn.body (by rw [hfn, hw]; exact hl)
    simp only [CoreMode.faOkB, CoreMode.faPtrK_eq, CoreMode.stmtsAll_eq, hneed, Bool.not_true, Bool.false_or,
      List.all_eq_true] at hfa0
    have hc := hfa0 _ hmem
    simp only [CoreMode.faCellB, Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at hc
    obtain ⟨hx, hidx⟩ := hc
    have hloc : Cf.X.locAt r0.idx = cellJ j r0 := by
      rw [← hx0]
      exact Bridge.locAt_ofData (List.all_eq_true.mpr hlocs) hx hidx
    rw [hloc, ← hfpL]
    exact hF.addr (p, r0) (List.mem_filterMap.mpr ⟨_, hl, rfl⟩)
  · -- a returned value at its cell
    rw [hfn, hw, Memory.Out.ret.injEq] at hw0
    obtain ⟨rfl, rfl⟩ := hw0
    have hc := hrc _ (Bridge.walk_retS _ (by rw [hfn]; exact hw))
    simp only [CoreMode.retCellAt, List.all_eq_true] at hc
    have hc := hc v hv
    simp only [CoreMode.valCell, Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hx, hidx⟩, h2⟩, h3⟩ := hc
    have hloc : Cf.X.locAt v.idx = cellJ j v := by
      rw [← hx0]
      exact Bridge.locAt_ofData (List.all_eq_true.mpr hlocs) hx hidx
    have hnamed : v ∈ namedOf (coreOf j).params (e.pre ++ e.es) vs := List.mem_append_right _ hv
    have := hF.val v hnamed h2 h3
    rw [hloc, ← hfpL]
    simpa [CoreMode.Rd, addressOfIndex, pow_add] using this
  · -- its returned values after its parameters
    rw [hfn, hw, Memory.Out.ret.injEq] at hw0
    obtain ⟨rfl, rfl⟩ := hw0
    obtain ⟨args, rets, hv⟩ := inst_valid' hr hI hIt
    have hv' := hv
    obtain ⟨fn', hfind, hargs, es', vs', hw', hrets, -, -⟩ := hv'
    have hfe : fn' = e.fn := Option.some.inj (hfind.symm.trans hE.find)
    rw [hfe, hw, Memory.Out.ret.injEq] at hw'
    obtain ⟨rfl, rfl⟩ := hw'
    rw [hfe, ← hfn] at hargs
    have hnm : e.I.t.name = fn_idx% «main» → e.I.fp = 0 := fun hm ↦ hfpL.trans (hroot ((B2C.idx_one_iff hj).mpr hm))
    obtain ⟨-, -, -, -, -, hrr⟩ := B2C.inst_runs B2C.b2Hyps hr.name hH hXh.covers (e.I.t.total B2C.fs + 1) e.I hI
      (Nat.lt_succ_self _) hnm args rets (by rw [hIt]; exact hv)
    subst hargs hrets
    have := hrr k (by simpa using hk)
    rw [← hfpL]
    simpa [CoreMode.Rd, addressOfIndex, pow_add] using this
  · -- a call's callee frame
    rw [hfn, hw, Memory.Out.ret.injEq] at hw0
    obtain ⟨rfl, rfl⟩ := hw0
    obtain ⟨kfp, hk, hq, h0, h1, -⟩ := hJC.site _ _ hw i0 c q s0 hc htk (by rw [hXA]; exact hs0)
    have hkid := (hF.kid i0 c kfp hc hk).2.2.1
    have hret := kid_rets hr hI hIt hE.find hw hc hk htk
    refine ⟨kfp, ?_, ?_, ?_, fun k hk' ↦ ?_, fun k hk' ↦ ?_⟩
    · rw [← hfpL]; simpa [CoreMode.Rd, Bridge.cellAt, addressOfIndex, pow_add] using hq
    · simpa [CoreMode.Rd, Bridge.cellAt, addressOfIndex, pow_add] using h0
    · rw [← hfpL]; simpa [CoreMode.Rd, Bridge.cellAt, addressOfIndex, pow_add] using h1
    · simpa [CoreMode.Rd, addressOfIndex, pow_add] using hkid k hk'
    · have := hret k hk'
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some] at this
      simpa [CoreMode.Rd, addressOfIndex, pow_add] using this
  · -- a dispatch's target cell: its callee's entry
    rw [hfn, hw, Memory.Out.ret.injEq] at hw0
    obtain ⟨rfl, rfl⟩ := hw0
    obtain ⟨kfp, -, -, -, -, htgt⟩ := hJC.site _ _ hw i0 c q s0 hc htk (by rw [hXA]; exact hs0)
    rw [← hXA, hAX _ _ hj] at hte
    obtain ⟨c', hc', hce⟩ := ctxOf_ent hte
    rw [hAX _ _ hc', hce] at htgt
    rw [← hfpL]
    simpa [CoreMode.Rd, Bridge.cellAt, addressOfIndex, pow_add] using htgt htg0

  · -- what its jumps read
    rw [← hx0, ← hc0]
    simp only [Nat.blt_eq] at hj1
    have hJT := B2C.jumpTables_cover hH.toHonest hXh.covers hr.name
    rw [← hfpL]
    have hwb : walk e.σ (coreOf j).body = .ret (e.pre ++ e.es) vs := by rw [hc0, hfn]; exact hw
    -- a selector used by a top-level atom before it: at its cell
    have hselU : ∀ x, (CoreMode.cellB j x = true ∧ (x ∈ (coreOf j).params ∨ ∃ a, (a ∈ ([] : List Atom) ∨
        Ev.atom a ∈ e.pre ++ e.es) ∧ x ∈ Memory.atomUses a)) →
        CoreMode.Rd r.img e.I.fp ((Bridge.ctxOf j).locAt x.idx) = some (e.σ x) := by
      rintro x ⟨hc, hsel⟩
      simp only [CoreMode.cellB, CoreMode.valCell, Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hx, hidx⟩, h2⟩, h3⟩ := hc
      have hloc : (Bridge.ctxOf j).locAt x.idx = cellJ j x := Bridge.locAt_ofData (List.all_eq_true.mpr hlocs) hx hidx
      have hnamed : x ∈ namedOf (coreOf j).params (e.pre ++ e.es) vs := by
        unfold namedOf
        rcases hsel with hp | ⟨a, ha, hu⟩
        · exact List.mem_append_left _ (List.mem_append_left _ hp)
        rcases ha with ha | ha
        · cases ha
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨_, ha, by simpa [Ev.uses] using hu⟩))
      have := hF.val x hnamed h2 h3
      rw [hloc]
      simpa [CoreMode.Rd, addressOfIndex, pow_add] using this
    refine Bridge.jumpF_of hj1 (fun h ↦ hfpL.trans (hroot h)) hj0 (List.all_eq_true.mpr hlocs) hF (by rw [hc0, hfn]; exact hw)
      (End.jtHolds_of hJT) hJT (fun x arms rest pre' es' vs' hin hb' hp' ↦ ?_) (fun x fs args rets hm ↦ ?_)
    · obtain ⟨zs, ss, hz, hcur, rfl⟩ := hin
      rw [← Bridge.Zip.pos_head hcur] at hp'
      have hm : Stmt.match_ x arms ∈ Bridge.stmtsOf (coreOf j).body :=
        Bridge.zok_stmts hz (by rw [Bridge.Zip.pos, hcur]; exact List.mem_append_left _ List.mem_cons_self)
      have hnl : CoreMode.loopBC Cf.fn = false := by
        cases hl : CoreMode.loopBC Cf.fn
        · rfl
        · exact absurd (hc0 ▸ hm) (CoreMode.loopBC_noMatch hl)
      simp only [hnl, Bool.or_false] at hbody hselB
      simp only [CoreMode.bodyCore, Bool.and_eq_true] at hbody
      rw [hwb, Memory.Out.ret.injEq] at hb'
      obtain ⟨hE, rfl⟩ := hb'
      obtain ⟨hc, hr⟩ := Bridge.selGo_reach (hc0 ▸ hselB) (hc0 ▸ hbody.2) hz hcur (hE ▸ hwb) hp'
      exact hselU x ⟨hc, hr.imp id fun ⟨a, ha, hu⟩ ↦ ⟨a, Or.inr (hE ▸ ha), hu⟩⟩
    · have hnl : CoreMode.loopBC Cf.fn = false := by
        cases hl : CoreMode.loopBC Cf.fn
        · rfl
        · exact absurd (hc0 ▸ hm) (CoreMode.loopBC_noDsp hl)
      simp only [hnl, Bool.or_false] at hbody hselB
      simp only [CoreMode.bodyCore, Bool.and_eq_true] at hbody
      obtain ⟨hc, hr⟩ := Bridge.selGo_selD [] _ (hc0 ▸ hselB) (hc0 ▸ hbody.2) hwb x fs args rets hm
      exact hselU x ⟨hc, hr⟩

  · -- the events hold on the reference: the tree is valid on it
    rw [hfn, hw, Memory.Out.ret.injEq] at hw0
    obtain ⟨rfl, rfl⟩ := hw0
    rcases insts_good (P := coreProgram) _ _ _ (hXh.covers.valid hH.toHonest) e.I hI with ⟨args, rets, hv⟩ |
      ⟨f', σ', hph⟩
    · rw [hIt] at hv
      obtain ⟨fn', hfind, -, es', vs', hw', -, hh', -⟩ := hv
      rw [hE.find, Option.some.injEq] at hfind
      subst hfind
      rw [hw, Memory.Out.ret.injEq] at hw'
      obtain ⟨rfl, -⟩ := hw'
      exact hh' e0 he0
    · rw [hIt] at hph; cases hph
  · -- a loop's tail call, its next frame
    rw [hfn, hw, Memory.Out.ret.injEq] at hw0
    obtain ⟨rfl, rfl⟩ := hw0
    have hfm := End.fnOf_mem hj0
    have hlenf : (fnOf j).code.length = (fnOf j).instructionCount :=
      CompiledFunction.length_code (CompiledFunction.wellChunked_of_mem hfm)
    have hX : Cf.X = Bridge.ctxOf j := hx0.symm
    rw [hX] at hoff hfetch hnx
    have hcode := Bridge.jump_of_fetch hfm (by rw [hlenf]; exact hoff) hoc hod hq hfetch
    simp only [Nat.blt_eq] at hj1
    rw [← hfpL]
    exact ⟨B2C.fsN j, by have := B2C.two_le_fsN j; omega, B2C.fsN_lt j,
      Bridge.tailF_of (by omega) hj0 hF (by rw [hc0, hfn]; exact hw) hc hi0 hcode hnx⟩
  · -- `main`'s frame
    rw [← hx0] at hmX
    simpa [Bridge.ctxOf, Bridge.AlignCtx.ofData] using hmX

end

end LeanVM.Guest.EndExec
