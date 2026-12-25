/-
  LeanVM.Guest.CoreMode.Fn.pcs_keccak.SemAt

  The semantic contracts' obligations of a leanPCS hash and of a tail at the honest instances, from
  the kernel's check of their bodies.
-/

module

public import LeanVM.Guest.CoreMode.Fn.pcs_keccak.Sem
public import LeanVM.Guest.EndExecCoreFn
public import LeanVM.Guest.CoreMode.Fam.CarryDefs
public import LeanVM.Guest.CoreMode.Fam.FamDefs
public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.CoreMode.Fam.ResF
import LeanVM.Guest.CoreMode.Fam.SemReg
public import LeanVM.Guest.CoreMode.Fam.PRef
import LeanVM.Guest.EndExecW
import LeanVM.Guest.B1.Pcs.Absorb
import LeanVM.Guest.B1.Opening.WalkPath
import Clean.Circuit.Explicit

/-!
# A hash and a tail at the honest instances

A hash's obligations (`hash_semF`) need two facts of its frame: `sel` is a tail's power of `g`,
which its range check gives, and the cells `pcs_absorb` returned are the message's past the pairs,
which `pcs_absorb`'s relation gives at the call the honest instance made.

* `hashBodyB`: the kernel's check of a hash's body: its call sites, its returned words, its
  top-level call of `pcs_absorb`, its range check of `sel` and its first three parameters.
* `absorb_at`: at an honest instance of such a body, `pairs_g = g^e`, `e ≤ PCS_MAX_BLOCK_PAIRS`, and
  the cells returned are the message's past the pairs.
* `hash_semAt`, `tail_semAt`: a hash's and a tail's obligations at an honest instance, with the
  registry's contracts.
* `hash_semFns_ok`: a hash's and its tails' obligations, as the registry asks them.
* `hash_expOk`: a hash's exponent fact.
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_keccak

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory
    LeanVM.Guest.EndExec
open LeanVM.Guest.B1 (rangeCheck_lt word_two_pow)
open LeanVM.Guest.Res (scanCall)
open LeanVM.Guest.B1.Pcs (pcsTails pairCells pcsMaxBlockPairs pcs_absorb_iff)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- A call of `pcs_absorb` on the first two parameters, returning `st` and `blk`. -/
def absorbCallB (st blk : V) (g : FnId) (args rets : List V) : Bool :=
  Nat.beq g fn_idx% «pcs_absorb» && decide (args = [.n 0, .n 1]) && decide (rets = [st, blk])

/-- **The kernel's check of a hash's body**: its call sites (`hashSiteB`), three returned words, a
top-level call of `pcs_absorb` returning `st` and `blk`, the range check of `sel` below the tails'
count, and its `3 + pads` parameters, the first three `msg`, `pairs_g`, `sel`. -/
noncomputable def hashBodyB (fn : Fn) (tails : List FnId) (st blk : V) (pads : ℕ) : Bool :=
  sitesXB (hashSiteB fn_idx% «pcs_absorb» tails st blk pads) fn.body && stmtsAll
      (retIs 3) fn.body &&
    scanCall (absorbCallB st blk) fn.body &&
    decide (Res.rcBound (Res.topAtoms fn.body) (.n 2) = some pcsTails) &&
    decide (fn.params.take 3 = [.n 0, .n 1, .n 2]) && Nat.beq fn.params.length (3 + pads)

/-- **The kernel's check of a tail**: `np` parameters, two at least, three returned words, no call.
-/
noncomputable def tailBodyB (np : ℕ) (f : FnId) : Bool :=
  (coreProgram.find? f).any fun fn ↦ Nat.beq fn.params.length np && Nat.ble 2 np &&
    stmtsAll (retIs 3) fn.body && sitesXB (fun _ _ _ _ ↦ false) fn.body

end

public section

/-- A call entered among a valid node's calls is a call of the program's relation. -/
theorem kidsValid_rel {P : Core.Program} {rd : Reader} {σ : Val} :
    ∀ {cs : List Call} {ks : List Tree},
    Tree.KidsValid P rd σ cs ks → ∀ c ∈ cs, c.taken = true →
        P.Rel rd c.f (c.args.map σ) (c.rets.map σ)
  | [], [], _, _, hc, _ => (List.not_mem_nil hc).elim
  | c :: cs, k :: ks, ⟨hn, hk, hks⟩, c', hc', ht => by
      rcases List.mem_cons.mp hc' with rfl | hc'
      · rw [ite_eq_left ht] at hk
        rw [← hn]
        exact Tree.Valid.rel k hk
      · exact kidsValid_rel hks c' hc' ht
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim

/-- **The pairs' call at an honest instance** of a function whose body calls `pcs_absorb` at top
level on its first two parameters: `pairs_g = g^e`, `e ≤ PCS_MAX_BLOCK_PAIRS`, and the cells
returned are the message's past the pairs. -/
theorem absorb_at {r : PRef} (hr : r.Ok) {I : Inst}
    (hI : I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T) {f : FnId} {σ : Val} {bufs : List ℕ}
    {kids : List Tree} (hIt : I.t = .node f σ bufs kids) {fn : Fn}
    (hfind : coreProgram.find? f = some fn) {st blk : V}
    (hscan : scanCall (absorbCallB st blk) fn.body = true) :
    ∃ e < pcsMaxBlockPairs + 1, σ (.n 1) = gen ^ e ∧ σ blk = σ (.n 0) * gen ^ (pairCells * e) := by
  have hκ : r.κ ≤ 32 := le_trans hr.log28 (by norm_num)
  obtain ⟨args, rets, hv⟩ := inst_valid' hr hI hIt
  obtain ⟨fn', hf', -, es, vs, hw, -, -, hk⟩ := hv
  obtain rfl : fn = fn' := Option.some.inj (hfind.symm.trans hf')
  obtain ⟨g, a, rs, hp, he⟩ := scanCall_sound hscan hw
  simp only [absorbCallB, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at hp
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hp
  have hrel : coreProgram.Rel r.img.read fn_idx% «pcs_absorb» [σ (.n 0), σ (.n 1)] [σ st, σ blk] :=
    kidsValid_rel hk _ (mem_calls_of_call he) rfl
  obtain ⟨⟨y, t1, t2, hrange⟩, chain, -, -, hrets⟩ := (pcs_absorb_iff _ _ _).mp hrel
  have hb : σ blk = σ (.n 0) * σ (.n 1) ^ pairCells := (List.cons.inj (List.cons.inj hrets).2).1
  obtain ⟨e, he4, hpe⟩ := rangeCheck_lt hκ rfl (c := pcsMaxBlockPairs + 1) (by decide) hrange
    (by rw [word_two_pow (by decide)]; exact (pow_succ _ _).symm)
  exact ⟨e, he4, hpe, by rw [hb, hpe, ← pow_mul, Nat.mul_comm]⟩

/-- `pcs_absorb` has no semantic contract. -/
theorem absorb_noSem : FnReg.semOf fn_idx% «pcs_absorb» = none := by
  have h : semsBits.testBit fn_idx% «pcs_absorb» = false := by decide +kernel
  have h2 := semOf_isNone fn_idx% «pcs_absorb»
  rw [h] at h2
  exact Option.isNone_iff_eq_none.mp h2

/-- **A hash's obligations at an honest instance**, for core data of a function whose body the
kernel checked (`hashBodyB`), with the registry's contracts: its own `S`, needing the message's
cells, and each tail's, needing no more than the cells it reads. -/
theorem hash_semAt {r : PRef} (hr : r.Ok) {I : Inst}
    (hI : I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T)
    {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree}
    (hIt : I.t = .node f σ bufs kids) {Cf : CFun}
    (hfind : coreProgram.find? f = some Cf.fn) {tails : List FnId} {st blk : V} {pads : ℕ}
    (hbody : hashBodyB Cf.fn tails st blk pads = true) (hbk : blk.idx < GB)
    (hsm : Cf.sm = FnReg.semOf) {S : SemC} (hS : FnReg.semOf f = some S) (hnp : S.np = 3 + pads)
    (hnr : S.nr = 3)
    (hpre : ∀ rd' ws y, hashMsg (ws.getD 0 0) (ws.getD 1 0) (ws.getD 2 0) y → S.pre rd' ws y)
    (hpost : ∀ rd' ws y, ¬ S.post rd' ws y)
    (htl : ∀ j (hj : j < tails.length), ∃ T, FnReg.semOf tails[j] = some T ∧ T.np = 2 +
        pads ∧ T.nr = 3 ∧
      ∀ rd' ws y, T.pre rd' ws y → tailMsg j (ws.getD 1 0) y)
    (hlen : tails.length = pcsTails)
    (hxpre : ∀ q ∈ Cf.xpre, hashXpre q = true) (hxpost : ∀ q ∈ Cf.xpost, false = true)
    {σ' : Val} (hag : ∀ v : V, v.idx < GB → σ' v = σ v) (hB : HonP r.img Cf σ') :
    SemF Cf r.img.read σ' := by
  have hκ : r.κ ≤ 32 := le_trans hr.log28 (by norm_num)
  simp only [hashBodyB, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at hbody
  obtain ⟨⟨⟨⟨⟨hsites, hret⟩, hscan⟩, hrc⟩, hp3⟩, hpl⟩ := hbody
  have hid : Cf.fn.id = f := Program.id_of_find? hfind
  have hpar : Cf.fn.params = [.n 0, .n 1, .n 2] ++ Cf.fn.params.drop 3 := by
    rw [← hp3, List.take_append_drop]
  have hps :
      Cf.fn.params.map σ' = σ' (.n 0) :: σ' (.n 1) :: σ' (.n 2) :: (Cf.fn.params.drop 3).map σ' :=
    (congrArg (List.map σ') hpar).trans (by
      simp only [List.map_cons, List.cons_append, List.nil_append])
  obtain ⟨es0, vs0, -, hw0, -⟩ := hB.path
  have hsel : ∃ s < pcsTails, σ' (.n 2) = gen ^ s :=
    rcBound_sound hκ r.img (fun a ha ↦ hB.holds _ _ hw0 _ (EndExec.topAtoms_on_path hw0 ha)) hrc
  obtain ⟨e, he, hp1, hb⟩ := absorb_at hr hI hIt hfind hscan
  exact hash_semF hsites hret hps (by rw [hsm, hid]; exact hS) (hnp.trans hpl.symm) hnr hpre hpost
    (by rw [hsm]; exact absorb_noSem) (fun j hj ↦ by rw [hsm]; exact htl j hj) hlen hxpre
    (List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpost q hq)) hsel
    ⟨e, lt_trans he (by decide), by rw [hag _ (by decide)]; exact hp1,
      by rw [hag _ hbk, hag _ (by decide)]; exact hb⟩

/-- **A hash's exponent fact**: its number of pairs is `pcs_absorb`'s, which its range check bounds.
-/
theorem hash_expOk {f : FnId} {fn : Fn} (hfn : coreProgram.find? f = some fn) {tails : List FnId}
    {st blk : V} {pads : ℕ} (hbody : hashBodyB fn tails st blk pads = true) :
    ExpOk (f, 1, none, pcsMaxBlockPairs + 1) := by
  intro r hr J hJ σ bufs kids ht fn' hf v hv
  obtain rfl : fn = fn' := Option.some.inj (hfn.symm.trans hf)
  simp only [hashBodyB, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at hbody
  obtain ⟨⟨⟨⟨-, hscan⟩, -⟩, hp3⟩, -⟩ := hbody
  have hpar : fn.params = [.n 0, .n 1, .n 2] ++ fn.params.drop 3 := by
    rw [← hp3, List.take_append_drop]
  have hv1 : ([V.n 0, .n 1, .n 2] ++ fn.params.drop 3)[1]? = some (.n 1) := rfl
  rw [← hpar] at hv1
  obtain rfl : V.n 1 = v := Option.some.inj (hv1.symm.trans hv)
  obtain ⟨e, he, hp1, -⟩ := absorb_at hr hJ ht hfn hscan
  exact ⟨e, he, hp1⟩

/-- **A tail's obligations**, for core data of a function the kernel checked (`tailBodyB`), with the
registry's contract `S`, needing no more than the cells the tail `s` reads. -/
theorem tail_semAt {np s : ℕ} {f : FnId} (hok : tailBodyB np f = true) {Cf : CFun}
    (hfind : coreProgram.find? f = some Cf.fn) (hsm : Cf.sm = FnReg.semOf) {S : SemC}
    (hS : FnReg.semOf f = some S) (hnp : S.np = np) (hnr : S.nr = 3)
    (hpre : ∀ rd' ws y, tailMsg s (ws.getD 1 0) y → S.pre rd' ws y)
    (hpost : ∀ rd' ws y, ¬ S.post rd' ws y) (hxpre : ∀ q ∈ Cf.xpre, tailXpre s q = true)
    (hxpost : ∀ q ∈ Cf.xpost, false = true) {rd : Reader} {σ : Val} : SemF Cf rd σ := by
  unfold tailBodyB at hok
  rw [hfind, Option.any_some] at hok
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hok
  obtain ⟨⟨⟨hl, h2⟩, hret⟩, hsites⟩ := hok
  have hid : Cf.fn.id = f := Program.id_of_find? hfind
  exact tail_semF hsites hret (by omega) (by rw [hsm, hid]; exact hS) (hnp.trans hl.symm)
      hnr hpre hpost hxpre
    (List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpost q hq))

/-- **A hash's and its tails' obligations hold** (`hash_semAt`, `tail_semAt`), its body and its tails'
checked by the kernel, their contracts in the registry: its own needing the message's cells, each
tail's the cells it reads. -/
theorem hash_semFns_ok {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) {tails : List FnId}
    {st blk : V} {pads : ℕ} (hbody : hashBodyB fn tails st blk pads = true) (hbk : blk.idx < GB)
    (htails : ∀ p ∈ tails.zipIdx, tailBodyB (2 + pads) p.1 = true) (hlen : tails.length = pcsTails)
    (hS : FnReg.semOf f = some ⟨3 + pads, 3,
      fun _ ws ↦ hashMsg (ws.getD 0 0) (ws.getD 1 0) (ws.getD 2 0), fun _ _ _ ↦ False⟩)
    (hT : ∀ p ∈ tails.zipIdx, FnReg.semOf p.1 = some ⟨2 + pads, 3,
      fun _ ws ↦ tailMsg p.2 (ws.getD 1 0), fun _ _ _ ↦ False⟩) :
    ∀ c ∈ ((f, hashXpre, fun _ ↦ false) :: tails.zipIdx.map fun p ↦
      (p.1, tailXpre p.2, fun _ ↦ false) : List (FnId × (CRun → Bool) × (CRun → Bool))),
      SemFnOk c := by
  intro c hc
  simp only [List.mem_cons, List.mem_map] at hc
  rcases hc with rfl | ⟨p, hp, rfl⟩
  · intro r hr I hI σ bufs kids hIt Cf hfind hsm hxpre hxpost _ _ _ σ' hag _ hB
    have hfn : Cf.fn = fn := Option.some.inj (hfind.symm.trans hf)
    exact hash_semAt hr hI hIt hfind (by rw [hfn]; exact hbody) hbk hsm hS rfl rfl
      (fun _ _ _ h ↦ h) (fun _ _ _ h ↦ h)
      (fun j hj ↦ ⟨_, hT (tails[j], j)
        (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj)), rfl, rfl,
          fun _ _ _ h ↦ h⟩)
      hlen hxpre hxpost hag hB
  · intro r hr I hI σ bufs kids hIt Cf hfind hsm hxpre hxpost _ _ _ σ' _ _ _
    exact tail_semAt (htails p hp) hfind hsm (hT p hp) rfl rfl (fun _ _ _ h ↦ h)
      (fun _ _ _ h ↦ h) hxpre hxpost

end

end LeanVM.Guest.CoreMode.Own.pcs_keccak
