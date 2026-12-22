/-
  LeanVM.Guest.EndExecCoreFn

  What each entry of a function's own routing facts and families must satisfy (`CoreMode/FnReg.lean`): the
  predicates its `Sound.lean` proves of them, one per kind.
-/

module

public import LeanVM.Guest.CoreMode.Fam.ResS
public import LeanVM.Guest.CoreMode.CoreRes

/-!
# A function's own facts and families, the soundness they owe

Each kind of a function's own routing data or family (`CoreMode.FnReg`) has a predicate on its entries, which the
function's `Sound.lean` proves of each of its own (`<kind>_ok`) and the generated `Gen/FnSound.lean` of every entry of
the registry; the shared theorems use only these. Their facts at an instance: `ExpH`, an exponent fact (the word, or
the word read through it, is `g^e`, `e` below the bound); `DimH`, a dimension fact; `ExpQ r J`, `DimQ r J`, each listed
fact of `J`'s function holding at `J` on the reference memory.

* `ExpOk c`: an exponent fact (`Res.expFacts`) holds at every honest instance of its function (`ExpH`);
* `DimOk c`: a dimension fact (`Res.dimFacts`) likewise (`DimH`);
* `ExpValOk c`: a listed value is `g^e`, `e` below the bound, at every honest instance (`CoreMode.expVal`);
* `StLoopOk c`: a stream-cursor loop (`CoreMode.stLoops`): at every honest instance its header names its caller's frame
  `a`, whose cell `D` holds the proof stream `M`, its cursor `v` is `M·g^q` with room for an iteration's `S` words;
* `MlLoopOk c`, `CmLoopOk c`: a ghost family specialization (`CoreMode.mlK`), a frame loop over its caller's table
  (`CoreMode.cmK`): at every honest instance, ghost words at which its reads hold, and its caller's cells linked;
* `NzOk c`: a listed parameter is nonzero at every honest instance (`NzVal`, `CoreMode.coreNzs`);
* `OwnOk c`: a ghost-free family's residuals hold at every honest instance of its function (`CoreMode.ownFam`);
* `SemFnOk c`: the semantic contracts' obligations of a function (`CoreMode.SemF`) hold at every honest instance of it,
  its exempt runs among those its entry allows;
* `GwFamOk c`: a family over the function's own parameter words as ghosts holds at a valuation agreeing below `GB` with
  an honest instance's, its ghosts those words (`CoreMode.gwFam`);
* `LkFnOk c`: a function with a linked stream in sight (`CoreMode.lkFam`; `Core.lean`'s "Linked streams"): at every
  honest instance, a word `M`, the one its own link names if it has one, at which its family's residuals hold, and
  before each call of a function with a link the callee's run written.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Prover.Exec

@[expose] public section

/-- An exponent fact: the word `x` (offset `none`), or the word read at `x·g^k`, is `g^e`, `e < b`. -/
def ExpH (rd : Reader) : Option ℕ → ℕ → E → Prop
  | none, b, x => ∃ e < b, x = gen ^ e
  | some k, b, x => ∃ e < b, LoadHolds rd x k (gen ^ e)

/-- A dimension fact: `gb = g^m`, and for each pair `(k, c)` the word at `kb·g^k` is `g^e`, `e + c ≤ m`. -/
def DimH (rd : Reader) (kb gb : E) (ps : List (ℕ × ℕ)) : Prop :=
  ∃ m < 2 ^ 33, gb = gen ^ m ∧ ∀ p ∈ ps, ∃ e, LoadHolds rd kb p.1 (gen ^ e) ∧ e + p.2 ≤ m

/-- **The exponent facts at an instance.** -/
def ExpQ (r : Ref) (J : Inst) : Prop :=
  ∀ f σ bufs kids, J.t = .node f σ bufs kids → ∀ fn, coreProgram.find? f = some fn → ∀ c ∈ Res.expFacts,
    c.1 = f → ∀ v, fn.params[c.2.1]? = some v → ExpH r.img.read c.2.2.1 c.2.2.2 (σ v)

/-- **The dimension facts at an instance.** -/
def DimQ (r : Ref) (J : Inst) : Prop :=
  ∀ f σ bufs kids, J.t = .node f σ bufs kids → ∀ fn, coreProgram.find? f = some fn → ∀ c ∈ Res.dimFacts,
    c.1 = f → ∀ vk vb, fn.params[c.2.1]? = some vk → fn.params[c.2.2.1]? = some vb →
      DimH r.img.read (σ vk) (σ vb) c.2.2.2

/-- **An exponent fact holds** at every honest instance of its function. -/
def ExpOk (c : FnId × ℕ × Option ℕ × ℕ) : Prop :=
  ∀ {r : Ref}, r.Ok → ∀ J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, ∀ σ bufs kids,
    J.t = .node c.1 σ bufs kids → ∀ fn, coreProgram.find? c.1 = some fn → ∀ v, fn.params[c.2.1]? = some v →
      ExpH r.img.read c.2.2.1 c.2.2.2 (σ v)

/-- **A dimension fact holds** at every honest instance of its function. -/
def DimOk (c : FnId × ℕ × ℕ × List (ℕ × ℕ)) : Prop :=
  ∀ {r : Ref}, r.Ok → ∀ J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, ∀ σ bufs kids,
    J.t = .node c.1 σ bufs kids → ∀ fn, coreProgram.find? c.1 = some fn → ∀ vk vb, fn.params[c.2.1]? = some vk →
      fn.params[c.2.2.1]? = some vb → DimH r.img.read (σ vk) (σ vb) c.2.2.2

/-- **A listed value is `g^e`, `e` below its bound**, at every honest instance of its function. -/
def ExpValOk (c : FnId × ℕ × ℕ) : Prop :=
  ∀ {r : Ref}, r.Ok → ∀ J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, ∀ σ bufs kids,
    J.t = .node c.1 σ bufs kids → ∃ e < c.2.2, σ (.n c.2.1) = gen ^ e

/-- **The listed values' facts at an instance** (`CoreMode.expVal`). -/
def ExpVQ (J : Inst) : Prop :=
  ∀ f σ bufs kids, J.t = .node f σ bufs kids → ∀ c ∈ CoreMode.FnReg.expVals, c.1 = f → ∃ e < c.2.2, σ (.n c.2.1) = gen ^ e

/-- **A stream-cursor loop's cursor** at every honest instance: its header names its caller's frame `a`, `D > 0`, the
cursor `v < GB` is the stream at the caller's cell `D` times `g^q`, room for `S` words past it. -/
def StLoopOk (c : FnId × ℕ × ℕ × ℕ) : Prop :=
  c.2.1 ≠ 0 ∧ c.2.2.1 < CoreMode.GB ∧
    ∀ {r : Ref}, r.Ok → ∀ I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, ∀ σ bufs kids,
      I.t = .node c.1 σ bufs kids → ∀ fn, coreProgram.find? c.1 = some fn →
        ∃ a q, I.hdr.2 = ofK (addressOfIndex a) ∧ a + c.2.1 < maxCells ∧
        σ (.n c.2.2.1) = refMem r.img (a + c.2.1) * gen ^ q ∧ q + c.2.2.2 ≤ 8192

/-- **A ghost family specialization's reads and links** (`CoreMode.mlK`) at every honest instance whose header cell `1`
holds its caller's frame: ghost words at which its reads (`CoreMode.mlSub`) hold, and its caller's cells linked as its
entry says (`CoreMode.mlGl`) holding there. -/
def MlLoopOk (c : FnId × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ {r : Ref}, r.Ok → ∀ I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, ∀ σ bufs kids,
    I.t = .node c.1 σ bufs kids → ∀ fn, coreProgram.find? c.1 = some fn → CoreMode.mlK fn = some c.2 →
      r.img.read (addressOfIndex (I.fp + 1)) = some I.hdr.2 → ∃ gw : List E,
        (∀ x, CoreMode.mlSub fn x = true → x.Holds (CoreMode.setG σ gw)) ∧
        ∀ Cf : CoreMode.CFun, Cf.fn = fn → Cf.gl = c.2.2.2.2.2.2.2 → Cf.H.sig.ghosts = 1 →
          CoreMode.GlF r.img Cf.gl I.fp
            (Cf.fn.params.map (CoreMode.setG σ gw) ++ CoreMode.ownG Cf.H.sig (CoreMode.setG σ gw))

/-- **A frame loop's reads and links** (`CoreMode.cmK`) at every honest instance whose header cell `1` holds its
caller's frame: ghost words at which its reads (`CoreMode.cmSub`) hold, and its caller's cells linked as its entry
says (`CoreMode.cmGl`) holding there. -/
def CmLoopOk (c : FnId × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) : Prop :=
  ∀ {r : Ref}, r.Ok → ∀ I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, ∀ σ bufs kids,
    I.t = .node c.1 σ bufs kids → ∀ fn, coreProgram.find? c.1 = some fn → CoreMode.cmK fn = some c.2 →
      r.img.read (addressOfIndex (I.fp + 1)) = some I.hdr.2 → ∃ gw : List E,
        (∀ x, CoreMode.cmSub fn x = true → x.Holds (CoreMode.setG σ gw)) ∧
        ∀ Cf : CoreMode.CFun, Cf.fn = fn → Cf.gl = CoreMode.loopGl Cf.fn.params.length c.2.2.2.2.2.2 →
          Cf.H.sig.ghosts = 3 → CoreMode.GlF r.img Cf.gl I.fp
            (Cf.fn.params.map (CoreMode.setG σ gw) ++ CoreMode.ownG Cf.H.sig (CoreMode.setG σ gw))

/-- **A listed parameter is nonzero** at every honest instance of its function. -/
def NzOk (c : FnId × V) : Prop := NzVal c.1 c.2

/-- **A function's own family holds** at every honest instance of it. -/
def OwnOk (c : FnId × (Fn → CoreMode.CRes → Bool)) : Prop :=
  ∀ {r : Ref}, r.Ok → ∀ I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, ∀ σ bufs kids,
    I.t = .node c.1 σ bufs kids → ∀ fn, coreProgram.find? c.1 = some fn → ∀ x, c.2 fn x = true → x.Holds σ

/-- **A function's semantic contracts' obligations hold** (`CoreMode.SemF`) at every honest instance of it, for core
data of it with the registry's contracts (`FnReg.semOf`) whose runs exempt from the static checks are among those the
entry allows (at entry `c.2.1`, at return `c.2.2`), the frame run cells guaranteed at return (`faNeed`) where its
contract may name them but in a loop, the runs its proofs take as written at entry (`FnReg.semReqOf`) its heap
signature's, the cells, runs, pointer facts and pointer runs they take as written by a callee (`FnReg.semPostOf`)
that callee's heap signature's guarantees: at a valuation agreeing below `GB` with the instance's, its ghost words, as many as the registry
lists, the body values it lists (`CoreMode.vgK`), in a frame holding what the route reads of it. -/
def SemFnOk (c : FnId × (CoreMode.CRun → Bool) × (CoreMode.CRun → Bool)) : Prop :=
  ∀ {r : Ref}, r.Ok → ∀ I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, ∀ σ bufs kids,
    I.t = .node c.1 σ bufs kids → ∀ Cf : CoreMode.CFun, coreProgram.find? c.1 = some Cf.fn →
      Cf.sm = CoreMode.FnReg.semOf → (∀ q ∈ Cf.xpre, c.2.1 q = true) → (∀ q ∈ Cf.xpost, c.2.2 q = true) →
        (Cf.fn.loop || !CoreMode.faTail Cf || CoreMode.faNeed Cf) = true →
        (∀ q ∈ CoreMode.FnReg.semReqOf c.1, q ∈ Cf.H.sig.preR) →
        (∀ p ∈ CoreMode.FnReg.semPostOf c.1,
          (∀ x ∈ p.2.1, x ∈ (Cf.sigOf p.1).post) ∧ (∀ q ∈ p.2.2.1, q ∈ (Cf.sigOf p.1).postR) ∧
            (∀ x ∈ p.2.2.2.1, x ∈ (Cf.sigOf p.1).postP) ∧ ∀ q ∈ p.2.2.2.2, q ∈ (Cf.sigOf p.1).postPR) →
        ∀ σ' : Val, (∀ v : V, v.idx < CoreMode.GB → σ' v = σ v) →
        (∀ vs, CoreMode.vgK Cf.fn = some vs → Cf.H.sig.ghosts = vs.length ∧
          ∀ j v, vs[j]? = some v → σ' (.n (CoreMode.GB + j)) = σ (.n v)) →
        CoreMode.HonB r.img Cf I.fp σ' → CoreMode.SemF Cf r.img.read σ'

/-- **A function's own family over its own parameter words as ghosts holds** at a valuation agreeing below `GB` with
an honest instance's, its ghost slots those words (`GwR`). -/
def GwFamOk (c : FnId × (Fn → List (CoreMode.CCell × ℕ) → CoreMode.CRes → Bool)) : Prop :=
  ∀ {r : Ref}, r.Ok → ∀ I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, ∀ σ bufs kids,
    I.t = .node c.1 σ bufs kids → ∀ fn, coreProgram.find? c.1 = some fn → ∀ σ' : Val,
      (∀ v : V, v.idx < CoreMode.GB → σ' v = σ v) → CoreMode.ngB fn = true → ∀ G : CoreMode.HSig,
        CoreMode.GwR r.img G σ' → ∀ x, c.2 fn G.gw x = true → x.Holds σ'

/-- **A linked stream's family** (`CoreMode.lkFam`), at every honest instance of its function whose header cell `1`
holds its caller's frame, for core data of it with the registry's contracts: a word `M` such that

* if the function has a linked stream (`FnReg.lkLoops`, its run's length `L`), its semantic contract has the link
  `(h, D, L)`, of at least one hop, and `M` is the word that link names from the instance's frame (`CoreMode.LkAt`);
  if it has none, its semantic contract has no link;
* the family's residuals hold at any valuation agreeing below `GB` with the instance's whose ghost `v` is `M`;
* at such a valuation with the instance's path, in a frame holding what the route reads of it, where the function's
  own run at `M` (if it has one) is among its heap signature's preconditions: before a call of a function whose
  contract has a link, that link is one hop more than a link from the instance's frame, and the run at the word it
  names is written by the events before the call or given by a contract (`CoreMode.LkF.call`). -/
def LkFnOk (c : FnId × (Fn → ℕ → CoreMode.CRes → Bool)) : Prop :=
  ∀ {r : Ref}, r.Ok → ∀ I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, ∀ σ bufs kids,
    I.t = .node c.1 σ bufs kids → ∀ Cf : CoreMode.CFun, coreProgram.find? c.1 = some Cf.fn →
      Cf.sm = CoreMode.FnReg.semOf → r.img.read (addressOfIndex (I.fp + 1)) = some I.hdr.2 → ∃ M : E,
        (∀ L, CoreMode.FnReg.lkLoops.lookup c.1 = some L → ∃ S h D, CoreMode.FnReg.semOf c.1 = some S ∧
          S.lk = some (h, D, L) ∧ h ≠ 0 ∧ CoreMode.LkAt r.img.read h I.fp D M) ∧
        (CoreMode.FnReg.lkLoops.lookup c.1 = none → ∀ S, CoreMode.FnReg.semOf c.1 = some S → S.lk = none) ∧
        ∀ σ' : Val, (∀ x : V, x.idx < CoreMode.GB → σ' x = σ x) →
          (∀ v, CoreMode.GB ≤ v → σ' (.n v) = M → ∀ x, c.2 Cf.fn v x = true → x.Holds σ') ∧
          (walk σ' Cf.fn.body = walk σ Cf.fn.body → CoreMode.HonB r.img Cf I.fp σ' →
            (∀ L, CoreMode.FnReg.lkLoops.lookup c.1 = some L → ∀ j < L,
              CoreMode.SigSet Cf.H.sig.pre Cf.H.sig.preR (Cf.fn.params.map σ' ++ CoreMode.ownG Cf.H.sig σ')
                ((M * ofK (addressOfIndex j)).limb 0)) →
            ∀ t f, Check.getF Cf.X.ents t = some f → f ≠ Cf.fn.id → ∀ pre args rets es vs S p,
              walk σ' Cf.fn.body = .ret (pre ++ Ev.call f args rets :: es) vs → Cf.sm f = some S →
              S.lk = some p → ∃ h, p.1 = h + 1 ∧ ∀ M', CoreMode.LkAt r.img.read h I.fp p.2.1 M' → ∀ j < p.2.2,
                CoreMode.WrittenS Cf.sigOf Cf.H r.img.read σ' (Cf.fn.params.map σ') pre
                    ((M' * ofK (addressOfIndex j)).limb 0) ∨
                  CoreMode.SemW Cf r.img.read σ' pre ((M' * ofK (addressOfIndex j)).limb 0))

end

end LeanVM.Guest.EndExec
