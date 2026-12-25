/-
  LeanVM.Guest.EndExecCoreFn

  What each entry of a function's own routing facts and families must satisfy (`CoreMode/FnReg.lean`): the
  predicates its `Sound.lean` proves of them, one per kind.
-/

module

public import LeanVM.Guest.CoreMode.Fam.ResS
public import LeanVM.Guest.CoreMode.CoreRes
public import LeanVM.Guest.CoreMode.CoreResG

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
  (`CoreMode.cmK`): at every honest instance its header names its caller's frame `a`, at whose cells (`2`; the entry's
  cells) as its ghost words its reads hold;
* `NzOk c`: a listed parameter is nonzero at every honest instance (`NzVal`, `CoreMode.coreNzs`);
* `OwnOk c`: a ghost-free family's residuals hold at every honest instance of its function (`CoreMode.ownFam`);
* `SemFnOk c`: the semantic contracts' obligations of a function (`CoreMode.SemF`) hold at every honest instance of it,
  its exempt runs among those its entry allows;
* `GwFamOk c`: a family over the function's own parameter words as ghosts holds at a valuation agreeing below `GB` with
  an honest instance's, its ghosts those words (`CoreMode.gwFam`);
* `LkFnOk c`: a function with a passed stream (`CoreMode.lkFam`; `CoreRes.lean`'s "Passed streams"): at every honest
  instance and every word passed down to it (`LkW`), its family's residuals hold at a valuation whose ghost is that
  word.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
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
def ExpQ (r : PRef) (J : Inst) : Prop :=
  ∀ f σ bufs kids, J.t = .node f σ bufs kids → ∀ fn, coreProgram.find? f = some fn → ∀ c ∈ Res.expFacts,
    c.1 = f → ∀ v, fn.params[c.2.1]? = some v → ExpH r.img.read c.2.2.1 c.2.2.2 (σ v)

/-- **The dimension facts at an instance.** -/
def DimQ (r : PRef) (J : Inst) : Prop :=
  ∀ f σ bufs kids, J.t = .node f σ bufs kids → ∀ fn, coreProgram.find? f = some fn → ∀ c ∈ Res.dimFacts,
    c.1 = f → ∀ vk vb, fn.params[c.2.1]? = some vk → fn.params[c.2.2.1]? = some vb →
      DimH r.img.read (σ vk) (σ vb) c.2.2.2

/-- **An exponent fact holds** at every honest instance of its function. -/
def ExpOk (c : FnId × ℕ × Option ℕ × ℕ) : Prop :=
  ∀ {r : PRef}, r.Ok → ∀ J ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, ∀ σ bufs kids,
    J.t = .node c.1 σ bufs kids → ∀ fn, coreProgram.find? c.1 = some fn → ∀ v, fn.params[c.2.1]? = some v →
      ExpH r.img.read c.2.2.1 c.2.2.2 (σ v)

/-- **A dimension fact holds** at every honest instance of its function. -/
def DimOk (c : FnId × ℕ × ℕ × List (ℕ × ℕ)) : Prop :=
  ∀ {r : PRef}, r.Ok → ∀ J ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, ∀ σ bufs kids,
    J.t = .node c.1 σ bufs kids → ∀ fn, coreProgram.find? c.1 = some fn → ∀ vk vb, fn.params[c.2.1]? = some vk →
      fn.params[c.2.2.1]? = some vb → DimH r.img.read (σ vk) (σ vb) c.2.2.2

/-- **A listed value is `g^e`, `e` below its bound**, at every honest instance of its function. -/
def ExpValOk (c : FnId × ℕ × ℕ) : Prop :=
  ∀ {r : PRef}, r.Ok → ∀ J ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, ∀ σ bufs kids,
    J.t = .node c.1 σ bufs kids → ∃ e < c.2.2, σ (.n c.2.1) = gen ^ e

/-- **The listed values' facts at an instance** (`CoreMode.expVal`). -/
def ExpVQ (J : Inst) : Prop :=
  ∀ f σ bufs kids, J.t = .node f σ bufs kids → ∀ c ∈ CoreMode.FnReg.expVals, c.1 = f → ∃ e < c.2.2, σ (.n c.2.1) = gen ^ e

/-- **A stream-cursor loop's cursor** at every honest instance: its header names its caller's frame `a`, `D > 0`, the
cursor `v < GB` is the stream at the caller's cell `D` times `g^q`, room for `S` words past it. -/
def StLoopOk (c : FnId × ℕ × ℕ × ℕ) : Prop :=
  c.2.1 ≠ 0 ∧ c.2.2.1 < CoreMode.GB ∧
    ∀ {r : PRef}, r.Ok → ∀ I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, ∀ σ bufs kids,
      I.t = .node c.1 σ bufs kids → ∀ fn, coreProgram.find? c.1 = some fn →
        ∃ a q, I.hdr.2 = ofK (addressOfIndex a) ∧ a + c.2.1 < maxCells ∧
        σ (.n c.2.2.1) = refMem r.img (a + c.2.1) * gen ^ q ∧ q + c.2.2.2 ≤ 8192

/-- **A ghost family specialization's reads** (`CoreMode.mlK`) at every honest instance: its header names its caller's
frame `a`, at whose cell `2` as its ghost word its reads (`CoreMode.mlSub`) hold. -/
def MlLoopOk (c : FnId × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ {r : PRef}, r.Ok → ∀ I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, ∀ σ bufs kids,
    I.t = .node c.1 σ bufs kids → ∀ fn, coreProgram.find? c.1 = some fn → CoreMode.mlK fn = some c.2 →
      ∃ a, I.hdr.2 = ofK (addressOfIndex a) ∧ a + 2 < maxCells ∧
        ∀ x, CoreMode.mlSub fn x = true → x.Holds (CoreMode.setG σ [refMem r.img (a + 2)])

/-- **A frame loop's reads** (`CoreMode.cmK`) at every honest instance: its header names its caller's frame `a`, at
whose cells (the entry's) as its ghost words its reads (`CoreMode.cmSub`) hold. -/
def CmLoopOk (c : FnId × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) : Prop :=
  ∀ {r : PRef}, r.Ok → ∀ I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, ∀ σ bufs kids,
    I.t = .node c.1 σ bufs kids → ∀ fn, coreProgram.find? c.1 = some fn → CoreMode.cmK fn = some c.2 →
      ∃ a, I.hdr.2 = ofK (addressOfIndex a) ∧ (∀ d ∈ c.2.2.2.2.2.2, a + d < maxCells) ∧
        ∀ x, CoreMode.cmSub fn x = true → x.Holds (CoreMode.setG σ (c.2.2.2.2.2.2.map fun d ↦ refMem r.img (a + d)))

/-- **A listed parameter is nonzero** at every honest instance of its function. -/
def NzOk (c : FnId × V) : Prop := NzVal c.1 c.2

/-- **A function's own family holds** at every honest instance of it. -/
def OwnOk (c : FnId × (Fn → CoreMode.CRes → Bool)) : Prop :=
  ∀ {r : PRef}, r.Ok → ∀ I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, ∀ σ bufs kids,
    I.t = .node c.1 σ bufs kids → ∀ fn, coreProgram.find? c.1 = some fn → ∀ x, c.2 fn x = true → x.Holds σ

/-- **A function's semantic contracts' obligations hold** (`CoreMode.SemF`) at every honest instance of it, for core
data of it with the registry's contracts (`FnReg.semOf`) whose runs exempt from the static checks are among those the
entry allows (at entry `c.2.1`, at return `c.2.2`), the frame run cells guaranteed at return (`faNeed`) where its
contract may name them but in a loop, the runs its proofs take as written at entry (`FnReg.semReqOf`) its heap
signature's, the cells, runs and pointer runs they take as written by a callee (`FnReg.semPostOf`) that callee's
heap signature's guarantees: at a valuation agreeing below `GB` with the instance's, its ghost words, as many as the
registry lists, the body values it lists (`CoreMode.vgK`), its path returning with its events holding
(`CoreMode.HonP`). -/
def SemFnOk (c : FnId × (CoreMode.CRun → Bool) × (CoreMode.CRun → Bool)) : Prop :=
  ∀ {r : PRef}, r.Ok → ∀ I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, ∀ σ bufs kids,
    I.t = .node c.1 σ bufs kids → ∀ Cf : CoreMode.CFun, coreProgram.find? c.1 = some Cf.fn →
      Cf.sm = CoreMode.FnReg.semOf → (∀ q ∈ Cf.xpre, c.2.1 q = true) → (∀ q ∈ Cf.xpost, c.2.2 q = true) →
        (Cf.fn.loop || !CoreMode.faTail Cf || CoreMode.faNeed Cf) = true →
        (∀ q ∈ CoreMode.FnReg.semReqOf c.1, q ∈ Cf.H.sig.preR) →
        (∀ p ∈ CoreMode.FnReg.semPostOf c.1,
          (∀ x ∈ p.2.1, x ∈ (Cf.sigOf p.1).post) ∧ (∀ q ∈ p.2.2.1, q ∈ (Cf.sigOf p.1).postR) ∧
            ∀ q ∈ p.2.2.2, q ∈ (Cf.sigOf p.1).postPR) →
        ∀ σ' : Val, (∀ v : V, v.idx < CoreMode.GB → σ' v = σ v) →
        (∀ vs, CoreMode.vgK Cf.fn = some vs → Cf.H.sig.ghosts = vs.length ∧
          ∀ j v, vs[j]? = some v → σ' (.n (CoreMode.GB + j)) = σ (.n v)) →
        CoreMode.HonP r.img Cf σ' → CoreMode.SemF Cf r.img.read σ'

/-- **A function's own family over its own parameter words as ghosts holds** at a valuation agreeing below `GB` with
an honest instance's, its ghost slots those words (`GwR`). -/
def GwFamOk (c : FnId × (Fn → List (CoreMode.CCell × ℕ) → CoreMode.CRes → Bool)) : Prop :=
  ∀ {r : PRef}, r.Ok → ∀ I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, ∀ σ bufs kids,
    I.t = .node c.1 σ bufs kids → ∀ fn, coreProgram.find? c.1 = some fn → ∀ σ' : Val,
      (∀ v : V, v.idx < CoreMode.GB → σ' v = σ v) → CoreMode.ngB fn = true → ∀ G : CoreMode.HSig,
        CoreMode.GwR r.img G σ' → ∀ x, c.2 fn G.gw x = true → x.Holds σ'

/-- **An entered call of an honest instance**: `J` is the instance of the callee of the `i`-th call `c` of the instance
`I` of `fn` at `σ`, on its returning path, whose events hold on the memory. -/
structure Entered (r : PRef) (I J : Inst) (f : FnId) (σ : Val) (fn : Fn) (es : List Ev) (vs : List V) (i : ℕ)
    (c : Call) : Prop where
  hI : I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T
  hJ : J ∈ honestInsts coreProgram r.fs r.H r.hdr r.T
  hIt : ∃ bufs kids, I.t = .node f σ bufs kids ∧ kids[i]? = some J.t
  hf : coreProgram.find? f = some fn
  hw : walk σ fn.body = .ret es vs
  hh : ∀ e ∈ es, e.Holds r.img.read σ
  hc : (calls es)[i]? = some c
  taken : c.taken = true
  hfp : I.kidFps[i]? = some J.fp
  hhdr : J.hdr = r.H I i
  hname : J.t.name = c.f
  hval : J.t.Valid coreProgram r.img.read (c.args.map σ) (c.rets.map σ)

/-- **The word passed down to an instance**, the stream its caller names as its last ghost word: the value of a caller
that owns a stream (`CoreMode.lkSrcK`, `src`), or the word passed down to a caller that has a passed stream
(`CoreMode.lkK`, `pass`). -/
inductive LkW (r : PRef) : Inst → E → Prop
  | src {I J : Inst} {f : FnId} {σ : Val} {fn : Fn} {es : List Ev} {vs : List V} {i : ℕ} {c : Call} {v : ℕ} :
      Entered r I J f σ fn es vs i c → CoreMode.lkSrcK fn = some v → LkW r J (σ (.n v))
  | pass {I J : Inst} {f : FnId} {σ : Val} {fn : Fn} {es : List Ev} {vs : List V} {i : ℕ} {c : Call} {M : E} :
      Entered r I J f σ fn es vs i c → (CoreMode.lkK fn).isSome = true → LkW r I M → LkW r J M

/-- **A passed stream's family** (`CoreMode.lkFam`) holds at every honest instance of its function, at a valuation
agreeing below `GB` with the instance's whose ghost `v` is a word passed down to the instance (`LkW`). -/
def LkFnOk (c : FnId × (Fn → ℕ → CoreMode.CRes → Bool)) : Prop :=
  ∀ {r : PRef}, r.Ok → ∀ I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, ∀ σ bufs kids,
    I.t = .node c.1 σ bufs kids → ∀ fn, coreProgram.find? c.1 = some fn → ∀ M, LkW r I M → ∀ σ' : Val,
      (∀ x : V, x.idx < CoreMode.GB → σ' x = σ x) → ∀ v, CoreMode.GB ≤ v → σ' (.n v) = M →
        ∀ x, c.2 fn v x = true → x.Holds σ'

end

end LeanVM.Guest.EndExec
