/-
  Rv64mcFaithful.ProofF.Transcript.Merkle

  **`verifier::transcript::Transcript::merkle` keeps its contract** (`MerkleC`, `Shared/Contracts/Merkle.lean`) on
  any program holding its faithful template (376 instructions, a frame of `0x180` bytes), from the contracts of
  `allocate_first_fit` (`AffSpecT`), `memcpy`, `keccak_hash`, `HoleList::deallocate` (`DeallocSpecTC`), `halt`,
  `memset`, `keccak_f`, `memcmp` and `__rust_alloc` (`RustAllocSpecT`). One call (`run`): the entry to `PathAt 0`,
  `Coll` or `Ret` (`entry_ok`); the path loop by strong induction on the paths left, each the leaf (`leaf_ok`), the
  sibling loop by strong induction on the levels left (`sib_ok`), and the root's check (`chk_ok`, `chk'_ok`); the
  result's collection (`coll_ok`) and the epilogue (`exit_ok`).

  ## Main results

  * `run`, `total`
-/

import Rv64mcFaithful.ProofF.Transcript.Merkle.Leaf
import Rv64mcFaithful.ProofF.Transcript.Merkle.Check
import Rv64mcFaithful.ProofF.Transcript.Merkle.Entry

namespace Rv64mc.ProofF.Transcript.Merkle

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Alloc.Hyps (RustAllocSpecT)
open Rv64mc.GenF.Verifier.Transcript.Transcript.Merkle (Link tmpl)

/-- **One call of `merkle`**: from the entry's precondition and heap, the caller's continuation at `MerkleC`'s post
or the stop. -/
theorem run {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hLk : LinkOk L) (O : X.Ok need) (hF : AffSpecT X.env p L.allocateFirstFit.idx)
    (hcp : MemcpyGH X.env p L.memcpy.idx 16) (hkh : KeccakH X.env p L.keccakHash.idx 1152)
    (hdl : DeallocSpecTC X.env p L.deallocate.idx 80) (hH : HaltH X.env p L.halt.idx)
    (hms : MemsetGH X.env p L.memset.idx 0) (hkf : KeccakFC X.env p L.keccakF.idx 656)
    (hmc : MemcmpH X.env p L.memcmp.idx 0) {needA : Nat} (hra : RustAllocSpecT X.env p L.rustAlloc.idx needA)
    (hnA : 0x180 + needA ≤ need) (hP : Pre X.env X.t X.bs X.root X.qs X.live [] X.τ X.regs X.m) (H : Hp X X.m)
    (h2 : X.regs .x2 = X.top) (hst : X.env.Static X.m) {Q : State rvIsa → Prop} {rest : List Frame}
    (hstop : Stop X p Q) (hk : Cont X p Q rest) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, X.regs .x1, X.top⟩ :: rest, X.regs, X.m⟩ := by
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hLk.1
  have eA : (0xa0002008#64 : Word).toNat = X.env.alloc.heap := by rw [(imgFacts O.alloc).1]; rfl
  have hRet := fun R M (h : RetS X R M) => exit_ok hp O hk h
  have hCo := fun R M (h : Coll X R M) => coll_ok hp hL O hra hnA hstop hRet h
  have hpath : ∀ d k, X.n - k = d → ∀ R M, PathAt X k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 196, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro k hd R M hA
      have hkn : k < X.n := hA.1.2.2.2.2.2.1.2.1
      have hPa := fun R M (h : PathAt X (k + 1) R M) => ih _ (by omega) (k + 1) rfl R M h
      have hsib : ∀ e j, X.height - j = e → ∀ R M, SibAt X k j R M →
          rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 348, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
        intro e
        induction e using Nat.strong_induction_on with
        | _ e ihs =>
          intro j he R M hS
          have hj : j < X.height := hS.2.2.1
          exact sib_ok hp hL O hms hkf (fun R M h => ihs _ (by omega) (j + 1) rfl R M h)
            (fun R M h => chk'_ok hp hL O hmc hPa hCo hRet h) hS
      exact leaf_ok hp hL O hA8 eA hF hcp hkh hdl hH hms hkf hstop (hsib _ 0 rfl)
        (fun R M h => chk_ok hp hL O hmc hPa hCo hRet h) hA
  exact entry_ok hp hL hLk O hP H h2 hst hRet hCo (hpath _ 0 rfl)

/-- **`Transcript::merkle` keeps its contract**, on the image's allocator, with the de Bruijn multiplier and table
in the static data and `0x180` bytes of frame above `__rust_alloc`'s need. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hLk : LinkOk L) (hae : env.alloc = AllocEnv.image)
    (hdmul : (0xa00003d0#64, 0x0218a392cd3d5dbf#64) ∈ env.data)
    (hdtab : ∀ k (h : k < 9), (0xa0000600#64 + BitVec.ofNat 64 (8 * k), tabW[k]) ∈ env.data)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hcp : MemcpyGH env p L.memcpy.idx 16)
    (hkh : KeccakH env p L.keccakHash.idx 1152) (hdl : DeallocSpecTC env p L.deallocate.idx 80)
    (hH : HaltH env p L.halt.idx) (hms : MemsetGH env p L.memset.idx 0) (hkf : KeccakFC env p L.keccakF.idx 656)
    (hmc : MemcmpH env p L.memcmp.idx 0) {needA need : Nat} (hra : RustAllocSpecT env p L.rustAlloc.idx needA)
    (hnA : 0x180 + needA ≤ need) (hn : GenF.Needs.Verifier.Transcript.Transcript.Merkle ≤ need) :
    MerkleC env p i need := by
  intro t bs root qs live own τ Q ret top rest regs m ⟨⟨⟨h1, h2⟩, hstk, hst, ⟨⟨hown, hP⟩, hHP⟩, hal⟩, hW⟩ hstop hk
  subst hown h1
  obtain ⟨g, hAM, -, hτ⟩ := hHP
  let X : Ctx := ⟨env, regs, m, top, t, bs, root, qs, live, τ⟩
  have O : X.Ok need := ⟨hn, hstk, hal, hW, hae, hdmul, hdtab⟩
  exact run (X := X) hp hL hLk O hF hcp hkh hdl hH hms hkf hmc hra hnA ⟨rfl, hP⟩ ⟨g, hAM, hτ⟩ h2 hst
    (fun fr st r' m' ⟨h10, hr⟩ hacc => hstop fr st r' m' ⟨h10, .inl hr⟩ hacc) hk

end Rv64mc.ProofF.Transcript.Merkle

/-- info: 'Rv64mc.ProofF.Transcript.Merkle.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Transcript.Merkle.total
