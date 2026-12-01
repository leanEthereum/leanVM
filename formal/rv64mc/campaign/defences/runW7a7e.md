# Defence: wave 7, track T1, batch 7e: `Vec<BusBlock>::extend_trusted` (176), second contract `ExtendTrustedKeepT` (finding F1 of `runW7a7`)

Worktree `/home/devops/leanEthereum/leanVM-t10`, branch `formal/rv64mc-total-t1-7e`. Base `3e4075043`. Head `f4a60f04f` (one commit: the proof module, the `Table` instance, ledger and README).

## D1. The contract (exact statement, for 45's worker)

`Rv64mc/Proof/Layout/ExtendTrustedKeepT.lean`, namespace `Rv64mc.Proof.Layout.ExtendTrustedKeepT` (`PreT`, `PostT`, `OutT`, `InFoot` are `ExtendTrustedT`'s):

```lean
def KW (m : MachineState) (a P : Word) (M : MachineState) : Prop :=
  ∀ i, i < (vecLen m a).toNat →
    M.getMem (P + BitVec.ofNat 64 (48 * i)) = m.getMem (vecPtr m a + BitVec.ofNat 64 (48 * i)) ∧
    M.getMem (P + BitVec.ofNat 64 (48 * i) + 8#64) = m.getMem (vecPtr m a + BitVec.ofNat 64 (48 * i) + 8#64) ∧
    M.getMem (P + BitVec.ofNat 64 (48 * i) + 16#64) = m.getMem (vecPtr m a + BitVec.ofNat 64 (48 * i) + 16#64)

def Kept (m m' : MachineState) (a : Word) : Prop := KW m a (vecPtr m' a) m'

def PostKT (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ Kept m m' (regs .x10)

def SpecT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostKT env) OutT AbortStop

theorem spec_of (h : SpecT env p i need) : ExtendTrustedT.SpecT env p i need

theorem old_foot (hpre : PreT env regs m) (hsp : (env.next m).toNat ≤ (regs .x2).toNat)
    (hF : env.Frame (regs .x2) (OutT regs m) m m') (hK : Kept m m' (regs .x10))
    {i : Nat} (hi : i < (vecLen m (regs .x10)).toNat) (x : Word)
    (hx : InFoot m' (vecPtr m' (regs .x10) + BitVec.ofNat 64 (48 * i)) x) :
    InFoot m (vecPtr m (regs .x10) + BitVec.ofNat 64 (48 * i)) x

theorem total (env p i) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hnR : 144 + needR ≤ need)
    (hnC : 144 + needC ≤ need) (hres : ReserveSpecT env 8 48 p L.reserve.idx needR)
    (hcl : CloneFormsFreshT.SpecT env p L.clone.idx needC) : SpecT env p i need
```

`Table`: `Rv64mc.Table.LayoutT7a7e.extendTrustedKeep (hd : DataRef.InData env [clone's two bound words]) : ExtendTrustedKeepT.SpecT env (liftProg fns) Idx.Alloc.Vec.VecBusBlock.ExtendTrustedMapIterVecFH61757d77 Needs.Alloc.Vec.VecBusBlock.ExtendTrustedMapIterVecFH61757d77`, under `hnext`, `hend` (the same environment facts as `FormT6c.extendTrusted`), axioms pinned `[propext, Classical.choice, Quot.sound]`.

- **What**: same `PreT`, `OutT`, `Stop` as `ExtendTrustedT.SpecT`; post adds `Kept`: for each block `i` below the length at entry, the three words of its first 24 bytes (its coordinates' `Vec<Form>` header: capacity, pointer, length), read at the buffer the header holds at exit, equal those at the entry's buffer.
- **Why**: F1. When `reserve` grows, the old blocks are moved by its bytes; the first contract's `BlocksT` gives `VecFormT` of each at exit with its footprint apart from the new buffer, but not where it lies relative to the entry; 45 needs each old `push` block's footprint to miss `pull`'s next `OutT`. `Kept` gives the pointer and length words; with the frame (the `Form` headers lie below `NEXT` at entry, apart from the entry's buffer by `PreT`'s `BlocksT`, and below the header, which is at or above the stack pointer) `old_foot` gives `InFoot m' (old block at exit) x → InFoot m (old block at entry) x`, so whatever the old footprint avoided at entry it still avoids.
- **Rejected**: stating `Kept` in terms of `InFoot` directly (the words are the primitive fact, `old_foot` derives the footprint; a caller wanting `VecFormT.move` needs the three words anyway); making `Kept` irreducible (not needed: the executor left it as one goal, closed by `kept_exit`).
- **Which caller uses which conjunct**: only caller 45 (`build_layout`, steps 241 `push`, 256 `pull`). It uses `PostT` as before, and at `push`'s (`pull`'s) call `k` uses `Kept` plus `old_foot` (with `hsp` from its `Windows`, `hF` from `HoldsT.post`) to carry each old block's footprint, located at its creating call's `[NEXT at entry, NEXT at exit)`, across a grow, so that the other vector's later `OutT` (its buffer at entry, allocated in a different call's range) misses it.
- **Pre at the call sites**: identical to `ExtendTrustedT.PreT`, so the existing obligation entry for 45 (notes, the 45/176 entry) applies unchanged.

## D2. The proof

- **What**: `ExtendTrustedT.total`'s structure replayed with one more invariant `KW m a0 P1 M` (old blocks' words at the buffer after `reserve`, `P1`): `LInvK = LInv ∧ KW`. New lemmas: `KW.keep` (memory agreeing on `[P1, P1 + 48 len)`), `Buf.old`, `KW.keep_low` (agreement below `NEXT`, the old blocks below `N1 ≤ NEXT`), `KW.six` (a `BusBlock`'s six stores at slot `len + j`), `kept_exit` (the length store into the header), `after_reserve_kw` (kept buffer: `KW` at the entry's pointer, words below `NEXT` kept by `reserve`'s frame; grown: `word_of_grown` on `Grown`'s bytes, as in `after_reserve`). `exit`, `body`, `loop`, `total` are `ExtendTrustedT`'s with `KW` threaded (the executor scripts unchanged but for the extra closer `exact hKp _` in `exit` and the `KW` facts passed on); `exit_post`, `blk_mem`, `call_mem`, `after_reserve`, `Args`, `Buf`, `MInv`, `LInv`, `LRegs` are reused from `ExtendTrustedT`.
- **Why a replay**: the first contract's `Total` conclusions give no intermediate facts, and its frame cannot give `Kept` (the entry's buffer is in `OutT`, a grown one is fresh), so the loop is re-run.
- **maxHeartbeats**: `total` keeps the first contract's `400000` with the same comment. Measured: with the option removed, `total` fails (`(deterministic) timeout at whnf, maximum number of heartbeats (200000)`, lines 516/518 of a scratch copy); with it, passes.
- **Evidence**: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.ExtendTrustedKeepT Rv64mc.Table.LayoutT7a7e` -> `Built Rv64mc.Proof.Layout.ExtendTrustedKeepT (20s)`, `Built Rv64mc.Table.LayoutT7a7e (1.4s)`, `Build completed successfully (5298 jobs).`, no warnings from the new modules; both `#guard_msgs` pins (`total`, `extendTrustedKeep`) `[propext, Classical.choice, Quot.sound]`. No `sorry`; no existing Lean file changed (`git show --stat f4a60f04f`: two new `.lean` files, `README.md`, `notes/total-status.md`).

## D3. Ledger and README

- Row 176: module `ExtendTrustedT; ExtendTrustedKeepT (second contract ...)`, `Table` `FormT6c.extendTrusted; LayoutT7a7e.extendTrustedKeep`, open hypotheses unchanged.
- The F1 obligation entry (45 and 176) gains "Met by `ExtendTrustedKeepT.SpecT` (`LayoutT7a7e.extendTrustedKeep`) ...; 45's proof uses it at both calls".
- README: `Proof/` bullet gains `Proof/Layout/ExtendTrustedKeepT`, `Table/` list gains `LayoutT7a7e`.

## Not done

- No review round. 45 itself is untouched (another worker's).

## Where to look hardest

- Whether `Kept` plus `old_foot` really suffices for 45's alternation (45's worker's argument; `old_foot` needs `hsp : next m ≤ sp`, a `Windows` fact at the call).
- `old_foot`'s case split over `MayWrite` (the `Form` headers not in the header: header at or above `sp`, headers below `NEXT at entry ≤ sp`).
