# Defence: wave 7, `walk` (42), the prefix from 48 to `S5s`'s entry `I285s` (run W7g-a)

Base `74b77b5f7`. Worktree `/home/devops/leanEthereum/leanVM-t3`, branch `formal/rv64mc-total-t6-2`. Head `e2a41eb97`, tree clean. Only new modules: `WalkT/CutsA`, `WalkT/P48S2`, `WalkT/P48s`, `WalkT/S3s`, `WalkT/S4s`. No existing module edited.

## Commits

- `46d7c52c4` feat(formal): walk's cuts with the column claims fresh (WalkT.CutsA: CF, I129a, I138s, I252s, fpiece_lt, H5.keepW, h5_intro)
- `0fc8fbe0b` feat(formal): walk's part S2 to I129a, s3 = -1 for P48 (WalkT.P48S2: s2cs, s2s)
- `1f87c12d7` feat(formal): walk's part P48 from verify_bus_balance's specTC, to I138s (WalkT.P48s: pre48, sealed48, p48s)
- `eb102aef8` feat(formal): walk's part S3 from I138s to I252s, H5 built from CF and kept (WalkT.S3s: M3s, s3s)
- `859d4e825` feat(formal): walk's part S4 from I252s to I285s, H5 kept across table_sumcheck (WalkT.S4s: tsH, s4s)
- `e2a41eb97` feat(formal): P48s, S3s, S4s chained from I129a to I285s (WalkT.CutsA: to285)

## Status

Done: `P48s`, `S3s`, `S4s` proved, each of exactly its `Part` type, and chained (`to285`) from `I129a` to `S5s`'s entry `I285s` (the existing `S5Defs.I285s`, unchanged), with exits `X192`, `X236`. `S2s` (S2 ending at `I129a`) proved. Each `Part` theorem's axioms pinned `[propext, Classical.choice, Quot.sound]`. No `sorry`, `admit`, `native_decide`, `bv_decide`, `maxHeartbeats` in the new modules; no em-dash or en-dash; no line over 120 characters (counted in characters with Python).

## F1 (finding). `P48` from `I129` is false as stated; `P48s` is from `I129a`

Template (`runW7f/walk.txt`): label 125 sets `x19 = -1`; labels 129 to 133 set the arguments and call 48; label 137 is `beq x23, x19 -> 232` (the `Err` path). `I129` does not state `R .x19 = -1`. With `R .x19 ≠ -1` and 48 returning `Err` (tag `-1` at the slot), the run falls through to label 138, where `I138` asks the tag `≠ -1`: no end cut applies. So `P48` (and the brief's `P48s : Part ... I129 ...`) is unprovable. Fix without editing existing modules: `I129a := I129 ∧ R .x19 = -1` (`CutsA`), and `S2s := Part 170 I85 [(258, I129a), (472, X236)]` proved by `s2s` (`P48S2.lean`): `S2`'s `s2a`, `s2b` and a copy of `s2c` (`s2cs`) whose last line also gives `rfl` for `x19` (the executor's register after label 125). Same callee hypotheses as `s2`.

## D1. `CF` (what `ClaimsFresh` gives at walk's state after the call), `CutsA.lean`

```lean
def CF (env : Env) (top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  ∃ M0, (env.next m).toNat ≤ (env.next M0).toNat ∧ LayS env top regs M0 ∧ OpeningsT env M0 (regs .x13) ∧
    Agree env top M0 M ∧
    (∀ b : Word, top.toNat ≤ b.toNat + 752 → b.toNat + 560 < top.toNat → M.getMem b = M0.getMem b) ∧
    ((M.getMem (top + 18446744073709551056#64)).toNat = 0 ∨
      ((env.next M0).toNat ≤ (M.getMem (top + 18446744073709551064#64)).toNat ∧
        ∀ b, FPiece M (M.getMem (top + 18446744073709551136#64)) (M.getMem (top + 18446744073709551144#64)).toNat b →
          ¬ InRange (M.getMem (top + 18446744073709551064#64))
            (48 * (M.getMem (top + 18446744073709551056#64)).toNat) b))
def I129a : Inv := fun env ret top regs m R M => I129 env ret top regs m R M ∧ R .x19 = 18446744073709551615#64
def I138s : Inv := fun env ret top regs m R M => I138 env ret top regs m R M ∧ CF env top regs m M
def I252s : Inv := fun env ret top regs m R M =>
  I252 env ret top regs m R M ∧ H5 env top regs m M (R .x23) (M.getMem (top + 18446744073709550496#64))
def S2s  ... := Part env p i need 170 I85 [(258, I129a), (472, X236)]
def P48s ... := Part env p i need 258 I129a [(276, I138s), (472, X236)]
def S3s  ... := Part env p i need 276 I138s [(504, I252s), (384, X192)]
def S4s  ... := Part env p i need 504 I252s [(570, I285s), (384, X192)]
```

(`slot = top + ...1056` = `sp + 0x2c0`: capacity at `+0`, pointer `+8` (`...1064`), the forms' pointer and count at `+80`, `+88` (`...1136`, `...1144`); `Agree` is `KeepPre`'s: `NEXT` no lower, every word below `NEXT M0` and at or above `top` kept.)

- **Why a snapshot `M0`** (48's entry memory, `I129`'s): the `Layout`'s and the openings' heap objects are `Live` at 48's entry, so below `NEXT M0 ≤ q` (when the capacity is not 0), hence outside the claims' buffer; keeping them through a memory that differs from the state inside the buffer needs agreement with a memory where they hold and whose `NEXT` bounds their footprint. `LayW.keep`/`OpeningsT.keep` ask agreement below `NEXT` of the memory where the object holds, so `M0` is that memory. The forms are newer than `M0` (built inside 48), so their apartness is `ClaimsFresh`'s `FPiece` clause, at the state `M` itself.
- **Why `I252s` carries `H5` itself** (the brief's `CF'`): at `I252` `W3`'s words are stored, so `H5` (`S5Defs`, the closure over every memory `Rl`-agreeing outside the buffer) is stated there and then only kept. `I285s`'s `H5` (`S5Defs`: `I285 ∧ H5 env top regs m M (R .x23) (M.getMem (top + ...0496))`) is literally `I252s`'s conjunct at the later memory.
- **Who gives / uses**: `CF` is given by `p48s` (from `PostTC`'s `ClaimsFresh`, `M0 :=` the call's memory) and used once, by `s3as`, at the fourteen stores (`h5_intro`). `H5` is given by `s3as`, kept by `s3loops`, `s3cs` (`M3s.keep`), `s4s` (`tsH`), used by `S5s` (`s5s`/`s5sa`, existing, from `I285s`).

## D2. Lemmas (`CutsA.lean`)

```lean
theorem cap_lt {M : MachineState} {a b : Word} {s : Nat} (h : VecT env M a s)
    (hb : InRange (vecPtr M a) (s * (vecCap M a).toNat) b) : b.toNat < (env.next M).toNat
theorem fpiece_lt {M : MachineState} {P b : Word} {n : Nat} (hBF : Bus.TableSumcheckT.BusFormsT env M P n)
    (hb : FPiece M P n b) : b.toNat < (env.next M).toNat
theorem H5.keepW {top : Word} {regs : Reg → Word} {m M X : MachineState} {c q : Word}
    (h : H5 env top regs m M c q) (hA : Agree env top M X) (hw : ∀ b, W5 top b → X.getMem b = M.getMem b) :
    H5 env top regs m X c q
theorem h5_intro {top : Word} {regs : Reg → Word} {m M X : MachineState} (hC : Ctx env top regs m)
    (hlim : 1264 ≤ top.toNat) (hCF : CF env top regs m M) (hR : BusResW env M (top + 18446744073709551056#64))
    (hA : Agree env top M X)
    (hlay : ∀ b : Word, top.toNat ≤ b.toNat + 752 → b.toNat + 560 < top.toNat → X.getMem b = M.getMem b)
    (hW3 : W3 env top X)
    (e90 : X.getMem (top + 18446744073709550496#64) = M.getMem (top + 18446744073709551064#64))
    (e78 : X.getMem (top + 18446744073709550472#64) = M.getMem (top + 18446744073709551136#64))
    (e80 : X.getMem (top + 18446744073709550480#64) = M.getMem (top + 18446744073709551144#64)) :
    H5 env top regs m X (M.getMem (top + 18446744073709551056#64)) (X.getMem (top + 18446744073709550496#64))
theorem to285 {p : Lprog (Op Reg) Reg} {i need : Nat} (h48 : P48s env p i need) (h3 : S3s env p i need)
    (h4 : S4s env p i need) : Part env p i need 258 I129a [(570, I285s), (384, X192), (472, X236)]
```

- `fpiece_lt` is review t48c R1-2's lemma: every piece (the forms' buffer, an element's `Form` headers, a `Form`'s terms buffer up to its capacity, a term's monomial buffer up to its capacity) below `NEXT`, from `BusFormsT`'s `VecT`s (`cap_lt` reads the capacity's `BufT` from `RawVecT`).
- `h5_intro`'s argument, for `Y` with `Rl X Y q (q + 48 c)`: `Agree M0 Y` (below `NEXT M0`: outside the buffer by `CF`, so `Y = X = M = M0` there); `LayS Y` by `LayS.keep` from `M0` (the `Layout`'s bytes: `W5`'s third range, `hlay`, `CF`); `OpeningsT Y` by `OpeningsT.keep` from `M0` (the proof `Owned` at `M0` from `Ctx.pO` and `NEXT m ≤ NEXT M0`); `W3 Y`: its frame words are `W5`'s first two ranges, `VecOk`/`BufT` need only `NEXT`, and `BusFormsT Y` by `busForms_congr` from `BusResW`'s forms at `M` (every piece below `NEXT M` by `fpiece_lt`, outside the buffer by `CF`, so `Y = X = M` on it).

## D3. `P48s` (`P48s.lean`)

```lean
@[irreducible] def CallPre48 (top : Word) (M1 : MachineState) (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = top + 18446744073709551056#64 ∧ r .x11 = top + 18446744073709550864#64 ∧
    r .x12 = tr top ∧ M' = M1
@[irreducible] def CallPost48 (env : Env) (ret top : Word) (regs : Reg → Word) (m M1 : MachineState)
    (_r : Reg → Word) (_M : MachineState) (_r' : Reg → Word) (M' : MachineState) : Prop :=
  BaseM env ret top regs m M' ∧ OpeningsT env M' (regs .x13) ∧ LayS env top regs M' ∧
    (env.next M1).toNat ≤ (env.next M').toNat ∧
    (M'.getMem (top + 18446744073709551056#64) ≠ 18446744073709551615#64 →
      BusResW env M' (top + 18446744073709551056#64) ∧ CF env top regs m M')
theorem pre48 {ret top : Word} {regs R r : Reg → Word} {m M : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hC : Ctx env top regs m) (hI : I129 env ret top regs m R M) (e2 : r .x2 = sp top)
    (e10 : r .x10 = top + 18446744073709551056#64) (e11 : r .x11 = top + 18446744073709550864#64)
    (e12 : r .x12 = tr top) : Bus.BusBalT.PreTB env r M
theorem sealed48 {p : Lprog (Op Reg) Reg} {j need48 : Nat} {ret top : Word} {regs R : Reg → Word}
    {m M1 : MachineState} (h48 : Bus.BusBalT.specTC env p j need48)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hC : Ctx env top regs m) (hI : I129 env ret top regs m R M1) :
    HoldsT env p j need48 (CallPre48 top M1) (CallPost48 env ret top regs m M1) Bus.BusBalT.Out
      (Stop := AbortStop)
theorem p48s (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need need48 : Nat} (hn : 1264 + need48 ≤ need)
    (h48 : Bus.BusBalT.specTC env p L.verifyBusBalance.idx need48) : P48s env p i need
```

- `pre48`, each `PreTB` conjunct (as review t48a-R1's table): `tT`, `tO` from `BaseM`; `hT`, `wS`, `aS`, `hS`, `apST`, `apSL`, `apLT` frame offsets; `apSP` from `BaseM`'s word 328 `= regs .x13` and the entry's `Ctx.pO` (below `NEXT m` or at or above `top`), as the review said; `lay` from `LayW` (tables by `TabT`'s first conjunct with the length `6`, the three block vectors `BlkW` = `VecT ∧ BlocksF` by definition, the bytecode pointer `= regs .x11` with `BcT`'s `InWin 64`, aligned, `Owned M top 64` lowered to `Owned M sp 32`, `VecT 24`, `BlocksT`); `BcApart` from `BcT`'s `Owned` at `top` (both the slot and the transcript lie in `[sp, top)`).
- `sealed48`'s post: `BaseM.call` with 48's `Out` (result `[top-560, top-440)`, sponge, stream word: all in the frame below the saved slots, none in the `Layout`'s bytes); openings by `OpeningsT.keep`, `LayS` by `LayS.keep`; `ResOk` gives `BusResW` (same body; `BusBalT.BusFormsT` and `TableSumcheckT.BusFormsT` unify by unfolding); `CF` with `M0 := M1`, the `ClaimsFresh` disjunction rewritten by `vecCap_eq`, `vecPtr_eq`, `vecLen_eq`.
- `p48s`: one executor run (labels 129 to 137, 232 to 235), stop `[276, 472]`; the `Err` exit as `s2c`'s (`outs3`, `LayW.out3`); `Ok` gives `I138s`, the `VecOk` of the out-of-domain point by `mono` with `NEXT M1 ≤ NEXT M'`.
- At the `Table` level `h48` is `Table/BusT7c4.verifyBusBalanceC`.

## D4. `S3s` (`S3s.lean`)

```lean
def M3s (env : Env) (top : Word) (regs : Reg → Word) (m M : MachineState) (c p t n : Word) : Prop :=
  M3 env top regs M c p t n ∧ H5 env top regs m M c (M.getMem (top + 18446744073709550496#64))
theorem M3s.keep {top : Word} {regs : Reg → Word} {m M X : MachineState} {c p t n : Word}
    (h : M3s env top regs m M c p t n) (hA : Agree env top M X) (hlim : 1264 ≤ top.toNat)
    (hs : ∀ b : Word, FrameW top b → X.getMem b = M.getMem b) : M3s env top regs m X c p t n
theorem s3s (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needK needG needC needS needW : Nat} (hnK : 1264 + needK ≤ need) (hnG : 1264 + needG ≤ need)
    (hnC : 1264 + needC ≤ need) (hnS : 1264 + needS ≤ need) (hnW : 1264 + needW ≤ need)
    (hnc : Layout.TableT.nConstraintsSpecT env p L.nConstraints.idx needK)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needG)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needC)
    (hsa : Transcript.SampleT.specT env p L.sample.idx needS) (hpw : Field.PowersT.SpecT env p L.powers.idx needW) :
    S3s env p i need
```

`C3s`, `L170s`, `TabIs` are `S3`'s `C3`, `L170`, `TabI` with `M3s` for `M3`. `s3as`, `s3loops`, `s3cs` are `S3`'s three runs, text-identical but for: `s3as` destructures `CF` and builds `M3s` as `⟨m3_intro ..., h5_intro hC _ hCF hR hA (stores_lay ...) hM3a.2.1 (by rd) (by rd) (by rd)⟩`; the projections of `M3` in `s3cs` shift by one level; `s3cs` ends at `I252s` with `hM34.2`. Same callee hypotheses as `s3`.

**Why not a keep argument over `s3` itself** (the brief's preference): a `Part` says "total from the first cut if total from each end cut"; it relates no state at an end cut to the first one, so from `s3` nothing can be said about the memory at `I252` relative to the memory at `I138` (and `I252`'s state need not satisfy `H5`, so `Goes 504 I252s` does not give `Goes 504 I252`). The runs were repeated instead (each a few seconds), keeping every executor call and closing script of `S3` unchanged. The same holds for `S4`.

## D5. `S4s` (`S4s.lean`)

```lean
@[irreducible] def TsPreH (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) (c18 c23 n : Word)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  TsPre env ret top regs m M c18 c23 n r M' ∧ H5 env top regs m M c23 (M.getMem (top + 18446744073709550496#64))
@[irreducible] def TsPostH (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (c23 : Word)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  TsPost env ret top regs m c23 r M' r' m' ∧ H5 env top regs m m' c23 (m'.getMem (top + 18446744073709550496#64))
theorem tsH {p : Lprog (Op Reg) Reg} {j needT : Nat} {c18 c23 n : Word}
    (hts : Bus.TableSumcheckT.specT env p j needT) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needT (TsPreH env ret top regs m M c18 c23 n) (TsPostH env ret top regs m c23)
      Bus.TableSumcheckT.Out (Stop := AbortStop)
theorem s4s (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needP needD needT : Nat} (hnP : 1264 + needP ≤ need) (hnD : 1264 + needD ≤ need)
    (hnT : 1264 + needT ≤ need) (hpf : Runtime.Aborts env p L.panicFmt.idx needP)
    (hdot : Multilinear.DotOwnT.specT env p L.dot.idx needD)
    (hne : Keccak.VerifyKeccakT.NeSpecT env p L.dot.idx needD)
    (hts : Bus.TableSumcheckT.specT env p L.tableSumcheck.idx needT) : S4s env p i need
```

`tsH` is `ts_sealed` by `TContract.mono`; its extra post: `Agree M M'` (`TsPre`'s frame of `dot` and the four stores, `[sp, sp+32)`), `Agree M' m'` (`table_sumcheck`'s `Out`: slot `[top-560, top-536)`, sponge `[top-1112, top-784)`, stream word `top-776`), and `W5` plus the claims' pointer word `top-1120` kept through both (`TsPre`'s `∀ a ≥ sp` clause, `Frame.getMem_above`), then `H5.keepW`. `s4s` is `s4`'s run with `tsH` for `ts_sealed` (same callee hypotheses as `s4`).

## Evidence

- `campaign/scripts/lean-slot.sh --timeout 1800 lake build Rv64mc.Proof.WalkT.CutsA Rv64mc.Proof.WalkT.P48S2 Rv64mc.Proof.WalkT.P48s Rv64mc.Proof.WalkT.S3s Rv64mc.Proof.WalkT.S4s` -> `Build completed successfully (5491 jobs).`, no warning from these modules (the only warnings are Mathlib's module-system notices on `Field.Reverse`, `ESumBlockT`).
- File checks (`campaign/scripts/lean-check.sh`): `CutsA` 2.7 s, `P48S2` 3.9 s, `P48s` 4.8 s, `S3s` 6.5 s, `S4s` 4.4 s; peak about 4.7 GB.
- `#guard_msgs` pins `[propext, Classical.choice, Quot.sound]` on `s2s`, `p48s`, `s3s`, `s4s`.
- `grep -n "sorry\|admit\|native_decide\|bv_decide\|maxHeartbeats\|—\|–"` over the five files -> none.
- The first build of the base rebuilt the BusBalT chain merged with 48's `specTC` (`Build completed successfully (5481 jobs)`, once).

## Not done / for the integration

- `Total.lean`'s composition with the new parts (a `totalA` variant, not mine to edit): `S2` -> `S2s` (`s2s`), `P48` -> `P48s` (`p48s`), `S3` -> `S3s` (`s3s`), `S4` -> `S4s` (`s4s`), `S5` -> `S5s`/`S5sa` (existing `s5s`/`s5sa`), and `S6`/`S7` from `I524a` (worker in `leanVM-t11`). `to285` checks the three middle parts chain from `I129a` to `I285s`.
- Row 42 and `README.md` not updated (row stays `no`; the coordinator merges ledger text).

## Where to look hardest

- `CF`'s `M0` clause against `h5_intro`'s use: `Agree M0 M` and the `Layout`'s bytes are carried from 48's entry; `OpeningsT M0` with the proof owned at `M0` by `NEXT m ≤ NEXT M0`.
- `h5_intro`'s `W3` at `Y`: the forms read through `busForms_congr` from `M`'s result (not from `W3 X`'s forms), with `e78`, `e80` tying `X`'s frame words to the result's.
- `tsH`'s address bounds: `table_sumcheck`'s `Out` misses `W5` (`[top-1184, top-1152)`, `[top-1144, top-1128)`, `[top-752, top-560)`) and `top-1120`.
- F1: confirm label 137 compares with `x19` (`runW7f/walk.txt` lines 125 to 138).
