# Defence: wave 7, track T1, batch 7o (worker W7a7o): `build_layout` (45), the outer loop and its inner loop (pc 424 to 630)

Worktree `/home/devops/leanEthereum/leanVM-t10`, branch `formal/rv64mc-total-t1-7o`, base `17125dce5`, head `1f7b953c7`. Commits: `ca04da993` (OuterHeap, OuterExt), `41c904fcf` (OuterA), `7bf3cd690` (OuterC), `00fc1a633` (OuterW), `a12ffe87b` (OuterStmt), `025354384` (OuterSt), `64a451ab3` (OuterL, OuterSt amended), `1f7b953c7` (OuterE). Only new modules `Rv64mc/Proof/Layout/BuildLayoutT/Outer*.lean`; no existing file changed (no ledger or README edit: the coordinator's at the merge). No `sorry`, no raised `maxHeartbeats`, no `set_option` but `rv_sym.heap`/`hygiene` as in the existing parts.

## The result (exact statement)

`OuterStmt.lean`:

```lean
def OuterT (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (need : Nat) : Prop :=   -- verbatim, as Total.lean takes it
  ∀ Q ret top rest regs m, (∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) →
    env.stackLimit.toNat + need ≤ top.toNat → Windows env top m → top.toNat % 16 = 0 →
    (∀ R M, MS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩) →
    ∀ R M, OI env top ret regs m 0 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 424, ret, top⟩ :: rest, R, M⟩

def OuterTn ... :=  -- OuterT with `PreT env regs m →` after `top % 16 = 0`, and `OIn ... 0` in place of `OI ... 0`
```

`OIn k R M` (`OuterA.lean`) = `OI k R M`'s body (same existentials, same conjuncts) `∧ (env.next m).toNat ≤ (env.next MT).toNat`.

`OuterE.outer_ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hnE hnC hnR hnA hnCo hnL hnD hnP : 544 + need_x ≤ need) (hext : ExtKeepSpec env p L.extendTrustedMapIterVecFH61757d77.idx needE) (hcc : CountColumnsWinT.SpecT env p L.countColumns.idx needC) (hres : ReserveSpecT env 8 48 p L.vecBusBlock_Reserve.idx needR) (halloc : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop)) (hcol : ColAlT.colSpecT env p L.col.idx needCo) (hcl : CloneFormsFreshT.SpecT env p L.clone.idx needL) (hdr : DropT.DropSpecT env p L.dropGlueVecForm.idx needD) (hpanic : Aborts env p L.panicNounwindFmt.idx needP) : OuterTn env p i need`. Axioms pinned `[propext, Classical.choice, Quot.sound]`.

## F (finding): `OI` is too weak; `OuterT` as stated is not provable from it

1. **`NEXT` at the entry vs at `tables`' return.** `extend_trusted` writes `push`'s (`pull`'s) buffer at entry (its `OutT`), and the inner loop stores into `count`'s buffer. `build_layout`'s `Mem` (frame from the entry `m`) needs those words in `[NEXT m, NEXT now)` (`MayWrite`). `V3`/`VI` only give each nonempty buffer at or above `N = NEXT MT` (`tables`' return); nothing in `OI`/`SF` relates `NEXT MT` to `NEXT m`. So the needed fact is `next m ≤ next MT`, carried as `OIn`. It holds at `tb_ok`'s exit (`MT = m1`: `hn0 : next m ≤ next M` and `hnx1 : next M ≤ next m1` are in `tb_ok`'s context), but `tb_ok` gives only `OI 0`.
2. **The rows' window.** Label 217 loads `rows[k]` at `regs.x13 + 8k`; its window comes only from `PreT`'s rows clause (`k < hl = min(rows, 6)` makes `rows ≠ 0`). `OuterT` has no `PreT`. (`pa_ok`'s `wR`.)

Fix for the merge (not mine to edit): either (a) in `Total.lean` pass `outer_ok` as `OuterTn` (it has `hpre`), with `tb_ok` strengthened to give `OIn 0` (add `next m ≤ next m1` to its `h424` continuation; one line from `hn0`, `hnx1`), or (b) add `(env.next m).toNat ≤ (env.next MT).toNat` to `Inv.SF`/`TF` and `PreT env regs m →` to `OuterT`; then `OIn = OI` and `outer_ok` gives `OuterT` by unfolding. I put `OuterT` verbatim in `OuterStmt.lean` (Total.lean can import it; no clash if its own copy is removed).

## Parts

| part | module | pc | calls | lemma |
| --- | --- | --- | --- | --- |
| heap lemmas | OuterHeap | | | `VI.oth`, `VI.tgt`, `Step`, `Step.v3` (three vectors across a call writing one: target's old blocks via `KW3`, new blocks given) |
| extend pre/post | OuterExt | | | `src_ok` (table's source vector from `TabsT` at `MT`), `et_pre`, `sfb_call`, `step_of`, `et_post` (`SF` again from `PostKT`, `old_foot` not needed: `Kept` + frame give the moved blocks' `VecFormT.move'`) |
| head, push, pull | OuterA | 424 to 484, 484 to 514 | `extend_trusted` x2 | `et_sealed` (`EtPre`/`EtPost`), `etpre_of`, `SF.slot`, `pa_ok`, `pb_ok` |
| count_columns, reserve | OuterC | 514 to 544 / 416 | `count_columns`, `reserve` | `cc_sealed`, `rs_sealed` (`rs_post`: grown buffer's bytes via `word_of_grown`), `pc_ok`; states `SFc`, `II`, `P208` |
| inner calls | OuterW | | alloc, col, clone, drop | `Fr.callH`, `al_sealed`, `co_sealed` (`formT_of`, `heapEnd_le` from `Windows`), `cl_sealed`, `dr_sealed` |
| stores | OuterSt | | | `SFc.fr`, `SFc.st`, `inner_st` (six stores, new block = clone moved) |
| inner loop | OuterL | 544 to 544 / 416 | 4 + panic | `in_ok`, `in_loop` (induction on `n - j`) |
| close | OuterE | 416 to 424 / 630 | | `SFc.setlen` (`count`'s length word), `pe_ok`, `ob_ok`, `outer_ok` (induction on `6 - k`) |

- `VI`'s buffer clause across `extend_trusted` and `reserve`: proved (`Step.v3`'s `hb'`: kept branch keeps both words, fresh branch gives `N ≤ NEXT at the call ≤ ptr`).
- Every call behind a sealed wrapper (`EtPre/EtPost`, `CPre/CcPost/RsPost`, `AlPre/AlPost`, `CoPre/CoPost`, `ClPre/ClPost`, `DrPre/DrPost`); the panic at 503 through `hpanic` directly (the executor ends that branch).
- Evidence: `campaign/scripts/lean-slot.sh --timeout 1800 lake build Rv64mc.Proof.Layout.BuildLayoutT.OuterE` -> `Built Rv64mc.Proof.Layout.BuildLayoutT.OuterE (2.0s)`, `Build completed successfully (4877 jobs).`; each module built clean when committed; `outer_ok`'s `#guard_msgs` pin passes.

## Not done

- `OuterT` itself (finding F): needs the merge's change to `Total.lean`/`Tables.lean` or `Inv.lean`.
- No review round; no ledger/README edits.

## Where to look hardest

- `OIn`/`PreT` in `OuterTn` against what `Total.lean` can supply (F).
- `in_ok`'s closers rely on the executor's call numbering (alloc 1, panic branch 2, col 3, clone 4, drop 5).
