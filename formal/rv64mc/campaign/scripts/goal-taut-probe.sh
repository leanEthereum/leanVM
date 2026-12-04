#!/usr/bin/env bash
# Tautology probe for part goals: every `def <Name>Goal : Prop` in the given Parts files must NOT be closed by
# `intros` and one of its own hypotheses (applied, its premises closed by hypotheses), after unfolding. A goal so
# closed proves nothing: its conclusion is one of its hypotheses, as in `fun .. k _ => k` or `by intros; assumption`.
#
#   campaign/scripts/goal-taut-probe.sh Rv64mcFaithful/ProofF/Whir/GluedEval/Parts.lean [more Parts.lean ...]
#
# Run from formal/rv64mc. The modules must already build. Exit 0 when no goal closes, 1 when one does, 2 on a
# probe error. Lean runs through lean-slot with a timeout (the campaign's env is set below unless already set;
# `LEAN_SLOT_DIR` is left to lean-slot's default, which every worker shares).
#
# With `THEOREMS=1` it probes instead every theorem declared in the given modules, its statement as stated (parts
# stated inline, as `verify_bus_balance`'s and `table_sumcheck`'s, whose continuations are hypotheses): a part
# closed by one of its own continuations proves nothing. A small lemma may close so harmlessly (a projection
# stated as a theorem); each hit is read by hand.
#
# `GOAL_RE` (a Perl regex, default `\w+Goal`) names the part goals; parts named otherwise (`G...`) need
# `GOAL_RE='(?:G\w+|\w+Goal)'`, or they are skipped silently.
#
# `goal-taut-probe.sh --selftest` probes built-in controls instead (no project import): circular goals, a loop goal
# with its continuation at the same index, a continuation whose conclusion is a definition over binders (`Run`),
# and a circular theorem must be flagged; their fixed forms must not. Exit 0 when every verdict is as expected.
set -u
selftest=
if [ "${1:-}" = --selftest ]; then selftest=1; shift
else [ $# -gt 0 ] || { echo "usage: goal-taut-probe.sh [--selftest] <Parts.lean>..." >&2; exit 2; }
fi
export LEAN_SLOT_MIN_FREE=${LEAN_SLOT_MIN_FREE:-40}
export LEAN_SLOTS=${LEAN_SLOTS:-12} LEAN_SLOT_NOSCOPE=${LEAN_SLOT_NOSCOPE:-1}
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/goal-taut-probe.XXXXXX")
trap '[ -n "${KEEP:-}" ] || rm -rf "$work"' EXIT
probe=$work/Probe.lean
{
  for f in "$@"; do
    m=${f%.lean}; echo "import ${m//\//.}"
  done
  cat <<'EOF'
import Lean
open Lean Meta Elab Command

/-- Whether the goal `g` (after `intros`) follows by `assumption`, or by applying one local hypothesis (its binders
opened both unreduced and reduced) whose premises are then each closed by a local hypothesis, every unification at
reducible transparency. A runtime limit
inside one attempt counts as no match: a tautology matches syntactically. -/
def oneStep (g : MVarId) : MetaM Bool := g.withContext do
  let tgt ← g.getType
  let lctx ← getLCtx
  let hyps := lctx.foldl (fun acc d => if d.isImplementationDetail then acc else acc.push d) #[]
  let tryDefEq (a b : Expr) : MetaM Bool :=
    tryCatchRuntimeEx (withReducible (isDefEq a b)) (fun _ => pure false)
  for h in hyps do
    for reducing in [false, true] do
      let ok ← withoutModifyingState do
        -- unreduced first: reducing unfolds a conclusion that is a definition over binders (`Run`), which the
        -- target, unreduced, then no longer matches
        let (args, _, concl) ← if reducing then forallMetaTelescopeReducing h.type else forallMetaTelescope h.type
        if !(← tryDefEq concl tgt) then return false
        for a in args do
          if (← a.mvarId!.isAssigned) then continue
          let aty ← instantiateMVars (← inferType a)
          unless (← isProp aty) do continue
          let mut found := false
          for h' in hyps do
            if ← withoutModifyingState (tryDefEq h'.type aty) then
              discard <| tryDefEq h'.type aty
              found := true
              break
          if !found then return false
        return true
      if ok then return true
  return false

/-- Logs `TAUT` when the goal constant, unfolded and quantified over its parameters, is closed after `intros`
by one step from its own hypotheses (`oneStep`), else `ok`. -/
elab "#taut_probe " id:ident : command => do
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  liftTermElabM do
    let info ← getConstInfo c
    let ty ← forallTelescope info.type fun xs _ => do
      let app := mkAppN (← mkConstWithLevelParams c) xs
      let some body ← unfoldDefinition? app | throwError "{c}: cannot unfold"
      mkForallFVars xs body
    let hit ← withoutModifyingState do
      let mv ← mkFreshExprMVar ty
      let (_, g) ← mv.mvarId!.intros
      oneStep g
    if hit then logError m!"TAUT {c}: closed by one of its own hypotheses"
    else logInfo m!"ok {c}"

/-- One theorem `c`, its statement after `intros`, by `oneStep` (the theorem mode's step, for controls). -/
elab "#taut_probe_thm " id:ident : command => do
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  liftTermElabM do
    let info ← getConstInfo c
    let hit ← withoutModifyingState do
      let mv ← mkFreshExprMVar info.type
      let (_, g) ← mv.mvarId!.intros
      oneStep g
    if hit then logError m!"TAUT {c}: closed by one of its own hypotheses"
    else logInfo m!"ok {c}"

/-- `THEOREMS=1`: every theorem declared in the module `m`, its statement after `intros`, by `oneStep`. -/
elab "#taut_probe_mod " id:ident : command => do
  let env ← getEnv
  let some idx := env.getModuleIdx? id.getId | throwError "module {id.getId} not imported"
  let names := env.constants.map₁.fold (fun acc n ci =>
    if env.getModuleIdxFor? n == some idx && !n.isInternal && ci matches .thmInfo _ then acc.push n else acc) #[]
  liftTermElabM do
    for c in names.qsort (·.toString < ·.toString) do
      let info ← getConstInfo c
      let hit ← withoutModifyingState do
        let mv ← mkFreshExprMVar info.type
        let (_, g) ← mv.mvarId!.intros
        oneStep g
      if hit then logError m!"TAUT {c}: closed by one of its own hypotheses"
      else logInfo m!"ok {c}"
EOF
  [ -z "$selftest" ] || cat <<'EOF'

namespace TautSelf
def Run (n : Nat) : Prop := ∀ m : Nat, m = n → m = n
def Ys (n : Nat) : Prop := n = n
def FlatGoal : Prop := ∀ a b : Nat, a = b → a = b
def SymmGoal : Prop := ∀ a b : Nat, a = b → b = a
def LoopSameGoal : Prop := ∀ (P Q : Nat → Prop), (∀ k, P k → Q k) → ∀ k, P k → Q k
def LoopNextGoal : Prop := ∀ (P Q : Nat → Prop) (k : Nat), (P (k + 1) → Q k) → P k → Q k
def RunSameGoal : Prop := ∀ x : Nat, Ys x → (∀ y, Ys y → Run 3686) → Run 3686
def RunNextGoal : Prop := ∀ x : Nat, Ys x → (Ys (x + 1) → Run 3686) → Run 3686
theorem runSame (x : Nat) (h : Ys x) (hk : ∀ y, Ys y → Run 3686) : Run 3686 := hk x h
theorem symm' (a b : Nat) (h : a = b) : b = a := h.symm
end TautSelf

#taut_probe TautSelf.FlatGoal
#taut_probe TautSelf.SymmGoal
#taut_probe TautSelf.LoopSameGoal
#taut_probe TautSelf.LoopNextGoal
#taut_probe TautSelf.RunSameGoal
#taut_probe TautSelf.RunNextGoal
#taut_probe_thm TautSelf.runSame
#taut_probe_thm TautSelf.symm'
EOF
  for f in "$@"; do
    if [ -n "${THEOREMS:-}" ]; then
      m=${f%.lean}; echo "#taut_probe_mod ${m//\//.}"
      continue
    fi
    ns=$(grep -m1 -oP '^namespace \K\S+' "$f")
    grep -oP "^def \\K(?:${GOAL_RE:-\\w+Goal})(?=\\b)" "$f" | while read -r g; do echo "#taut_probe $ns.$g"; done
  done
} > "$probe"
n=$(grep -c '^#taut_probe' "$probe")
[ "$n" -gt 0 ] || { echo "no goals found" >&2; exit 2; }
out=$("$here/lean-slot.sh" --timeout 1800 timeout 1900 lake env lean "$probe" 2>&1)
# KEEP=1 keeps the probe file and Lean's output for debugging
[ -n "${KEEP:-}" ] && { printf "%s\n" "$out" > "$work/out.txt"; echo "kept $work"; }
if [ -n "$selftest" ]; then
  got=$(grep -oP "(ok|TAUT|INCONCLUSIVE) TautSelf\.[^: ]+" <<<"$out" | sort)
  want=$(printf '%s\n' 'TAUT TautSelf.FlatGoal' 'ok TautSelf.SymmGoal' 'TAUT TautSelf.LoopSameGoal' \
    'ok TautSelf.LoopNextGoal' 'TAUT TautSelf.RunSameGoal' 'ok TautSelf.RunNextGoal' 'TAUT TautSelf.runSame' \
    "ok TautSelf.symm'" | sort)
  printf '%s\n' "$got"
  [ "$got" = "$want" ] && { echo "selftest: all 8 controls as expected"; exit 0; }
  echo "selftest FAILED; expected:"; printf '%s\n' "$want"; grep -P '(^|:\s)error' <<<"$out" | head; exit 1
fi
ok=$(grep -cP '(^|\s)ok \S+$' <<<"$out"); taut=$(grep -c 'TAUT ' <<<"$out"); inc=$(grep -c 'INCONCLUSIVE ' <<<"$out")
grep -oP '(ok|TAUT|INCONCLUSIVE) \S+.*' <<<"$out"
echo "goals: $n, ok: $ok, tautologies: $taut, inconclusive: $inc"
[ "$taut" -eq 0 ] || exit 1
if [ -n "${THEOREMS:-}" ]; then
  bad=$(grep -P '(^|:\s)error' <<<"$out" | grep -vc 'TAUT ')
  [ "$ok" -gt 0 ] && [ "$bad" -eq 0 ] || { echo "probe error:"; grep -vP '(^|\s)ok \S+$' <<<"$out" | head -20; exit 2; }
  n=$((ok + taut))
fi
[ "$ok" -eq "$n" ] || { echo "probe error or inconclusive:"; grep -vP '(^|\s)ok \S+$' <<<"$out" | head -20; exit 2; }
