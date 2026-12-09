/-
  LeanVM.Guest.B1.Whir.CHonRunK

  The honest data's sponges at the levels' positions and the closing rounds, on an accepting run.
-/

module

public import LeanVM.Guest.B1.Whir.CHonest
public import LeanVM.Guest.B1.Whir.OsRunK
import LeanVM.Guest.B1.Whir.CHonLvP
import LeanVM.Guest.B1.Whir.CHonLvs
import LeanVM.Guest.B1.Whir.CHonNamed
import LeanVM.Guest.B1.Whir.CLvCommit
import LeanVM.Guest.B1.Whir.CInvRound
import LeanVM.Guest.B1.Whir.CDisp

/-!
# The run's sponges at the positions

On the levels' facts (`LvFacts`): a non-final level's positions start from its commitment's permutation
(`commitPerm`, by `midEqs`' `S2` and `commitS_eq`), the final level's from the state its message leaves
(`finPerm`, by `finEqs`' `S2` and `msgIn`), and each level's positions end at `lvSp`'s `Q`, `squeezes - 1`
permutations on (`lamLpR`, by `lvAt_words` and `squeezeN_lpR`). `HonRun.osRunK`: the honest data of an accepting
run (`osHonest`) has `OsRunK`, its closing rounds' words one pair a round (`BodyFacts.pl`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

namespace LvFacts

variable {h : OsHD} {xs : List E} {lane : ℕ} {w : WhirEnd} (F : LvFacts h xs lane w)
include F

/-- **A non-final level's positions start from its commitment's permutation**: the OOD value and the query nonce
on the state after the OOD point's squeezes. -/
theorem commitPerm {l : ℕ} (hl : l < h.c.yrLevel) :
    (h.L l).qS h.logN = (⟨(lvSp h.logN h.Ls l).P,
      [((lvSp h.logN h.Ls l).y0, dsObserve), ((lvSp h.logN h.Ls l).nq, dsPowNonce)]⟩ : Fs).perm := by
  obtain ⟨-, hfold, -, -, hdepth, hqueries, -, -, -, hsq, -⟩ := F.mid l hl
  have hmu := F.mu_eq hl
  have hdep : (h.c.levels.getD l default).depth = (h.L l).dp h.logN := by
    rw [hdepth]; show _ = (h.L l).mu h.logN + _; rw [hmu]
  have hE := midEqs (F.step l hl) hfold hmu hdep hqueries hsq 0 0 0 0
  rw [← hE.S2, MidW.S2, hE.S1, commitS_eq, ← hmu]
  rfl

/-- **The final level's positions start from the state its message leaves.** -/
theorem finPerm :
    h.Lf.qS h.logN = osMsgOutA h.c (h.SAt 0) (lvSp h.logN h.Ls) (h.msgW h.c.yrLevel) h.c.yrLevel := by
  have hy := F.yrE
  have hln : h.c.yrLevel < h.c.levels.length := by omega
  obtain ⟨-, hfold, hlog, -, hdepth, hqueries, -, -, -, hsq, -⟩ := F.fin
  have hdep : (h.c.levels.getD h.c.yrLevel default).depth = h.Lf.dp h.logN := by
    rw [hdepth]
    show _ = h.logN - h.Lf.s1.alphas.length + _
    rw [LvAt.s1, roundsSpec_alphas_length, F.gam _ hln, hfold, hlog]
  have hE := finEqs F.last hfold hdep hqueries hsq 0 0 0 0
  rw [osMsgOutA, F.msgIn hln, ← hE.S2, FinWD.S2, hE.S1]
  simp only [OsHD.msgW, ↓reduceIte]
  rfl

/-- **Each level's positions end at `lvSp`'s `Q`**, `squeezes - 1` permutations after they start. -/
theorem lamLpR {l : ℕ} (hl : l < h.c.levels.length) :
    (lvSp h.logN h.Ls l).Q = lpR ((h.L l).qS h.logN) ((osLvA h.c l).squeezes - 1) := by
  have hy := F.yrE
  obtain ⟨hdep, hq, hsq⟩ : (osLvA h.c l).depth = (h.L l).dp h.logN ∧
      (h.L l).level.queries = (osLvA h.c l).queries ∧
      (osLvA h.c l).squeezes = sqCount (128 / (osLvA h.c l).depth) (osLvA h.c l).queries := by
    by_cases hf : l = h.c.yrLevel
    · subst hf
      obtain ⟨-, hfold, hlog, -, hdepth, hqueries, -, -, -, hsq, -⟩ := F.fin
      refine ⟨?_, hqueries, hsq⟩
      rw [hdepth]
      show _ = h.logN - h.Lf.s1.alphas.length + _
      rw [LvAt.s1, roundsSpec_alphas_length, F.gam _ hl, hfold, hlog]
    · obtain ⟨-, -, -, -, hdepth, hqueries, -, -, -, hsq, -⟩ := F.mid l (by omega)
      refine ⟨?_, hqueries, hsq⟩
      rw [hdepth]; show _ = (h.L l).mu h.logN + _; rw [F.mu_eq (by omega)]
  show ((h.L l).F3 h.logN).state = _
  rw [← (lvAt_words (h.L l) h.logN hdep hq hsq).2.2.2, LvAt.sqS, sqStateD, squeezeN_lpR]

end LvFacts

namespace HonRun

variable {μ r lanes : ℕ} {target : E} {S : KeccakState} {root : Digest256} {xs : List E}
  {os : List (List Opening)} {w : WhirEnd} {cfg : List Whir.Level} {Ls : List LvAt}
  (hR : HonRun μ r lanes target S root xs os w cfg Ls)
include hR

/-- **The honest data's sponges at the positions and the closing rounds** on an accepting run. -/
theorem osRunK {placed : ℕ} {tok cur tabs sq : E} (h20 : minOpenLog ≤ μ)
    (hlo : 2 ^ (μ - 1) < placed) (hhi : placed ≤ 2 ^ μ) (hlanes : lanes = committedLanes placed μ) :
    OsRunK (hR.osHonest (tok := tok) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes) := by
  have B := hR.bodyFacts tok 0 cur tabs sq
  have hS0 : (hdOf μ r lanes Ls).SAt 0 = S := by
    rw [OsHD.SAt_of _ (Nat.zero_le _)]
    exact hR.start.2.1
  obtain ⟨eA, esp, eD, em, etw⟩ :
      (hR.osHonest (tok := tok) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes).A0 = S ∧
      (hR.osHonest (tok := tok) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes).sp = lvSp μ Ls ∧
      (hR.osHonest (tok := tok) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes).D =
        (hdOf μ r lanes Ls).D ∧
      (hR.osHonest (tok := tok) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes).msg =
        (hdOf μ r lanes Ls).msgW ∧
      (hR.osHonest (tok := tok) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes).tw =
        (hdOf μ r lanes Ls).Lf.fw.pairs := by
    unfold HonRun.osHonest
    dsimp only
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨fun l hl ↦ ?_, ?_, fun l hl ↦ ?_, ?_⟩
  · rw [esp, eD]
    exact B.lv.commitPerm hl
  · rw [eA, esp, eD, em, ← hS0]
    exact B.lv.finPerm
  · rw [esp, eD]
    exact B.lv.lamLpR hl
  · rw [etw]
    exact B.pl

end HonRun

end
end LeanVM.Guest.B1.Whir
