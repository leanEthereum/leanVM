module

public import Iop.Bridges.ToCompPoly.PowerBatching
public import Iop.RoundByRound.Prob
public import Iop.RoundByRound.Script
public import Iop.RoundByRound.SpecRules.Frame
public import Iop.Stack
public import Iop.Verifier.Tables

/-! # The interactive oracle proof toolkit

The prover's scripts (`Iop/Statement/Prover/`), the stack and the sumcheck and multilinear verifier
blocks (`Iop/Statement/`), the stack claims, and the round-by-round calculus of verifier programs
(`Iop/RoundByRound/`), over the verifier language of `common` (`Common/Statement/Verifier/`). `iop`
states no end theorem; `pcs` and `zkvm` build on it. -/
