module

public import LeanVM.Pcs.Zk.Hybrids
public import LeanVM.Pcs.Ladder

/-!
# Extending the challenges of a history

`exists_nonzeroBetas_ext`: challenges on which no code switch has received all-zero pad weights
(`zeroBeta`) extend to a stream in which every code switch has a nonzero pad weight
(`NonzeroBetas`), which the shift lemma asks.
-/

-- TODO(padding): remove with the `sorry` below.
set_option warningAsError false

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

/-- **Challenges with no all-zero pad weights extend to a stream with a nonzero pad weight at
every code switch**, at a valid shape: a code switch whose pad weights are not all received gets
a nonzero one from the extension, as every level before the last has a pad. -/
theorem exists_nonzeroBetas_ext {shape : Shape} (hvalid : shape.Valid) {levels : List Level}
    (hlevels : ladder shape.n shape.logInvRate = some levels) (challenges : List E)
    (h : zeroBeta levels challenges = false) :
    ∃ ext : List E, NonzeroBetas levels (challenges ++ ext) := by
  sorry -- TODO(padding)

end LeanPcs.Zk

end
