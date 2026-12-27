"""`lean_pcs_cap_node`'s contract (`sigc.py`)."""
from sigseed import cell, sig

# `lean_pcs_cap_node(node, kid)`: the two children's six cells read at `kid`, the node's three at `node`, in the order the
# body reads them; nothing written but its own frame.
CONTRACTS = {'lean_pcs_cap_node': sig(range(4), None, [],
                                 pre=[cell(j, [(3, 1)]) for j in (0, 3, 4, 5)] + [cell(j, [(2, 1)]) for j in range(3)]
                                 + [cell(j, [(3, 1)]) for j in (1, 2)])}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
