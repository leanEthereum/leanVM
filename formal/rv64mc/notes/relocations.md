# What the template generator can rely on in the guest's ELF

The guest links with `--emit-relocs` (`guest/build.rs`), so the image keeps its relocations as metadata (the loaded bytes are the same without them). `scripts/check-relocs.py ELF` checks every claim below and fails otherwise; `scripts/regen.sh` runs it on every build, and `scripts/gen.py` repeats the checks it depends on.

- No relaxation: no `R_RISCV_RELAX` or `R_RISCV_ALIGN`. The target does not enable relaxation, so every call is `auipc ra` (or `t1` for a tail call) followed by `jalr`, whatever the distance, and code size does not depend on layout.
- Every `auipc` in `.text` carries exactly one relocation, `R_RISCV_CALL_PLT` (a call, completed by the `jalr` right after it, which reads the `auipc`'s register) or `R_RISCV_PCREL_HI20` (an address), with one exception: a call from a function to its own entry, which the assembler resolves itself. Such a call is a fixed offset within the function, so its template is `L.base`, not a callee field.
- Every `R_RISCV_PCREL_LO12_I` / `_S` names the label of its `auipc`, reads the register that `auipc` wrote, and with it computes the `HI20`'s target. One `auipc` may have several `lo12` users, so a data reference is keyed by its `auipc`, with a list of users.
- No other relocation lands in `.text`: branches and `jal` carry none, so each is resolved by the assembler within its function, and the lift's labels (instruction indices) do not depend on layout.
- Every relocation in a data section is an `R_RISCV_64` absolute word equal to its target (vtables, panic locations): the data image the link step checks depends on addresses through these words only.
- No jump table or other computed jump in a function the entry reaches: `gen.py` fails on a call with more than one candidate.

The call site's two constants, the `auipc` value `hi` and the `jalr` offset `lo`, change whenever the distance to the callee changes, even for an unchanged caller, so a template takes each site as a field (`Site`) and its callee as another (`Callee`: index and entry), tied by `Site.WF` and `Callee.WF` (`Rv64mc/Link/Basic.lean`).
