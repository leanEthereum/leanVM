module

public import Elf.X64.Sym.Cfg.At2
public import Elf.X64.Got

/-!
# GOT-indirect calls in a cut proof

`call *sym@GOTPCREL(%rip)` (the prover's `malloc`, `free`, `memcpy`, `memset`, the wrappers' verifiers)
needs no new walk rule: the executor reads the call's target from the slot's memory
(`SState.target`), and when that word is the symbolic value `.label sym` the call leaf is
`Stop.call sym` and `At2.call` takes the callee's `Spec (label! sym)` as for a direct call.

What the cut must say is where the slot is and what it holds. The slot of `sym` is a read-only
label region of 8 bytes at `gotLabel sym` (`sym@GOTPCREL`, `gotAddr sym`), whose known word is
`.label sym`: `gotLabs`, `gotWords`, `gotRo` and the entry cut `Cut2.entryGot`. The loader's
hypothesis is `GotAt m0 n areas syms` (`Bridge.Elf.X64.Spec.Got`): the slots hold the symbols'
addresses and are apart from the stack and from the areas. `entryGot_words` gives from it the bytes
`At2.entry2` asks of the slots' words; across a callee the slot's word is kept by the call rule
like any word of an inherited region (`CallEff.apart`: the callee's footprint is apart from the
slot, `GotAt.unchanged`-style).
-/

namespace NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The label regions of the GOT slots of `syms`: `sym@GOTPCREL`, 8 bytes. -/
def gotLabs (syms : List Label) : List (Label × Nat) := syms.map fun l => (gotLabel l, 8)

/-- The slots' words: slot `j`, region `1 + rest + j`, holds `.label syms[j]`. -/
def gotWords (rest : Nat) (syms : List Label) : List Write :=
  syms.mapIdx fun j l => ⟨1 + rest + j, 0, 8, .label l⟩

/-- The slots' regions: read-only. -/
def gotRo (rest : Nat) (n : Nat) : List Nat := (List.range n).map (1 + rest + ·)

/-- The entry cut of a function that calls through the GOT slots of `syms`: the frame, the regions
`rest`, then the slots (read-only label regions). -/
def Cut2.entryGot (fsz : Nat) (rest : List (Nat × Nat)) (syms : List Label) (ret : Nat := 0) :
    Cut2 :=
  Cut2.entry fsz rest (gotLabs syms) (gotWords rest.length syms) ret
    (gotRo rest.length syms.length)

variable [Host]

/-- The base of label region `j` of an entry cut is its label's address. -/
theorem entry_label_base {fsz : Nat} {rest : List (Nat × Nat)} {labs : List (Label × Nat)}
    {lw : List Write} {ret : Nat} {ro : List Nat} {bd : List (Sym × Nat)} {m0 : MachineData} {k j : Nat}
    (hj : j < labs.length) :
    ((Cut2.entry fsz rest labs lw ret ro bd).envAt k (entryG m0 fsz labs) m0).base
      (1 + rest.length + j) = (Kraken.Labels.label! labs[j].1).toBitVec := by
  show (((Cut2.entry fsz rest labs lw ret ro bd).toCut.regions (entryG m0 fsz labs))[
    1 + rest.length + j]?.map (·.1)).getD 0 = _
  rw [Cut.regions_get]
  simp only [Cut2.entry, Cut.entry]
  rw [show 1 + rest.length + j = rest.length + j + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by omega), show rest.length + j - rest.length = j by omega,
    List.getElem?_mapIdx, List.getElem?_eq_getElem hj]
  simp only [Option.map_some, Option.getD_some]
  show entryG m0 fsz labs (18 + j) = _
  unfold entryG
  rw [dite_eq_left ⟨by omega, by omega⟩]
  simp only [show 18 + j - 18 = j by omega]

/-- **The slots' words at the entry**: from the loader's hypothesis, each slot holds its symbol's
address (the shape of a `GotSlots` hypothesis; `GotAt.byte` gives it from `GotAt`), the bytes `At2.entry2` asks of the words of `Cut2.entryGot`. -/
theorem entryGot_words {fsz : Nat} {rest : List (Nat × Nat)} {syms : List Label} {ret : Nat}
    {m0 : MachineData} {k : Nat}
    (hg : ∀ l ∈ syms, ∀ i < 8,
      m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
        some (byteOf (Kraken.Labels.label! l).toBitVec i)) :
    ∀ w ∈ gotWords rest.length syms, ∀ i < w.n,
      m0.dmem.get? (((Cut2.entryGot fsz rest syms ret).envAt k (entryG m0 fsz (gotLabs syms))
        m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval ((Cut2.entryGot fsz rest syms ret).envAt k
        (entryG m0 fsz (gotLabs syms)) m0)) i) := by
  intro w hw i hi
  simp only [gotWords, List.mem_mapIdx] at hw
  obtain ⟨j, hj, rfl⟩ := hw
  have hj' : j < (gotLabs syms).length := by simpa [gotLabs] using hj
  have hb := entry_label_base (fsz := fsz) (rest := rest) (labs := gotLabs syms)
    (lw := gotWords rest.length syms) (ret := ret)
    (ro := gotRo rest.length syms.length) (bd := []) (m0 := m0) (k := k) hj'
  show m0.dmem.get? (((Cut2.entry fsz rest (gotLabs syms) (gotWords rest.length syms) ret
    (gotRo rest.length syms.length)).envAt k (entryG m0 fsz (gotLabs syms)) m0).base
      (1 + rest.length + j) + BitVec.ofNat 64 (0 + i)) = _
  rw [hb]
  simp only [Nat.zero_add, gotLabs, List.getElem_map]
  exact hg _ (List.getElem_mem hj) i (by simpa using hi)

end

end NativeRustcX64.Sym.Cfg
