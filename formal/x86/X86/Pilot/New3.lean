module

public import X86.Pilot.New3Entry

/-!
# Pilot: `BitFold::new`

`BitFold::new(weights)` (`crates/stable_prover/primitives/src/bit_fold.rs`): the entry (`entry`), then per chunk the
table zeroed (`setCall`, `setBack`), its 255 entries (`turn`), its copy to the block (`cpyCall`, `cpyBack`); the
contract `spec` (`New3Defs.Pre`, `Post`), from `malloc`'s, `memset`'s and `memcpy`'s.
-/

namespace X86.Pilot.New3

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.New_3

@[expose] public section

section
variable [AllocModel] [Host]

/-- **A chunk**: from the head at chunk `t` to the head at `t + 1`, or the return. -/
theorem chunk {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {m : MachineData} (hpre : Pre m) {t : Nat}
    {p : BitVec 64} {st : MachineState} (hH : Hd k m t p st) :
    Eventually (step1 Host.exe) (fun s => Hd k m (t + 1) p s ∨ Ret m s) st :=
  Eventually.bind (setCall hp hms hpre hH) fun s1 h1 => Eventually.bind (setBack hp hpre h1) fun s2 h2 =>
    Eventually.bind (Sym.loop (Q := AtCpy k m t p) (fun n s => ∃ v, n = 256 - v ∧ In k m t p v s)
      (fun _ s ⟨v, hn, hI⟩ => Eventually.mono (turn hp hpre hI) fun s' h => by
        rcases h with h | h
        · exact .inr ⟨256 - (v + 1), by have := hI.v255; omega, v + 1, rfl, h⟩
        · exact .inl h) ⟨1, rfl, h2⟩) fun s3 h3 =>
      Eventually.bind (cpyCall hpre hmc h3) fun s4 h4 => cpyBack hp hpre h4

/-- **The contract**: placed anywhere, `BitFold::new(weights)` writes `out` the vector of `n / 8` tables, table `t`'s
entry `v` the Rust's subset XOR of chunk `t`'s weights over the set bits of `v` (`tbl`). -/
theorem spec {k : Nat} (hp : Placed code k)
    (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost))
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hmal hpre) fun st h => ?_
  rcases h with hR | ⟨p, hH⟩
  · exact .done _ hR
  · exact Sym.loop (Q := Ret m) (fun n s => ∃ t, n = cOf m - t ∧ Hd k m t p s)
      (fun _ s ⟨t, hn, hH⟩ => Eventually.mono (chunk hp hms hmc hpre hH) fun s' h => by
        rcases h with h | h
        · exact .inr ⟨cOf m - (t + 1), by have := hH.core.lt; omega, t + 1, rfl, h⟩
        · exact .inl h) ⟨0, rfl, hH⟩

end

end

end X86.Pilot.New3
