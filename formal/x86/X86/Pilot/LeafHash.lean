module

public import X86.Pilot.LeafHashTurn

/-!
# Pilot: `<stable_pcs::merkle::LeafHasher>::hash`

The contract (`LeafHashDefs`): digest `i` is Keccak-256 from `self.state` over leaf `i`'s image, `image - row_bytes`
zeros then row `i` (`leafH`). The entry and `vec![0u8; n * image]` (`allocStep`), the checks and the divisions
(`divStep`), the copy loop (`turn`), `hash_many_from_state_uninit` (`hmStep`, its precondition from
`HashManyCall.Desc`), the exit through `free` (`exitStep`).
-/

namespace X86.Pilot.LeafHash

open X86.Sym X86.Alloc X86.AllocModel X86.Code.F.Hash_d0f4fd82

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **The copy loop**: from row `i`, every row copied and `hash_many` back. -/
theorem loop {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hhm : Spec (Labels.label hmL) HashMany.Pre HashMany.Post) {m : MachineData} (hpre : Pre m) {p : BitVec 64}
    {i : Nat} (st : MachineState) (hL : AtL k m p i st) : Eventually (stepX) (AtX k m p) st :=
  Sym.loop (Q := AtX k m p) (fun j st => ∃ i, j = (nOf m).toNat - i ∧ AtL k m p i st)
    (fun _ st ⟨i, hj, hL⟩ => Eventually.mono (turn hp hmc hhm hpre st hL) fun st' h =>
      h.elim (fun hL' => .inr ⟨(nOf m).toNat - (i + 1), by have := hL.lt; omega, i + 1, rfl, hL'⟩) .inl)
    ⟨i, rfl, hL⟩

/-- **The contract**: placed anywhere, `LeafHasher::hash` writes digest `i`, Keccak-256 from `self.state` over leaf
`i`'s image, for every leaf. -/
theorem spec {k : Nat} (hp : Placed code k) (hfe : Spec (Labels.label feL) FromElemU8.Pre FromElemU8.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hhm : Spec (Labels.label hmL) HashMany.Pre HashMany.Post)
    (hfree : Spec (Labels.label "free") FreePre FreePost) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (allocStep hp hfe hpre) fun st1 ⟨p, hV⟩ => ?_
  refine Eventually.bind (divStep hp hhm hpre st1 hV) fun st2 h2 => ?_
  have hX : Eventually (stepX) (AtX k m p) st2 :=
    h2.elim (fun hL => loop hp hmc hhm hpre st2 hL) fun hX => .done _ hX
  exact Eventually.bind hX fun st3 h3 => exitStep hp hfree hpre st3 h3

end

end

end X86.Pilot.LeafHash
