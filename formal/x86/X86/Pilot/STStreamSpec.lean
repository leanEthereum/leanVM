module

public import X86.Pilot.STStreamEnd
public meta import X86.Code.F.Stream_8ace1ff9
public meta import X86.Sym

/-!
# Pilot: `Hints::stream`

The contract (`spec`): `entry` (the pushes, the length tested), `search` (the elements' names compared with the
name, to the hit's return or the miss), `toZ` (the name's copy), `from64` (the capacity test, `grow_one`), `store`.
-/

namespace X86.Pilot.STStream

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Code.F.Stream_8ace1ff9

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The contract of `Hints::stream`**: placed anywhere, given `__rust_alloc`'s (nonnull), `memcpy`'s and
`grow_one`'s (48-byte elements) contracts, the first element whose name is the name gives its entries' address, else
`(name.to_string(), Vec::new())` is pushed and its entries' address returned. -/
theorem spec {k : Nat} (hp : Placed code k) (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hg : Spec (Labels.label growL) (GrowOne.PreNN 8 48) (GrowOne.Post 8 48)) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have miss : ∀ st : MachineState, st.pc = Host.addrOf (k + 38) ∧ N m st.data → Eventually (stepX) (Ret m) st :=
    fun st ⟨hpc, hN⟩ => Eventually.bind (toZ hp hra hmc hpre hpc hN) fun _ ⟨hpc2, _, hZ⟩ =>
      Eventually.bind (from64 hp hg hpre hpc2 hZ) fun _ ⟨hpc3, hS⟩ => store hp hpre hpc3 hS
  refine Eventually.bind (entry hp hpre) fun st h => ?_
  rcases h with hN | ⟨hpc, hH⟩
  · exact miss _ hN
  · exact Eventually.bind (search hp hpre hpc hH) fun _ h' => h'.elim (fun r => .done _ r) (miss _)

end

end X86.Pilot.STStream
