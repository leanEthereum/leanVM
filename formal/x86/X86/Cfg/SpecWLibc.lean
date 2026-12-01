module

public import X86.Cfg.SpecWX

/-!
# libc's `posix_memalign`, `realloc` and `free`, confined

Each is one step of its contract (`SpecWX.of_ext`). Besides its stack below RSP (`Alloc.Win`), the registry and the
bytes not data memory before the call (a fresh block), `posix_memalign` writes the result's word (`PmWin`), `realloc`
and `free` the old block (`OldWin`; `realloc`'s new block past the old one was not data memory).
-/

namespace X86.Alloc

@[expose] public section

variable [AllocModel] [XHostV]

/-- `posix_memalign`'s window: its stack and the result's word. -/
def PmWin (m : MachineData) (p : BitVec 64) : Prop := Win m p ∨ InRange (reg m .rdi) 8 p

/-- `realloc`'s and `free`'s window: its stack and the old block (empty for null). -/
def OldWin (m : MachineData) (p : BitVec 64) : Prop := Win m p ∨ InRange (reg m .rdi) (oldOf m) p

omit [AllocModel] [XHostV] in
theorem off_eq (a q : BitVec 64) : a + BitVec.ofNat 64 (q - a).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- **`posix_memalign`, confined**: its stack, the result's word, the registry and the fresh block. -/
theorem Libc.posixMemalignWX (h : Libc) :
    SpecWX Reg (Labels.label "posix_memalign") PosixMemalignPre PmWin PmSuccess :=
  SpecWX.of_ext h.posixMemalignC nofun (fun _ _ _ hq => hq.1) fun m d _ hq p hp => by
    replace hq := hq.1
    obtain ⟨-, hF, -, -, hfr⟩ := hq.1.1 hq.2
    refine hfr p fun h => ?_
    rcases h with (h | h) | h | h
    · exact hp (.inl (.inr h))
    · exact hp (.inr (.inr (fresh_none hF h)))
    · exact hp (.inr (.inl h))
    · exact hp (.inl (.inl h))

/-- **`realloc`, confined**: its stack, the old block, the registry, and the new block's bytes past the old block
(not data memory before). -/
theorem Libc.reallocWX (h : Libc) : SpecWX Reg (Labels.label "realloc") ReallocPre OldWin (Success ReallocPost) :=
  SpecWX.of_ext h.reallocC nofun (fun _ _ _ hq => hq.1) fun m d _ hq p hp => by
    replace hq := hq.1
    obtain ⟨-, -, -, -, -, hnew, -, -, -, -, hfr, -⟩ := hq.1.2 hq.2
    refine hfr p fun h => ?_
    rcases h with (h | h) | h | h
    · exact hp (.inl (.inr h))
    · by_cases ho : InRange (reg m .rdi) (oldOf m) p
      · exact hp (.inl (.inr ho))
      · have e := off_eq (reg d .rax) p
        have hn := hnew _ h (by rwa [e])
        rw [e] at hn
        exact hp (.inr (.inr hn))
    · exact hp (.inr (.inl h))
    · exact hp (.inl (.inl h))

/-- **`free`, confined**: its stack, the old block and the registry. -/
theorem Libc.freeWX (h : Libc) : SpecWX Reg (Labels.label "free") FreePre OldWin FreePost :=
  SpecWX.of_ext h.freeC (fun _ => h.freeOk) (fun _ _ _ hq => hq.1) fun m d hpre hq p hp => by
    replace hq := hq.1
    by_cases h0 : reg m .rdi = 0
    · refine (hq.1 h0).2.1 p fun h => ?_
      rcases h with h | h | h
      · exact h
      · exact hp (.inr (.inl h))
      · exact hp (.inl (.inl h))
    · obtain ⟨n, hn⟩ := hpre.2.resolve_left h0
      have ho : oldOf m = n := by unfold oldOf; rw [hn.1]; rfl
      obtain ⟨-, -, -, hfr, -⟩ := hq.2 n hn.1 h0
      refine hfr p fun h => ?_
      rcases h with h | h | h
      · exact hp (.inl (.inr (ho ▸ h)))
      · exact hp (.inr (.inl h))
      · exact hp (.inl (.inl h))

end

end X86.Alloc
