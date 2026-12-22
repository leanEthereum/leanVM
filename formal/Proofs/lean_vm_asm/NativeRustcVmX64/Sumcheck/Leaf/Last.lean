module

public import NativeRustcVmX64.Sumcheck.Leaf.Pad

/-!
# `keccak256_words::<query_openings's closure>` on x86-64: the last block

From `b28` (`At28`: the whole blocks permuted, the row's end and start, the output and the bytes'
count in registers): `b28` finds the row whole, `b31` starts the last block's lane loop
(`loopB`), `b29` pads (its padding word `1` into lane `8 W % 136 / 8`, `PAD_LAST` into lane 16)
and permutes (`fin29`), and `b30` stores the first four lanes at the output and returns
(`fin30`): `hashWords` of the leaf.
-/

namespace NativeRustcVmX64.Sumcheck.Leaf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Keccak256WordsOfQueryOpenings
open NativeRustcVmX64.Transcript NativeRustcVm.Transcript NativeVm.Model LeanVM.Semantics
open NativeRustcVm.Keccak (wordBlocks padLane finalState)
open NativeRustcVmX64.Sumcheck.RowsLeaf (ult_ofNat beq_ofNat add_ofNat mul_ofNat)
open NativeRustcVmX64.Sumcheck.InsD (add64 mul64 keep_reg)

@[expose] public section

variable [Kraken.Labels]

/-- **At `b28`**: the whole blocks permuted. -/
structure At28 (rows : RowsW) (m0 : MachineData) (P : BitVec 64) (d : MachineData) : Prop where
  cm : Cm m0 8 d
  nb : NativeRustcVm.WordAt d.dmem (off (fb m0) 16) (nbk rows).toUInt64
  ln : LanesAt d.dmem (fb m0) (Keccak.lane (wordBlocks (wv rows (kk m0)) (nbk rows)))
  r8 : reg d .r8 = BitVec.ofNat 64 (8 * rows.row)
  rdx : reg d .rdx = BitVec.ofNat 64 (stop rows (kk m0))
  rdi : reg d .rdi = BitVec.ofNat 64 (start rows (kk m0))
  r9 : reg d .r9 = P
  r12 : reg d .r12 = reg m0 .rdi
  r14 : reg d .r14 = BitVec.ofNat 64 (8 * wid rows)
  r15 : reg d .r15 = BitVec.ofNat 64 (wid rows)
  rbx : reg d .rbx = BitVec.ofNat 64 rows.zeros

/-- The postcondition, reached. -/
abbrev Goal (rows : RowsW) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Keccak256WordsLeafPost rows m0 st.data

end

public section

variable {a : NativeRustcVm.Region} {rows : RowsW} {m0 : MachineData} {P : BitVec 64}

theorem Geo.stk_in [Kraken.Labels] (g : Geo a rows m0 P) {q : BitVec 64}
    (h : NativeRustcVm.InRange (fb m0) 336 q) : Stk m0 q := by
  have h1 := g.fb_toNat
  have h2 := g.sb_toNat
  have := g.rsp
  have hnw := g.fnw
  rw [inRange_iff' (by unfold NativeRustcVm.NoWrap at hnw ⊢; omega)] at h
  show NativeRustcVm.InRange _ _ _
  rw [inRange_iff' (by unfold NativeRustcVm.NoWrap; omega)]
  omega

variable [Host] {c0 : Nat}

/-! ## The last block's lane loop -/

/-- **The last block's lane loop** from `b35`, to `b29`. -/
theorem loopB (hp : Placed code c0) (g : Geo a rows m0 P) :
    ∀ (c : Nat) {st : MachineState}, st.pc = Host.addrOf (c0 + b35Offset) → c < 17 →
      LB rows m0 P c st.data →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (c0 + b29Offset) ∧
        LB rows m0 P 17 st'.data) st := by
  intro c st hpc hc h
  refine Sym.loop (fun n st ↦ st.pc = Host.addrOf (c0 + b35Offset) ∧
    ∃ c, 17 - c = n ∧ c < 17 ∧ LB rows m0 P c st.data) (fun n st ⟨hpc, c, hcn, hc, h⟩ ↦ ?_)
    ⟨hpc, c, rfl, hc, h⟩
  refine Eventually.mono (stepB hp g hpc h hc) fun st' ⟨hpc', h'⟩ ↦ ?_
  by_cases he : c + 1 = 17
  · simp only [he, ↓reduceIte] at hpc'
    exact Or.inl ⟨hpc', he ▸ h'⟩
  · simp only [he, ↓reduceIte] at hpc'
    exact Or.inr ⟨17 - (c + 1), by omega, hpc', c + 1, rfl, by omega, h'⟩

end

end NativeRustcVmX64.Sumcheck.Leaf
