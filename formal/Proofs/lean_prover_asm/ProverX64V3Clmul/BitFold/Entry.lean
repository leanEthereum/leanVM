module

public import ProverX64V3Clmul.BitFold.Head
public import ProverX64V3Clmul.BitFold.NibEval
import Mathlib.Tactic.IntervalCases
public import ProverAsm.Heavy
import Elf.X64.Sym.Cfg.RtPost
public meta import ProverAsm.Heavy
public meta import ProverX64V3Clmul.BitFold.Cuts
public meta import Elf.X64.Sym.WalkCmd

/-!
# `BitFold::new`, x86v3clmul: from the entry to the first `malloc`

- `wEntry`: the entry's walk, five leaves: three at `panic_fmt`'s call (a row of another length),
  the call of `malloc(6216 n_chunks)`, and `capacity_overflow`'s call;
- `rows_of_conds`: the call leaf's conditions say a row is `n_chunks` bytes, one of `chunkCounts`;
- `entry_step`: from the entry, a stop, or `alloc1` with `Pa1`.
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Field.BitFoldNew (code)

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

/-- The heap of the tables' phase: the tables' block (ghost 21), `6216 n_chunks` bytes (ghost 22). -/
def H1 (g : Nat → BitVec 64) (a : BitVec 64) : Prop := InRange (g 21) (tableBytes * (g 22).toNat) a

/-- **After the first `malloc`**: the rows, `n_chunks` (ghost 22), the block (ghost 21) handed out
or a null pointer, the direction flag clear. -/
structure Pa1 [Kraken.Labels] (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  rows : Rows c
  g22 : g 22 = BitVec.ofNat 64 c.nc
  rt : ∃ σ', (g 21 = 0 ∧ RtNow c σ' [] d) ∨ (g 21 ≠ 0 ∧ RtNow c σ' [(g 21, tableBytes * c.nc)] d)
  df : d.df = false

/-- The ghost of `n_chunks` the call's edge gives. -/
def σE : List (Nat × Sym) := [(22, .bin .shr .W64 (.var 3) (.lit 3))]

end

public section

/-! ## The rows -/

theorem low8_merge8 (x y : BitVec 64) : low .W8 (BinOp.apply .merge .W8 x y) = low .W8 y :=
  lo_merge8 x y

theorem rows_of_nc {n : Nat} (h1 : n.toUInt64.toBitVec.cpop.setWidth 32 = 1)
    (h2 : 8 ≤ n ∧ n < 129) : n ∈ chunkCounts := by
  obtain ⟨h8, h129⟩ := h2
  revert h1
  interval_cases n <;> decide

end

public section

variable [Kraken.Labels] {c : Call}

omit [Kraken.Labels] in
/-- A byte of the frame's region by its offset. -/
theorem frame_byte {b a : BitVec 64} {n : Nat} (h : b.toNat ≤ a.toNat) (h2 : a.toNat < b.toNat + n) :
    ∃ i < n, a = b + BitVec.ofNat 64 i := by
  obtain ⟨i, hi, rfl⟩ := addr_of_range h h2
  exact ⟨i, hi, rfl⟩

/-- **The runtime after no new block**: as `RtNow.alloc`, the live blocks unchanged. -/
theorem RtNow.same {σ' σ'' : RtState} {bl : List (BitVec 64 × Nat)}
    {d1 d2 : MachineData} (hrt : RtNow c σ' bl d1) (hk : KeptOff c.σ.own c.m0.dmem d1.dmem)
    (hpost : RtPost c.rt c.S σ' σ'' (fun _ ↦ False) d1 d2) (hlive : σ''.live = σ'.live) :
    RtNow c σ'' bl d2 := by
  have hown : ∀ q, σ''.own q → Heapish c q := fun q hq => by
    rcases hpost.2.2.2.2.1 q hq with h | h | h
    · exact hrt.own q h
    · exact heapish_of_none hk h
    · exact h.elim
  refine ⟨hpost.rtAt, hown, ⟨hpost.2.2.2.2.2.2.1.trans hrt.threads.1, hpost.2.2.2.2.2.2.2.trans hrt.threads.2⟩,
    by rw [hlive, hrt.live], fun b hb => ?_⟩
  obtain ⟨-, h2, h3⟩ := hrt.handed b hb
  have hbl : b ∈ σ''.live := by rw [hlive, hrt.live]; exact List.mem_append_left _ hb
  exact ⟨(hpost.2.2.1.2.2 b hbl).1, h2, fun i hi => ⟨(h3 i hi).1, hpost.2.2.1.1 b hbl i hi, (h3 i hi).2.2⟩⟩

end

public section

variable [Host] {k : Nat} {c : Call}

/-- The regions of a cut over the base regions and the GOT labels: the base ghosts. -/
theorem base_ghosts {A : Cut2} {more : List (Nat × Nat)}
    (hrs : A.rs = baseRs ++ more) (hlab : A.labels = gotLs) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) H A P g st (rtRel c.σ.own)) :
    g 17 = c.base ∧ g 5 = c.out ∧ g 18 = gotAddr "malloc" ∧ g 19 = gotAddr "memset" ∧
      g 20 = gotAddr "memcpy" := by
  have hreg : ∀ r, r < 5 → (A.envAt k g st.data).regions[r]? =
      ([(g 17, 6568), (g 5, 56), (g 18, 8), (g 19, 8), (g 20, 8)] : List _)[r]? := fun r hr => by
    show (A.regions g)[r]? = _
    rw [Cut.regions_get, hrs, List.getElem?_append_left (by simp [baseRs]; omega)]
    rcases r with _ | _ | _ | _ | _ | r <;> rfl
  have hl : ∀ l r, (l, r) ∈ gotLs → (A.envAt k g st.data).base r = (Kraken.Labels.label! l).toBitVec :=
    fun l r h => hA.m.labels l r (by
      simp only [Cut2.S, init, hlab]
      simp only [gotLs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
  refine ⟨hA.fixed.base_eq, hA.fixed.regs .rdi, ?_, ?_, ?_⟩
  · have := hl (gotLabel "malloc") 2 (by simp [gotLs]); rwa [Env.base_eq (hreg 2 (by decide))] at this
  · have := hl (gotLabel "memset") 3 (by simp [gotLs]); rwa [Env.base_eq (hreg 3 (by decide))] at this
  · have := hl (gotLabel "memcpy") 4 (by simp [gotLs]); rwa [Env.base_eq (hreg 4 (by decide))] at this

end

end ProverX64V3Clmul.BitFold
