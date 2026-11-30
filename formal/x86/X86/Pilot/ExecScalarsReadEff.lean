module

public import X86.Pilot.ExecScalarsReadApart

/-!
# `cpu::execute::execute_scalars`: `Mem::read`'s effect from `PostD`

`post_of`: the proved contract's `ReadOwn.PostD` gives `ReadPost`. The word from `at`'s memory is the model's cell's;
`MemEff`'s fields: `dec`, `memInv`, the frame (`same`: `Post`'s, its bytes in `self`, the `Mem`'s blocks, the window,
bytes not data memory, the registry), the blocks after old bytes or fresh (`new`), `live_of`, `kept_of`.
-/

namespace X86.Pilot.ExecScalarsRead

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemCall
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCongr

@[expose] public section

/-- The read's word is the cell's. -/
theorem read_w (mw : MemW) (c : Nat) : (mw.read c).1 = (mw.cell c).w := by
  unfold MemW.read MemW.ensure
  dsimp only
  split <;> rfl

variable [AllocModel] {m m' : MachineData} {d d0 : DataMem}

/-- `Mem::read`'s stack is in the loop's callee window. -/
theorem win_of {m : MachineData} (hs : Stk (cStk - 8) m) {q : BitVec 64} (h : InRange (W 376 m) (stack + 376) q) :
    Win m q := by
  have hc : cStk = 4096 := rfl
  obtain ⟨hW, -⟩ := hs.nat
  have hsp := hs.sp
  have w0 := hs.wNw
  unfold NoWrap at w0
  have hW' : (W 376 m).toNat = (rspOf m).toNat - (stack + 376) := toNat_below (by omega_only [hsp, hc])
  have hr := (rspOf m).isLt
  unfold Win
  rw [X86.Sym.inRange_iff (by omega_only [hW', hsp, hc, hr])] at h
  rw [X86.Sym.inRange_iff (by omega_only [w0, hc])]
  omega_only [h, hW, hW', hsp, hc]

omit [AllocModel] in
/-- A byte of a page or the array after was the `Mem`'s or not data memory. -/
theorem pa_new {D : DataMem} {M q : BitVec 64} (hpa : PA D M q) : InMem D M q ∨ D.get? q = none := by
  rcases hpa with ⟨j, hj, h⟩ | h | h
  · exact .inl ⟨_, List.mem_of_getElem? (mb_pg hj), h⟩
  · exact .inl ⟨_, List.mem_of_getElem? (mb_arr _ _), h⟩
  · exact .inr h

/-- Not data memory after `at`: the old array's, or not data memory at the entry. -/
theorem fresh_d {D D' : DataMem} {M q : BitVec 64} (hg : Grown D D' M) (h : D'.get? q = none) :
    InArr D M q ∨ D.get? q = none := by
  by_cases ha : InArr D M q
  · exact .inl ha
  · right
    rcases hq : D.get? q with _ | x
    · rfl
    · have := hg.kept q ha (by rw [hq]; rfl)
      rw [h] at this
      exact absurd this (by decide)

namespace Cx

variable (hc : Cx m m' d d0)
include hc

/-- **The frame.** -/
theorem same : SameOutside m.dmem m'.dmem fun q => InRange (reg m .rdi) 144 q ∨ InMem m.dmem (reg m .rdi) q ∨
    Win m q ∨ m.dmem.get? q = none ∨ InRange base size q := by
  have hN := hc.pre.1.hNw
  refine hc.fr0.mono fun q hq => ?_
  rcases hq with h | h | h | h | h | h | h
  · exact .inl (h.mono (by decide))
  · exact .inl (h.widen (by decide) hN (by decide))
  · have h' : InRange (cellAddr d0 (reg m .rdi) (ReadOwn.cOf m) + BitVec.ofNat 64 0) 21 q := by
      rw [BitVec.add_zero]
      exact h
    rcases pa_new (pa_of_pg hc.g0 (cell_pg hc.g0.pages hc.lt0 (by decide) h')) with h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inl h)))
  · rcases h with h | h
    · exact .inr (.inl ⟨_, List.mem_of_getElem? (mb_arr _ _), h⟩)
    · exact .inr (.inl ⟨_, List.mem_of_getElem? (mb_rd _ _), h⟩)
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))
  · exact .inr (.inr (.inl (win_of hc.pre.1.stk h)))

/-- **The blocks after**: bytes of the `Mem`'s blocks or not data memory at the entry. -/
theorem new : ∀ b ∈ memBlocks m'.dmem (reg m .rdi), ∀ i < b.2, InMem m.dmem (reg m .rdi) (b.1 + BitVec.ofNat 64 i) ∨
    m.dmem.get? (b.1 + BitVec.ofNat 64 i) = none := by
  have hI := hc.inv
  rw [hc.mb_eq]
  intro b hb i hi
  unfold mbs at hb
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    exact pa_new (pa_pg hc.gr (List.mem_range.mp hj) hi)
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | hb
    · exact pa_new (pa_arr hc.gr hi)
    · exact .inl (inMem_of hI (List.mem_of_getElem? (mb_lk _ _)) hi)
    · exact .inl (inMem_of hI (List.mem_of_getElem? (mb_ch _ _)) hi)
    · exact .inl (inMem_of hI (List.mem_of_getElem? (mb_ed _ _)) hi)
    · have hin : ReadOwn.InRd m'.dmem (ReadOwn.RV m)
          ((vblk m'.dmem (at' (reg m .rdi) 104) 4).1 + BitVec.ofNat 64 i) :=
        inRange_add (vblk_own hc.unread (by omega)).2.1 hi
      rcases hc.rd' hin with h | h
      · exact .inl ⟨_, List.mem_of_getElem? (mb_rd _ _), h⟩
      · rcases fresh_d hc.gr h with h | h
        · exact .inl ⟨_, List.mem_of_getElem? (mb_arr _ _), h⟩
        · exact .inr h
    · cases hb

end Cx

/-- **`Mem::read`'s effect in the model's terms**, from the proved contract's postcondition. -/
theorem post_of (h : ReadPre m) (hq : ReadOwn.PostD m m') : ReadPost m m' := by
  obtain ⟨d, d0, hc⟩ := cx_of h hq
  have hx : (memOf m.dmem (reg m .rdi)).cell (reg m .rsi).toNat =
      cellOf d (cellAddr d (reg m .rdi) (reg m .rsi).toNat) := by
    rw [← hc.cell_dm]
    simp only [hc.lt, ↓reduceIte]
  have hca : ReadOwn.cellOf m d = cellAddr d (reg m .rdi) (reg m .rsi).toNat := by
    unfold ReadOwn.cellOf ReadOwn.MOf
    rw [hc.c_eq]
  dsimp only [ReadPost]
  rw [read_w, hx]
  refine ⟨?_, ?_, ⟨hc.dec, hc.memInv, hc.same, hc.new, live_of hq, kept_of hq⟩, regs_of hq⟩
  · rw [hc.x.rax, hca]
    rfl
  · rw [hc.x.rdx, hca]
    rfl

end

end X86.Pilot.ExecScalarsRead
