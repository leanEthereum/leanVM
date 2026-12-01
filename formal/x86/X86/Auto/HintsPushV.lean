module

public import X86.Auto.HintsVMov
public import X86.Cfg.Rec

/-!
# `Hints::push` as views

`Hints::push(name, entry)` (`Push`): `PreV`: the hints at `RDI` as views (`HintsV`) over the owned cells `own K m`
(the window of `K` bytes plus the allocator's with the return slot, the hints' header, the entry's header) and the
entry's block (`blk`, last), the name read-only; pure facts. `PostV`: the push's effect (`HintsEff`, the block moved
into the hints, the window written), the callee-saved registers and DF. `specV` bridges from the classic contract
(`ADCallees.HPush.Pre`, `STHLv.Post`).

A caller crosses the call by `HintsV.push` with `I` matching `(hOf m, 24)` and the window (`own K m`'s first two).
-/

namespace X86.Auto.HintsPush

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit X86.Auto.V
open X86.Pilot.ADCallees (Strm HintsAt hBlksOf InAny blkR vecV hPush)
open X86.Pilot.ADCallees.HPush (hOf nmOf nlOf eOf nameOf)
open X86.Pilot.MallocKit (W Stk)

@[expose] public section

section
variable [AllocModel]

/-- The entry's block. -/
def blk (m : MachineData) : Rng := (ptrAt m.dmem (eOf m), 16 * capAt m.dmem (eOf m))

/-- The owned cells: the window (with the allocator's and the return slot), the hints' header, the entry's header. -/
def own (K : Nat) (m : MachineData) : List Rng := [(W K m, stack + K + 8), (hOf m, 24), (eOf m, 24)]

/-- **`Hints::push`'s precondition as views**: the hints at `RDI` holding `hs` over the owned cells and the entry's
block, the name read-only; the entry a vector with a block; pure facts. -/
structure PreV (K : Nat) (hs : List Strm) (m : MachineData) : Prop where
  hv : HintsV m.dmem (own K m ++ [blk m]) [(nmOf m, nlOf m)] (hOf m) hs
  sp : stack + K ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  evec : VecAt m.dmem (eOf m) 16
  cap : capAt m.dmem (eOf m) ≠ 0
  fit : nlOf m < 2 ^ 32 ∧ hs.length < 2 ^ 32 ∧ ∀ s ∈ hs, s.2.length < 2 ^ 32

/-- **`Hints::push`'s postcondition as views**: the entry's elements pushed onto stream `name`, the entry's block
moved into the hints, the window written; the callee-saved registers and DF kept. -/
def PostV (K : Nat) (hs : List Strm) (m m' : MachineData) : Prop :=
  HintsEff m.dmem m'.dmem (hOf m) hs (blk m) [(W K m, stack + K)] (hPush hs (nameOf m) (vecV m.dmem (eOf m))) ∧
    (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧ m'.df = m.df

omit [AllocModel] in
theorem blkR_eq {m : MachineData} (h : capAt m.dmem (eOf m) ≠ 0) : blkR m.dmem (eOf m) 16 = blk m := by
  simp only [blkR, blk, blkAt, h, ↓reduceIte, Nat.mul_comm]

/-- **The classic precondition from the views.** -/
theorem preV {K : Nat} {hs : List Strm} {m : MachineData} (h : PreV K hs m) : ADCallees.HPush.Pre K hs m := by
  have hS := h.hv.sep
  have c0 := hS.cell (c := (W K m, stack + K + 8)) (by simp [own])
  have cH := hS.cell (c := (hOf m, 24)) (by simp [own])
  have cE := hS.cell (c := (eOf m, 24)) (by simp [own])
  have cN := hS.cell (c := (nmOf m, nlOf m)) (by simp)
  refine ⟨⟨h.sp, c0.1, c0.2.1, c0.2.2, h.df⟩, h.al, h.hv.hat, ?_, ⟨cH.1, cH.2.1⟩, ⟨cE.1, cE.2.1⟩, ⟨cN.1, cN.2.1⟩,
    h.evec, h.fit⟩
  have s1 : ADCallees.Sep ((own K m ++ [blk m]) ++ (hBlksOf m.dmem (hOf m) hs).filter (fun b => b.2 != 0) ++
      [(nmOf m, nlOf m), (base, size)]) := by
    have := adSep_reg hS.toOwn
    simpa only [hintsCells, List.append_assoc, List.cons_append, List.nil_append] using this
  have s2 := adSep_unfilter s1
  rw [blkR_eq h.cap]
  refine STHPush.sep_perm ?_ s2
  simp only [own, List.cons_append, List.nil_append]
  refine List.perm_iff_count.mpr fun x => ?_
  simp only [List.count_append, List.count_cons, List.count_nil]
  omega

/-- **The views' postcondition from the classic one.** -/
theorem postV {K : Nat} {hs : List Strm} {m m' : MachineData} (hcap : capAt m.dmem (eOf m) ≠ 0)
    (q : STHLv.Post K hs m m') : PostV K hs m m' := by
  obtain ⟨⟨hat, hsep, hnew, hsame, hsv⟩, -, hlv⟩ := q
  refine ⟨⟨hat, (List.pairwise_cons.mp hsep).2, hsame.mono fun a ha => ?_, fun r hr i hi => ?_,
    fun a ha hs => hsv.2.1 a ha hs, fun a hs ha => hlv a hs ha⟩, hsv.1, hsv.2.2⟩
  · rcases ha with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inl ⟨_, List.mem_singleton_self _, h⟩)))
    · exact .inr (.inr (.inr (.inr (.inr h))))
  · rcases hnew r (mem_hintsCells.mp hr).1 i hi with ⟨x, hx, h⟩ | h
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact .inr (.inl (by rw [← blkR_eq hcap]; exact h))
      · exact .inl ⟨x, hx, h⟩
    · exact .inr (.inr h)

/-- **A caller's precondition**: its hints views with the entry's block last among its owned cells, the callee's
owned cells matched into the others (`I`), the name into its read-only cells (`J`). -/
theorem preOf {K : Nat} {hs : List Strm} {m : MachineData} {cs ro : List Rng} {I J : List Nat}
    (hV : HintsV m.dmem (cs ++ [blk m]) ro (hOf m) hs) (hI : I.Nodup) (ho : All2 (WIn cs) I (own K m))
    (hr : All2 (WIn ro) J [(nmOf m, nlOf m)]) (hsp : stack + K ≤ (rspOf m).toNat) (hal : (rspOf m).toNat % 16 = 8)
    (hdf : m.df = false) (hev : VecAt m.dmem (eOf m) 16) (hcap : capAt m.dmem (eOf m) ≠ 0)
    (hfit : nlOf m < 2 ^ 32 ∧ hs.length < 2 ^ 32 ∧ ∀ s ∈ hs, s.2.length < 2 ^ 32) : PreV K hs m := by
  have hlt := All2.idx_lt ho
  refine ⟨hV.sub (I := I ++ [cs.length])
    (List.nodup_append.mpr ⟨hI, List.pairwise_singleton _ _, fun a ha b hb e => ?_⟩)
    (All2.append (All2.wInApp ho) (.cons ⟨blk m, ?_, wi_refl _⟩ .nil)) hr, hsp, hal, hdf, hev, hcap, hfit⟩
  · rw [List.mem_singleton.mp hb] at e
    have := hlt a ha
    omega
  · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl

/-- **A caller across the call**: its hints views without the entry's block, holding the streams pushed; every other
owned cell (outside `I`, which matches the hints' header and the window) and every read-only cell unchanged. -/
theorem postOf {K : Nat} {hs : List Strm} {m m' : MachineData} {cs ro : List Rng} {I : List Nat}
    (hV : HintsV m.dmem (cs ++ [blk m]) ro (hOf m) hs) (hq : PostV K hs m m')
    (hF : All2 (WIn cs) I [(hOf m, 24), (W K m, stack + K)]) :
    HintsV m'.dmem cs ro (hOf m) (hPush hs (nameOf m) (vecV m.dmem (eOf m))) ∧
      (∀ i c, cs[i]? = some c → i ∉ I → SameOn m.dmem m'.dmem c) ∧ ∀ c ∈ ro, SameOn m.dmem m'.dmem c :=
  hV.push hq.1 hF

/-- **The call's effect for `At2H.callOJ`**: the hints' header, their cells and the entry's block among the outer
ranges `J`; the window `stack + K` bytes below the call's RSP. -/
theorem effJ {K : Nat} {hs : List Strm} {m m' : MachineData} {J : List (BitVec 64 × Nat)} (hq : PostV K hs m m')
    (hH : ∀ a, In (hOf m, 24) a → InOuter J a) (hI : ∀ a, InHints m.dmem (hOf m) hs a → InOuter J a)
    (hB : ∀ a, In (blk m) a → InOuter J a) :
    SameOutside m.dmem m'.dmem (fun a => InRange (rspOf m - BitVec.ofNat 64 (stack + K)) (stack + K) a ∨
      InRange base size a ∨ m.dmem.get? a = none ∨ InOuter J a) ∧
    (∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) ∧
    (∀ q, ¬InOuter J q → (m.dmem.get? q).isSome → (m'.dmem.get? q).isSome) ∧ m'.df = m.df :=
  let h := hq.1.mov.outer hH hI hB
  ⟨h.1, hq.2.1, h.2, hq.2.2⟩

/-- **The contract as views**, from the classic one with liveness. -/
theorem specV [XHostV] {e : Int64} {K : Nat} {hs : List Strm}
    (h : Spec e (ADCallees.HPush.Pre K hs) (STHLv.Post K hs)) : Spec e (PreV K hs) (PostV K hs) :=
  (h.pre fun _ hp => preV hp).post fun _ _ hp q => postV hp.cap q

end

end

end X86.Auto.HintsPush
