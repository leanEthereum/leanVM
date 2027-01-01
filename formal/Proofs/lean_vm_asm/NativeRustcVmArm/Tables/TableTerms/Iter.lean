module

public import NativeRustcVmArm.Tables.TableTerms.Blocks
public import NativeRustcVmArm.Tables.TableTerms.Regions

/-!
# `table_terms`: the iteration over table `i`, what it keeps

After table `i`'s evaluations `xs` were read (the `TState` then at `s'`): the frame, the frame's
argument words, the registers walking the tables, the width, the running sum, the `TState`, the
evaluations' `Buf` at entry `i`'s byte `728`, the finished entries (`It`). `keep_mem`, `It.step`:
across a block or a call that changes only the stack and entry `i`'s first `728` bytes.
`wok_frame`: a block whose writes are all in the frame; `written_stack`: they are in the stack.
-/

namespace NativeRustcVmArm.Tables.TableTerms

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Layout
open NativeRustcVm (wordOf ewsOf BufEWAt)
open NativeRustcVm.Tables.TableTerms

@[expose] public section

/-- **During table `i`**, its evaluations `xs` read, the `TState` at `s'`, the entries before it
`o`, the running sum `f`: the frame, its argument words, the loop's registers, the width (X28),
the running sum (X19, X24, X29). -/
structure It [Labels] (a : NativeRustcVm.Region) (m0 : MachineData) (i : Nat) (f : EW)
    (o : Array (Array EW × Array EW)) (xs : Array EW) (s' : TState) (m : MachineData) : Prop where
  fr : Fr m0 272 N slots [] (outs m0) m
  cw : FW m0 m (cws m0)
  x26 : rg m .X26 = BitVec.ofNat 64 (8 + 32 * i)
  x20 : rg m .X20 = wp m0 + BitVec.ofNat 64 (24 * i)
  x21 : rg m .X21 = rg m0 .X6 + BitVec.ofNat 64 (lit% (3 * formBufBytes) * i)
  x22 : rg m .X22 = rg m0 .X5 + BitVec.ofNat 64 (8 * i)
  x27 : rg m .X27 = evi m0 i
  x28 : m.regs.X28.toNat = (tb i).width
  x19 : m.regs.X19 = f.c0
  x24 : m.regs.X24 = f.c1
  x29 : m.regs.X29 = f.c2
  ts : TStateAt m.dmem m0.regs.X1.toBitVec a s'
  vals : BufEWAt m.dmem (evi m0 i + BitVec.ofNat 64 728) lit% widthCap xs.toList
  evs : ∀ j (h : j < o.size), TableEvalAt m.dmem (evi m0 j) o[j]
  osz : o.size = i

end

public section

/-- A block's writes, all in the frame. -/
theorem wok_frame {S : SState} {szs : List Nat} {outR : List Bool}
    (hL : outR.all (· == false) = true) (h : wok S szs outR = true) :
    ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 272 := by
  intro w hw
  have := List.all_eq_true.mp h w hw
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  rcases this with ⟨⟨hr, hle⟩, -⟩ | ⟨-, ho⟩
  · exact ⟨hr, hle⟩
  · exfalso
    rw [List.getD_eq_getElem?_getD] at ho
    cases hv : outR[w.r]? with
    | none => rw [hv] at ho; cases ho
    | some v =>
      rw [hv] at ho
      have := List.all_eq_true.mp hL v (List.mem_of_getElem? hv)
      simp only [Option.getD_some] at ho
      rw [ho] at this
      cases this

/-- Writes in the frame are in the stack. -/
theorem written_stack {m0 m : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}
    (hN : N ≤ m0.regs.SP.toNat) (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 272) {q : BitVec 64}
    (hq : Written (Env.ofMachine m ((base m0 272, 272) :: rs)) S q) :
    InRange (stackBelow m0 N) N q :=
  Bus.frame_inRange hN (by rw [N_eq]; omega)
    (Bus.Written.inRange (r := 0) rfl (base_noWrap (by rw [N_eq] at hN; omega)) hw hq)

theorem cs_saved : ∀ r ∈ cs, calleeSaved r = true := by decide

/-- The frame's words depend on the memory only. -/
theorem FW.of_dmem {m0 m m' : MachineData} {L : List (Nat × BitVec 64)} (hd : m'.dmem = m.dmem)
    (h : FW m0 m L) : FW m0 m' L := fun p hp ↦ by rw [← h p hp]; unfold fw; rw [hd]

theorem cws_offs (m0 : MachineData) : (cws m0).map Prod.fst = [16, 24, 32, 40, 48] := rfl

theorem cws_mem {m0 : MachineData} {p : Nat × BitVec 64} (hp : p ∈ cws m0) :
    p.1 ∈ [16, 24, 32, 40, 48] := by
  rw [← cws_offs m0]; exact List.mem_map_of_mem hp

theorem cws_lt {m0 : MachineData} {p : Nat × BitVec 64} (hp : p ∈ cws m0) : p.1 + 8 ≤ 56 := by
  have := cws_mem hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  omega

theorem lr_cs : ∀ r ∈ lr, r ∈ cs := by simp [lr, cs]

section
variable [Labels] {a : NativeRustcVm.Region} {s : TState} {heights : Array Nat} {forms : Array (Array FormW)}
  {m0 : MachineData}

theorem e728_in (h : TableTermsPre a s heights forms m0) {i : Nat} (hi : i < 6) {q : BitVec 64}
    (hq : InRange (evi m0 i) 728 q) : InRange (evi m0 i) lit% tableEvalBytes q :=
  NativeRustcVm.InRange.mono hq (NativeRustcVm.NoWrap.mono (evi_noWrap h hi) (by omega))
    (evi_noWrap h hi) le_rfl (by omega)

/-- A byte from entry `i`'s byte `728` is not one of its first `728`. -/
theorem not_e728 (h : TableTermsPre a s heights forms m0) {i j : Nat} (hi : i < 6) (hj : j < 4592) :
    ¬InRange (evi m0 i) 728 (evi m0 i + BitVec.ofNat 64 728 + BitVec.ofNat 64 j) := by
  rw [NativeRustcVm.addr_add_add]
  have := NativeRustcVm.not_inRange_sub (a := evi m0 i) (o := 0) (m := 728) (evi_noWrap h hi)
    (by omega) (show 728 + j < lit% tableEvalBytes by omega) (.inr (by omega))
  rwa [NativeRustcVm.addr_add_zero] at this

/-- **The memory of table `i`** across a change of the stack and entry `i`'s first `728` bytes:
the `TState`, the evaluations' `Buf` and the finished entries. -/
theorem keep_mem (h : TableTermsPre a s heights forms m0) {i : Nat} (hi : i < 6)
    {o : Array (Array EW × Array EW)} {xs : Array EW} {s' : TState} {d d' : Mem 64}
    (hk : Kept d d') {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ q, W q → InRange (stackBelow m0 N) N q ∨ InRange (evi m0 i) 728 q)
    (ts : TStateAt d m0.regs.X1.toBitVec a s')
    (vals : BufEWAt d (evi m0 i + BitVec.ofNat 64 728) lit% widthCap xs.toList)
    (evs : ∀ j (h : j < o.size), TableEvalAt d (evi m0 j) o[j]) (osz : o.size = i) :
    TStateAt d' m0.regs.X1.toBitVec a s' ∧
      BufEWAt d' (evi m0 i + BitVec.ofNat 64 728) lit% widthCap xs.toList ∧
      ∀ j (h : j < o.size), TableEvalAt d' (evi m0 j) o[j] := by
  have hch : ∀ q, W q → Ch m0 i q := fun q hq ↦
    (hW q hq).elim .inl fun h' ↦ .inr (.inl (e728_in h hi h'))
  refine ⟨ts_keep h hi hk hs hch ts, ?_, fun j hj ↦ ?_⟩
  · refine BufEWAt.of_same vals (n := 4592) (Same.of_sameOutside hs fun j hj hq ↦ ?_) (by omega)
    rcases hW _ hq with hq | hq
    · have hin : InRange (evi m0 i) lit% tableEvalBytes (evi m0 i + BitVec.ofNat 64 728 + BitVec.ofNat 64 j) := by
        rw [NativeRustcVm.addr_add_add]
        exact NativeRustcVm.inRange_add (by omega) (by norm_num)
      exact NativeRustcVm.Apart.not_inRange (evi_out h hi).2.2.2.2.1 (evi_noWrap h hi)
        (Bus.stack_noWrap (Pre.stack h)) hin hq
    · exact not_e728 h hi hj hq
  · exact ev_keep h hi (by rw [← osz]; exact hj) hs (fun q hq ↦ .inl (hch q hq)) (evs j hj)

/-- **Across a change** of the stack and entry `i`'s first `728` bytes. -/
theorem It.step (h : TableTermsPre a s heights forms m0) {i : Nat} (hi : i < 6)
    {f : EW} {o : Array (Array EW × Array EW)} {xs : Array EW} {s' : TState} {m m' : MachineData}
    (H : It a m0 i f o xs s' m) (hfr : Fr m0 272 N slots [] (outs m0) m')
    (hk : Kept m.dmem m'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside m.dmem m'.dmem W)
    (hW : ∀ q, W q → InRange (stackBelow m0 N) N q ∨ InRange (evi m0 i) 728 q)
    (cw : FW m0 m' (cws m0)) (r : ∀ x ∈ lr, m'.regs.getXReg x = m.regs.getXReg x) :
    It a m0 i f o xs s' m' := by
  obtain ⟨ts, vals, evs⟩ := keep_mem h hi hk hs hW H.ts H.vals H.evs H.osz
  have g : ∀ {x : XReg}, x ∈ lr → rg m' x = rg m x := fun hx ↦ by unfold rg; rw [r _ hx]
  have g' : ∀ {x : XReg}, x ∈ lr → m'.regs.getXReg x = m.regs.getXReg x := fun hx ↦ r _ hx
  exact ⟨hfr, cw, (g (by simp [lr])).trans H.x26, (g (by simp [lr])).trans H.x20,
    (g (by simp [lr])).trans H.x21, (g (by simp [lr])).trans H.x22, (g (by simp [lr])).trans H.x27,
    (congrArg UInt64.toNat (g' (x := .X28) (by simp [lr]))).trans H.x28,
    (g' (x := .X19) (by simp [lr])).trans H.x19, (g' (x := .X24) (by simp [lr])).trans H.x24,
    (g' (x := .X29) (by simp [lr])).trans H.x29, ts, vals, evs, H.osz⟩

end

end

end NativeRustcVmArm.Tables.TableTerms
