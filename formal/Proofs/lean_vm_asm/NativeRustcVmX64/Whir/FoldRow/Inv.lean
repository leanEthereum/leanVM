module

public import NativeRustcVmX64.Whir.FoldRow.Exec
public import NativeRustcVm.Whir.MathFold
public import NativeRustcVmX64.Arrays.Common
public meta import NativeRustcVmX64.Whir.FoldRow.Exec

namespace NativeRustcVmX64.Whir.FoldRow

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVm (Region WordAt EWAt ewOf)
open NativeRustcVmX64.Arrays (load_word)
open NativeRustcVmX64.Field (frameEnv)

@[expose] public section

abbrev fb (m : MachineData) := stackBelow m frameBytes
abbrev o (m : MachineData) := reg m .rdi
abbrev a (m : MachineData) := reg m .rsi
abbrev n (m : MachineData) := (reg m .rdx).toNat
abbrev p (m : MachineData) := reg m .rcx
abbrev rn (m : MachineData) := (reg m .r8).toNat
abbrev alphas (m : MachineData) := slice m (p m) (reg m .r8)
abbrev lane (m : MachineData) (i : Nat) := a m + BitVec.ofNat 64 (24 * i)
abbrev challenge (m : MachineData) (r : Nat) := p m + BitVec.ofNat 64 (24 * r)
abbrev count (m : MachineData) (r : Nat) := n m >>> r
abbrev initial (m : MachineData) (i : Nat) := ewOf m.dmem (lane m i)
abbrev lanes (m : MachineData) (r : Nat) := foldMem (alphas m) (n m) (initial m) r
abbrev alpha (m : MachineData) (r : Nat) := (alphas m).getD r default

def LanesAt (m : MachineData) (d : DataMem) (f : Nat → EW) : Prop :=
  ∀ i < laneCap, EWAt d (lane m i) (f i)

abbrev outs (m : MachineData) : List Region := [⟨o m, 24⟩, ⟨a m, lanesBytes⟩]
abbrev Fr (m st : MachineData) := Frame m frameBytes foldRowStack slots (outs m) st
abbrev Local (m st : MachineData) (i : Nat) (w : BitVec 64) :=
  WordAt st.dmem (fb m + BitVec.ofNat 64 i) (.ofBitVec w)

structure Inputs (m : MachineData) : Prop where
  stk : StackOk m foldRowStack
  out : WhirIn m (o m) 24 foldRowStack
  vec : WhirIn m (a m) lanesBytes foldRowStack
  point : WhirIn m (p m) (24 * rn m) foldRowStack
  vp : Apart (a m) lanesBytes (p m) (24 * rn m)
  ov : Apart (o m) 24 (a m) lanesBytes
  op : Apart (o m) 24 (p m) (24 * rn m)
  rounds : rn m ≤ roundCap
  active : n m ≤ laneCap

theorem inputs {m : MachineData} (h : FoldRowPre m) : Inputs m := by
  obtain ⟨s, o, v, p, vp, ov, op, hr, hn⟩ := h
  exact ⟨s, o, v, p, vp, ov, op, hr, hn⟩

structure Body (m st : MachineData) : Prop where
  fr : Fr m st
  out : Local m st 8 (o m)
  vec : Local m st 16 (a m)

structure RBase (m st : MachineData) : Prop extends Body m st where
  last : Local m st 24 (challenge m (rn m))
  vecReg : reg st .r14 = a m

structure RInv (m : MachineData) (r : Nat) (st : MachineData) : Prop extends RBase m st where
  hr : r < rn m
  cursor : reg st .r9 = challenge m r
  active : reg st .rdx = BitVec.ofNat 64 (count m r)
  vecAt : LanesAt m st.dmem (lanes m r)

structure TRegs (m : MachineData) (r i : Nat) (st : MachineData) : Prop extends RBase m st where
  hr : r < rn m
  hi : i < count m (r + 1)
  cursor : reg st .r9 = challenge m r
  active : reg st .rdx = BitVec.ofNat 64 (count m (r + 1))
  index : reg st .r13 = BitVec.ofNat 64 i
  laneOff : reg st .rbx = BitVec.ofNat 64 (16 + 24 * i)
  savedCursor : Local m st 32 (challenge m r)
  savedActive : Local m st 40 (BitVec.ofNat 64 (count m (r + 1)))

structure TInv (m : MachineData) (r i : Nat) (st : MachineData) : Prop extends TRegs m r i st where
  vecAt : LanesAt m st.dmem (foldPart (alpha m r) i (lanes m r))

structure Done (m st : MachineData) : Prop extends Body m st where
  active : reg st .rdx = BitVec.ofNat 64 (count m (rn m))
  vecAt : LanesAt m st.dmem (lanes m (rn m))

end

public section

theorem frame_le : frameBytes ≤ foldRowStack := by native_decide
theorem callee_le : frameBytes + ewMulStack ≤ foldRowStack := le_rfl

theorem Inputs.outputs {m : MachineData} (h : Inputs m) :
    ∀ x ∈ outs m, OffStack m x.addr x.size foldRowStack ∧ NoWrap x.addr x.size := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨h.out.2, h.out.1.2⟩
  · exact ⟨h.vec.2, h.vec.1.2⟩

theorem alpha_at {m : MachineData} {r : Nat} (hr : r < rn m) :
    alpha m r = ewOf m.dmem (challenge m r) := by
  simp [slice, NativeRustcVm.ewsOf, hr]

theorem Local.load {m st : MachineData} {i : Nat} {w : BitVec 64}
    (h : Local m st i w) {rs : List (BitVec 64 × Nat)} {x : Nat → BitVec 64} {ret : BitVec 64} :
    (Env.ofMachine st ((fb m, 152) :: rs) x ret).load 0 i 8 = w := by
  rw [load_word (show WordAt st.dmem ((fb m) + BitVec.ofNat 64 i) (.ofBitVec w) from h),
    UInt64.toBitVec_ofBitVec]

theorem count_le {m : MachineData} (h : Inputs m) (r : Nat) : count m r ≤ 64 :=
  (Nat.shiftRight_le _ _).trans h.active

theorem half_le {m : MachineData} (h : Inputs m) (r : Nat) : count m (r + 1) ≤ 32 := by
  change n m >>> (r + 1) ≤ 32
  rw [shiftRight_succ']
  have hr : n m >>> r ≤ 64 := count_le h r
  omega

theorem lanes_succ {m : MachineData} (h : Inputs m) (r : Nat) :
    lanes m (r + 1) = foldPart (alpha m r) (count m (r + 1)) (lanes m r) := by
  rw [show lanes m (r + 1) = foldPart (alpha m r) (min (n m) 64 >>> (r + 1)) (lanes m r) from rfl,
    Nat.min_eq_left (show n m ≤ 64 from h.active)]

theorem result_eq {m : MachineData} (h : Inputs m) :
    foldRow (ewSlice m (a m) (n m)) (alphas m) =
      if count m (rn m) = 0 then 0 else lanes m (rn m) 0 := by
  have hn : n m ≤ 64 := h.active
  have ha : (alphas m).size = rn m := by simp [slice, NativeRustcVm.ewsOf]
  rw [foldRow_eq (alphas m) (n m) (initial m) _ (by
    simp [ewSlice, NativeRustcVm.ewsOf, hn]) (fun i hi ↦ by
    simp [ewSlice, NativeRustcVm.ewsOf]), ha, Nat.min_eq_left hn]

theorem LanesAt.congr {m : MachineData} {d d' : DataMem} {f : Nat → EW}
    (hf : LanesAt m d f) (h : ∀ i < lanesBytes,
      d'.get? (a m + BitVec.ofNat 64 i) = d.get? (a m + BitVec.ofNat 64 i)) : LanesAt m d' f := by
  intro i hi j hj
  rw [NativeRustcVm.length_ewBytes] at hj
  rw [show lane m i + BitVec.ofNat 64 j = a m + BitVec.ofNat 64 (24 * i + j) from addr_add _ _ _, h]
  · rw [← addr_add]; exact hf i hi j (by rw [NativeRustcVm.length_ewBytes]; exact hj)
  · change i < 64 at hi; change _ < 1536; omega

theorem LanesAt.update {m : MachineData} {d d' : DataMem} {f : Nat → EW} {i : Nat} {v : EW}
    (hf : LanesAt m d f) (h : Inputs m) (hi : i < laneCap) (hv : EWAt d' (lane m i) v)
    (hs : SameOutside d d' (InRange (lane m i) 24)) : LanesAt m d' (Function.update f i v) := by
  intro j hj
  by_cases hji : j = i
  · subst j; simpa using hv
  · rw [Function.update_of_ne hji]
    have hn := h.vec.1.2
    change NoWrap (a m) 1536 at hn
    change i < 64 at hi; change j < 64 at hj
    refine NativeRustcVm.BytesAt.of_sameOutside_apart (hf j hj) hs ?_ ?_ ?_
    · rw [NativeRustcVm.length_ewBytes]; unfold NativeRustcVm.Apart
      rw [toNat_add_ofNat _ _ (by unfold NoWrap at hn; omega),
        toNat_add_ofNat _ _ (by unfold NoWrap at hn; omega)]; omega
    · rw [NativeRustcVm.length_ewBytes]; exact NativeRustcVm.NoWrap.sub hn (by omega)
    · exact NativeRustcVm.NoWrap.sub hn (by omega)

end
end NativeRustcVmX64.Whir.FoldRow
