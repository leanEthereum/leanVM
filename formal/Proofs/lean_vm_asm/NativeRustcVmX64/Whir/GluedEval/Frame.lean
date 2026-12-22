module

public import NativeRustcVmX64.Whir.GluedEval.Exec
public import NativeRustcVmX64.Whir.SubspaceAtTable.Leaf
public meta import NativeRustcVmX64.Whir.GluedEval.Exec

namespace NativeRustcVmX64.Whir.GluedEval

open NativeRustcX64 NativeRustcX64.Sym
open NativeVm.Model (EW)
open NativeRustcVm (Region WordAt EWAt InAny)
open NativeRustcVm.Transcript (off)
open NativeRustcVmX64.Arrays (load8_eq stackBelow_toNat wordAt_congr)
open NativeRustcVmX64.Field (midS)
open NativeRustcVmX64.Whir.Leaf (out_nil fb_toNat inRange_fb_iff inRange_low_of)

public section

abbrev N := gluedEvalStack
abbrev fb (m : MachineData) := stackBelow m F
abbrev loc (m : MachineData) (o : Nat) := off (fb m) o
abbrev Fr (m d : MachineData) := Frame m F N slots [] d

variable {m d d' : MachineData}

theorem frame_le : F ≤ N := by native_decide

theorem frame_addr_nat (hS : StackOk m N) {o : Nat} (ho : o < F + 8) :
    (loc m o).toNat = (fb m).toNat + o := by
  rw [fb_toNat hS frame_le ho, (frame_ok hS frame_le).2.2]

theorem frame_apart (hS : StackOk m N) {a n b q : Nat} (ha : a < F + 8)
    (hb : b < F + 8) (hab : a + n ≤ b ∨ b + q ≤ a) : Apart (loc m a) n (loc m b) q := by
  unfold Apart
  rw [frame_addr_nat hS ha, frame_addr_nat hS hb]
  omega

theorem apart_loc_arg (hS : StackOk m N) {a : BitVec 64} {n o q : Nat}
    (ha : OffStack m a n N) (ho : o < F + 8) (hq : o + q ≤ F + 8) :
    Apart (loc m o) q a n := by
  have h := (NativeRustcVmX64.Whir.Leaf.apart_frame' hS frame_le ha).symm
  change Apart (fb m) (F + 8) a n at h
  unfold Apart at *
  rw [frame_addr_nat hS ho]
  omega

theorem localReadable (hS : StackOk m N) (hk : Kept m.dmem d.dmem) {o n : Nat}
    (hle : o + n ≤ F + 8) : Readable d (loc m o) n :=
  Readable.keep (Readable.sub (show Readable m (fb m) (F + 8) from
    ⟨(frame_ok hS frame_le).1, (frame_ok hS frame_le).2.1⟩) hle) hk

theorem localIn (hS : StackOk m N) (hk : Kept m.dmem d.dmem) (hsp : rspOf d = fb m)
    {o n D : Nat} (ho : 8 ≤ o) (hb : o < F + 8) (hle : o + n ≤ F + 8) (hD : F + D ≤ N) :
    WhirIn d (loc m o) n D := by
  refine ⟨localReadable hS hk hle, ?_⟩
  have hf : (fb m).toNat = (rspOf m).toNat - F := (frame_ok hS frame_le).2.2
  have hsize := hS.1
  unfold OffStack Apart
  rw [frame_addr_nat hS hb, stackBelow_toNat (m := d) (n := D) (by rw [hsp, hf]; omega),
    hsp, hf]
  omega

theorem ewArg {a : BitVec 64} {D : Nat} (h : WhirIn d a 24 D) : EWArgOk d a D :=
  ⟨h.1.1, h.1.2, h.2⟩

theorem localChange (hS : StackOk m N) {o n : Nat} (_ho : o < F + 8) (hn : o + n ≤ 160)
    {p : BitVec 64} (h : InRange (loc m o) n p) : InRange (fb m) 160 p :=
  inRange_low_of hS frame_le (by native_decide) hn h

theorem localKeep {a n o : Nat} (hS : StackOk m N) (hsp : rspOf d = fb m)
    {D : Nat} (hD : F + D ≤ N)
    (hs : SameOutside d.dmem d'.dmem (fun p ↦ InRange (loc m a) n p ∨ InRange (stackBelow d D) D p))
    {len : Nat} (ha : a < F + 8) (han : a + n ≤ F + 8) (hol : o + len ≤ F + 8)
    (hap : a + n ≤ o ∨ o + len ≤ a) : ∀ i < len,
      d'.dmem.get? (loc m o + BitVec.ofNat 64 i) = d.dmem.get? (loc m o + BitVec.ofNat 64 i) := by
  intro i hi
  rw [addr_add]
  apply hs
  rintro (hw | hw)
  · rw [inRange_fb_iff hS frame_le ha han (by omega)] at hw
    omega
  · exact not_inRange_callee hS hsp hD (by omega) hw

theorem ewKeep {d₀ d₁ : DataMem} {a : BitVec 64} {x : EW}
    (h : EWAt d₀ a x) (hk : ∀ i < 24, d₁.get? (a + BitVec.ofNat 64 i) =
      d₀.get? (a + BitVec.ofNat 64 i)) : EWAt d₁ a x := by
  intro i hi
  rw [hk i (by simpa only [NativeRustcVm.length_ewBytes] using hi)]
  exact h i hi

theorem loadWord {e : Env} {r sz o : Nat} {b : BitVec 64} {v : UInt64}
    (hb : e.regions[r]? = some (b, sz)) (hw : WordAt e.mem0 (off b o) v) :
    e.load r o 8 = v.toBitVec := by
  rw [load8_eq]
  have hbase : e.base r = b := by simp [Env.base, hb]
  rw [hbase]
  exact congrArg UInt64.toBitVec (NativeRustcVm.wordOf_of_wordAt hw)

theorem blockKeep [Labels] {rs : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {S : SState} {s : MachineData} {o n : Nat}
    (hm : Match (Env.ofMachine d ((fb m, F + 8) :: rs) (fun _ ↦ 0) ret) S s)
    (hwf : (Env.ofMachine d ((fb m, F + 8) :: rs) (fun _ ↦ 0) ret).WF)
    (hle : o + n ≤ F + 8)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ (w.off + w.n ≤ o ∨ o + n ≤ w.off)) :
    ∀ i < n, s.dmem.get? (loc m o + BitVec.ofNat 64 i) =
      d.dmem.get? (loc m o + BitVec.ofNat 64 i) := by
  intro i hi
  rw [addr_add]
  exact Match.keep hm hwf (r := 0) rfl hle hw i hi

theorem callLocal [Host] {l : Label} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hspec : Spec (Labels.label l) P Q) {rs : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {S₀ S₁ : SState} {s : MachineState} {next : Int64} {R : MachineState → Prop} {D o n : Nat}
    (hfr : Fr m d) (hS : StackOk m N) (hD : F + D ≤ N)
    (ho : o < F + 8) (hn : o + n ≤ 160)
    (hwf : (Env.ofMachine d ((fb m, F + 8) :: rs) (fun _ ↦ 0) ret).WF)
    (hm₀ : Match (Env.ofMachine d ((fb m, F + 8) :: rs) (fun _ ↦ 0) ret) S₀ d)
    (hm : Match (Env.ofMachine d ((fb m, F + 8) :: rs) (fun _ ↦ 0) ret) S₁ s.data)
    (hpc : PcOk (Env.ofMachine d ((fb m, F + 8) :: rs) (fun _ ↦ 0) ret) (.call l) next s)
    (hf : CallFoot S₀ S₁) (hP : P s.data)
    (hQ : ∀ d', Q s.data d' → Saved s.data d' ∧ SameOutside s.data.dmem d'.dmem
      (fun p ↦ InRange (loc m o) n p ∨ InRange (stackBelow s.data D) D p))
    (cont : ∀ s' : MachineState, s'.pc = next → Fr m s'.data → Q s.data s'.data →
      Eventually (step1 Host.exe) R s') : Eventually (step1 Host.exe) R s := by
  unfold CallFoot at hf
  refine Frame.call hspec hfr hS hD (L := 160) (by native_decide) slots_ok out_nil hwf hm₀ hm hpc
    hf.1 hf.2.1 hf.2.2 hP (fun d' hq ↦ ?_) cont
  obtain ⟨hs, hc⟩ := hQ d' hq
  exact ⟨hs, fun p hp ↦ hc p fun h ↦ hp (.inr (h.elim
    (fun h ↦ .inl (localChange hS ho hn h)) .inr))⟩

end
end NativeRustcVmX64.Whir.GluedEval
