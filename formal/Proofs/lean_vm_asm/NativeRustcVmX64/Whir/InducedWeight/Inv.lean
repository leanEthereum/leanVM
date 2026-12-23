module

public import NativeRustcVmX64.Whir.InducedWeight.Exec
public import NativeRustcVmX64.Whir.SubspaceAtTable.Leaf
public import NativeRustcVm.Whir.MathInduced
public import NativeRustcVm.Whir.MathSubspace
public import NativeRustcVmX64.Transcript.Glue
public meta import NativeRustcVmX64.Whir.InducedWeight.Exec

namespace NativeRustcVmX64.Whir.InducedWeight

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVm (EWAt WordAt)
open NativeRustcVm.Transcript (OptEWAt off)
open NativeRustcVmX64.Whir.Leaf (fb_toNat inRange_fb_iff out_nil inRange_low_of)
open NativeRustcVmX64.Field (midS frameEnv)
open NativeRustcVmX64.Arrays (load8_eq stackBelow_toNat wordAt_congr)

@[expose] public section

abbrev N := inducedWeightStack
abbrev fb (m : MachineData) := stackBelow m F
abbrev loc (m : MachineData) (o : Nat) := off (fb m) o
abbrev Fr (m d : MachineData) := Frame m F N slots [] d

abbrev mu (m : MachineData) := (reg m .rsi).toNat
abbrev qs (m : MachineData) := wordSlice m (reg m .rdx) (reg m .rcx).toNat
abbrev quantum (m : MachineData) := NativeRustcVm.ewOf m.dmem (reg m .r8)
abbrev pt (m : MachineData) := slice m (reg m .r9) (stackArg m 0)
abbrev tab (m : MachineData) := subspaceTable (mu m)
abbrev len (m : MachineData) := min (pt m).size (tab m).size
abbrev acc (m : MachineData) (j : Nat) := indTot (mu m) (qs m) (quantum m) (pt m) j
abbrev what (m : MachineData) (q : UInt64) := subspaceAt (mu m) q
abbrev prod (m : MachineData) (j : Nat) (q : UInt64) (i : Nat) := indProd (pt m) (what m q) (acc m j).2 i

abbrev Pre [Labels] (m : MachineData) := InducedWeightPre m ∧ mu m ≤ stackCap
abbrev Goal (m : MachineData) (s : MachineState) :=
  s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ InducedWeightPost m s.data

/-- The state reused across the query loop. -/
structure Fixed (m d : MachineData) : Prop where
  fr : Fr m d
  out : WordAt d.dmem (loc m 64) (.ofBitVec (reg m .rdi))
  point : WordAt d.dmem (loc m 72) (.ofBitVec (reg m .r9))
  tablePtr : WordAt d.dmem (loc m 80) (.ofBitVec (loc m 736))
  endPtr : WordAt d.dmem (loc m 88) (.ofBitVec (off (reg m .rdx) (8 * (qs m).size)))
  tableLen : WordAt d.dmem (loc m 96) (tab m).size.toUInt64
  lam : WordAt d.dmem (loc m 104) (.ofBitVec (reg m .r8))
  table : BufPairsAt d.dmem (loc m 728) rootCap (tab m).toList

structure Outer (m : MachineData) (j : Nat) (d : MachineData) : Prop where
  fixed : Fixed m d
  hj : j < (qs m).size
  ptr : reg d .r15 = off (reg m .rdx) (8 * j)
  count : reg d .rdx = (tab m).size.toUInt64.toBitVec
  dest : reg d .rbp = loc m 152
  weight : EWAt d.dmem (loc m 16) (acc m j).2
  sum0 : reg d .r13 = (acc m j).1.c0.toBitVec
  sum1 : reg d .r12 = (acc m j).1.c1.toBitVec
  sum2 : reg d .rbx = (acc m j).1.c2.toBitVec

structure ProdBase (m : MachineData) (j : Nat) (q : UInt64) (d : MachineData) : Prop where
  fixed : Fixed m d
  hj : j < (qs m).size
  query : (qs m)[j] = q
  cursor : WordAt d.dmem (loc m 136) (.ofBitVec (off (reg m .rdx) (8 * j)))
  tot : EWAt d.dmem (loc m 112) (acc m j).1
  weight : EWAt d.dmem (loc m 16) (acc m j).2
  what : NativeRustcVm.BufWordsAt d.dmem (loc m 216) rootCap (what m q).toList

structure Inner (m : MachineData) (j : Nat) (q : UInt64) (i : Nat) (d : MachineData) : Prop where
  base : ProdBase m j q d
  hi : i < len m
  point : reg d .r14 = off (reg m .r9) (24 * i)
  what : reg d .r12 = loc m (224 + 8 * i)
  remain : reg d .r15 = BitVec.ofNat 64 (len m - i)
  value : EWAt d.dmem (loc m 40) (prod m j q i)

end

public section

section
variable {m d d' : MachineData}

theorem frame_le : F ≤ N := by native_decide

theorem qs_size : (qs m).size = (reg m .rcx).toNat := by simp [wordSlice]
theorem pt_size : (pt m).size = (stackArg m 0).toNat := by simp [slice]
theorem what_size (q : UInt64) : (what m q).size = (tab m).size := subspaceAtTable_size _ _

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
  rw [show (loc m o).toNat = (rspOf m).toNat - F + o from fb_toNat hS frame_le hb,
    stackBelow_toNat (m := d) (n := D) (by rw [hsp, hf]; omega), hsp, hf]
  omega

theorem ewArg {a : BitVec 64} {D : Nat} (h : WhirIn d a 24 D) : EWArgOk d a D :=
  ⟨h.1.1, h.1.2, h.2⟩

theorem locApart (hS : StackOk m N) {a n b q : Nat} (ha : a < F + 8) (hb : b < F + 8)
    (h : a + n ≤ b ∨ b + q ≤ a) : Apart (loc m a) n (loc m b) q := by
  unfold Apart
  rw [show (loc m a).toNat = (rspOf m).toNat - F + a from fb_toNat hS frame_le ha,
    show (loc m b).toNat = (rspOf m).toNat - F + b from fb_toNat hS frame_le hb]
  omega

theorem loadWord {e : Env} {r sz o : Nat} {b : BitVec 64} {v : UInt64}
    (hb : e.regions[r]? = some (b, sz)) (hw : WordAt e.mem0 (off b o) v) :
    e.load r o 8 = v.toBitVec := by
  rw [load8_eq]
  have hbase : e.base r = b := by simp [Env.base, hb]
  rw [hbase]
  exact congrArg UInt64.toBitVec (NativeRustcVm.wordOf_of_wordAt hw)

/-- Byte agreement over a frame subrange. -/
abbrev Keep (m : MachineData) (d d' : DataMem) (o n : Nat) :=
  ∀ i < n, d'.get? (loc m o + BitVec.ofNat 64 i) = d.get? (loc m o + BitVec.ofNat 64 i)

theorem kWord {o : Nat} {w : UInt64} (h : Keep m d.dmem d'.dmem o 8) (hw : WordAt d.dmem (loc m o) w) :
    WordAt d'.dmem (loc m o) w := wordAt_congr hw h

theorem kEW {o : Nat} {x : EW} (h : Keep m d.dmem d'.dmem o 24) (hx : EWAt d.dmem (loc m o) x) :
    EWAt d'.dmem (loc m o) x := fun i hi ↦
  (h i (by simpa only [NativeRustcVm.length_ewBytes] using hi)).trans (hx i hi)

theorem Keep.trans {d₀ d₁ d₂ : DataMem} {o n : Nat} (h : Keep m d₀ d₁ o n) (h' : Keep m d₁ d₂ o n) :
    Keep m d₀ d₂ o n := fun i hi ↦ (h' i hi).trans (h i hi)

theorem Keep.sub {d₀ d₁ : DataMem} {o n o' n' : Nat} (h : Keep m d₀ d₁ o n)
    (hlo : o ≤ o') (hhi : o' + n' ≤ o + n) : Keep m d₀ d₁ o' n' := fun i hi ↦ by
  have ho : o + (o' - o + i) = o' + i := by omega
  simpa only [loc, off, addr_add, ho] using h (o' - o + i) (by omega)

theorem Fixed.keep (h : Fixed m d) (hf : Fr m d')
    (h0 : Keep m d.dmem d'.dmem 64 48) (h1 : Keep m d.dmem d'.dmem 728 504) :
    Fixed m d' := by
  refine ⟨hf, kWord (h0.sub (by native_decide) (by native_decide)) h.out,
    kWord (h0.sub (by native_decide) (by native_decide)) h.point, kWord (h0.sub (by native_decide) (by native_decide)) h.tablePtr,
    kWord (h0.sub (by native_decide) (by native_decide)) h.endPtr, kWord (h0.sub (by native_decide) (by native_decide)) h.tableLen,
    kWord (h0.sub (by native_decide) (by native_decide)) h.lam, h.table.1,
    kWord (h1.sub (by native_decide) (by native_decide)) h.table.2.1, ?_⟩
  have hv := h.table.2.2
  rw [show off (loc m 728) 8 = loc m 736 from addr_add _ 728 8] at hv ⊢
  intro i hi
  have he : i < 496 := by
    have hs : ((pairWords (tab m).toList).flatMap NativeRustcVm.wordBytes).length = 16 * (tab m).size := by
      rw [NativeRustcVm.length_wordsBytes]
      simp [pairWords, List.length_flatMap, List.sum_replicate, Nat.mul_comm, Nat.mul_left_comm]
      omega
    have hlen : (tab m).size ≤ rootCap := by simpa only [Array.length_toList] using h.table.1
    change (tab m).size ≤ 31 at hlen
    change i < ((pairWords (tab m).toList).flatMap NativeRustcVm.wordBytes).length at hi
    omega
  rw [h1.sub (o' := 736) (n' := 496) (by native_decide) (by native_decide) i he]
  exact hv i hi

theorem ProdBase.keep {j : Nat} {q : UInt64} (h : ProdBase m j q d) (hf : Fixed m d')
    (h0 : Keep m d.dmem d'.dmem 16 24) (h1 : Keep m d.dmem d'.dmem 112 32)
    (h2 : Keep m d.dmem d'.dmem 216 256) : ProdBase m j q d' := by
  refine ⟨hf, h.hj, h.query, kWord (h1.sub (by native_decide) (by native_decide)) h.cursor,
    kEW (h1.sub (by native_decide) (by native_decide)) h.tot, kEW h0 h.weight, h.what.1,
    kWord (h2.sub (by native_decide) (by native_decide)) h.what.2.1, ?_⟩
  have hv := h.what.2.2
  rw [show loc m 216 + 8#64 = loc m 224 from addr_add _ 216 8] at hv ⊢
  intro i hi
  have he : i < 248 := by
    have hlen : (InducedWeight.what m q).toList.length ≤ 31 := h.what.1
    change i < ((InducedWeight.what m q).toList.flatMap NativeRustcVm.wordBytes).length at hi
    rw [NativeRustcVm.length_wordsBytes] at hi
    omega
  rw [h2.sub (o' := 224) (n' := 248) (by native_decide) (by native_decide) i he]
  exact hv i hi

theorem stepWrite [Labels] {e : Env} {s t : SState} (hS : StackOk m N)
    (hf : Fr m d) (hm : Match e s d) (hm' : Match e t d') (hwf : e.WF) (hd : d.dmem = e.mem0)
    (hr : e.regions[0]? = some (fb m, F + 8))
    (hregs : NativeRustcVmX64.Arrays.keepsRegs s t (.rsp :: NativeRustcVmX64.Arrays.freeRegs slots) = true)
    (hw : ∀ w ∈ t.mem, w.r = 0 ∧ w.off + w.n ≤ 1232) : Fr m d' :=
  hf.of_write hm hm' hwf hd hregs (r := 0) hr (by native_decide) hw
    (fun _ h ↦ .inr (inRange_frame hS frame_le (by native_decide) h))
    (fun q hq i hi ↦ by
      rw [addr_add]
      apply NativeRustcVmX64.Arrays.not_inRange_above (by have := (slots_ok q hq).1; omega)
      have hn : (fb m).toNat + (F + 8) ≤ 2 ^ 64 := (frame_ok hS frame_le).2.1
      have := (slots_ok q hq).2
      omega)

theorem keepBlock [Labels] {e : Env} {s : SState} {o n : Nat}
    (hm : Match e s d') (hwf : e.WF) {sz : Nat} (hr : e.regions[0]? = some (fb m, sz))
    (hle : o + n ≤ sz) (hw : ∀ w ∈ s.mem, w.r = 0 ∧ (w.off + w.n ≤ o ∨ o + n ≤ w.off)) :
    Keep m e.mem0 d'.dmem o n := fun i hi ↦ by
  rw [addr_add]
  exact Match.keep hm hwf hr hle hw i hi

theorem keepCall {a n D o l : Nat} (hS : StackOk m N) (hsp : rspOf d = fb m)
    (hD : F + D ≤ N) (ha : a < F + 8) (han : a + n ≤ F + 8) (hol : o + l ≤ F + 8)
    (hap : a + n ≤ o ∨ o + l ≤ a)
    (hs : SameOutside d.dmem d'.dmem (fun p ↦ InRange (loc m a) n p ∨ InRange (stackBelow d D) D p)) :
    Keep m d.dmem d'.dmem o l := by
  intro i hi
  rw [addr_add]
  apply hs
  rintro (hw | hw)
  · rw [inRange_fb_iff hS frame_le ha han (by omega)] at hw
    omega
  · exact not_inRange_callee hS hsp hD (by omega) hw

theorem callLocal [Host] {l : Label} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hspec : Spec (Labels.label l) P Q) {rs : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {S₀ S₁ : SState} {s : MachineState} {next : Int64} {R : MachineState → Prop} {D o n : Nat}
    (hfr : Fr m d) (hS : StackOk m N) (hD : F + D ≤ N) (hn : o + n ≤ 1232)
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
  refine Frame.call hspec hfr hS hD (L := 1232) (by native_decide) slots_ok out_nil hwf hm₀ hm hpc
    hf.1 hf.2.1 hf.2.2 hP (fun d' hq ↦ ?_) cont
  obtain ⟨hs, hc⟩ := hQ d' hq
  exact ⟨hs, fun p hp ↦ hc p fun h ↦ hp (.inr (h.elim
    (fun h ↦ .inl (inRange_low_of hS frame_le (by native_decide) hn h)) .inr))⟩

end
end
end NativeRustcVmX64.Whir.InducedWeight
