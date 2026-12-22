module

public import ProverX64V3Clmul.Pool.Fixups.Count
public import ProverX64V3Clmul.Pool.Fixups.FixValues
public import ProverX64V3Clmul.Pool.Fixups.Panic

/-!
# A fixup's arms and count (x86-64)

From the jump table's arm for a fixup's table to the fixup's end:

- `FSame m st0 st`: `st` keeps `st0`'s memory but the frame below region offset `64` (the
  delta's `u32` and the three counts' addresses), RSP, the frame mapped and the direction flag;
- `AtCnt`: at the count's update (`L32`, directive `277`), RDI the count's address, the delta in
  the frame's `u32` at region offset `20`, the registers `segKeep` and R8 as at the fixup's head;
- `cnt_step`: from `AtCnt`, the count's update (`cnt_spec`) to `FixPost`, the fixup done;
- `arm24_spec`, `armSet_spec`, `armK_spec`: from an arm, `AtCnt` with the count `CountAt` names.
-/

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.ExecuteRunClosure02
open ProverAsm.Runtime (WordAt AtStop wordOf rmw32 get?_rmw32 wordOf_congr)

@[expose] public section

/-- The frame's byte at region offset `o`. -/
abbrev fr (m : MachineData) (o : Nat) : BitVec 64 := stackBelow m 208 + BitVec.ofNat 64 o

/-- The registers a fixup keeps. -/
def segKeep : List Reg64 := [.rax, .rbx, .rcx, .rsi, .rbp, .r9, .r10, .r12, .r13]

/-- `st` keeps `st0`'s memory but the frame below region offset `64`, RSP at the frame's offset
`8`, the frame mapped, and the direction flag. -/
structure FSame (m st0 st : MachineData) : Prop where
  out : ∀ q, ¬ InFrame m q → st.dmem.get? q = st0.dmem.get? q
  hi : ∀ j, 64 ≤ j → j < 216 → st.dmem.get? (fr m j) = st0.dmem.get? (fr m j)
  rsp : rspOf st = stackBelow m 200
  frame : Mapped st.dmem (stackBelow m 208) 216
  df : st.df = st0.df

/-- At the count's update: RDI the count's address `a`, the delta `δ` in the frame's `u32` at
region offset `20`, `segKeep` and R8 as in `st0`. -/
structure AtCnt (m st0 : MachineData) (a : BitVec 64) (δ : Nat) (st : MachineData) : Prop where
  same : FSame m st0 st
  rdi : reg st .rdi = a
  delta : WordAt st.dmem (fr m 20) 4 δ
  regs : ∀ r ∈ segKeep, reg st r = reg st0 r
  r8 : reg st .r8 = reg st0 .r8

/-- A fixup done from `st0`: memory outside the frame `rmw32 a δ` of `st0`'s, the frame from
region offset `64`, RSP, the frame mapped, the direction flag and `segKeep` as in `st0`, R8 12 past
`st0`'s. -/
structure FixPost (m st0 : MachineData) (a : BitVec 64) (δ : Nat) (st : MachineData) : Prop where
  out : ∀ q, ¬ InFrame m q → st.dmem.get? q = (rmw32 a δ st0.dmem).get? q
  hi : ∀ j, 64 ≤ j → j < 216 → st.dmem.get? (fr m j) = st0.dmem.get? (fr m j)
  rsp : rspOf st = stackBelow m 200
  frame : Mapped st.dmem (stackBelow m 208) 216
  df : st.df = st0.df
  regs : ∀ r ∈ segKeep, reg st r = reg st0 r
  r8 : reg st .r8 = reg st0 .r8 + 12#64

end

public section

theorem FSame.refl {m st : MachineData} (hrsp : rspOf st = stackBelow m 200)
    (hf : Mapped st.dmem (stackBelow m 208) 216) : FSame m st st :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, hrsp, hf, rfl⟩

theorem FSame.trans {m a b c : MachineData} (h1 : FSame m a b) (h2 : FSame m b c) :
    FSame m a c :=
  ⟨fun q hq ↦ (h2.out q hq).trans (h1.out q hq),
    fun j h1' h2' ↦ (h2.hi j h1' h2').trans (h1.hi j h1' h2'), h2.rsp, h2.frame,
    h2.df.trans h1.df⟩

/-- A frame byte is in the frame. -/
theorem inFrame_fr {m : MachineData} {j : Nat} (hj : j < 216) : InFrame m (fr m j) :=
  inRange_self_add hj (by decide)

/-- A range apart from the frame holds no frame byte. -/
theorem not_inFrame_of_apart {m : MachineData} (hnf : NoWrap (stackBelow m 208) 216)
    {a : BitVec 64} {n : Nat} (haw : NoWrap a n) (hap : Apart (stackBelow m 208) 216 a n)
    {i : Nat} (hi : i < n) : ¬ InFrame m (a + BitVec.ofNat 64 i) := by
  unfold InFrame
  unfold NoWrap at haw hnf
  unfold Apart at hap
  rw [inRange_iff hnf, toNat_add_ofNat _ _ (by omega)]
  omega

/-- A frame byte is not in a range apart from the frame. -/
theorem not_inRange_fr {m : MachineData} (hnf : NoWrap (stackBelow m 208) 216)
    {a : BitVec 64} {n : Nat} (haw : NoWrap a n) (hap : Apart (stackBelow m 208) 216 a n)
    {j : Nat} (hj : j < 216) : ¬ InRange a n (fr m j) := by
  unfold NoWrap at haw hnf
  unfold Apart at hap
  rw [inRange_iff haw, toNat_add_ofNat _ _ (by omega)]
  omega

variable [Host] {k : Nat}

/-- **The count's update ends the fixup** (`cnt_spec`): from `AtCnt`, `FixPost`, at `L33` when R8
reaches the fixups' end `e` (the frame's word at region offset `152`), else at `L12`. -/
theorem cnt_step (hp : Placed code k) {m st0 : MachineData} {st : MachineState}
    (hnf : NoWrap (stackBelow m 208) 216) (hpc : st.pc = Host.addrOf (k + 277)) {a : BitVec 64}
    {δ e : Nat} (h : AtCnt m st0 a δ st.data) (he : WordAt st0.dmem (fr m 152) 8 e)
    (ha : Mapped st0.dmem a 4) (haw : NoWrap a 4) (hap : Apart (stackBelow m 208) 216 a 4) :
    Eventually (step1 Host.exe) (fun st' ↦ FixPost m st0 a δ st'.data ∧
      st'.pc = if reg st0 .r8 + 12#64 = BitVec.ofNat 64 e then Host.addrOf (k + 284)
        else Host.addrOf (k + 94)) st := by
  have hs := h.same
  have hfr : ∀ q, InFrame m q → ¬ InRange a 4 q := fun q hq hin ↦ by
    unfold InFrame at hq
    unfold NoWrap at haw hnf
    unfold Apart at hap
    rw [inRange_iff hnf] at hq
    rw [inRange_iff haw] at hin
    omega
  have hout : ∀ i < 4, ¬ InFrame m (a + BitVec.ofNat 64 i) :=
    fun i hi ↦ not_inFrame_of_apart hnf haw hap hi
  have he' : WordAt st.data.dmem (fr m 152) 8 e :=
    he.of_agree fun i hi ↦ by
      rw [ProverAsm.Runtime.add_ofNat_ofNat _ rfl]
      exact hs.hi _ (by omega) (by omega)
  have ha' : Mapped st.data.dmem a 4 := fun i hi ↦ by
    rw [hs.out _ (hout i hi)]
    exact ha i hi
  refine (cnt_spec hp hpc hs.rsp hs.frame hnf h.rdi h.delta he' ha' haw hap).mono
    fun st' ⟨hmem, hr8, hrsp, hk, hdf, hpc'⟩ ↦ ⟨⟨fun q hq ↦ ?_, fun j hj1 hj2 ↦ ?_,
      hrsp.trans hs.rsp, fun i hi ↦ ?_, hdf.trans hs.df, fun r hr ↦ ?_, ?_⟩, ?_⟩
  · have hw : wordOf st.data.dmem a 4 = wordOf st0.dmem a 4 :=
      wordOf_congr fun i hi ↦ hs.out _ (hout i hi)
    rw [hmem, get?_rmw32, get?_rmw32, hw]
    split
    · rfl
    · exact hs.out q hq
  · rw [hmem, get?_rmw32, ite_eq_right (hfr _ (inFrame_fr hj2))]
    exact hs.hi j hj1 hj2
  · rw [hmem, get?_rmw32, ite_eq_right (hfr _ (inFrame_fr hi))]
    exact hs.frame i hi
  · have hr' : r ∈ cntKept := by
      simp only [segKeep, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [cntKept]
    exact (hk r hr').trans (h.regs r hr)
  · rw [hr8, h.r8]
  · rw [hpc', h.r8]

end

end ProverX64V3Clmul.Pool.Fixups
