module

public import X86.Pilot.EqTableSerialModel

/-!
# `multilinear::eq_table_serial`: the entry, `calloc(16 · 2^n, 1)`, the header and `eq[0] = 1`

The entry walk (the pushes, the size check) to `calloc`; its block zeroed, 16-byte aligned; then the header
`Vec { cap: 2^n, ptr, len: 2^n }` and `eq[0]`'s low word, and the return for `n = 0` or the first outer head.
-/

namespace X86.Pilot.EqTableSerial

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Multilinear_eq_table_serial_5b3c2f89
open X86.Pilot.LayerMulAdd (tV tVal tV_val)
open X86.Pilot.VecLanes (G0 G1)
open X86.Pilot.FromElemUsize (zero_test word_zero)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The frame's place: mapped, not wrapping, apart from the registry, the output, `r` and the table. -/
theorem Pre.geo {m : MachineData} (hpre : Pre m) :
    Mapped m.dmem (R 48 m) 56 ∧ NoWrap (R 48 m) 56 ∧ Apart (R 48 m) 56 base size ∧
      Apart (R 48 m) 56 (outOf m) 24 ∧ Apart (R 48 m) 56 (rP m) (16 * nOf m) ∧ Apart (R 48 m) 56 T 16 := by
  have hs := hpre.stk
  obtain ⟨hW, hR⟩ := hs.nat
  obtain ⟨hRm, hRn⟩ := hs.frame
  have hs0 := hs.sp
  have w0 := hs.wNw
  have oW := hpre.oW
  have rW := hpre.rW
  have tW := hpre.tW
  unfold NoWrap at w0
  unfold Apart at oW rW tW
  exact ⟨hRm, hRn, hs.frameG, by unfold Apart; omega, by unfold Apart; omega, by unfold Apart; omega⟩

/-- The entry's environment: the frame. -/
abbrev EA (k : Nat) (m : MachineData) : Env :=
  Env.ofMachine m [(R 48 m, 56)] (fun _ => 0) (Host.addrOf (k + 25)).toBitVec

/-- After `calloc`: the frame, the output, `eq[0]`, the table. -/
abbrev EB (m d : MachineData) (q : BitVec 64) : Env :=
  Env.ofMachine d [(R 48 m, 56), (outOf m, 24), (q, 16), (T, 16)] (fun _ => 0) 0

/-- Where `calloc` returns: its block, the frame carried, the registers `wB` reads. -/
structure AtB (k : Nat) (m : MachineData) (q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 25)
  q0 : q ≠ 0
  rax : reg st.data .rax = q
  al : q.toNat % 16 = 0
  fresh : Fresh m.dmem st.data.dmem q (szOf m)
  zero : ∀ i < szOf m, st.data.dmem.get? (q + BitVec.ofNat 64 i) = some 0
  adds : Adds m.dmem st.data.dmem q (szOf m)
  frame : SameOutside m.dmem st.data.dmem (fun a => InRange q (szOf m) a ∨ InRange base size a ∨
    InRange (W 48 m) (stack + 48) a)
  cf : CallFrame m (R 48 m) (ws m) st.data
  rsp : rspOf st.data = R 48 m + BitVec.ofNat 64 8
  r15 : reg st.data .r15 = outOf m
  r14 : reg st.data .r14 = rP m
  rbx : reg st.data .rbx = reg m .rdx
  r12 : reg st.data .r12 = reg m .rdx
  cs : ∀ r ∈ [Reg64.rbp, .r13], reg st.data r = reg m r

end

end

end X86.Pilot.EqTableSerial
