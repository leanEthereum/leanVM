module

public import X86.Pilot.FvPGOpStore

/-!
# `leanvm_fv_prove`'s guest: the stored instruction decodes

`elemOk`: after `w119`, the slot holds the record's kept words as an `Op` (`opM_dec` over the store's values and
`RegsOp`).
-/

namespace X86.Pilot.FvPG

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn X86.Pilot.FvPOut X86.Pilot.FvPGOpWalks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] {k K Kn Kc : Nat} {M : Ms} {m : MachineData}

/-- The slot is below the capacity. -/
theorem A119.slt {i : Nat} {hd : List Nat} {ops : List (List Nat)} {rest : List UInt8} {st : MachineState}
    (hA : A119 k K m i hd ops rest st) : i < capAt st.data.dmem (fa m 480) := by
  have := hA.lt
  rw [(len_i hA.ls).1] at this
  exact this

/-- **The stored instruction decodes** to the record's kept words. -/
theorem elemOk (hpre : Pre K Kn M m) {i : Nat} {hd : List Nat} {ops : List (List Nat)} {rest : List UInt8}
    {st : MachineState} (hA : A119 k K m i hd ops rest st) {ret : BitVec 64} {d1 : MachineData}
    (hm1 : Match (E2 m st.data i ret) w119.S0 d1) :
    OpM d1.dmem (slot (m := m) st.data i) ((opW rest).take (opLen (opW rest))) := by
  have hk := hA.bd.kept
  have hwf := E2_wf hpre hA.ls hk hA.slt ret
  ok_split (by have h := f119; unfold stOk at h; exact h) with
    sp rg r12 r13 bp ww l512 b0 b1 b2 b3 l4 q8 q16 u8 u12 u16 u20 u24 u28 u32
  obtain ⟨c, dx, si, di, r8, b1', k5⟩ := hA.regs
  have hw := opW_lt rest
  have e : ∀ r, (E2 m st.data i ret).regs r = reg st.data r := fun _ => rfl
  have L : ∀ o n, o + n ≤ 40 → n ≤ 8 → wordN d1.dmem (slot (m := m) st.data i + BitVec.ofNat 64 o) n =
      (loadSym w119.S0.mem 1 o n).eval (E2 m st.data i ret) := fun o n h1 h2 => wN_r hm1 hwf rfl h1 h2
  have byt : ∀ o r, o < 4 → loadSym w119.S0.mem 1 o 1 = .un (.bytes 0 1) .W64 (tr .W8 r) →
      IsaFrom.byteAt d1.dmem (slot (m := m) st.data i) o = (reg st.data r).toNat % 256 := fun o r ho hl => by
    unfold IsaFrom.byteAt
    rw [L o 1 (by omega) (by decide), hl, ev_b01, tr, ev_tr, e]
    simp only [Width.bits, Nat.reducePow]
    omega
  have u32r : ∀ o r, o + 4 ≤ 40 → loadSym w119.S0.mem 1 o 4 = tr .W32 r →
      IsaFrom.u32At d1.dmem (slot (m := m) st.data i) o = (reg st.data r).toNat % 2 ^ 32 := fun o r ho hl => by
    unfold IsaFrom.u32At
    rw [L o 4 ho (by decide), hl, tr, ev_tr, e]
  have hrax : ((raxS).eval (E2 m st.data i ret)).toNat =
      (reg st.data .rdi).toNat % 2 ^ 32 + 2 ^ 32 * ((reg st.data .r8).toNat % 2 ^ 32) := ev_rax _
  have u32s : ∀ o (x : Sym) t, o + 4 ≤ 40 → loadSym w119.S0.mem 1 o 4 = .un (.bytes t 4) .W64 x →
      IsaFrom.u32At d1.dmem (slot (m := m) st.data i) o =
        (x.eval (E2 m st.data i ret)).toNat / 2 ^ (8 * t) % 2 ^ 32 := fun o x t ho hl => by
    unfold IsaFrom.u32At
    rw [L o 4 ho (by decide), hl, ev_bytes]
  have h2 := hw 2
  have h3 := hw 3
  have h4 := hw 4
  have h5 := hw 5
  have wd : ∀ o, o + 8 ≤ 40 → word d1.dmem (slot (m := m) st.data i + BitVec.ofNat 64 o) =
      (loadSym w119.S0.mem 1 o 8).eval (E2 m st.data i ret) := fun o ho =>
    Sym.Match.word hm1 hwf (by rw [rg]; rfl) rfl ho
  refine opM_dec hw hA.ok (by rw [byt 0 .rcx (by decide) b0]; exact c)
    (fun h => by rw [byt 1 .r15 (by decide) b1]; exact b1' h) (fun h => ?_)
    (by rw [u32r 4 .rdx (by decide) l4]; exact dx) ?_ ?_ ?_ ?_ (fun h => ?_)
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := k5 h
    refine ⟨by rw [byt 1 .r15 (by decide) b1]; exact a1, by rw [byt 2 .r11 (by decide) b2]; exact a2,
      by rw [byt 3 .r14 (by decide) b3]; exact a3, ?_, by rw [u32r 24 .rbx (by decide) u24]; exact a4,
      by rw [u32r 28 .r10 (by decide) u28]; exact a5, by rw [u32r 32 .r9 (by decide) u32]; exact a6⟩
    rw [u32s 20 raxS 4 (by decide) u20, hrax, ← r8 (.inr h)]
    simp only [Nat.reduceMul, Nat.reducePow]
    omega
  · rw [u32s 8 (.reg .rsi) 0 (by decide) u8]
    show (reg st.data .rsi).toNat / 2 ^ (8 * 0) % 2 ^ 32 = _
    rw [si]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    omega
  · rw [u32s 12 (.reg .rsi) 4 (by decide) u12]
    show (reg st.data .rsi).toNat / 2 ^ (8 * 4) % 2 ^ 32 = _
    rw [si]
    simp only [Nat.reduceMul, Nat.reducePow]
    omega
  · rw [u32s 16 raxS 0 (by decide) u16, hrax, ← di]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    omega
  · rw [wd 8 (by decide), q8]
    apply BitVec.eq_of_toNat_eq
    show (reg st.data .rsi).toNat = _
    rw [si, BitVec.toNat_ofNat]
    omega
  · rw [wd 16 (by decide), q16]
    apply BitVec.eq_of_toNat_eq
    rw [hrax, BitVec.toNat_ofNat, di, r8 (.inl h)]
    omega

end

end

end X86.Pilot.FvPG
