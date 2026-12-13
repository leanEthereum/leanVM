module

public import NativeRustcArm.SphincsVerify.Parse.Layers
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify.Part1
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify.Part2
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify.Part3
public meta import NativeRustcArm.SphincsVerify.Parse.Layers

/-!
# The parse's third layer and its assembly: `b18` to `b26`

Layer 2's chain values go through the same chain of `memcpy`s; its counter is read into X22, the
three counters are then reversed into X19, X20 and X25 (`b19`). `b23` copies the randomizer and the
openings into the signature's frame, `b24` and `b25` move layers 0 and 2 there, with the counters
(stored from the registers), `b26` the paths and the third counter.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym LeanVM.Protocol.KeccakHash

namespace Parse

open NativeRustcArm.Sphincs.SphincsVerify

@[expose] public section

/-- All the pointer words the parse spills. -/
def sdA : List (Nat × Nat) := sd12 ++ (sd6 ++ sd5)

/-- Layers 0 and 1 done. -/
def LL1 (r : Run) : List Fact := ch1 r 4612 :: pa1 r :: ctr1 r :: LL0 r

/-- The registers after `b18`. -/
def kn18 : List (XReg × Kind) :=
  [(.X19, .f 14132), (.X20, .s 0), (.X21, .f 12872), (.X23, .f 13520), (.X24, .f 13826),
    (.X25, .f 5960), (.X26, .f 13916), (.X27, .f 13988), (.X28, .f 14078)]

/-- The registers after `b19`. -/
def kn19 : List (XReg × Kind) :=
  [(.X21, .f 12872), (.X23, .f 13520), (.X24, .f 13826), (.X26, .n 5628), (.X27, .f 13988),
    (.X28, .f 14078)]

/-- The registers after `b23`. -/
def kn23 : List (XReg × Kind) :=
  [(.X21, .f 12872), (.X22, .f 5916), (.X23, .f 13520), (.X24, .f 288), (.X26, .n 5628),
    (.X27, .f 13988), (.X28, .f 14078)]

/-- The registers after `b25`. -/
def kn25 : List (XReg × Kind) :=
  [(.X20, .f 288), (.X21, .f 12872), (.X22, .f 5916), (.X23, .f 13520), (.X24, .f 288),
    (.X25, .f 6464), (.X26, .n 5628), (.X27, .f 13988), (.X28, .f 14078)]

/-- The third counter's bytes in X22 (`b18`). -/
def cr18 (r : Run) : List (XReg × List UInt8) := [(.X22, slice r.sigBytes 4670 4)]

/-- The third counter, reversed, in X19. -/
def cr25 (r : Run) : List (XReg × List UInt8) := [(.X19, (slice r.sigBytes 4670 4).reverse)]

/-- The counters in X19, X20, X25. -/
def cr23 (r : Run) : List (XReg × List UInt8) :=
  cr25 r ++ [(.X20, (slice r.sigBytes 3928 4).reverse), (.X25, (slice r.sigBytes 3186 4).reverse)]

/-- The counters after `b19`. -/
def cr19 (r : Run) : List (XReg × List UInt8) := cr23 r ++ [(.X22, slice r.sigBytes 4670 4)]

end

set_option Elab.async false

sym_block run_s18 := exec b18 (stageS kn12 sdA)
sym_block run_s19 := exec b19 (stageS kn18 sdA)
sym_block run_s20 := exec b20 (stageS kn19 sdA)
sym_block run_s21 := exec b21 (stageS kn19 sdA)
sym_block run_s22 := exec b22 (stageS kn19 sdA)

public section

variable (r : Run)

/-- **A counter's bytes in a register** loaded from the raw signature. -/
theorem crLoad1 [Labels] (hpre : r.Pre) {m m₁ m₂ : MachineData} {S : SState} (hF : r.Frame m)
    (hm₁ : Match (r.envSig m) S m₁) (hS : Saved m₁ m₂) {y : XReg} {o : Nat}
    (hy : calleeSaved y = true) (h : S.reg y = some (.load 1 o 4)) (ho : o + 4 ≤ 5646) :
    (List.range 4).map (byteOf (m₂.regs.getXReg y).toBitVec) = slice r.sigBytes o 4 := by
  rw [hS.1 y hy, hm₁.regs y _ h]
  exact Run.bytes_load1 r (vars := fun _ ↦ 0) (p := r.sigPtr) (sz := 5646) (m := m)
    (wire_bytes r hpre hF ho) (by simp [slice, r.hsig]; omega) (by omega)

/-- **A reversed frame word in a register.** -/
theorem crRev0 [Labels] {m m₁ m₂ : MachineData} {S : SState} (hm₁ : Match (r.envSig m) S m₁)
    (hS : Saved m₁ m₂) {y : XReg} {o : Nat} (hy : calleeSaved y = true)
    (h : S.reg y = some (.un .rev .W32 (.load 0 o 4))) {bs : List UInt8}
    (hb : BytesAt m.dmem (r.off o) bs) (hl : bs.length = 4) :
    (List.range 4).map (byteOf (m₂.regs.getXReg y).toBitVec) = bs.reverse := by
  rw [hS.1 y hy, hm₁.regs y _ h]
  show (List.range 4).map (byteOf (UnOp.apply .rev .W32 ((r.envSig m).load 0 o 4))) = _
  rw [bytes_rev32_rev, bytes_load0G r hb hl (by omega)]

/-- **A reversed register's bytes in a register.** -/
theorem crRevReg [Labels] {m m₁ m₂ : MachineData} {S : SState} (hm₁ : Match (r.envSig m) S m₁)
    (hS : Saved m₁ m₂) {y z : XReg} (hy : calleeSaved y = true)
    (h : S.reg y = some (.un .rev .W32 (.reg z))) {bs : List UInt8}
    (hz : (List.range 4).map (byteOf (m.regs.getXReg z).toBitVec) = bs) :
    (List.range 4).map (byteOf (m₂.regs.getXReg y).toBitVec) = bs.reverse := by
  rw [hS.1 y hy, hm₁.regs y _ h]
  show (List.range 4).map (byteOf (UnOp.apply .rev .W32 ((m.regs.getXReg z).toBitVec))) = _
  rw [bytes_rev32_rev, hz]

/-- **A register's bytes stored** at a frame offset. -/
theorem cfOfReg [Labels] {m m₁ : MachineData} {S : SState} (hm₁ : Match (r.envSig m) S m₁)
    {y : XReg} {o : Nat} (hc : holdsW S.mem o 4 (.reg y) = true) (hle : o + 4 ≤ 14592)
    {bs : List UInt8} (hz : (List.range 4).map (byteOf (m.regs.getXReg y).toBitVec) = bs) :
    BytesAt m₁.dmem (r.off o) bs := by
  have := bytesAt_holds hm₁ (B := r.base) (sz := 14592) (o := o) (n := 4) rfl hle hc
  rw [show Sym.eval (r.envSig m) (.reg y) = (m.regs.getXReg y).toBitVec from rfl, hz] at this
  exact this


/-- **A register kept**: its counter bytes. -/
theorem crSame [Labels] {m m₁ m₂ : MachineData} {S : SState} (hm₁ : Match (r.envSig m) S m₁)
    (hS : Saved m₁ m₂) {y : XReg} (hy : calleeSaved y = true) (h : S.reg y = some (.reg y))
    {bs : List UInt8} (hz : (List.range 4).map (byteOf (m.regs.getXReg y).toBitVec) = bs) :
    (List.range 4).map (byteOf (m₂.regs.getXReg y).toBitVec) = bs := by
  rw [hS.1 y hy, hm₁.regs y _ h]
  exact hz

end

public section

variable (r : Run) [NativeRustcArm.Host]

/-- **`b18`**: layer 2's counter into X22 and its chain values from the raw signature, moved to
`12872`. -/
theorem l18 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r sdA (LL1 r) kn12 [] m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b19Offset ∧ PS r sdA (ch2 r 12872 :: LL1 r) kn18 (cr18 r) st.data)
      ⟨m, r.pc b18Offset⟩ := by
  have hP := h
  obtain ⟨hF, hSp, hL, hK, hC⟩ := h
  refine scall r hp hpre hc b18_in_code b18_next run_s18 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 12872) (b := 13520) (n := 648) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega) hP ?_
  intro m₁ m₂ hm₁ hF₁ hF₂ hS hB hout
  have hwf := r.envG_wf hpre hF (r.sig_mapped hpre hF).1 (r.sig_mapped hpre hF).2 (r.pre_sig hpre).2.2
  have hch := sigCopy r hpre hF hm₁ (o := 13520) (s := 4674) (n := 648) (by omega) (by omega)
    (by decide +kernel)
  have hB' : BytesAt m₂.dmem (r.off 12872) (slice r.sigBytes 4674 648) := by
    have hl : (slice r.sigBytes 4674 648).length = 648 := by simp [slice, r.hsig]
    rwa [bytesOf_eq hch hl] at hB
  have hSp₂ : Facts r m₂ (spillFacts r sdA) :=
    Facts.of_range r hpre (by fdec [sdA, sd12, sd6, sd5, LL1, LL0]) (a := 12872) (n := 648)
      (by omega) (by fdec [sdA, sd12, sd6, sd5, LL1, LL0]) hout
      (spillOfHolds r hm₁ (by decide +kernel) (by decide +kernel))
  have hL₂ := Facts.thru r hpre hm₁ hwf (frameWrites_all0 (by decide +kernel))
    (by fdec [LL1, LL0]) (by fdec [LL1, LL0]) (a := 12872) (n := 648) (by omega)
    (by fdec [LL1, LL0]) hout hL
  refine .done _ ⟨rfl, hF₂, hSp₂, Facts.cons r hB' hL₂, KR.after r hm₁ hS (by decide +kernel), ?_⟩
  intro p hp
  simp only [cr18, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  exact crLoad1 r hpre hF hm₁ hS (y := .X22) (o := 4670) (by decide) (by decide +kernel) (by omega)

/-- **`b19`**: layer 2's path nodes from the raw signature, the three counters reversed into X19,
X20 and X25, the chain values moved to `11576`. -/
theorem l19 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r sdA (ch2 r 12872 :: LL1 r) kn18 (cr18 r) m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b20Offset ∧ PS r sdA (ch2 r 11576 :: pa2 r :: LL1 r) kn19 (cr19 r) st.data)
      ⟨m, r.pc b19Offset⟩ := by
  have hF := h.1
  refine shop r hp hpre hc b19_in_code b19_next run_s19 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 11576) (b := 12872) (s := 4674) (n := 648) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Ln := [pa2 r]) (kn' := kn19) (cr' := cr19 r) h (by decide +kernel) (by decide +kernel)
    (by fdec [sdA, sd12, sd6, sd5]) (by fdec [sdA, sd12, sd6, sd5])
    (fun m₁ hm₁ ↦ Facts.cons r (sigCopy r hpre hF hm₁ (o := 6140) (s := 5322) (n := 324)
      (by omega) (by omega) (by decide +kernel)) (Facts.nil r m₁))
    (by fdec [LL1, LL0]) (by fdec [LL1, LL0]) (by decide +kernel) (by fdec [LL1, LL0])
    (by decide +kernel) ?_ ?_
  · intro m₁ m₂ hm₁ hS p hp
    simp only [cr19, cr23, cr25, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact crRevReg r hm₁ hS (y := .X19) (z := .X22) (by decide) (by decide +kernel)
        (h.2.2.2.2 (.X22, slice r.sigBytes 4670 4) (by simp [cr18]))
    · exact crRev0 r hm₁ hS (y := .X20) (o := 96) (by decide) (by decide +kernel)
        (h.2.2.1 (ctr1 r) (by simp [LL1, LL0])) (by simp [slice, r.hsig])
    · exact crRev0 r hm₁ hS (y := .X25) (o := 100) (by decide) (by decide +kernel)
        (h.2.2.1 (ctr0 r) (by simp [LL1, LL0])) (by simp [slice, r.hsig])
    · exact crSame r hm₁ hS (y := .X22) (by decide) (by decide +kernel)
        (h.2.2.2.2 (.X22, slice r.sigBytes 4670 4) (by simp [cr18]))
  · intro m₂ hm₂
    exact .done _ ⟨rfl, hm₂⟩

/-- **`b20`**: layer 2's chain values moved from `11576` to `10928`. -/
theorem l20 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r sdA (ch2 r 11576 :: (pa2 r :: LL1 r)) kn19 (cr19 r) m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b21Offset ∧ PS r sdA (ch2 r 10928 :: (pa2 r :: LL1 r)) kn19 (cr19 r) st.data)
      ⟨m, r.pc b20Offset⟩ := by
  refine shop r hp hpre hc b20_in_code b20_next run_s20 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 10928) (b := 11576) (s := 4674) (n := 648) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Ln := []) (kn' := kn19) (cr' := cr19 r) h (by decide +kernel) (by decide +kernel)
    (by fdec [sdA, sd12, sd6, sd5]) (by fdec [sdA, sd12, sd6, sd5]) (fun _ _ ↦ Facts.nil r _)
    (by fdec [LL1, LL0]) (by fdec [LL1, LL0]) (by decide +kernel) (by fdec [LL1, LL0])
    (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after' r hm₁ hS (by simp only [cr19, cr23, cr25, List.cons_append, List.nil_append, List.map_cons, List.map_nil]; decide +kernel) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b21`**: layer 2's chain values moved from `10928` to `10280`. -/
theorem l21 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r sdA (ch2 r 10928 :: (pa2 r :: LL1 r)) kn19 (cr19 r) m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b22Offset ∧ PS r sdA (ch2 r 10280 :: (pa2 r :: LL1 r)) kn19 (cr19 r) st.data)
      ⟨m, r.pc b21Offset⟩ := by
  refine shop r hp hpre hc b21_in_code b21_next run_s21 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 10280) (b := 10928) (s := 4674) (n := 648) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Ln := []) (kn' := kn19) (cr' := cr19 r) h (by decide +kernel) (by decide +kernel)
    (by fdec [sdA, sd12, sd6, sd5]) (by fdec [sdA, sd12, sd6, sd5]) (fun _ _ ↦ Facts.nil r _)
    (by fdec [LL1, LL0]) (by fdec [LL1, LL0]) (by decide +kernel) (by fdec [LL1, LL0])
    (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after' r hm₁ hS (by simp only [cr19, cr23, cr25, List.cons_append, List.nil_append, List.map_cons, List.map_nil]; decide +kernel) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b22`**: layer 2's chain values moved from `10280` to `12224`. -/
theorem l22 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r sdA (ch2 r 10280 :: (pa2 r :: LL1 r)) kn19 (cr19 r) m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b23Offset ∧ PS r sdA (ch2 r 12224 :: (pa2 r :: LL1 r)) kn19 (cr19 r) st.data)
      ⟨m, r.pc b22Offset⟩ := by
  refine shop r hp hpre hc b22_in_code b22_next run_s22 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 12224) (b := 10280) (s := 4674) (n := 648) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Ln := []) (kn' := kn19) (cr' := cr19 r) h (by decide +kernel) (by decide +kernel)
    (by fdec [sdA, sd12, sd6, sd5]) (by fdec [sdA, sd12, sd6, sd5]) (fun _ _ ↦ Facts.nil r _)
    (by fdec [LL1, LL0]) (by fdec [LL1, LL0]) (by decide +kernel) (by fdec [LL1, LL0])
    (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after' r hm₁ hS (by simp only [cr19, cr23, cr25, List.cons_append, List.nil_append, List.map_cons, List.map_nil]; decide +kernel) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

end

end Parse

end NativeRustcArm.SphincsVerifyProof
