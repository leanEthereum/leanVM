module

public import NativeRustcArm.SphincsVerify.Parse.Layers
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify.Part1
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify.Part2
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify.Part3
public meta import NativeRustcArm.SphincsVerify.Parse.Layers

/-!
# The parse's third layer: `b18` to `b22`

Layer 2's counter and chain values go to `36` and `112`, the pointer words the next blocks store
through are spilled (`sd18`), and its chain values go through the same chain of `memcpy`s, to
`15256`; `b19` copies its path nodes to `7112` and reverses the three counters into X19, X20 and
X21.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym LeanVM.Protocol.KeccakHash

namespace Parse

open NativeRustcArm.Sphincs.SphincsVerify

@[expose] public section

/-- The pointer words `b18` spills. -/
def sd18 : List (Nat × Nat) := [(24, 7452), (48, 732)]

/-- Layers 0 and 1 done. -/
def LL1 (r : Run) : List Fact := ch1 r 11256 :: pa1 r :: ctr1 r :: LL0 r

/-- The registers after `b18`. -/
def kn18 : List (XReg × Kind) :=
  [(.X19, .f 7212), (.X20, .s 0), (.X21, .f 7172), (.X22, .f 7492), (.X23, .f 15256),
    (.X24, .f 7412), (.X25, .f 7252), (.X26, .f 7372), (.X27, .f 7332), (.X28, .f 7292)]

/-- The registers after `b19`. -/
def kn19 : List (XReg × Kind) :=
  [(.X22, .f 7492), (.X23, .f 15256), (.X24, .f 7412), (.X25, .f 7252), (.X26, .f 7372),
    (.X27, .f 7332), (.X28, .f 7292)]

/-- The third counter, reversed, in X19. -/
def cr27 (r : Run) : List (XReg × List UInt8) := [(.X19, (slice r.sigBytes 5568 4).reverse)]

/-- The second and third counters, reversed, in X20 and X19. -/
def cr26 (r : Run) : List (XReg × List UInt8) :=
  cr27 r ++ [(.X20, (slice r.sigBytes 4664 4).reverse)]

/-- The counters, reversed, in X19, X20, X21. -/
def cr19 (r : Run) : List (XReg × List UInt8) :=
  cr26 r ++ [(.X21, (slice r.sigBytes 3760 4).reverse)]

end

set_option Elab.async false

sym_block run_s18 := exec b18 (stageS kn12 [])
sym_block run_s19 := exec b19 (stageS kn18 sd18)
sym_block run_s20 := exec b20 (stageS kn19 sd18)
sym_block run_s21 := exec b21 (stageS kn19 sd18)
sym_block run_s22 := exec b22 (stageS kn19 sd18)

public section

variable (r : Run)

/-- **A reversed frame word in a register.** -/
theorem crRev0 [Kraken.Labels] {m m₁ m₂ : MachineData} {S : SState} (hm₁ : Match (r.envSig m) S m₁)
    (hS : Saved m₁ m₂) {y : XReg} {o : Nat} (hy : calleeSaved y = true)
    (h : S.reg y = some (.un .rev .W32 (.load 0 o 4))) {bs : List UInt8}
    (hb : BytesAt m.dmem (r.off o) bs) (hl : bs.length = 4) :
    (List.range 4).map (byteOf (m₂.regs.getXReg y).toBitVec) = bs.reverse := by
  rw [hS.1 y hy, hm₁.regs y _ h]
  show (List.range 4).map (byteOf (UnOp.apply .rev .W32 ((r.envSig m).load 0 o 4))) = _
  rw [bytes_rev32_rev, bytes_load0G r hb hl (by omega)]

/-- **A register's bytes stored** at a frame offset. -/
theorem cfOfReg [Kraken.Labels] {m m₁ : MachineData} {S : SState} (hm₁ : Match (r.envSig m) S m₁)
    {y : XReg} {o : Nat} (hc : holdsW S.mem o 4 (.reg y) = true) (hle : o + 4 ≤ 16960)
    {bs : List UInt8} (hz : (List.range 4).map (byteOf (m.regs.getXReg y).toBitVec) = bs) :
    BytesAt m₁.dmem (r.off o) bs := by
  have := bytesAt_holds hm₁ (B := r.base) (sz := 16960) (o := o) (n := 4) rfl hle hc
  rw [show Sym.eval (r.envSig m) (.reg y) = (m.regs.getXReg y).toBitVec from rfl, hz] at this
  exact this


end

public section

variable (r : Run) [NativeRustcArm.Host]

/-- **`b18`**: layer 2's counter and chain values from the raw signature to `36` and `112`, the
pointer words spilled, the chain values moved to `16056`. -/
theorem l18 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r [] (LL1 r) kn12 [] m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b19Offset ∧ PS r sd18 (ch2 r 16056 :: ctr2 r :: LL1 r) kn18 [] st.data)
      ⟨m, r.pc b18Offset⟩ := by
  have hP := h
  obtain ⟨hF, hSp, hL, hK, hC⟩ := h
  refine scall r hp hpre hc b18_in_code b18_next run_s18 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 16056) (b := 112) (n := 800) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega) hP ?_
  intro m₁ m₂ hm₁ hF₁ hF₂ hS hB hout
  have hwf := r.envG_wf hpre hF (r.sig_mapped hpre hF).1 (r.sig_mapped hpre hF).2 (r.pre_sig hpre).2.2
  have hctr := sigCopy r hpre hF hm₁ (o := 36) (s := 5568) (n := 4) (by omega) (by omega)
    (by decide +kernel)
  have hch := sigCopy r hpre hF hm₁ (o := 112) (s := 5572) (n := 800) (by omega) (by omega)
    (by decide +kernel)
  have hB' : BytesAt m₂.dmem (r.off 16056) (slice r.sigBytes 5572 800) := by
    have hl : (slice r.sigBytes 5572 800).length = 800 := by simp [slice, r.hsig]
    rwa [bytesOf_eq hch hl] at hB
  have hSp₂ : Facts r m₂ (spillFacts r sd18) :=
    Facts.of_range r hpre (by fdec [sd18]) (a := 16056) (n := 800)
      (by omega) (by fdec [sd18]) hout
      (spillOfHolds r hm₁ (by decide +kernel) (by decide +kernel))
  have hL₂ := Facts.thru2 r hpre hm₁ hwf (frameWrites_all0 (by decide +kernel)) (Ln := [ctr2 r])
    (by fdec [LL1, LL0]) (by fdec [LL1, LL0]) (a := 16056) (n := 800) (by omega)
    (by fdec [LL1, LL0]) hout (Facts.cons r hctr (Facts.nil r m₁)) hL
  exact .done _ ⟨rfl, hF₂, hSp₂, Facts.cons r hB' hL₂, KR.after r hm₁ hS (by decide +kernel),
    fun _ h ↦ by simp at h⟩

/-- **`b19`**: layer 2's path nodes from the raw signature to `7112`, the three counters reversed
into X19, X20 and X21, the chain values moved to `14456`. -/
theorem l19 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r sd18 (ch2 r 16056 :: ctr2 r :: LL1 r) kn18 [] m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b20Offset ∧ PS r sd18 (ch2 r 14456 :: pa2 r :: ctr2 r :: LL1 r) kn19 (cr19 r) st.data)
      ⟨m, r.pc b19Offset⟩ := by
  have hF := h.1
  refine shop r hp hpre hc b19_in_code b19_next run_s19 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 14456) (b := 16056) (s := 5572) (n := 800) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Ln := [pa2 r]) (kn' := kn19) (cr' := cr19 r) h (by decide +kernel) (by decide +kernel)
    (by fdec [sd18]) (by fdec [sd18])
    (fun m₁ hm₁ ↦ Facts.cons r (sigCopy r hpre hF hm₁ (o := 7112) (s := 6372) (n := 400)
      (by omega) (by omega) (by decide +kernel)) (Facts.nil r m₁))
    (by fdec [LL1, LL0]) (by fdec [LL1, LL0]) (by decide +kernel) (by fdec [LL1, LL0])
    (by decide +kernel) ?_ ?_
  · intro m₁ m₂ hm₁ hS p hp
    simp only [cr19, cr26, cr27, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact crRev0 r hm₁ hS (y := .X19) (o := 36) (by decide) (by decide +kernel)
        (h.2.2.1 (ctr2 r) (by simp)) (by simp [slice, r.hsig])
    · exact crRev0 r hm₁ hS (y := .X20) (o := 40) (by decide) (by decide +kernel)
        (h.2.2.1 (ctr1 r) (by simp [LL1, LL0])) (by simp [slice, r.hsig])
    · exact crRev0 r hm₁ hS (y := .X21) (o := 56) (by decide) (by decide +kernel)
        (h.2.2.1 (ctr0 r) (by simp [LL1, LL0])) (by simp [slice, r.hsig])
  · intro m₂ hm₂
    exact .done _ ⟨rfl, hm₂⟩

/-- **`b20`**: layer 2's chain values moved from `14456` to `13656`. -/
theorem l20 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r sd18 (ch2 r 14456 :: (pa2 r :: ctr2 r :: LL1 r)) kn19 (cr19 r) m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b21Offset ∧ PS r sd18 (ch2 r 13656 :: (pa2 r :: ctr2 r :: LL1 r)) kn19 (cr19 r) st.data)
      ⟨m, r.pc b20Offset⟩ := by
  refine shop r hp hpre hc b20_in_code b20_next run_s20 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 13656) (b := 14456) (s := 5572) (n := 800) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Ln := []) (kn' := kn19) (cr' := cr19 r) h (by decide +kernel) (by decide +kernel)
    (by fdec [sd18]) (by fdec [sd18]) (fun _ _ ↦ Facts.nil r _)
    (by fdec [LL1, LL0]) (by fdec [LL1, LL0]) (by decide +kernel) (by fdec [LL1, LL0])
    (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after' r hm₁ hS (by simp only [cr19, cr26, cr27, List.cons_append, List.nil_append, List.map_cons, List.map_nil]; decide +kernel) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b21`**: layer 2's chain values moved from `13656` to `12856`. -/
theorem l21 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r sd18 (ch2 r 13656 :: (pa2 r :: ctr2 r :: LL1 r)) kn19 (cr19 r) m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b22Offset ∧ PS r sd18 (ch2 r 12856 :: (pa2 r :: ctr2 r :: LL1 r)) kn19 (cr19 r) st.data)
      ⟨m, r.pc b21Offset⟩ := by
  refine shop r hp hpre hc b21_in_code b21_next run_s21 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 12856) (b := 13656) (s := 5572) (n := 800) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Ln := []) (kn' := kn19) (cr' := cr19 r) h (by decide +kernel) (by decide +kernel)
    (by fdec [sd18]) (by fdec [sd18]) (fun _ _ ↦ Facts.nil r _)
    (by fdec [LL1, LL0]) (by fdec [LL1, LL0]) (by decide +kernel) (by fdec [LL1, LL0])
    (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after' r hm₁ hS (by simp only [cr19, cr26, cr27, List.cons_append, List.nil_append, List.map_cons, List.map_nil]; decide +kernel) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b22`**: layer 2's chain values moved from `12856` to `15256`. -/
theorem l22 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r sd18 (ch2 r 12856 :: (pa2 r :: ctr2 r :: LL1 r)) kn19 (cr19 r) m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b23Offset ∧ PS r sd18 (ch2 r 15256 :: (pa2 r :: ctr2 r :: LL1 r)) kn19 (cr19 r) st.data)
      ⟨m, r.pc b22Offset⟩ := by
  refine shop r hp hpre hc b22_in_code b22_next run_s22 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 15256) (b := 12856) (s := 5572) (n := 800) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Ln := []) (kn' := kn19) (cr' := cr19 r) h (by decide +kernel) (by decide +kernel)
    (by fdec [sd18]) (by fdec [sd18]) (fun _ _ ↦ Facts.nil r _)
    (by fdec [LL1, LL0]) (by fdec [LL1, LL0]) (by decide +kernel) (by fdec [LL1, LL0])
    (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after' r hm₁ hS (by simp only [cr19, cr26, cr27, List.cons_append, List.nil_append, List.map_cons, List.map_nil]; decide +kernel) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

end

end Parse

end NativeRustcArm.SphincsVerifyProof
