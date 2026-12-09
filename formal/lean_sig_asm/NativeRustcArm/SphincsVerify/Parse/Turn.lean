module

public import NativeRustcArm.SphincsVerify.Parse.Entry
public import NativeRustcArm.SphincsVerify.Compose
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify.Part0
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify.Part1

/-!
# One turn of the openings' loop (`b3` to `b6`)

Turn `c` copies the raw opening `c` (the secret, then the path: 198 bytes at `18 + 198 c` of the
signature) into rustc's layout (the path, then the secret) at `10520 + 198 c`, by direct copies
into scratch and three `memcpy`s. Its blocks run with the raw opening as region 1.
-/

namespace NativeRustcArm.SphincsVerifyProof.Parse

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym NativeRustcArm.Sphincs.SphincsVerify
  LeanVM.Protocol.KeccakHash

@[expose] public section

/-- `b3`, `b4`: the frame and the raw opening, X25 its byte `90`. -/
def openS : SState := init [(25776, true), (198, false)] (.ptr 0 0)
  [(.X29, .ptr 0 25680), (.X25, .ptr 1 90), (.X22, .ptr 0 23840), (.X21, .ptr 0 22544),
   (.X23, .ptr 0 92), (.X26, .ptr 0 10520)]

/-- `b5`, `b6`: the frame. -/
def open5S : SState := init [(25776, true)] (.ptr 0 0)
  [(.X29, .ptr 0 25680), (.X26, .ptr 0 10520)]

end

set_option Elab.async false

sym_block run_b3 := exec b3 openS
sym_block run_b4 := exec b4 openS
sym_block run_b5 := exec b5 open5S
sym_block run_b6 := exec b6 open5S

public section

theorem bytesOf_eq {d : DataMem} {a : BitVec 64} {bs : List UInt8} {n : Nat} (h : BytesAt d a bs)
    (hl : bs.length = n) : bytesOf d a n = bs := by
  subst hl
  exact bytesOf_of_bytesAt h

theorem wrap_add (c : Nat) :
    BitVec.ofNat 64 (2 ^ 64 - 5544 + 198 * c) + BitVec.ofNat 64 5544 = BitVec.ofNat 64 (198 * c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod,
    show 2 ^ 64 - 5544 + 198 * c + 5544 = 198 * c + 2 ^ 64 by omega, Nat.add_mod_right]

theorem next_x28 (c : Nat) :
    BitVec.ofNat 64 (2 ^ 64 - 5544 + 198 * c) + 198#64 =
      BitVec.ofNat 64 (2 ^ 64 - 5544 + 198 * (c + 1)) := by
  rw [show 198#64 = BitVec.ofNat 64 198 from rfl, ← BitVec.ofNat_add,
    show 2 ^ 64 - 5544 + 198 * c + 198 = 2 ^ 64 - 5544 + 198 * (c + 1) by omega]

theorem x28_nz {c : Nat} (hc : c < 27) :
    (BitVec.ofNat 64 (2 ^ 64 - 5544 + 198 * (c + 1)) == 0#64) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  have hv : 2 ^ 64 - 5544 + 198 * (c + 1) < 2 ^ 64 := by omega
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at this
  simp at this

theorem x28_z : BitVec.ofNat 64 (2 ^ 64 - 5544 + 198 * (27 + 1)) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, show 2 ^ 64 - 5544 + 198 * (27 + 1) = 2 ^ 64 by omega, Nat.mod_self]
  simp

/-- Linear arithmetic of addresses (`BitVec.ofNat`, modulo `2 ^ 64`). -/
macro "bv_lin" : tactic => `(tactic| (
  have hbase := Run.base_lt _
  try simp only [Run.off, Run.sigPtr]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
    Int.toNat_natCast, Int.toNat_ofNat]
  omega))

variable (r : Run) [Labels]

/-- **The frame and a slice of the raw signature** make a well-formed environment. -/
theorem wf_wire (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {s k : Nat}
    (hs : s + k ≤ 9930) (hk : 0 < k) : (r.envG m [(r.sigPtr + BitVec.ofNat 64 s, k)]).WF := by
  obtain ⟨hmap, hnw⟩ := sig_reg r hpre hF.2.2.2.1 hs hk
  refine r.envG_wf hpre hF hmap hnw ?_
  have hA := (r.pre_sig hpre).2.2
  have hw := (r.pre_sig hpre).2.1
  unfold Apart NoWrap at *
  rw [Sym.toNat_add_ofNat _ _ (by omega)]
  omega

/-- A slice of the raw signature, in any state of the frame. -/
theorem wire_bytes (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {s k : Nat}
    (hs : s + k ≤ 9930) :
    BytesAt m.dmem (r.sigPtr + BitVec.ofNat 64 s) (slice r.sigBytes s k) :=
  bytesAt_sub (r.sig_bytesAt hpre hF) (by rw [r.hsig]; exact hs)

/-- **The openings' blocks start from a state of the loop**: the frame and the raw opening. -/
theorem match_open (hpre : r.Pre) {c : Nat} {m : MachineData} (hF : r.Frame m)
    (hR : r.OpenRegs c m) :
    Match (r.envG m [(r.sigPtr + BitVec.ofNat 64 (18 + 198 * c), 198)]) openS m := by
  obtain ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩ := hR
  refine r.match_frameG hpre hF ⟨hF.2.1.trans (Run.eval_ptr0G r 25680).symm, ?_, ?_, ?_, ?_, ?_,
    trivial⟩ trivial trivial trivial
  · show _ = Sym.eval _ (.ptr 1 ((90 : Nat) : Int))
    rw [Run.eval_ptr1G, h25, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 18 + 198 * c + 90 = 108 + 198 * c by omega]
  · show _ = Sym.eval _ (.ptr 0 ((23840 : Nat) : Int))
    rw [Run.eval_ptr0G, h22]
  · show _ = Sym.eval _ (.ptr 0 ((22544 : Nat) : Int))
    rw [Run.eval_ptr0G, h21]
  · show _ = Sym.eval _ (.ptr 0 ((92 : Nat) : Int))
    rw [Run.eval_ptr0G, h23]
  · show _ = Sym.eval _ (.ptr 0 ((10520 : Nat) : Int))
    rw [Run.eval_ptr0G, h26]

/-- A register after a block and a call, in the block's symbolic value. -/
theorem regs_after {env : Env} {S : SState} {m₁ m₂ : MachineData} (hm : Match env S m₁)
    (hS : Saved m₁ m₂) {y : XReg} (hy : calleeSaved y = true) {e : Sym} (h : S.reg y = some e) :
    (m₂.regs.getXReg y).toBitVec = e.eval env := by
  rw [hS.1 y hy]
  exact hm.regs y e h

omit [Labels] in
theorem length_openPre {c : Nat} (hc : c ≤ 28) : (r.openPre c).length = 198 * c :=
  ParseMem.length_openingsB r.hsig hc

/-- **What the loop keeps through a block** that writes none of it. -/
theorem OpenMem.of_block (hpre : r.Pre) {c : Nat} (hc : c ≤ 28) {m m₁ : MachineData}
    {rs : List (BitVec 64 × Nat)} {S : SState} (hm : Match (r.envG m rs) S m₁)
    (hwf : (r.envG m rs).WF) (hfw : S.mem.all (·.r == 0) = true)
    (hn1 : Run.noWriteIn S 56 36 = true) (hn2 : Run.noWriteIn S 48 8 = true)
    (hn3 : Run.noWriteIn S 10024 18 = true) (hn4 : Run.noWriteIn S 10520 (198 * c) = true)
    (h : r.OpenMem c m.dmem) : r.OpenMem c m₁.dmem := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have l := length_openPre r hc
  refine ⟨r.bytesAt_keptG hpre hm hwf (by rw [r.hpk]; omega) h1 hfw (by rw [r.hpk]; exact hn1),
    r.bytesAt_keptG hpre hm hwf (by simp [length_wordBytes]) h2 hfw (by simp [length_wordBytes]; exact hn2),
    r.bytesAt_keptG hpre hm hwf (by rw [r.length_randomizer]; omega) h3 hfw
      (by rw [r.length_randomizer]; exact hn3),
    r.bytesAt_keptG hpre hm hwf (by omega) h4 hfw (by rw [l]; exact hn4)⟩

/-- **What the loop keeps through a call** that changes only `a .. a + n`. -/
theorem OpenMem.of_call (hpre : r.Pre) {c : Nat} (hc : c ≤ 28) {m m₁ : MachineData} {a n : Nat}
    (ha : a + n ≤ 25776) (hout : SameOutside m.dmem m₁.dmem (InRange (r.off a) n))
    (d1 : 92 ≤ a ∨ a + n ≤ 56) (d2 : 56 ≤ a ∨ a + n ≤ 48) (d3 : 10042 ≤ a ∨ a + n ≤ 10024)
    (d4 : 10520 + 198 * c ≤ a ∨ a + n ≤ 10520) (h : r.OpenMem c m.dmem) : r.OpenMem c m₁.dmem := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have l := length_openPre r hc
  refine ⟨keep r hpre h1 hout r.hpk (by omega) (by omega) ha,
    keep r hpre h2 hout (L := 8) (by simp [length_wordBytes]) (by omega) (by omega) ha,
    keep r hpre h3 hout (L := 18) r.length_randomizer (by omega) (by omega) ha,
    keep r hpre h4 hout (L := 198 * c) l (by omega) (by omega) ha⟩

end

public section

variable (r : Run) [NativeRustcArm.Host]

/-- After the first `memcpy` of a turn: the path copied to `92`. -/
def MidA (c : Nat) (m : MachineData) : Prop :=
  r.Frame m ∧ r.OpenMem c m.dmem ∧ r.OpenRegs c m ∧
    BytesAt m.dmem (r.off 92) (slice r.sigBytes (36 + 198 * c) 180)

/-- After the second `memcpy` of a turn: the opening in rustc's layout at `23840`. -/
def MidB (c : Nat) (m : MachineData) : Prop :=
  r.Frame m ∧ r.OpenMem c m.dmem ∧ r.OpenRegs c m ∧
    BytesAt m.dmem (r.off 23840) (ParseMem.obytesB r.sigBytes c)

/-- **A turn, first part**: `b3` and the `memcpy` of the path. -/
theorem turnA (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {c : Nat} (hcl : c < 28)
    {m : MachineData} (h : r.AtOpen c m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b4Offset ∧ MidA r c st.data) ⟨m, r.pc b3Offset⟩ := by
  have hR := h.2.2
  obtain ⟨hF, hOM, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩ := h
  have hwf := wf_wire r hpre hF (s := 18 + 198 * c) (k := 198) (by omega) (by omega)
  have hb0 : (r.envG m [(r.sigPtr + BitVec.ofNat 64 (18 + 198 * c), 198)]).regions[0]? =
      some (r.base, 25776) := rfl
  have hm := match_open r hpre hF hR
  have hw1 := wire_bytes r hpre hF (s := 36 + 198 * c) (k := 180) (by omega)
  refine r.pmemcpy hp hpre hc (rs := [(r.sigPtr + BitVec.ofNat 64 (18 + 198 * c), 198)])
    b3_in_code b3_next run_b3 hF hwf hm (by decide) (by decide) (by decide) (a := 92) (b := 23840)
    (n := 180) (fun m₁ hm₁ ↦ (hm₁.regs .X0 _ rfl).trans (Run.eval_ptr0G r 92))
    (fun m₁ hm₁ ↦ (hm₁.regs .X1 _ rfl).trans (Run.eval_ptr0G r 23840))
    (fun m₁ hm₁ ↦ x2_lit hm₁ rfl (by omega)) (by omega) (by omega) (by omega) ?_
  intro m₁ m₂ hm₁ hF₁ hF₂ hS hB hout
  have hpath₁ : BytesAt m₁.dmem (r.off 23840) (slice r.sigBytes (36 + 198 * c) 180) := by
    have := copy hm₁ hb0 (o := 23840) (r' := 1) (o' := 18) (n := 180) (by decide) (by decide)
      (bs := slice r.sigBytes (36 + 198 * c) 180) (by simp [slice, r.hsig]; omega) (by
        have e : r.sigPtr + BitVec.ofNat 64 (18 + 198 * c) + BitVec.ofNat 64 18 =
            r.sigPtr + BitVec.ofNat 64 (36 + 198 * c) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          congr 2
          omega
        show BytesAt m.dmem (r.sigPtr + BitVec.ofNat 64 (18 + 198 * c) + BitVec.ofNat 64 18) _
        rw [e]
        exact hw1)
    exact this
  have hB' : BytesAt m₂.dmem (r.off 92) (slice r.sigBytes (36 + 198 * c) 180) := by
    rwa [bytesOf_eq hpath₁ (by simp [slice, r.hsig]; omega)] at hB
  have hOM₁ : r.OpenMem c m₁.dmem :=
    OpenMem.of_block r hpre (by omega) hm₁ hwf (by decide) (by decide) (by decide) (by decide)
      (noWriteIn_mono (by decide : Run.noWriteIn _ 10520 5544 = true) le_rfl (by omega)) hOM
  have hOM₂ : r.OpenMem c m₂.dmem :=
    OpenMem.of_call r hpre (by omega) (a := 92) (n := 180) (by omega) hout (by omega) (by omega)
      (by omega) (by omega) hOM₁
  have hR₂ : r.OpenRegs c m₂ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (regs_after hm₁ hS (e := .reg .X19) rfl rfl).trans h19
    · exact (regs_after hm₁ hS (e := .reg .X20) rfl rfl).trans h20
    · exact (regs_after hm₁ hS (e := .ptr 0 ((22544 : Nat) : Int)) rfl rfl).trans (Run.eval_ptr0G r 22544)
    · exact (regs_after hm₁ hS (e := .ptr 0 ((23840 : Nat) : Int)) rfl rfl).trans (Run.eval_ptr0G r 23840)
    · exact (regs_after hm₁ hS (e := .ptr 0 ((92 : Nat) : Int)) rfl rfl).trans (Run.eval_ptr0G r 92)
    · exact (regs_after hm₁ hS (e := .reg .X24) rfl rfl).trans h24
    · refine (regs_after hm₁ hS (e := .ptr 1 ((90 : Nat) : Int)) rfl rfl).trans ?_
      rw [Run.eval_ptr1G, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 18 + 198 * c + 90 = 108 + 198 * c by omega]
    · exact (regs_after hm₁ hS (e := .ptr 0 ((10520 : Nat) : Int)) rfl rfl).trans (Run.eval_ptr0G r 10520)
    · exact (regs_after hm₁ hS (e := .reg .X27) rfl rfl).trans h27
    · exact (regs_after hm₁ hS (e := .reg .X28) rfl rfl).trans h28
  exact .done _ ⟨rfl, hF₂, hOM₂, hR₂, hB'⟩

/-- **A turn, second part**: `b4`, the secret, and the `memcpy` of the opening. -/
theorem turnB (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {c : Nat} (hcl : c < 28)
    {m₂ : MachineData} (h : MidA r c m₂) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b5Offset ∧ MidB r c st.data) ⟨m₂, r.pc b4Offset⟩ := by
  obtain ⟨hF₂, hOM₂, hR₂, hB'⟩ := h
  obtain ⟨g19, g20, g21, g22, g23, g24, g25, g26, g27, g28⟩ := hR₂
  have hwf₂ := wf_wire r hpre hF₂ (s := 18 + 198 * c) (k := 198) (by omega) (by omega)
  have hb0₂ : (r.envG m₂ [(r.sigPtr + BitVec.ofNat 64 (18 + 198 * c), 198)]).regions[0]? =
      some (r.base, 25776) := rfl
  have hm₃ := match_open r hpre hF₂ ⟨g19, g20, g21, g22, g23, g24, g25, g26, g27, g28⟩
  have hw2 := wire_bytes r hpre hF₂ (s := 18 + 198 * c) (k := 18) (by omega)
  refine r.pmemcpy hp hpre hc (rs := [(r.sigPtr + BitVec.ofNat 64 (18 + 198 * c), 198)])
    b4_in_code b4_next run_b4 hF₂ hwf₂ hm₃ (by decide) (by decide) (by decide) (a := 23840) (b := 92)
    (n := 198) (fun m₁ hm₁ ↦ (hm₁.regs .X0 _ rfl).trans (Run.eval_ptr0G r 23840))
    (fun m₁ hm₁ ↦ (hm₁.regs .X1 _ rfl).trans (Run.eval_ptr0G r 92))
    (fun m₁ hm₁ ↦ x2_lit hm₁ rfl (by omega)) (by omega) (by omega) (by omega) ?_
  intro m₃ m₄ hm₃' hF₃ hF₄ hS₂ hB₂ hout₂
  have hsec : BytesAt m₃.dmem (r.off 272) (slice r.sigBytes (18 + 198 * c) 18) := by
    have := copy hm₃' hb0₂ (o := 272) (r' := 1) (o' := 0) (n := 18) (by decide) (by decide)
      (bs := slice r.sigBytes (18 + 198 * c) 18) (by simp [slice, r.hsig]; omega) (by
        show BytesAt m₂.dmem (r.sigPtr + BitVec.ofNat 64 (18 + 198 * c) + BitVec.ofNat 64 0) _
        rw [add_ofNat_zero]
        exact hw2)
    exact this
  have hl180 : (slice r.sigBytes (36 + 198 * c) 180).length = 180 := by
    simp [slice, r.hsig]; omega
  have hpath₃ : BytesAt m₃.dmem (r.off 92) (slice r.sigBytes (36 + 198 * c) 180) :=
    r.bytesAt_keptG hpre hm₃' hwf₂ (by omega) hB' (by decide) (by rw [hl180]; decide)
  have hcat : BytesAt m₃.dmem (r.off 92)
      (slice r.sigBytes (36 + 198 * c) 180 ++ slice r.sigBytes (18 + 198 * c) 18) :=
    bytesAt_cat (r := r) (o := 92) (n := 180) (by simp [slice, r.hsig]; omega) hpath₃ hsec
  have hlen198 : (slice r.sigBytes (36 + 198 * c) 180 ++ slice r.sigBytes (18 + 198 * c) 18).length
      = 198 := by simp [slice, r.hsig]; omega
  have hB₂' : BytesAt m₄.dmem (r.off 23840)
      (slice r.sigBytes (36 + 198 * c) 180 ++ slice r.sigBytes (18 + 198 * c) 18) := by
    rwa [bytesOf_eq hcat hlen198] at hB₂
  have hOM₃ : r.OpenMem c m₃.dmem :=
    OpenMem.of_block r hpre (by omega) hm₃' hwf₂ (by decide) (by decide) (by decide) (by decide)
      (noWriteIn_mono (by decide : Run.noWriteIn _ 10520 5544 = true) le_rfl (by omega)) hOM₂
  have hOM₄ : r.OpenMem c m₄.dmem :=
    OpenMem.of_call r hpre (by omega) (a := 23840) (n := 198) (by omega) hout₂ (by omega)
      (by omega) (by omega) (by omega) hOM₃
  have hR₄ : r.OpenRegs c m₄ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (regs_after hm₃' hS₂ (e := .reg .X19) rfl rfl).trans g19
    · exact (regs_after hm₃' hS₂ (e := .reg .X20) rfl rfl).trans g20
    · exact (regs_after hm₃' hS₂ (e := .ptr 0 ((22544 : Nat) : Int)) rfl rfl).trans (Run.eval_ptr0G r 22544)
    · exact (regs_after hm₃' hS₂ (e := .ptr 0 ((23840 : Nat) : Int)) rfl rfl).trans (Run.eval_ptr0G r 23840)
    · exact (regs_after hm₃' hS₂ (e := .ptr 0 ((92 : Nat) : Int)) rfl rfl).trans (Run.eval_ptr0G r 92)
    · exact (regs_after hm₃' hS₂ (e := .reg .X24) rfl rfl).trans g24
    · refine (regs_after hm₃' hS₂ (e := .ptr 1 ((90 : Nat) : Int)) rfl rfl).trans ?_
      rw [Run.eval_ptr1G, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 18 + 198 * c + 90 = 108 + 198 * c by omega]
    · exact (regs_after hm₃' hS₂ (e := .ptr 0 ((10520 : Nat) : Int)) rfl rfl).trans (Run.eval_ptr0G r 10520)
    · exact (regs_after hm₃' hS₂ (e := .reg .X27) rfl rfl).trans g27
    · exact (regs_after hm₃' hS₂ (e := .reg .X28) rfl rfl).trans g28
  exact .done _ ⟨rfl, hF₄, hOM₄, hR₄, hB₂'⟩

/-- **A turn, last part**: `b5` with the last `memcpy`, and `b6`. -/
theorem turnC (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {c : Nat} (hcl : c < 28)
    {m₄ : MachineData} (h : MidB r c m₄) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      (st.pc = r.pc b3Offset ∧ r.AtOpen (c + 1) st.data ∧ c + 1 < 28) ∨
      (st.pc = r.pc b7Offset ∧ r.AtOpen 28 st.data ∧ c + 1 = 28))
      ⟨m₄, r.pc b5Offset⟩ := by
  obtain ⟨hF₄, hOM₄, hR₄, hB₂'⟩ := h
  unfold ParseMem.obytesB at hB₂'
  obtain ⟨k19, k20, k21, k22, k23, k24, k25, k26, k27, k28⟩ := hR₄
  have hwf₄ := r.frame_wf hpre hF₄ (fun _ ↦ 0)
  have hm₅ : Match (r.envG m₄ []) open5S m₄ :=
    r.match_frame hpre hF₄ (known := [(.X29, .ptr 0 25680), (.X26, .ptr 0 10520)])
      ⟨hF₄.2.1.trans (Run.eval_ptr0G r (m := m₄) (rs := []) 25680).symm,
        k26.trans (Run.eval_ptr0G r (m := m₄) (rs := []) 10520).symm, trivial⟩ trivial trivial trivial
  refine r.pmemcpy hp hpre hc (rs := []) b5_in_code b5_next run_b5 hF₄ hwf₄ hm₅ (by decide)
    (by decide) (by decide) (a := 10520 + 198 * c) (b := 23840) (n := 198) (fun m₁ hm₁ ↦ ?_)
    (fun m₁ hm₁ ↦ (hm₁.regs .X1 _ rfl).trans (Run.eval_ptr0G r (m := m₄) (rs := []) 23840))
    (fun m₁ hm₁ ↦ x2_lit hm₁ rfl (by omega)) (by omega) (by omega) (by omega) ?_
  · have e := hm₁.regs .X0 _ rfl
    simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64] at e
    unfold Run.RegIs
    rw [e]
    have e28 : (r.envG m₄ []).regs .X28 = BitVec.ofNat 64 (2 ^ 64 - 5544 + 198 * c) := k28
    have e19 : (r.envG m₄ []).regs .X19 = BitVec.ofNat 64 5544 := k19
    have eb : (r.envG m₄ []).base 0 = r.base := rfl
    rw [eb, e28, e19, BitVec.add_assoc, wrap_add, show BitVec.ofInt 64 10520 = BitVec.ofNat 64 10520 from rfl, Run.off,
      BitVec.add_assoc, ← BitVec.ofNat_add]
  intro m₅ m₆ hm₅' hF₅ hF₆ hS₃ hB₃ hout₃
  have hl198 : (slice r.sigBytes (36 + 198 * c) 180 ++ slice r.sigBytes (18 + 198 * c) 18).length
      = 198 := by simp [slice, r.hsig]; omega
  have hB5 : BytesAt m₅.dmem (r.off 23840)
      (slice r.sigBytes (36 + 198 * c) 180 ++ slice r.sigBytes (18 + 198 * c) 18) :=
    r.bytesAt_keptG hpre hm₅' hwf₄ (by omega) hB₂' (by decide) (by rw [hl198]; decide)
  have hB6 : BytesAt m₆.dmem (r.off (10520 + 198 * c)) (ParseMem.obytesB r.sigBytes c) := by
    rwa [bytesOf_eq hB5 hl198] at hB₃
  have hOM₅ : r.OpenMem c m₅.dmem :=
    OpenMem.of_block r hpre (by omega) hm₅' hwf₄ (by decide) (by decide) (by decide) (by decide)
      (noWriteIn_mono (by decide : Run.noWriteIn _ 10520 5544 = true) le_rfl (by omega)) hOM₄
  have hOM₆ : r.OpenMem c m₆.dmem :=
    OpenMem.of_call r hpre (by omega) (a := 10520 + 198 * c) (n := 198) (by omega) hout₃
      (by omega) (by omega) (by omega) (by omega) hOM₅
  have hOM₆' : r.OpenMem (c + 1) m₆.dmem := by
    obtain ⟨o1, o2, o3, o4⟩ := hOM₆
    refine ⟨o1, o2, o3, ?_⟩
    have hcat := bytesAt_cat (r := r) (o := 10520) (n := 198 * c) (length_openPre r (by omega)) o4
      hB6
    have e : r.openPre (c + 1) = r.openPre c ++ ParseMem.obytesB r.sigBytes c := by
      unfold Run.openPre
      rw [List.range_succ, List.map_append, List.flatten_append]
      simp
    rw [e]
    exact hcat
  have g19 := (regs_after hm₅' hS₃ (y := .X19) (e := .reg .X19) rfl rfl).trans k19
  have g20 := (regs_after hm₅' hS₃ (y := .X20) (e := .reg .X20) rfl rfl).trans k20
  have g21 := (regs_after hm₅' hS₃ (y := .X21) (e := .reg .X21) rfl rfl).trans k21
  have g22 := (regs_after hm₅' hS₃ (y := .X22) (e := .reg .X22) rfl rfl).trans k22
  have g23 := (regs_after hm₅' hS₃ (y := .X23) (e := .reg .X23) rfl rfl).trans k23
  have g24 := (regs_after hm₅' hS₃ (y := .X24) (e := .reg .X24) rfl rfl).trans k24
  have g25 := (regs_after hm₅' hS₃ (y := .X25) (e := .reg .X25) rfl rfl).trans k25
  have g26 := (regs_after hm₅' hS₃ (y := .X26) (e := .ptr 0 ((10520 : Nat) : Int)) rfl rfl).trans
    (Run.eval_ptr0G r (m := m₄) (rs := []) 10520)
  have g27 := (regs_after hm₅' hS₃ (y := .X27) (e := .reg .X27) rfl rfl).trans k27
  have g28 := (regs_after hm₅' hS₃ (y := .X28) (e := .reg .X28) rfl rfl).trans k28
  have hwf₆ := r.frame_wf hpre hF₆ (fun _ ↦ 0)
  have hm₆ : Match (r.envG m₆ []) open5S m₆ :=
    r.match_frame hpre hF₆ (known := [(.X29, .ptr 0 25680), (.X26, .ptr 0 10520)])
      ⟨hF₆.2.1.trans (Run.eval_ptr0G r (m := m₆) (rs := []) 25680).symm,
        g26.trans (Run.eval_ptr0G r (m := m₆) (rs := []) 10520).symm, trivial⟩ trivial trivial trivial
  refine r.pcond hp hpre b6_in_code b6_next (List.cons_ne_nil _ _) run_b6 hF₆ hwf₆ hm₆ (by decide)
    (by decide) (by decide) fun m₇ hm₇ hF₇ ↦ ?_
  have hOM₇ : r.OpenMem (c + 1) m₇.dmem :=
    OpenMem.of_block r hpre (by omega) hm₇ hwf₆ (by decide) (by decide) (by decide) (by decide)
      (noWriteIn_mono (by decide : Run.noWriteIn _ 10520 5544 = true) le_rfl (by omega)) hOM₆'
  have hR₇ : r.OpenRegs (c + 1) m₇ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hm₇.regs .X19 (.reg .X19) rfl).trans g19
    · exact (hm₇.regs .X20 (.reg .X20) rfl).trans g20
    · exact (hm₇.regs .X21 (.reg .X21) rfl).trans g21
    · exact (hm₇.regs .X22 (.reg .X22) rfl).trans g22
    · exact (hm₇.regs .X23 (.reg .X23) rfl).trans g23
    · exact (hm₇.regs .X24 (.reg .X24) rfl).trans g24
    · have e := hm₇.regs .X25 _ rfl
      simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64] at e
      have e25 : (r.envG m₆ []).regs .X25 = r.sigPtr + BitVec.ofNat 64 (108 + 198 * c) := g25
      unfold Run.RegIs
      rw [e, e25, BitVec.add_assoc, show 198#64 = BitVec.ofNat 64 198 from rfl,
        ← BitVec.ofNat_add, show 108 + 198 * c + 198 = 108 + 198 * (c + 1) by omega]
    · exact (hm₇.regs .X26 _ rfl).trans (Run.eval_ptr0G r (m := m₆) (rs := []) 10520)
    · exact (hm₇.regs .X27 (.reg .X27) rfl).trans g27
    · have e := hm₇.regs .X28 _ rfl
      simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64] at e
      have e28 : (r.envG m₆ []).regs .X28 = BitVec.ofNat 64 (2 ^ 64 - 5544 + 198 * c) := g28
      unfold Run.RegIs
      rw [e, e28, show 198#64 = BitVec.ofNat 64 198 from rfl, ← BitVec.ofNat_add,
        show 2 ^ 64 - 5544 + 198 * c + 198 = 2 ^ 64 - 5544 + 198 * (c + 1) by omega]
  have e28 : (r.envG m₆ []).regs .X28 = BitVec.ofNat 64 (2 ^ 64 - 5544 + 198 * c) := g28
  refine ⟨fun htrue ↦ ?_, fun hfalse ↦ ?_⟩
  · sym_simp at htrue
    rw [e28, next_x28] at htrue
    by_cases h27 : c = 27
    · subst h27
      rw [x28_z] at htrue
      simp at htrue
    · have hlt : c + 1 < 28 := by omega
      rw [hp.label NativeRustcArm.Sphincs.SphincsVerify.label_3_at]
      exact .done _ (Or.inl ⟨rfl, ⟨hF₇, hOM₇, hR₇⟩, hlt⟩)
  · sym_simp at hfalse
    rw [e28, next_x28] at hfalse
    by_cases h27 : c = 27
    · subst h27
      exact .done _ (Or.inr ⟨rfl, ⟨hF₇, hOM₇, hR₇⟩, rfl⟩)
    · rw [x28_nz (by omega)] at hfalse
      simp at hfalse

omit [NativeRustcArm.Host] in
/-- **A counted loop**: from turn `j < N` in `P j`, each turn reaches the exit `Q` or turn
`j + 1 < N`. -/
theorem count_loop {σ : Type} {tr : σ → (σ → Prop) → Prop} {Q : σ → Prop} {P : Nat → σ → Prop}
    (N : Nat) (step : ∀ j s, j < N → P j s →
      Eventually tr (fun s' ↦ Q s' ∨ (j + 1 < N ∧ P (j + 1) s')) s) :
    ∀ {j s}, j < N → P j s → Eventually tr Q s := by
  intro j s hj h
  refine Sym.loop (fun n s ↦ ∃ j, j < N ∧ n = N - j ∧ P j s) (fun n s ⟨j, hj, hn, h⟩ ↦ ?_)
    ⟨j, hj, rfl, h⟩
  refine eventually_weaken _ _ _ _ (fun s' h' ↦ ?_) (step j s hj h)
  rcases h' with hq | ⟨hj', hp⟩
  · exact Or.inl hq
  · exact Or.inr ⟨N - (j + 1), by omega, j + 1, hj', rfl, hp⟩

/-- **One turn of the openings' loop.** -/
theorem turn (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {c : Nat} (hcl : c < 28)
    {m : MachineData} (h : r.AtOpen c m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      (st.pc = r.pc b3Offset ∧ r.AtOpen (c + 1) st.data ∧ c + 1 < 28) ∨
      (st.pc = r.pc b7Offset ∧ r.AtOpen 28 st.data ∧ c + 1 = 28))
      ⟨m, r.pc b3Offset⟩ :=
  Eventually.bind (turnA r hp hpre hc hcl h) (at_pc fun _ hA ↦
    Eventually.bind (turnB r hp hpre hc hcl hA) (at_pc fun _ hB ↦ turnC r hp hpre hc hcl hB))

/-- **The openings' loop**: from turn 0 at `b3`, all 28 openings built, at `b7`. -/
theorem open_loop (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.AtOpen 0 m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b7Offset ∧ r.AtOpen 28 st.data) ⟨m, r.pc b3Offset⟩ := by
  refine count_loop (tr := step1 NativeRustcArm.Host.exe)
    (P := fun j s ↦ s.pc = r.pc b3Offset ∧ r.AtOpen j s.data) 28 (fun j s hj ⟨hpc, hA⟩ ↦ ?_)
    (j := 0) (s := ⟨m, r.pc b3Offset⟩) (by decide) ⟨rfl, h⟩
  obtain ⟨m', pc⟩ := s
  simp only at hpc
  subst hpc
  refine Eventually.mono (turn r hp hpre hc hj hA) fun st hst ↦ ?_
  rcases hst with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inr ⟨h3, h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩

end

end NativeRustcArm.SphincsVerifyProof.Parse
