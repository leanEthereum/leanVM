module

public import ProverX64V3Clmul.Pool.Fixups.Exec
public import ProverAsm.Runtime.FinishSite

/-!
# A fixup's count (x86-64)

`count_spec`: from `L32` (`b47`), with the count's address in RDI and the delta in the frame's
`u32` at `12`, the trampoline adds the delta to the count (`rmw32`, a `u32` read-modify-write),
steps R8 past the fixup (12 bytes), and goes on to the next fixup (`L12`) unless R8 reaches the
fixups' end (the frame's word at `144`), all other registers kept.
-/

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.ExecuteRunClosure02
open ProverAsm.Runtime (WordAt wordOf rmw32 get?_rmw32 u32Byte u32Byte_mod)

public section

/-- A load of `n ≤ 8` bytes is the runtime's little-endian `wordOf` of them. -/
theorem load_eq_wordOfN [Kraken.Labels] (env : Env) (r off n : Nat) :
    env.load r off n =
      BitVec.ofNat 64 (wordOf env.mem0 (env.base r + BitVec.ofNat 64 off) n) := by
  have ha : ∀ i, env.base r + BitVec.ofNat 64 (off + i) =
      env.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i := fun i ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [Env.load, ofBytes_natCast, natOfBytes_map_range, BitVec.ofInt_natCast, wordOf]
  simp only [ha]



/-- A `u32` sum's bytes: the executor's 32-bit add of two words is `u32Byte` of their sum. -/
theorem byteOf_add32 (x y : Nat) {i : Nat} (hi : i < 4) :
    byteOf (BinOp.apply .add .W32 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)) i =
      u32Byte (y + x) i := by
  rw [u32Byte_mod _ _ hi, byteOf]
  congr 1
  simp only [BinOp.apply, toNat_ext, BitVec.toNat_add, toNat_low, BitVec.toNat_ofNat, Width.bits]
  rw [show 2 ^ (8 * i) = 256 ^ i by rw [Nat.pow_mul]]
  congr 1
  omega

variable [Host] {k : Nat}

/-- **A fixup's count** (`L32`, `b47`): the delta (the frame's `u32` at `12`) added to the `u32`
at RDI, R8 past the fixup, then `L12` unless R8 is the fixups' end (the frame's word at `144`). -/
theorem count_spec (hb : b47.IsInfixAt Host.prog (k + b47Offset))
    (hl : Kraken.label! label_12 = Host.addrOf (k + b14Offset)) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b47Offset)) {a sp : BitVec 64} {δ e : Nat}
    (hsp : reg st.data .rsp = sp) (hrdi : reg st.data .rdi = a)
    (hδ : WordAt st.data.dmem (sp + 12#64) 4 δ) (he : WordAt st.data.dmem (sp + 144#64) 8 e)
    (hf : Mapped st.data.dmem sp 208) (hfw : NoWrap sp 208) (ha : Mapped st.data.dmem a 4)
    (haw : NoWrap a 4) (hap : Apart sp 208 a 4) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∀ q, st'.data.dmem.get? q = (rmw32 a δ st.data.dmem).get? q) ∧
      reg st'.data .r8 = reg st.data .r8 + 12#64 ∧
      (∀ r ∈ [Reg64.rax, .rbx, .rcx, .rsi, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
        reg st'.data r = reg st.data r) ∧
      st'.pc = if reg st.data .r8 + 12#64 = BitVec.ofNat 64 e then Host.addrOf (k + b48Offset)
        else Host.addrOf (k + b14Offset)) st := by
  let env := Env.ofMachine st.data [(sp, 208), (a, 4)]
  have hb0 : env.base 0 = sp := rfl
  have hb1 : env.base 1 = a := rfl
  have hwf : env.WF := Env.wf_of ⟨⟨hf, hfw⟩, ⟨ha, haw⟩, trivial⟩
    (List.pairwise_pair.2 hap)
  have hm : Match env countS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨by show reg st.data .rsp = sp + BitVec.ofInt 64 0; rw [hsp]; exact (BitVec.add_zero _).symm,
        by show reg st.data .rdi = a + BitVec.ofInt 64 0; rw [hrdi]; exact (BitVec.add_zero _).symm,
        trivial⟩ trivial trivial trivial
  have hload : ∀ (r off n : Nat), n ≤ 8 → ∀ v,
      WordAt st.data.dmem (env.base r + BitVec.ofNat 64 off) n v →
        (Sym.load r off n).eval env = BitVec.ofNat 64 v := fun r off n _ v h ↦ by
    simp only [Sym.eval]
    rw [load_eq_wordOfN]
    exact congrArg (BitVec.ofNat 64) h.2
  have hδe : (Sym.load 0 12 4).eval env = BitVec.ofNat 64 δ := hload 0 12 4 (by omega) δ hδ
  have hee : (Sym.load 0 144 8).eval env = BitVec.ofNat 64 e := hload 0 144 8 le_rfl e he
  have hce : (Sym.load 1 0 4).eval env = BitVec.ofNat 64 (wordOf st.data.dmem a 4) :=
    hload 1 0 4 (by omega) _ ⟨fun i hi ↦ by
      rw [hb1, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact ha i hi,
      by rw [hb1, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]⟩
  have hee' : env.load 0 144 8 = BitVec.ofNat 64 e := hee
  have hδe' : env.load 0 12 4 = BitVec.ofNat 64 δ := hδe
  have hce' : env.load 1 0 4 = BitVec.ofNat 64 (wordOf st.data.dmem a 4) := hce
  refine exec_at hb a47.run hwf (fun _ h ↦ by rw [a47_out.1] at h; cases h) hpc hm
    fun st' hm' hp' ↦ ?_
  obtain ⟨hx, -, hr8, hkeep, hmem⟩ := a47_out
  rw [hx] at hp'
  refine .done _ ⟨fun q ↦ ?_, (hm'.regs .r8 _ hr8).trans ?_, fun r hr ↦ ?_, ?_⟩
  · rw [get?_rmw32]
    by_cases hq : InRange a 4 q
    · rw [ite_eq_left hq]
      have hq' : a + BitVec.ofNat 64 (q - a).toNat = q := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      have hq4 : (q - a).toNat < 4 := hq
      rw [← hq', hm'.mem 1 a 4 rfl _ hq, hmem]
      simp only [memByte, findWrite, Nat.zero_le, hq4, Nat.zero_add, true_and, ite_true,
        Nat.sub_zero, Sym.eval, hδe', hce']
      rw [byteOf_add32 _ _ hq4, hq']
    · rw [ite_eq_right hq]
      by_cases hs : InRange sp 208 q
      · have hq' : sp + BitVec.ofNat 64 (q - sp).toNat = q := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        rw [← hq', hm'.mem 0 sp 208 rfl _ hs, hmem]
        simp [memByte, findWrite]
        rfl
      · refine hm'.outside q fun r b n hrn ↦ ?_
        rcases r with _ | _ | r
        · cases hrn; simp only [InRange] at hs; bv_omega
        · cases hrn; simp only [InRange] at hq; bv_omega
        · simp [env] at hrn
  · simp only [Sym.eval]
    rw [BitVec.add_comm]; rfl
  · have := List.all_eq_true.mp hkeep r hr
    simp only [beq_iff_eq] at this
    exact hm'.regs r _ this
  · simp only [PcOk, SBool.eval, Sym.eval, hee'] at hp'
    rw [hp', hl, Nat.add_assoc, b47_next]
    have hc : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 12#64 (env.regs .r8))
        (BitVec.ofNat 64 e) = decide (reg st.data .r8 + 12#64 = BitVec.ofNat 64 e) := by
      simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.add_comm]
      rfl
    rw [hc]
    by_cases h : reg st.data .r8 + 12#64 = BitVec.ofNat 64 e <;> simp [h]

end

end ProverX64V3Clmul.Pool.Fixups
