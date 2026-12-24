module

public import ProverX64V3Clmul.Calib.Frobenius.Contract
public import ProverX64V3Clmul.Calib.Frobenius.Index

/-!
# `frobenius` on x86-64

**`frobenius_spec`**: rustc's `primitives::field::gf2_64::frobenius`, placed anywhere in the
program, meets its contract (`FrobeniusPre`, `FrobeniusPost`). The environment's region 0 is the
frame, region 1 the table. The lookups' chain (`b0` to `b15`) falls through every bounds check,
as each index is below 256 (`toNat_idxS`); `b16`, with the indices bounded, loads nibble `p`'s
word `flat[16 p + nibble v p]` (`eval_wordS`) and returns their XOR, the model's
(`eval_raxS`, by `frobenius_eq`).
-/

namespace ProverX64V3Clmul.Calib.Frobenius

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Field ProverX64V3Clmul.Field.Gf264Frobenius

public section

theorem mapped_of_tableAt {d : DataMem} {a : BitVec 64} {flat : Vector UInt64 256}
    (h : TableAt d a flat) : Mapped d a 2048 := by
  intro j hj
  have := h (j / 8) (by omega) (j % 8) (by simp only [List.length_map, List.length_range]; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at this
  rw [this]
  rfl

variable [Kraken.Labels] (env : Env) {flat : Vector UInt64 256}

theorem idxS_lt {p : Nat} (hp : p < 16) : ((idxS p).eval env).toNat < 256 := by
  rw [toNat_idxS env hp]
  have := nibble_lt (UInt64.ofBitVec (env.regs .rdi)) p
  omega

/-- Nibble `p`'s word. -/
theorem eval_wordS (htab : TableAt env.mem0 (env.base 1) flat) {p : Nat} (hp : p < 16) :
    (wordS p).eval env = (flat[16 * p + nibble (UInt64.ofBitVec (env.regs .rdi)) p]!).toBitVec := by
  have hi := toNat_idxS env hp
  have hlt : 16 * p + nibble (UInt64.ofBitVec (env.regs .rdi)) p < 256 := by
    have := nibble_lt (UInt64.ofBitVec (env.regs .rdi)) p
    omega
  simp only [wordS, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, hi,
    BitVec.toNat_ofNat]
  rw [show 0 + (16 * p + nibble (UInt64.ofBitVec (env.regs .rdi)) p) * (8 % 2 ^ 64) % 2 ^ 64 =
      8 * (16 * p + nibble (UInt64.ofBitVec (env.regs .rdi)) p) by omega,
    getElem!_pos flat _ hlt]
  exact KeccakF.load_of_wordAt (htab _ hlt)

/-- **The return value is the model's.** -/
theorem eval_raxS (htab : TableAt env.mem0 (env.base 1) flat) :
    raxS.eval env = (frobenius (UInt64.ofBitVec (env.regs .rdi)) flat).toBitVec := by
  simp (disch := decide) only [raxS, Sym.eval, BinOp.apply, low_W64, ext_W64,
    eval_wordS env htab]
  rw [frobenius_eq]
  simp only [UInt64.toBitVec_xor, UInt64.toBitVec_zero, BitVec.zero_xor]
  ac_rfl

end

public section

variable [Host] {k : Nat}

/-- **`frobenius` meets its contract.** -/
theorem frobenius_spec (hp : Placed Gf264Frobenius.code k) (flat : Vector UInt64 256) :
    Spec (Kraken.label! entryLabel) (FrobeniusPre flat) (FrobeniusPost flat) := by
  intro m ⟨hst, htab, hnw, hap⟩
  have hentry : Kraken.label! entryLabel = Host.addrOf (k + entryOffset) := hp.label entry_at
  rw [hentry]
  let env := frameEnv m m frobeniusStack [(reg m .rsi, 2048)]
  have hwf : env.WF :=
    Env.wf_of ⟨⟨hst.2.2, frame_noWrap hst⟩, ⟨mapped_of_tableAt htab, hnw⟩, trivial⟩
      (List.pairwise_pair.mpr hap)
  have hm0 : Match env entryS m := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · exact ((frame_rsp (m := m) 88 0).trans (BitVec.add_zero _)).symm
    · exact (BitVec.add_zero _).symm
  have hlt : ∀ p ∈ List.range 16, ((idxS p).eval env).toNat < 256 :=
    fun p hp ↦ idxS_lt env (List.mem_range.mp hp)
  have hc : ∀ c ∈ (List.range 16).map condS, c.eval env = false := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    simp only [condS, SBool.eval, Sym.eval, CmpOp.apply, low_W64, Bool.not_eq_false',
      BitVec.ult, BitVec.toNat_ofNat]
    exact decide_eq_true (hlt p hp)
  have hk : lookups.flatten.IsInfixAt Host.prog k :=
    lookups_in_code.trans hp.1 (List.ne_nil_of_length_pos (by rw [lookups_length]; decide))
  have hb16 : b16.IsInfixAt Host.prog (k + lookups.flatten.length) := by
    rw [lookups_length]
    exact b16_in_code.trans hp.1 (List.cons_ne_nil _ _)
  obtain ⟨cs, hx, he⟩ := execPath_of_part lookup.run
  have hB : condsB cs = condsB ((List.range 16).map fun p ↦ (condS p, false)) :=
    (Exit.cond.inj (he.symm.trans lookup_exit)).1
  have hcs : ∀ p ∈ cs, p.1.eval env = p.2 := condsB_eval (by
    rw [hB]
    exact condsB_eval_of fun p hp ↦ by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact hc (condS q) (List.mem_map_of_mem hq))
  refine path_then hwf.toWFRo (chain lookups) (chainAt lookups k) (linked_chain lookups hk) hx hcs hm0 rfl
    fun st1 hm1 hpc1 ↦ ?_
  refine exec_at hb16 finish.run hwf (fun _ h ↦ by rw [finish_exit] at h; cases h) hpc1
    (Match.withBounds hm1 hlt) fun st2 hm2 hpc2 ↦ .done _ ?_
  rw [finish_exit] at hpc2
  obtain ⟨hpc, hsp, hso, hsv⟩ :=
    leaf_done hst hwf hm0 hm2 hpc2 finish_rsp finish_keeps finish_mem
  exact ⟨hpc, hsp, (hm2.regs .rax _ finish_rax).trans (eval_raxS env htab), hso, hsv, hm2.df⟩

end

/--
info: 'ProverX64V3Clmul.Calib.Frobenius.frobenius_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frobenius_spec

end ProverX64V3Clmul.Calib.Frobenius
