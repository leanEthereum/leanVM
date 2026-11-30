module

public import X86.Pilot.EqTableSerialTurn

/-!
# Pilot: `primitives::multilinear::eq_table_serial`

`eq_table_serial(r)` (`crates/stable_prover/primitives/src/multilinear.rs`): `calloc(16 · 2^n, 1)` for
`vec![0; 1 << n]` (`toCalloc`), the header and `eq[0] = 1` (`hdrStep`), then per level `i` the outer head (`outerStep`:
the bounds checks, `r_i` into XMM1 and XMM2) and `2^i` inner turns (`innerStep`: `eq[2^i + t] = eq[t] * r_i`,
`eq[t] += eq[2^i + t]`). The result is `eqT r n` (`Post`).
-/

namespace X86.Pilot.EqTableSerial

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Multilinear_eq_table_serial
open X86.Pilot.LayerMulAdd (tV tVal tV_val)

@[expose] public section

/-- The inner loop's test: turns remain. -/
def c99 : SBool := .not (.cmp .eq .W64 (.bin .sub .W64 (.reg .r9) (.lit 1)) (.lit 0))
/-- The outer loop's test: the last level. -/
def c48 : SBool := .cmp .eq .W64 (.bin .add .W64 (.lit 16) (.reg .r14)) (.reg .rbx)

theorem sub1 {x : Nat} (h1 : 1 ≤ x) (h2 : x < 2 ^ 64) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 1 = BitVec.ofNat 64 (x - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem sub1_beq {x : Nat} (h1 : 1 ≤ x) (h2 : x < 2 ^ 64) :
    (BitVec.ofNat 64 x - BitVec.ofNat 64 1 == BitVec.ofNat 64 0) = decide (x = 1) := by
  rw [sub1 h1 h2]
  by_cases hx : x = 1
  · subst hx
    rfl
  · simp only [hx, decide_false, beq_eq_false_iff_ne]
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega

theorem add16 (p : BitVec 64) (i : Nat) :
    BitVec.ofNat 64 16 + (p + BitVec.ofNat 64 (16 * i)) = p + BitVec.ofNat 64 (16 * (i + 1)) := by
  rw [show 16 * (i + 1) = 16 * i + 16 by omega, BitVec.ofNat_add (16 * i) 16]
  ac_rfl

theorem c48_beq (p : BitVec 64) {i n : Nat} (hi : i < n) (hn : p.toNat + 16 * n ≤ 2 ^ 64) :
    (BitVec.ofNat 64 16 + (p + BitVec.ofNat 64 (16 * i)) == p + BitVec.ofNat 64 (16 * n)) = decide (i + 1 = n) := by
  rw [add16]
  by_cases h : i + 1 = n
  · subst h
    simp only [beq_self_eq_true, decide_true]
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    omega

section
variable [Labels]

theorem c99_eval {E : Env} {x : Nat} (h9 : E.regs .r9 = BitVec.ofNat 64 x) (h1 : 1 ≤ x) (h2 : x < 2 ^ 64) :
    c99.eval E = !decide (x = 1) := by
  simp only [c99, SBool.eval, Sym.eval, h9, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  rw [sub1_beq h1 h2]

theorem c48_eval {E : Env} (p : BitVec 64) {i n : Nat} (h14 : E.regs .r14 = p + BitVec.ofNat 64 (16 * i))
    (hbx : E.regs .rbx = p + BitVec.ofNat 64 (16 * n)) (hi : i < n) (hn : p.toNat + 16 * n ≤ 2 ^ 64) :
    c48.eval E = decide (i + 1 = n) := by
  simp only [c48, SBool.eval, Sym.eval, h14, hbx, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  exact c48_beq p hi hn

end

section
variable [XHost] [AllocModel]

/-- **An inner turn**: the next turn, the next level's head, or the return after the last. -/
theorem innerStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {q : BitVec 64} {i t : Nat}
    (st : MachineState) (hH : IHead k m q i t st) :
    Eventually (stepX) (fun st' => IHead k m q i (t + 1) st' ∨ (Ret m st' ∨ OHead k m q (i + 1) st')) st := by
  obtain ⟨hwf, hm⟩ := match_I hpre hH
  obtain ⟨hRm, hRn, hRG, aRo, aRr, aRt⟩ := hpre.geo
  have hc := hH.com
  have hRm2 : Mapped st.data.dmem (R 48 m) 56 := hRm.of_kept hc.cf.kept
  have ht := hH.tl
  have hi := hH.lt
  have h58 := hpre.n58
  have hp16 : 16 * 2 ^ i ≤ 2 ^ 62 := pow_lt (by omega)
  have r0 := hpre.rNw
  unfold NoWrap at r0
  have h9 : (EI m st.data q i t).regs .r9 = BitVec.ofNat 64 (2 ^ i - t) := hH.r9
  have hc99 := c99_eval h9 (by omega) (by omega)
  have hc48 := c48_eval (E := EI m st.data q i t) (rP m) hH.regs.r14 hH.regs.rbx hi r0
  ok_split wI_ok with i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15
  refine walk_then hp wI hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc0, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc0, hpc'⟩ => .done _ (.inr (.inl ?_)), fun st' ⟨hm', hc0, hpc'⟩ => .done _ (.inr (.inr ?_)),
    trivial⟩
  · have h : c99.eval (EI m st.data q i t) = true := hc0.1
    rw [hc99] at h
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
    obtain ⟨fr, ad, w0, w8, w16, hf, tb, hcf⟩ := afterI hpre hH hwf hm' wI_st0
    have kr : ∀ r ∈ kI, reg st'.data r = reg st.data r := fun r hr =>
      hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp i3 r hr))
    refine ⟨hpc', hi, by omega, ⟨(kr .rax (by simp [kI])).trans hH.regs.rax,
      (kr .rbx (by simp [kI])).trans hH.regs.rbx, (kr .rcx (by simp [kI])).trans hH.regs.rcx,
      (kr .rdx (by simp [kI])).trans hH.regs.rdx, (kr .rsi (by simp [kI])).trans hH.regs.rsi,
      (kr .rdi (by simp [kI])).trans hH.regs.rdi, (kr .r14 (by simp [kI])).trans hH.regs.r14⟩,
      (kr .r8 (by simp [kI])).trans hH.r8, ?_, ?_, (hm'.vregs .mm1 _ i6).trans (aV_val _ _ _ _ _),
      (hm'.vregs .mm2 _ i7).trans (a2V_val _ _ _ _ _),
      ⟨hc.q0, hc.al, fr, ad, w0, w8, w16, hf, hcf, fun r hr => ?_, (hm'.regs .rsp _ i4).trans (eval_ptr rfl 8),
        (hm'.vregs .mm0 _ i5).trans (tV_val _)⟩, tb⟩
    · refine (hm'.regs .r9 _ i2).trans ?_
      show BinOp.apply .sub .W64 (st.data.regs.get64 .r9) (BitVec.ofNat 64 1) = _
      rw [show st.data.regs.get64 .r9 = BitVec.ofNat 64 (2 ^ i - t) from hH.r9]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [sub1 (by omega) (by omega)]
      congr 1
    · refine (hm'.regs .r10 _ i1).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .r10) = _
      rw [show st.data.regs.get64 .r10 = q + BitVec.ofNat 64 (16 * t + 8) from hH.r10, addB,
        show 16 * (t + 1) + 8 = (16 * t + 8) + 16 by omega, BitVec.ofNat_add (16 * t + 8) 16]
      ac_rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (kr .rbp (by simp [kI])).trans (hc.cs .rbp (by simp))
      · exact (kr .r13 (by simp [kI])).trans (hc.cs .r13 (by simp))
  · have h1 : c48.eval (EI m st.data q i t) = true := hc0.1
    have h2 : c99.eval (EI m st.data q i t) = false := hc0.2.1
    rw [hc48] at h1
    rw [hc99] at h2
    simp only [decide_eq_true_eq] at h1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h2
    obtain ⟨fr, ad, w0, w8, w16, hf, tb, hcf⟩ := afterI hpre hH hwf hm' wI_st1
    have hb : blk m st'.data = q := w8
    refine ⟨exit_ret (r := 0) rfl hRm2 (o := 48) (by decide) (hc.cf.word_at (by simp [ws])) hpc',
      exit_rsp hm' rfl i8 (k := 56) (by rw [← r_add 48 m, BitVec.add_assoc, ← BitVec.ofNat_add]), ?_⟩
    unfold Post
    rw [hb]
    refine ⟨w0, w16, hc.q0, hc.al, fr, ad, fun j hj => ?_, hf,
      exit_saved hm' rfl hRm2 i9 (popsW hc.cf) (keep_cs hc.cs), hc.cf.kept.trans (hm'.kept hwf),
      hm'.df.trans hc.cf.df⟩
    rw [← h1, ← midT_full, show 2 ^ i = t + 1 by omega]
    exact tb j hj
  · have h1 : c48.eval (EI m st.data q i t) = false := hc0.1
    have h2 : c99.eval (EI m st.data q i t) = false := hc0.2.1
    rw [hc48] at h1
    rw [hc99] at h2
    simp only [decide_eq_false_iff_not] at h1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h2
    obtain ⟨fr, ad, w0, w8, w16, hf, tb, hcf⟩ := afterI hpre hH hwf hm' wI_st2
    have kr : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rsi, .rdi, .rbp, .r12, .r13], reg st'.data r = reg st.data r :=
      fun r hr => hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp i13 r hr))
    refine ⟨hpc', by omega, ⟨(kr .rax (by simp)).trans hH.regs.rax, (kr .rbx (by simp)).trans hH.regs.rbx,
      (kr .rcx (by simp)).trans hH.regs.rcx, ?_, (kr .rsi (by simp)).trans hH.regs.rsi,
      (kr .rdi (by simp)).trans hH.regs.rdi, ?_⟩,
      ⟨hc.q0, hc.al, fr, ad, w0, w8, w16, hf, hcf, fun r hr => ?_, (hm'.regs .rsp _ i14).trans (eval_ptr rfl 8),
        (hm'.vregs .mm0 _ i15).trans (tV_val _)⟩, fun j hj => ?_⟩
    · refine (hm'.regs .rdx _ i11).trans ?_
      show BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64 1) = _
      rw [show st.data.regs.get64 .rdx = BitVec.ofNat 64 i from hH.regs.rdx, addB, ← BitVec.ofNat_add]
    · refine (hm'.regs .r14 _ i12).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .r14) = _
      rw [show st.data.regs.get64 .r14 = rP m + BitVec.ofNat 64 (16 * i) from hH.regs.r14, addB, add16]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (kr .rbp (by simp)).trans (hc.cs .rbp (by simp))
      · exact (kr .r13 (by simp)).trans (hc.cs .r13 (by simp))
    · rw [← midT_full, show 2 ^ i = t + 1 by omega]
      exact tb j hj

/-- Level `i`'s turns: from its first inner head to the next level's head or the return. -/
theorem levelLoop {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {q : BitVec 64} {i : Nat}
    (st : MachineState) (hI : IHead k m q i 0 st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ OHead k m q (i + 1) st') st :=
  Sym.loop (Q := fun st' => Ret m st' ∨ OHead k m q (i + 1) st') (fun n st => ∃ t, n = 2 ^ i - t ∧ IHead k m q i t st)
    (fun _ st ⟨t, hn, hI⟩ => Eventually.mono (innerStep hp hpre st hI) fun st' h =>
      h.elim (fun hI' => .inr ⟨2 ^ i - (t + 1), by have := hI.tl; omega, t + 1, rfl, hI'⟩) .inl)
    ⟨0, rfl, hI⟩

/-- **The contract**: placed anywhere, `eq_table_serial(r)` returns `eqT r n` in a fresh vector. -/
theorem spec {k : Nat} (hp : Placed code k) (hcal : Spec (Labels.label "calloc") CallocPre (NonNull CallocPost)) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (toCalloc hp hcal hpre) fun st ⟨q, hA⟩ => ?_
  refine Eventually.bind (hdrStep hp hpre st hA) fun st1 h => ?_
  rcases h with h | h
  · exact .done _ h
  · exact Sym.loop (Q := Ret m) (fun n st => ∃ i, n = nOf m - i ∧ OHead k m q i st)
      (fun _ st ⟨i, hn, hO⟩ => Eventually.bind (outerStep hp hpre st hO) fun st2 hI =>
        Eventually.mono (levelLoop hp hpre st2 hI) fun st' h =>
          h.elim .inl fun hO' => .inr ⟨nOf m - (i + 1), by have := hO.lt; omega, i + 1, rfl, hO'⟩)
      ⟨0, rfl, h⟩

end

end

end X86.Pilot.EqTableSerial
