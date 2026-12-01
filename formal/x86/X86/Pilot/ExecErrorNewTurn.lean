module

public import X86.Pilot.ExecErrorNewSearch

/-!
# `ExecError::new`: a turn of the search

From the head with entries `0..t` missed: entry `t` missed (the head with `t + 1`, or the default name's
`__rust_alloc` after the last), or held (its name's `__rust_alloc`, or the empty name past the copy). The entry is a
region of its own; its fields are the entry's at the entry machine, which only the frame's writes separate.
-/

namespace X86.Pilot.ExecErrorNew

open X86.Sym X86.Code.F.New_d537d7ad X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.FromElemUsize (zero_test)

@[expose] public section

theorem same_spec {S : SState} {rs : List Reg64} (h : same S rs = true) : ∀ q ∈ rs, S.reg q = some (.reg q) :=
  fun q hq => beq_iff_eq.mp (List.all_eq_true.mp h q hq)

theorem missOk_spec {S : SState} (h : missOk S = true) :
    S.reg .rax = some (.bin .add .W64 (.lit 32) (.reg .rax)) ∧
      S.reg .rcx = some (.bin .add .W64 (.lit 18446744073709551584) (.reg .rcx)) ∧
      S.reg .rsp = some (.ptr 0 8) ∧ same S [.rbx, .rbp, .r12, .r13, .r14, .r15] = true ∧ S.mem = [] := by
  simp only [missOk, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem callOk_spec {S : SState} {src len : Sym} (h : callOk S src len = true) :
    S.reg .rdi = some len ∧ S.reg .rsi = some (.lit 1) ∧ S.reg .rsp = some (.ptr 0 0) ∧ S.reg .r13 = some src ∧
      S.reg .r15 = some len ∧ same S [.rbx, .rbp, .r12, .r14] = true ∧ writesWithin S [(0, 0, 8)] = true ∧
      S.regions = [72, 32] := by
  simp only [callOk, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

section
variable [AllocModel] [XHostV]

/-- **A turn of the search.** -/
theorem turn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState)
    (hH : SHead k m t st) : Eventually (stepX) (fun st' => Mid k m st' ∨ SHead k m (t + 1) st') st := by
  obtain ⟨hRm, hRn, hRG, aRp, aRo, aRc⟩ := hpre.geo
  have hF := hpre.fns
  have hlt := hH.lt
  have fN := hF.nw
  have r0 := hRn
  unfold NoWrap at fN r0
  have aFR := hF.frame hpre
  have hk := hH.cf.kept
  have hem : Mapped st.data.dmem (entA m t) 32 := (hF.map.shift (o := 32 * t) (by omega)).of_kept hk
  have hen : NoWrap (entA m t) 32 := hF.nw.shift (by omega) (by decide)
  have hpe : (entA m t).toNat = (fpOf m).toNat + 32 * t := toNat_add_ofNat _ _ (by omega)
  have aRe : Apart (R 64 m) 72 (entA m t) 32 := by unfold Apart at aFR ⊢; omega
  have hRm1 : Mapped st.data.dmem (R 64 m) 72 := hRm.of_kept hk
  let E := Env.ofMachine st.data [(R 64 m, 72), (entA m t, 32)] (fun _ => 0) (Host.addrOf (k + 34)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hRm1, hRn⟩, ⟨hem, hen⟩, trivial⟩ (List.pairwise_pair.mpr aRe)
  have hm : Match E SS st.data := by
    have h0 : Match E (init [72, 32] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show reg st.data .rax = E.base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := entA m t) (n := 32) rfl, hH.rax, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm
  -- The entry's fields, as at the entry machine.
  have hfr : ∀ o w, o + w ≤ 32 → ∀ i < w, ¬InRange (R 64 m) 64 (entA m t + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o w ho i hi hx => by
      unfold Apart at aRe
      revert hx
      range_omega
  have hlN : ∀ o w, o + w ≤ 32 → w ≤ 8 → (Sym.load 1 o w).eval E = wordN m.dmem (entA m t + BitVec.ofNat 64 o) w :=
    fun o w ho hw => (load_eqN (r := 1) rfl hem ho).trans (hH.frame.wordN (hfr o w ho))
  have hlW : ∀ o, o + 8 ≤ 32 → (Sym.load 1 o 8).eval E = word m.dmem (entA m t + BitVec.ofNat 64 o) :=
    fun o ho => (load_eq (r := 1) rfl hem ho).trans (hH.frame.word (hfr o 8 ho))
  have hpcN : (reg st.data .rbp).toNat = pcOf m := by rw [hH.rbp, pcB, trunc32]; rfl
  have cS : ∀ b, (SBool.cmp .ult .W32 (.reg .rbp) (.load 1 24 4)).eval E = b →
      (b = true ↔ pcOf m < startOf m t) := fun b hb => by
    rw [← hb]
    show CmpOp.apply .ult .W32 (reg st.data .rbp) ((Sym.load 1 24 4).eval E) = true ↔ _
    rw [ult32, hlN 24 4 (by decide) (by decide), hpcN, decide_eq_true_iff]
    unfold startOf pcOf
    omega
  have cE : ∀ b, (SBool.cmp .ult .W32 (.reg .rbp) (.bin .add .W32 (.load 1 28 4) (.load 1 24 4))).eval E = b →
      (b = true ↔ pcOf m < (lenOf m t + startOf m t) % 2 ^ 32) := fun b hb => by
    rw [← hb]
    show CmpOp.apply .ult .W32 (reg st.data .rbp) (BinOp.apply .add .W32 ((Sym.load 1 28 4).eval E)
      ((Sym.load 1 24 4).eval E)) = true ↔ _
    rw [ult32, add32, hlN 24 4 (by decide) (by decide), hlN 28 4 (by decide) (by decide), hpcN,
      decide_eq_true_iff]
    unfold startOf lenOf pcOf
    omega
  have cZ : ∀ b, (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)).eval E = b →
      (b = true ↔ nameL m t = 0) := fun b hb => by
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at hb
    rw [← hb, beq_iff_eq, show (E.load 1 16 8) = (Sym.load 1 16 8).eval E from rfl, hlW 16 (by decide)]
    rfl
  have cM : ∀ b, (SBool.not (SBool.msb .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)))).eval E = b →
      (b = true ↔ (nameL m t).toNat < 2 ^ 63) := fun b hb => by
    rw [← hb]
    show (!(low .W64 (BinOp.apply .and .W64 ((Sym.load 1 16 8).eval E) ((Sym.load 1 16 8).eval E))).msb) = true ↔ _
    rw [msb64, hlW 16 (by decide)]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le]
    rfl
  have hcn : (word m.dmem (progOf m + BitVec.ofNat 64 64)).toNat = cntOf m := rfl
  have cC : ∀ b, (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551584) (.reg .rcx))
      (.lit 0))).eval E = b → (b = true ↔ t + 1 ≠ cntOf m) := fun b hb => by
    rw [← hb]
    show (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (reg st.data .rcx))
      (BitVec.ofNat 64 0)) = true ↔ _
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    rw [hH.rcx, ← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Width.bits]
    omega
  ok_split wS_ok with m0 m5 c1 c6 c3 h2bx h2r15 h2sp h2same h2mem
  -- The head after a missed entry.
  have next : ∀ (S : SState) (st' : MachineState), Match E S st'.data → missOk S = true →
      st'.pc = Host.addrOf (k + 19) → t + 1 ≠ cntOf m → ¬hit m t → SHead k m (t + 1) st' := by
    intro S st' hm' hok hpc hne hmiss
    obtain ⟨hax, hcx, hsp, hsm, hmem⟩ := missOk_spec hok
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
    have hs := same_spec hsm
    refine ⟨hpc, by omega, ?_, ?_, (hm'.regs .rbp _ (hs .rbp (by simp))).trans hH.rbp,
      (hm'.regs .r12 _ (hs .r12 (by simp))).trans hH.r12, (hm'.regs .r13 _ (hs .r13 (by simp))).trans hH.r13,
      (hm'.regs .r14 _ (hs .r14 (by simp))).trans hH.r14, (hm'.regs .r15 _ (hs .r15 (by simp))).trans hH.r15,
      (hm'.regs .rbx _ (hs .rbx (by simp))).trans hH.rbx, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 8),
      ⟨by rw [hd]; exact hH.cf.words, hm'.df.trans hH.cf.df, by rw [hd]; exact hH.cf.kept⟩,
      by rw [hd]; exact hH.frame, fun j hj => ?_⟩
    · rw [show reg st'.data .rax = _ from hm'.regs .rax _ hax]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (reg st.data .rax) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hH.rax]
      unfold entA
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
      omega
    · rw [show reg st'.data .rcx = _ from hm'.regs .rcx _ hcx]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (reg st.data .rcx) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hH.rcx]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
      omega
    · rcases Nat.lt_or_ge j t with h | h
      · exact hH.miss j h
      · obtain rfl : j = t := by omega
        exact hmiss
  -- A call of `__rust_alloc`.
  have call : ∀ (S : SState) (st' : MachineState) (src len : Sym) (vs vL : BitVec 64), Match E S st'.data →
      callOk S src len = true → src.eval E = vs → len.eval E = vL →
      st'.pc = Labels.label raL ∧ retOf st'.data = Host.addrOf (k + 34) → Name m vs vL → vL ≠ 0 → CallPt k m st' := by
    intro S st' src len vs vL hm' hok hvs hvL hpc hn hl0
    obtain ⟨hdi, hsi, hsp, h13, h15, hsm, hww, hr⟩ := callOk_spec hok
    have hs := same_spec hsm
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (R 64 m) 8) := by
      have h := hm'.sameOutside_range hwf hww (r := 0) (sz := 72) (lo := 0) (hi := 8) rfl (hRn.mono (by omega))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    refine ⟨hpc.1, hpc.2, vs, vL, hn, hl0, (hm'.regs .rsp _ hsp).trans (ptr0 rfl), (hm'.regs .rdi _ hdi).trans hvL,
      (hm'.regs .rsi _ hsi).trans rfl, (hm'.regs .r13 _ h13).trans hvs, (hm'.regs .r15 _ h15).trans hvL,
      (hm'.regs .rbp _ (hs .rbp (by simp))).trans hH.rbp, (hm'.regs .r12 _ (hs .r12 (by simp))).trans hH.r12,
      (hm'.regs .r14 _ (hs .r14 (by simp))).trans hH.r14, (hm'.regs .rbx _ (hs .rbx (by simp))).trans hH.rbx,
      hH.cf.walk hm' hwf hww (r := 0) (sz := 72) rfl rfl fun q hq hne => by
        simp only [List.mem_singleton] at hq
        subst hq
        exact absurd rfl hne,
      (hH.frame.trans hf).mono fun a h => h.elim id fun h => h.mono (by omega)⟩
  have hdef : t + 1 = cntOf m → ¬hit m t → ∀ j < cntOf m, ¬hit m j := fun h1 h2 j hj => by
    rcases Nat.lt_or_ge j t with h | h
    · exact hH.miss j h
    · obtain rfl : j = t := by omega
      exact h2
  have h13 : (Sym.reg .r13).eval E = anonB := hH.r13
  have h15 : (Sym.reg .r15).eval E = BitVec.ofNat 64 12 := hH.r15
  have nS : ∀ b, (SBool.cmp .ult .W32 (.reg .rbp) (.load 1 24 4)).eval E = b → b = false →
      startOf m t ≤ pcOf m := fun b hb h => by
    have := cS b hb
    rw [h] at this
    simp only [Bool.false_eq_true, false_iff, Nat.not_lt] at this
    exact this
  have nE : ∀ b, (SBool.cmp .ult .W32 (.reg .rbp) (.bin .add .W32 (.load 1 28 4) (.load 1 24 4))).eval E = b →
      b = false → ¬pcOf m < (lenOf m t + startOf m t) % 2 ^ 32 := fun b hb h => by
    have := cE b hb
    rw [h] at this
    simp only [Bool.false_eq_true, false_iff] at this
    exact this
  have nC : ∀ b, (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551584) (.reg .rcx))
      (.lit 0))).eval E = b → b = false → t + 1 = cntOf m := fun b hb h => by
    have := cC b hb
    rw [h] at this
    simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
    exact this
  refine walk_then hp wS hwf (by simp only [AllOf, Stop.RetOk, and_true, true_and, and_self]; rfl) hH.pc hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl (.inl ?_)), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl (.inr ?_)),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl (.inl ?_)), fun _ ⟨_, hc, _⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl (.inl ?_)), trivial⟩
  · -- Missed (`pc < entry`), more entries.
    exact next _ st' hm' m0 hpc' ((cC _ hc.1).mp rfl) fun h => absurd h.1 (by have := (cS _ hc.2.1).mp rfl; omega)
  · -- Missed (`pc < entry`), the last: the default name.
    have hlast : t + 1 = cntOf m := nC _ hc.1 rfl
    have hmiss : ¬hit m t := fun h => absurd h.1 (by have := (cS _ hc.2.1).mp rfl; omega)
    exact call _ st' _ _ _ _ hm' c1 h13 h15 hpc' (.inr ⟨hdef hlast hmiss, rfl, rfl⟩) (by decide)
  · -- Held, the name empty: past the copy.
    have hL0 := (cZ _ hc.1).mp rfl
    have hhit : hit m t := ⟨nS _ hc.2.2.2.1 rfl, (cE _ hc.2.2.1).mp rfl⟩
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf h2mem
    have hs := same_spec h2same
    have hs0 := hpre.stk.sp
    obtain ⟨hW, hR⟩ := hpre.stk.nat
    refine ⟨nameP m t, nameL m t, BitVec.ofNat 64 1, hpc', (hm'.regs .rsp _ h2sp).trans (eval_ptr rfl 8),
      (hm'.regs .rbx _ h2bx).trans rfl, (hm'.regs .r15 _ h2r15).trans (hL0 ▸ rfl),
      (hm'.regs .rbp _ (hs .rbp (by simp))).trans hH.rbp, (hm'.regs .r12 _ (hs .r12 (by simp))).trans hH.r12,
      (hm'.regs .r14 _ (hs .r14 (by simp))).trans hH.r14,
      ⟨by rw [hd]; exact hH.cf.words, hm'.df.trans hH.cf.df, by rw [hd]; exact hH.cf.kept⟩,
      .inl ⟨t, hlt, hhit, hH.miss, rfl, rfl⟩, fun _ => ⟨rfl, ?_⟩, fun h => absurd hL0 h, ?_⟩
    · rw [hd]
      exact live_eq hH.frame fun i hi hx =>
        not_inRange_of_apart (hRG.mono (by omega) (Nat.le_refl _)).symm base_nw (hRn.mono (by omega)) hi hx
    · rw [hd]
      refine hH.frame.mono fun a h => .inr (.inr (.inl ?_))
      rw [r_eqR] at h
      exact h.widen (by omega) (hpre.stk.wNw.mono (by omega)) (by decide)
  · -- Held, the name nonempty: its `__rust_alloc`.
    have hhit : hit m t := ⟨nS _ hc.2.2.2.1 rfl, (cE _ hc.2.2.1).mp rfl⟩
    have hL0 : nameL m t ≠ 0 := fun h => absurd ((cZ _ hc.1).mpr h) (by decide)
    exact call _ st' _ _ _ _ hm' c3 (hlW 8 (by decide)) (hlW 16 (by decide)) hpc'
      (.inl ⟨t, hlt, hhit, hH.miss, rfl, rfl⟩) hL0
  · -- Held, the name's length negative: excluded.
    exfalso
    have h := cM _ hc.1
    simp only [Bool.false_eq_true, false_iff, Nat.not_lt] at h
    have := hpre.nLen t hlt
    omega
  · -- Missed (`pc ≥ entry + len`), more entries.
    exact next _ st' hm' m5 hpc' ((cC _ hc.1).mp rfl) fun h => nE _ hc.2.1 rfl h.2
  · -- Missed (`pc ≥ entry + len`), the last: the default name.
    have hlast : t + 1 = cntOf m := nC _ hc.1 rfl
    have hmiss : ¬hit m t := fun h => nE _ hc.2.1 rfl h.2
    exact call _ st' _ _ _ _ hm' c6 h13 h15 hpc' (.inr ⟨hdef hlast hmiss, rfl, rfl⟩) (by decide)

end

end

end X86.Pilot.ExecErrorNew
