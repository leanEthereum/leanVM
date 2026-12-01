module

public import X86.Pilot.AddProdLoop
public meta import X86.Code.F.Add_product_c8be44e2
public meta import X86.Sym

/-!
# `constraints::Form::add_product`: one comparison of the scan

Group `j`'s key is `a.min(b)` (the tail jump with the group found), or not: the next head, or the scan done.
-/

namespace X86.Pilot.AddProd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.AddProdWalks
  X86.Code.F.Add_product_c8be44e2

@[expose] public section

theorem head_elem (d : DataMem) (p : BitVec 64) (t : Nat) :
    (elem d p 4 t).head? = some (word d (p + BitVec.ofNat 64 (32 * t))) := by
  show (((List.range 4).map fun i => word d (p + BitVec.ofNat 64 (8 * (4 * t + i)))).head?) = _
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.map_cons, List.head?_cons, Nat.add_zero]
  rw [show 8 * (4 * t) = 32 * t by omega]

theorem key_cmp [Labels] {E : Env} {x c : BitVec 64} (h1 : (Sym.load 1 0 8).eval E = x) (h2 : E.regs .r15 = c) :
    (SBool.cmp .eq .W64 (Sym.load 1 0 8) (.reg .r15)).eval E = decide (x = c) := by
  show CmpOp.apply .eq .W64 ((Sym.load 1 0 8).eval E) (E.regs .r15) = _
  rw [h1, h2, eqN]
  by_cases h : x = c
  · subst h; simp
  · simp only [h, decide_false, decide_eq_false_iff_not]
    exact fun h' => h (BitVec.eq_of_toNat_eq h')

theorem end_cmp [Labels] {E : Env} {n j : Nat} (hn : 32 * n < 2 ^ 63) (hj : j < n)
    (h1 : E.regs .rbp = BitVec.ofNat 64 (32 * n)) (h2 : E.regs .rdx = BitVec.ofNat 64 (32 * j)) :
    (SBool.not (SBool.cmp .eq .W64 (.reg .rbp) (.bin .add .W64 (.lit 32) (.reg .rdx)))).eval E =
      !decide (n = j + 1) := by
  show (!CmpOp.apply .eq .W64 (E.regs .rbp) (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (E.regs .rdx))) = _
  rw [h1, h2, eqN]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  omega

theorem rdx_next {j : Nat} : BinOp.apply .add .W64 (BitVec.ofNat 64 32) (BitVec.ofNat 64 (32 * j)) =
    BitVec.ofNat 64 (32 * (j + 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add]
  congr 1
  omega

theorem rsi_next {j : Nat} : BinOp.apply .add .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1) =
    BitVec.ofNat 64 (j + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add]

section
variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
/-- Group `t`'s key is word `t` of the entry's groups. -/
theorem xs_key {m : MachineData} {t : Nat} (ht : t < lenM m) :
    ((xsOf m).getD t []).head? = some (word m.dmem (slot m t)) := by
  unfold xsOf
  rw [AddTerm.elems_getD ht, head_elem]
  rfl

omit [AllocModel] [XHostV] in
/-- The first match is the acted-on group. -/
theorem g_found {m : MachineData} {j : Nat} (hj : j < lenM m) (hmiss : ∀ t < j, word m.dmem (slot m t) ≠ mnOf m)
    (hk : word m.dmem (slot m j) = mnOf m) : gOf m = j := by
  unfold gOf
  refine firstKey_at (by simp [xsOf, elems, hj]) (fun t ht => ?_) ?_
  · rw [xs_key (by omega)]
    exact fun h => hmiss t ht (Option.some.inj h)
  · rw [xs_key hj, hk]

omit [AllocModel] [XHostV] in
/-- No match: a new group. -/
theorem g_none {m : MachineData} (hmiss : ∀ t < lenM m, word m.dmem (slot m t) ≠ mnOf m) : gOf m = lenM m := by
  unfold gOf
  rw [firstKey_none fun x hx => ?_]
  · simp [xsOf, elems]
  · simp only [xsOf, elems, List.mem_map, List.mem_range] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rw [head_elem]
    exact fun h => hmiss t ht (Option.some.inj h)

/-- **One comparison**: group `j` found (the tail), the next head, or the scan done (the push's test). -/
theorem turn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {j : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 22)) (hH : Hd m j st) :
    Eventually (stepX) (fun st' => (st'.pc = Host.addrOf (k + 52) ∧ Tj m st') ∨
      (st'.pc = Host.addrOf (k + 22) ∧ Hd m (j + 1) st') ∨
      (st'.pc = Host.addrOf (k + 29) ∧ Pt m (lenM m) st')) st := by
  have hj := hH.lt
  obtain ⟨hB, hW, h0, w0⟩ := nats hpre.stk
  obtain ⟨hBm0, hBn⟩ := frame_ok hpre.stk
  obtain ⟨sM0, sN, sB, sV, se⟩ := slot_ok hpre hj
  have hlen := len32 hpre
  have hBm : Mapped st.data.dmem (B m) 88 := hBm0.of_kept hH.cf.kept
  have sM : Mapped st.data.dmem (slot m j) 8 := (sM0.mono (by decide)).of_kept hH.cf.kept
  have sB' := sB
  unfold Apart at sB'
  have sN' := sN
  unfold NoWrap at sN'
  have hrsp := hH.rsp
  have hsl : reg st.data .rax + reg st.data .rdx = slot m j + BitVec.ofInt 64 0 := by
    rw [hH.rax, hH.rdx, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    rfl
  let E := Env.ofMachine st.data [(B m, 88), (slot m j, 8)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E AddProdWalks.ST st.data := by match_auto using [AddProdWalks.ST] [hrsp, hsl]
  ok_split wT_ok with hk0 hbx0 hsp0 hmem0 hr0 hk1 hdx1 hsi1 hsp1 hmem1 hr1
  have hBn32 : NoWrap (B m + BitVec.ofNat 64 32) 48 := by
    have := hBn
    unfold NoWrap at this ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hA : Apart (slot m j) 32 (B m + BitVec.ofNat 64 32) 48 := by
    have := hBn
    unfold NoWrap at this
    unfold Apart
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hkey : word st.data.dmem (slot m j) = word m.dmem (slot m j) := hH.fr.word fun i hi =>
    not_inRange_of_apart hA sN hBn32 (by omega)
  have h1 : (Sym.load 1 0 8).eval E = word m.dmem (slot m j) := by
    rw [show (Sym.load 1 0 8).eval E = E.load 1 0 8 from rfl, load_eq (r := 1) rfl sM (by decide),
      BitVec.add_zero, hkey]
  have hkc := key_cmp (E := E) h1 hH.r15
  have hec := end_cmp (E := E) (n := lenM m) (j := j) (by omega) hj hH.rbp hH.rdx
  have hpt : ∀ st' : MachineState, Match E wT.S1 st'.data → word m.dmem (slot m j) ≠ mnOf m →
      Pt m (j + 1) st' := fun st' hm' hne => by
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem1
    refine ⟨(keepR hm' hk1 (by simp)).trans hH.rax, (keepR hm' hk1 (by simp)).trans hH.rbx,
      (keepR hm' hk1 (by simp)).trans hH.rbp, (keepR hm' hk1 (by simp)).trans hH.rcx,
      (keepR hm' hk1 (by simp)).trans hH.r8, (keepR hm' hk1 (by simp)).trans hH.r12,
      (keepR hm' hk1 (by simp)).trans hH.r13, (keepR hm' hk1 (by simp)).trans hH.r14,
      (keepR hm' hk1 (by simp)).trans hH.r15, (reg_of hm' hsp1).trans (eval_ptr rfl 8),
      ⟨by rw [hd]; exact hH.cf.words, hm'.df.trans hH.cf.df, by rw [hd]; exact hH.cf.kept⟩,
      by rw [hd]; exact hH.fr, fun t ht => ?_⟩
    rcases Nat.lt_or_ge t j with h | h
    · exact hH.miss t h
    · obtain rfl : t = j := by omega
      exact hne
  refine walk_then hp wT hwf (by walk_ret) hpc hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ => ?_, fun st' ⟨hm', hc, hpc'⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · have h := hc.1
    dsimp only at h
    rw [hkc] at h
    simp only [decide_eq_true_eq] at h
    have hg := g_found hj hH.miss h
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem0
    have hv8 : ptrAt st.data.dmem (gv m) = ptrM m := hH.fr.word fun i hi => by
      have vB' := vB hpre
      have vN := hpre.vN
      unfold Apart at vB'
      unfold NoWrap at hBn vN
      range_omega
    refine .done _ (.inl ⟨hpc', by rw [hd, hv8]; exact (keepR hm' hk0 (by simp)).trans hH.rax,
      (reg_of hm' hbx0).trans (by rw [hg]; exact hH.rsi), (keepR hm' hk0 (by simp)).trans hH.rcx,
      (keepR hm' hk0 (by simp)).trans hH.r8, (keepR hm' hk0 (by simp)).trans hH.r12,
      (keepR hm' hk0 (by simp)).trans hH.r14, (reg_of hm' hsp0).trans (eval_ptr rfl 8),
      by rw [hd]; exact hH.cf.words, hm'.df.trans hH.cf.df,
      .inl ⟨by omega, by rw [hd]; exact hH.fr, by rw [hd]; exact hH.cf.kept⟩⟩)
  · have h := hc.2.1
    dsimp only at h
    rw [hkc] at h
    simp only [decide_eq_false_iff_not] at h
    have h' := hc.1
    dsimp only at h'
    rw [hec] at h'
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h'
    refine .done _ (.inr (.inl ⟨hpc', ⟨hpt st' hm' h, by omega, ?_, ?_⟩⟩))
    · refine (reg_of hm' hsi1).trans ?_
      show BinOp.apply .add .W64 (reg st.data .rsi) (BitVec.ofNat 64 1) = _
      rw [hH.rsi, rsi_next]
    · refine (reg_of hm' hdx1).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (reg st.data .rdx) = _
      rw [hH.rdx, rdx_next]
  · have h := hc.2.1
    dsimp only at h
    rw [hkc] at h
    simp only [decide_eq_false_iff_not] at h
    have h' := hc.1
    dsimp only at h'
    rw [hec] at h'
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h'
    refine .done _ (.inr (.inr ⟨hpc', ?_⟩))
    rw [h']
    exact hpt st' hm' h

end

end

end X86.Pilot.AddProd
