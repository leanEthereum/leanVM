module

public import X86.Pilot.NC18Entry

/-!
# `build_leaves`' pool task: the row's search

From row `r`'s head: the formulas' header read, the first search (`Srch`: `partition_point`'s halving at `8r`, `hs`),
its last step (`Last`), the formula `at(8r)` found (`Disp`). What the task reads is as at the entry (`rdW`); a walk
that writes nothing keeps `Fix` (`Fix.of_eq`).
-/

namespace X86.Pilot.NC18Row

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit X86.Pilot.NC18Entry

@[expose] public section

variable [XHostV]

/-- The first search's head: the halving at `8r` from `base` over `size` formulas. -/
structure Srch (k : Nat) (m : MachineData) (r base size : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 31)
  fx : Fix m r st.data
  r15 : reg st.data .r15 = reg m .rdx
  rsi : reg st.data .rsi = fsP m
  rax : reg st.data .rax = BitVec.ofNat 64 (nF m)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (8 * r)
  rcx : reg st.data .rcx = BitVec.ofNat 64 base
  rdx : reg st.data .rdx = BitVec.ofNat 64 size
  fuel : ∃ f, hs (off m) (8 * r) f base size = hs (off m) (8 * r) (nF m) 0 (nF m) ∧ size ≤ f + 1
  two : 2 ≤ size
  le : base + size ≤ nF m

/-- The first search's last step: the halving's base. -/
structure Last (k : Nat) (m : MachineData) (r : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 46)
  fx : Fix m r st.data
  r15 : reg st.data .r15 = reg m .rdx
  rsi : reg st.data .rsi = fsP m
  rax : reg st.data .rax = BitVec.ofNat 64 (nF m)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (8 * r)
  rcx : reg st.data .rcx = BitVec.ofNat 64 (hs (off m) (8 * r) (nF m) 0 (nF m))

/-- The formula `at(8r)` found. -/
structure Disp (k : Nat) (m : MachineData) (r : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 54)
  fx : Fix m r st.data
  r15 : reg st.data .r15 = reg m .rdx
  rsi : reg st.data .rsi = fsP m
  rbp : reg st.data .rbp = BitVec.ofNat 64 (8 * r)
  rcx : reg st.data .rcx = BitVec.ofNat 64 (fi m (8 * r))

/-! ## What the task reads -/

/-- A word the task reads is as at the entry. -/
theorem rdW {m d : MachineData} (hpre : Pre m) {r : Nat} (hr : r ≤ hiN m)
    (hf : SameOutside m.dmem d.dmem (Xk m r)) {a : BitVec 64} {n : Nat} (hnw : NoWrap a n)
    (hK : Apart a n (K m) 1464) (hO : Apart a n (outR m) (outN m)) {o : Nat} (ho : o + 8 ≤ n) :
    word d.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) :=
  hf.word fun j hj hx => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx
    · exact not_inRange_of_apart (hK.mono (Nat.le_refl _) (by decide)) hnw (hpre.kNw.mono (by decide))
        (by omega) hx
    · exact not_inRange_of_apart (hO.mono (Nat.le_refl _) (by unfold outN; omega)) hnw
        (hpre.oNw.mono (by unfold outN; omega)) (by omega) hx

theorem rdOf {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat}
    (h : (a, n) ∈ [(cloP m, 40), (atP m, 8), (hdrP m, 24), (fsP m, 64 * nF m), (lenP m, 8)]) :
    Apart a n (K m) 1464 ∧ Apart a n (outR m) (outN m) := hpre.rd _ h

/-- The formulas' header and `len` as at the entry. -/
theorem hdrW {m d : MachineData} (hpre : Pre m) {r : Nat} (hr : r ≤ hiN m) (hf : SameOutside m.dmem d.dmem (Xk m r))
    {o : Nat} (ho : o + 8 ≤ 24) : word d.dmem (hdrP m + BitVec.ofNat 64 o) = word m.dmem (hdrP m + BitVec.ofNat 64 o) :=
  rdW hpre hr hf hpre.hNw (rdOf hpre (by simp)).1 (rdOf hpre (by simp)).2 ho

theorem atW {m d : MachineData} (hpre : Pre m) {r : Nat} (hr : r ≤ hiN m) (hf : SameOutside m.dmem d.dmem (Xk m r)) :
    word d.dmem (atP m) = hdrP m := by
  have := rdW hpre hr hf hpre.aNw (rdOf hpre (a := atP m) (by simp)).1 (rdOf hpre (a := atP m) (by simp)).2
    (o := 0) (by decide)
  rw [BitVec.add_zero] at this
  exact this

theorem lenW {m d : MachineData} (hpre : Pre m) {r : Nat} (hr : r ≤ hiN m) (hf : SameOutside m.dmem d.dmem (Xk m r)) :
    word d.dmem (lenP m) = word m.dmem (lenP m) := by
  have := rdW hpre hr hf hpre.lNw (rdOf hpre (a := lenP m) (by simp)).1 (rdOf hpre (a := lenP m) (by simp)).2
    (o := 0) (by decide)
  rw [BitVec.add_zero] at this
  exact this

/-- Formula `f`'s words as at the entry. -/
theorem fW {m d : MachineData} (hpre : Pre m) {r : Nat} (hr : r ≤ hiN m) (hf : SameOutside m.dmem d.dmem (Xk m r))
    {f : Nat} (hfn : f < nF m) {o : Nat} (ho : o + 8 ≤ 64) :
    word d.dmem (fA m f + BitVec.ofNat 64 o) = word m.dmem (fA m f + BitVec.ofNat 64 o) := by
  obtain ⟨-, n, a1, a2⟩ := mapF hpre (Kept.refl _) hfn
  exact rdW hpre hr hf n a1 a2 ho

/-- A walk that writes nothing and keeps the shared registers keeps `Fix`. -/
theorem Fix.of_eq {m d d' : MachineData} {r : Nat} (h : Fix m r d) (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df)
    (hbx : reg d' .rbx = reg d .rbx) (h12 : reg d' .r12 = reg d .r12) (h13 : reg d' .r13 = reg d .r13)
    (h14 : reg d' .r14 = reg d .r14) (hsp : rspOf d' = rspOf d) : Fix m r d' :=
  ⟨⟨fun p hp => by rw [hd]; exact h.cf.words p hp, hdf.trans h.cf.df, by rw [hd]; exact h.cf.kept⟩,
    hbx.trans h.rbx, h12.trans h.r12, h13.trans h.r13, h14.trans h.r14, hsp.trans h.rsp, h.ge, h.lt,
    fun k' h1 h2 e he c hc => by rw [hd]; exact h.done k' h1 h2 e he c hc, by rw [hd]; exact h.fr⟩

/-! ## Arithmetic of the walks -/

omit [XHostV] in
theorem toN (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := BitVec.ofNat_toNat 64 x |>.trans (BitVec.setWidth_eq x)

omit [XHostV] in
theorem mul8 {r : Nat} : BinOp.apply .mul .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * r) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [Nat.mul_comm, BitVec.ofNat_mul]

omit [XHostV] in
theorem nF_lt (m : MachineData) : nF m < 2 ^ 64 := (word m.dmem (hdrP m + BitVec.ofNat 64 16)).isLt

/-! ## The row head -/

/-- The header's region apart from the frame, `at`'s word apart from the frame and the header. -/
theorem sepR {m : MachineData} (hpre : Pre m) :
    [(B m, 360), (atP m, 8), (hdrP m, 24)].Pairwise fun e e' => Apart e.1 e.2 e'.1 e'.2 := by
  obtain ⟨g1, -, -, -⟩ := geo hpre
  have a1 : Apart (atP m) 8 (K m) 1464 := (rdOf hpre (a := atP m) (by simp)).1
  have a2 : Apart (hdrP m) 24 (K m) 1464 := (rdOf hpre (a := hdrP m) (by simp)).1
  have s : Apart (atP m) 8 (hdrP m) 24 := (List.pairwise_cons.mp hpre.sep).1 (hdrP m, 24) (by simp)
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h => by simp at h)
    List.Pairwise.nil))
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    unfold Apart at a1 a2
    rcases he with rfl | rfl
    · dsimp only; unfold Apart; omega
    · dsimp only; unfold Apart; omega
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact s

/-- **The row head**: the first search started, or its last step for one formula. -/
theorem rowStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {r : Nat} (st : MachineState)
    (hR : Row k m r st) :
    Eventually (stepX) (fun st' => Srch k m r 0 (nF m) st' ∨ Last k m r st') st := by
  have hfx := hR.fx
  have hk := hfx.cf.kept
  have hr : r ≤ hiN m := Nat.le_of_lt hfx.lt
  obtain ⟨bM, bW⟩ := mapB hpre hk
  let E := Env.ofMachine st.data [(B m, 360), (atP m, 8), (hdrP m, 24)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨bM, bW⟩, ⟨hpre.aMap.of_kept hk, hpre.aNw⟩, ⟨hpre.hMap.of_kept hk, hpre.hNw⟩, trivial⟩
    (sepR hpre)
  have hm : Match E SR st.data := by
    have h0 : Match E (init [360, 8, 24] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 8).symm,
        hfx.rbx.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show E.load 1 0 8 = E.base 2 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := hdrP m) (n := 24) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    have := load_eq (m := st.data) (R := [(B m, 360), (atP m, 8), (hdrP m, 24)]) (vars := fun _ => 0) (ret := 0)
      (r := 1) rfl (hpre.aMap.of_kept hk) (off := 0) (by decide)
    rw [this, BitVec.add_zero]
    exact atW hpre hr hfx.fr
  ok_split wR_ok with r0 b0 k0 m0 r2 b2 k2 m2
  simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at r0 r2
  obtain ⟨a0, c0, s0, rb0, p0⟩ := r0
  obtain ⟨a2, c2, d2, s2, rb2, p2⟩ := r2
  have hn : E.load 2 16 8 = BitVec.ofNat 64 (nF m) := by
    rw [load_eq (r := 2) rfl (hpre.hMap.of_kept hk) (by decide), hdrW hpre hr hfx.fr (by decide)]
    exact (toN _).symm
  have hs : E.load 2 8 8 = fsP m := by
    rw [load_eq (r := 2) rfl (hpre.hMap.of_kept hk) (by decide), hdrW hpre hr hfx.fr (by decide)]
    rfl
  have hp8 : (Sym.bin .mul .W64 (.reg .r14) (.lit 8)).eval E = BitVec.ofNat 64 (8 * r) := by
    show BinOp.apply .mul .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 8) = _
    rw [show st.data.regs.get64 .r14 = _ from hfx.r14, mul8]
  have hnL := nF_lt m
  have hnP := hpre.nPos
  simp only [NC18Walks.keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at k0 k2
  obtain ⟨k12, k13, k14, k15⟩ := k0
  obtain ⟨l12, l13, l14, l15⟩ := k2
  refine walk_then hp wR hwf (by walk_ret) hR.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => ?_, fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- One formula.
    have h1 : nF m = 1 := by
      have := hc.1
      simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, hn, beq_iff_eq] at this
      have := congrArg BitVec.toNat this
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hd := Match.dmem_eq hm' hwf m0
    refine ⟨hpc', Fix.of_eq hfx hd hm'.df ((hm'.regs .rbx _ b0).trans ((ptr0 rfl).trans hfx.rbx.symm))
      (hm'.regs .r12 _ k12) (hm'.regs .r13 _ k13) (hm'.regs .r14 _ k14)
      ((hm'.regs .rsp _ p0).trans ((eval_ptr rfl 8).trans hfx.rsp.symm)),
      (hm'.regs .r15 _ k15).trans hR.r15, (hm'.regs .rsi _ s0).trans hs, (hm'.regs .rax _ a0).trans hn,
      (hm'.regs .rbp _ rb0).trans hp8, (hm'.regs .rcx _ c0).trans ?_⟩
    rw [h1]
    rfl
  · -- No formula: refuted.
    exfalso
    have := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, hn, BitVec.and_self,
      beq_iff_eq] at this
    have := congrArg BitVec.toNat this
    simp only [BitVec.toNat_ofNat] at this
    omega
  · -- The search.
    have h2 : 2 ≤ nF m := by
      have q1 := hc.1
      have q2 := hc.2.1
      simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, hn, BitVec.and_self] at q1 q2
      have e1 : BitVec.ofNat 64 (nF m) ≠ 0#64 := by simpa using q1
      have e2 : BitVec.ofNat 64 (nF m) ≠ BitVec.ofNat 64 1 := by simpa using q2
      have f1 : nF m ≠ 0 := fun h => e1 (by rw [h])
      have f2 : nF m ≠ 1 := fun h => e2 (by rw [h])
      omega
    have hd := Match.dmem_eq hm' hwf m2
    refine ⟨hpc', Fix.of_eq hfx hd hm'.df ((hm'.regs .rbx _ b2).trans ((ptr0 rfl).trans hfx.rbx.symm))
      (hm'.regs .r12 _ l12) (hm'.regs .r13 _ l13) (hm'.regs .r14 _ l14)
      ((hm'.regs .rsp _ p2).trans ((eval_ptr rfl 8).trans hfx.rsp.symm)),
      (hm'.regs .r15 _ l15).trans hR.r15, (hm'.regs .rsi _ s2).trans hs, (hm'.regs .rax _ a2).trans hn,
      (hm'.regs .rbp _ rb2).trans hp8, (hm'.regs .rcx _ c2).trans rfl, (hm'.regs .rdx _ d2).trans hn,
      ⟨nF m, rfl, by omega⟩, h2, by omega⟩

end

end X86.Pilot.NC18Row
