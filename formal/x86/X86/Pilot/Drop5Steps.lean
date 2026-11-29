module

public import X86.Pilot.Drop5Kit

/-!
# `<Vec<(String, Vec<Vec<E>>)> as Drop>::drop`: the points and the inner steps

The tests' values, the prefixes of the blocks each point has freed, the walks' environments, the points (`Hd` at the
outer head, `Sd` after the string, `Id` at the inner head, `Bd` after an inner vector, `Td` after the inner loop, `Ud`
after the outer buffer) and the steps `head`, `sstep`, `istep`, `bstep`.
-/

namespace X86.Pilot.Drop5

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall X86.Code.F.Drop_5
open X86.Pilot.DropCoord (capOf ptrOf lenOf szOf bufB SameB same_off mem_buf)

@[expose] public section

/-! ## Values -/

theorem cz_eval [Labels] (E : Env) (r o : Nat) :
    (SBool.cmp .eq .W64 (.load r o 8) (.lit 0)).eval E = decide (E.load r o 8 = 0) := by
  show CmpOp.apply .eq .W64 (E.load r o 8) (BitVec.ofNat 64 0) = _
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact Iff.rfl

theorem az_eval [Labels] (E : Env) (x : Sym) :
    (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval E = decide ((x.eval E).toNat = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (x.eval E) (x.eval E)) (BitVec.ofNat 64 0) = _
  generalize x.eval E = v
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq (by rw [h]; rfl)⟩

theorem cnt_eval [Labels] {E : Env} {n j : Nat} (hr : E.regs .r13 = BitVec.ofNat 64 (n - j)) (hj : j < n)
    (hn : n < 2 ^ 64) :
    (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.reg .r13) (.lit 1)) (.lit 0))).eval E = !decide (j + 1 = n) := by
  show (!CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (E.regs .r13) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = _
  rw [hr]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  have h1 : BitVec.ofNat 64 (n - j) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (n - (j + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [h1]
  by_cases h : j + 1 = n
  · simp [h]
  · have : BitVec.ofNat 64 (n - (j + 1)) ≠ 0 := by
      intro h'
      have h2 : (BitVec.ofNat 64 (n - (j + 1))).toNat = 0 := by rw [h']; rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h2
      omega
    simpa [h] using this

theorem next_eval [Labels] {E : Env} {x : BitVec 64} {i : Nat} (hb : E.regs .rbx = x)
    (hr : E.regs .r15 = BitVec.ofNat 64 i) (hi : i < x.toNat) :
    (SBool.not (.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.reg .r15) (.lit 1)))).eval E =
      !decide (i + 1 = x.toNat) := by
  show (!CmpOp.apply .eq .W64 (E.regs .rbx) (BinOp.apply .add .W64 (E.regs .r15) (BitVec.ofNat 64 1))) = _
  rw [hb, hr]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

theorem eT_eval [Labels] {E : Env} {p : BitVec 64} {i : Nat} (h14 : E.regs .r14 = p)
    (h15 : E.regs .r15 = BitVec.ofNat 64 i) : eT.eval E = eAt p i := by
  show BinOp.apply .add .W64 (E.regs .r14) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (E.regs .r15)
    (BinOp.apply .mul .W64 (E.regs .r15) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4)) = _
  rw [h14, h15]
  have hs : shiftCount .W64 (BitVec.ofNat 64 4) = 4 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, hs, eAt]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Width.bits]
  omega

theorem nw {a : BitVec 64} {n : Nat} (h : a.toNat + n ≤ 2 ^ 64) : NoWrap a n := h

/-- A word of a region whose bytes are the entry's. -/
theorem ld [Labels] {m d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {r : Nat} {a : BitVec 64} {n o : Nat} (hR : R[r]? = some (a, n)) (hmap : Mapped d.dmem a n)
    (hs : SameB m.dmem d.dmem a n) (ho : o + 8 ≤ n) :
    (Env.ofMachine d R vars ret).load r o 8 = word m.dmem (a + BitVec.ofNat 64 o) := by
  rw [load_eq hR hmap ho]; exact same_word hs ho

/-! ## Prefixes -/

section
variable [AllocModel]

theorem buf_ne {d : DataMem} {s : BitVec 64} (hc : capOf d s ≠ 0) :
    bufB d s = [(ptrOf d s, szOf d (ptrOf d s))] := by unfold bufB; simp only [hc, ↓reduceIte]

theorem buf_zero {d : DataMem} {s : BitVec 64} (hc : capOf d s = 0) : bufB d s = [] := by
  unfold bufB; simp only [hc, ↓reduceIte]

theorem splitE {d : DataMem} {p : BitVec 64} {n i : Nat} (hi : i < n) :
    ∃ r, blks d p n = blks d p i ++ (bufB d (eAt p i) ++ (ins d (eAt p i) (lenOf d (vv (eAt p i))) ++
      (bufB d (vv (eAt p i)) ++ r))) := by
  obtain ⟨r, hr⟩ := blks_le d p (show i + 1 ≤ n by omega)
  exact ⟨r, by rw [hr, blks_succ]; unfold eblk; simp only [List.append_assoc]⟩

theorem pfxS {d : DataMem} {p : BitVec 64} {n i : Nat} (hi : i < n) (hc : capOf d (eAt p i) ≠ 0) :
    ∃ r, blks d p n = blks d p i ++ (ptrOf d (eAt p i), szOf d (ptrOf d (eAt p i))) :: r := by
  obtain ⟨r, hr⟩ := splitE (d := d) (p := p) hi
  rw [buf_ne hc] at hr
  exact ⟨_, hr⟩

theorem pfxI {d : DataMem} {p : BitVec 64} {n i j : Nat} (hi : i < n) (hj : j < lenOf d (vv (eAt p i)))
    (hc : capOf d (iAt d (eAt p i) j) ≠ 0) :
    ∃ r, blks d p n = (blks d p i ++ (bufB d (eAt p i) ++ ins d (eAt p i) j)) ++
      (ptrOf d (iAt d (eAt p i) j), szOf d (ptrOf d (iAt d (eAt p i) j))) :: r := by
  obtain ⟨r, hr⟩ := splitE (d := d) (p := p) hi
  obtain ⟨r', hr'⟩ := ins_le d (eAt p i) (show j + 1 ≤ lenOf d (vv (eAt p i)) by omega)
  rw [hr', ins_succ, buf_ne hc] at hr
  refine ⟨r' ++ (bufB d (vv (eAt p i)) ++ r), ?_⟩
  rw [hr]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem pfxT {d : DataMem} {p : BitVec 64} {n i : Nat} (hi : i < n) (hc : capOf d (vv (eAt p i)) ≠ 0) :
    ∃ r, blks d p n = (blks d p i ++ (bufB d (eAt p i) ++ ins d (eAt p i) (lenOf d (vv (eAt p i))))) ++
      (ptrOf d (vv (eAt p i)), szOf d (ptrOf d (vv (eAt p i)))) :: r := by
  obtain ⟨r, hr⟩ := splitE (d := d) (p := p) hi
  rw [buf_ne hc] at hr
  refine ⟨r, ?_⟩
  rw [hr]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem pfxB {d : DataMem} {p : BitVec 64} {n i j : Nat} (hi : i < n) (hj : j ≤ lenOf d (vv (eAt p i)))
    (hc : capOf d (vv (eAt p i)) ≠ 0) :
    ∃ r, blks d p n = (blks d p i ++ (bufB d (eAt p i) ++ ins d (eAt p i) j)) ++ r ∧
      (ptrOf d (vv (eAt p i)), szOf d (ptrOf d (vv (eAt p i)))) ∈ r := by
  obtain ⟨r, hr⟩ := splitE (d := d) (p := p) hi
  obtain ⟨r', hr'⟩ := ins_le d (eAt p i) hj
  rw [hr', buf_ne hc] at hr
  refine ⟨r' ++ ((ptrOf d (vv (eAt p i)), szOf d (ptrOf d (vv (eAt p i)))) :: r), ?_,
    List.mem_append_right _ (List.mem_cons_self ..)⟩
  rw [hr]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem pfxE {d : DataMem} {p : BitVec 64} {n i j : Nat} (hi : i < n) (hj : j ≤ lenOf d (vv (eAt p i))) :
    ∃ r, blks d p n = (blks d p i ++ (bufB d (eAt p i) ++ ins d (eAt p i) j)) ++ r := by
  obtain ⟨r, hr⟩ := splitE (d := d) (p := p) hi
  obtain ⟨r', hr'⟩ := ins_le d (eAt p i) hj
  rw [hr'] at hr
  exact ⟨r' ++ (bufB d (vv (eAt p i)) ++ r), by rw [hr]; simp only [List.append_assoc]⟩

/-! ## Environments -/

variable {m : MachineData}

theorem env0 [Labels] (hpre : Pre m) {d : MachineData} {L : List (BitVec 64 × Nat)} (hp : Pt m d L)
    {vars : Nat → BitVec 64} {ret : BitVec 64} : (Env.ofMachine d [(F m, 72)] vars ret).WF := by
  obtain ⟨r, hL⟩ := hp.pfx
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have := hpre.sp
  exact Env.wf_of ⟨⟨fmap hpre hL hp.eff, nw (a := F m) (n := 72) (by omega)⟩, trivial⟩ (List.pairwise_singleton _ _)

theorem env1 [Labels] (hpre : Pre m) {d : MachineData} {L : List (BitVec 64 × Nat)} (hp : Pt m d L) {i : Nat}
    (hi : i < nM m) {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (Env.ofMachine d [(F m, 72), (el m i, 48)] vars ret).WF ∧ Mapped d.dmem (el m i) 48 ∧
      SameB m.dmem d.dmem (el m i) 48 := by
  obtain ⟨r, hL⟩ := hp.pfx
  have hF := fmap hpre hL hp.eff
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have hsp := hpre.sp; have t0 := hpre.tNw; have tW := hpre.tW
  unfold NoWrap at t0; unfold Apart at tW
  have he := el_nat hpre hi
  have hes : SameB m.dmem d.dmem (el m i) 48 := same_off hp.com.elems (o := 48 * i) (by omega)
  have hem : Mapped d.dmem (el m i) 48 := fun j hj => by
    rw [hes j hj]; exact hpre.tMap.shift (o := 48 * i) (by omega) j hj
  refine ⟨Env.wf_of ⟨⟨hF, nw (a := F m) (n := 72) (by omega)⟩, ⟨hem, nw (a := el m i) (n := 48) (by omega)⟩, trivial⟩
    ?_, hem, hes⟩
  have h01 : Apart (F m) 72 (el m i) 48 := by unfold Apart; omega
  exact List.Pairwise.cons (fun a ha => by rw [List.mem_singleton] at ha; subst ha; exact h01)
    (List.pairwise_singleton _ _)

/-- The inner vector's facts at a point inside the inner loop. -/
theorem env2 [Labels] (hpre : Pre m) {d : MachineData} {i j j' : Nat}
    (hp : Pt m d (pre m i ++ (bufB m.dmem (el m i) ++ ins m.dmem (el m i) j'))) (hi : i < nM m)
    (hj' : j' ≤ ln2 m i) (hj : j < ln2 m i) {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (Env.ofMachine d [(F m, 72), (el m i, 48), (inr m i j, 24)] vars ret).WF ∧ Mapped d.dmem (inr m i j) 24 ∧
      SameB m.dmem d.dmem (inr m i j) 24 := by
  obtain ⟨-, hem, -⟩ := env1 hpre hp hi (vars := vars) (ret := ret)
  obtain ⟨r0, hL0⟩ := hp.pfx
  have hF := fmap hpre hL0 hp.eff
  have hg := hpre.good i hi
  have hc0 : capOf m.dmem (vv (el m i)) ≠ 0 := fun h => by
    have h' : ln2 m i = 0 := hg.1 h
    omega
  have h24 : 24 * ln2 m i ≤ szOf m.dmem (ptrOf m.dmem (vv (el m i))) := hg.2 hc0
  obtain ⟨r, hL, hbv⟩ := pfxB (d := m.dmem) (p := pM m) (n := nM m) hi hj' hc0
  obtain ⟨-, hbm0, hbs0⟩ := own_later hpre hL hp.eff hbv
  obtain ⟨-, -, -, hn0, -, hwb0, htb0⟩ := hpre.own _ (by
    show _ ∈ blks m.dmem (pM m) (nM m); rw [hL]; exact List.mem_append_right _ hbv)
  have hbm : Mapped d.dmem (ptrOf m.dmem (vv (el m i))) (szOf m.dmem (ptrOf m.dmem (vv (el m i)))) := hbm0
  have hbs : SameB m.dmem d.dmem (ptrOf m.dmem (vv (el m i))) (szOf m.dmem (ptrOf m.dmem (vv (el m i)))) := hbs0
  have hn : (ptrOf m.dmem (vv (el m i))).toNat + szOf m.dmem (ptrOf m.dmem (vv (el m i))) ≤ 2 ^ 64 := hn0
  have hwb : Apart (ptrOf m.dmem (vv (el m i))) (szOf m.dmem (ptrOf m.dmem (vv (el m i)))) (W m) (K + 8) := hwb0
  have htb : Apart (ptrOf m.dmem (vv (el m i))) (szOf m.dmem (ptrOf m.dmem (vv (el m i)))) (pM m) (48 * nM m) :=
    htb0
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have hsp := hpre.sp; have t0 := hpre.tNw; have tW := hpre.tW
  unfold NoWrap at t0; unfold Apart at tW hwb htb
  have he := el_nat hpre hi
  have hin : (inr m i j).toNat = (ptrOf m.dmem (vv (el m i))).toNat + 24 * j :=
    toNat_add_ofNat _ _ (by omega)
  have his : SameB m.dmem d.dmem (inr m i j) 24 := same_off hbs (o := 24 * j) (by omega)
  have him : Mapped d.dmem (inr m i j) 24 := hbm.shift (o := 24 * j) (by omega)
  refine ⟨Env.wf_of ⟨⟨hF, nw (a := F m) (n := 72) (by omega)⟩, ⟨hem, nw (a := el m i) (n := 48) (by omega)⟩,
    ⟨him, nw (a := inr m i j) (n := 24) (by omega)⟩, trivial⟩ ?_, him, his⟩
  have h01 : Apart (F m) 72 (el m i) 48 := by unfold Apart; omega
  have h02 : Apart (F m) 72 (inr m i j) 24 := by unfold Apart; omega
  have h12 : Apart (el m i) 48 (inr m i j) 24 := by unfold Apart; omega
  refine List.Pairwise.cons (fun a ha => ?_) (List.Pairwise.cons (fun a ha => ?_) (List.pairwise_singleton _ _))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact h01
    · exact h02
  · rw [List.mem_singleton] at ha; subst ha; exact h12

/-! ## The points -/

/-- The outer head at element `i`: elements `0` to `i - 1` freed. -/
structure Hd [Host] (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 13)
  pt : Pt m st.data (pre m i)
  lt : i < nM m
  r15 : reg st.data .r15 = BitVec.ofNat 64 i

/-- After element `i`'s string. -/
structure Sd [Host] (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 21)
  pt : Pt m st.data (pre m i ++ bufB m.dmem (el m i))
  lt : i < nM m
  r15 : reg st.data .r15 = BitVec.ofNat 64 i
  r12 : reg st.data .r12 = el m i

/-- The inner head at inner vector `j` of element `i`. -/
structure Id [Host] (k : Nat) (m : MachineData) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 27)
  pt : Pt m st.data (pre m i ++ (bufB m.dmem (el m i) ++ ins m.dmem (el m i) j))
  lt : i < nM m
  r15 : reg st.data .r15 = BitVec.ofNat 64 i
  r12 : reg st.data .r12 = el m i
  jl : j < ln2 m i
  rbp : reg st.data .rbp = inr m i j + BitVec.ofNat 64 8
  r13 : reg st.data .r13 = BitVec.ofNat 64 (ln2 m i - j)

/-- After inner vector `j` of element `i`. -/
structure Bd [Host] (k : Nat) (m : MachineData) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 32)
  pt : Pt m st.data (pre m i ++ (bufB m.dmem (el m i) ++ ins m.dmem (el m i) (j + 1)))
  lt : i < nM m
  r15 : reg st.data .r15 = BitVec.ofNat 64 i
  r12 : reg st.data .r12 = el m i
  jl : j < ln2 m i
  rbp : reg st.data .rbp = inr m i j + BitVec.ofNat 64 8
  r13 : reg st.data .r13 = BitVec.ofNat 64 (ln2 m i - j)

/-- After element `i`'s inner loop. -/
structure Td [Host] (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 36)
  pt : Pt m st.data (pre m i ++ (bufB m.dmem (el m i) ++ ins m.dmem (el m i) (ln2 m i)))
  lt : i < nM m
  r15 : reg st.data .r15 = BitVec.ofNat 64 i
  r12 : reg st.data .r12 = el m i

/-- After element `i`'s outer buffer. -/
structure Ud [Host] (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 41)
  pt : Pt m st.data (pre m (i + 1))
  lt : i < nM m
  r15 : reg st.data .r15 = BitVec.ofNat 64 i

omit [AllocModel] in
theorem ptr10 [Labels] {d : MachineData} {i : Nat} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} (hR : R[1]? = some (el m i, 48)) : (Sym.ptr 1 0).eval (Env.ofMachine d R vars ret) = el m i :=
  (eval_ptr (env := Env.ofMachine d R vars ret) hR 0).trans (BitVec.add_zero _)

/-! ## The steps -/

/-- **The outer head**: the string's capacity, then nothing or `free` on its buffer. -/
theorem head [Host] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hpre : Pre m) {i : Nat} {st : MachineState} (h : Hd k m i st) : Eventually (step1 Host.exe) (Sd k m i) st := by
  obtain ⟨hwf, hem, hes⟩ := env1 hpre h.pt h.lt (vars := fun _ => 0) (ret := (Host.addrOf (k + 21)).toBitVec)
  have hn : i < 2 ^ 64 := by have := (reg m .rsi).isLt; have := h.lt; unfold nM at *; omega
  have hm : Match (Env.ofMachine st.data [(F m, 72), (el m i, 48)] (fun _ => 0) (Host.addrOf (k + 21)).toBitVec)
      hS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.pt.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial
      ⟨(eT_eval h.pt.com.r14 h.r15).trans (ptr10 rfl).symm, trivial⟩
  have he12 : eT.eval (Env.ofMachine st.data [(F m, 72), (el m i, 48)] (fun _ => 0) (Host.addrOf (k + 21)).toBitVec)
      = el m i := eT_eval h.pt.com.r14 h.r15
  ok_split wH_ok with m0 c1 r120 r121 r150 r151 rdi1 rg0 rg1
  have hcap := cz_eval (Env.ofMachine st.data [(F m, 72), (el m i, 48)] (fun _ => 0) (Host.addrOf (k + 21)).toBitVec)
    1 0
  rw [ld (m := m) rfl hem hes (by omega), BitVec.add_zero] at hcap
  refine walk_then hp wH hwf (by walk_ret) h.pc hm ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hcd, hpc'⟩ => ?_, trivial⟩
  · have hc0 : capOf m.dmem (el m i) = 0 := by
      have := hcd.1; dsimp only at this; rw [hcap] at this; exact of_decide_eq_true this
    have hpt := pt_mid hpre h.pt hwf hm' m0
    refine ⟨hpc', ?_, h.lt, (hm'.regs .r15 _ r150).trans h.r15, (hm'.regs .r12 _ r120).trans he12⟩
    rw [buf_zero hc0, List.append_nil]; exact hpt
  · have hc0 : capOf m.dmem (el m i) ≠ 0 := by
      have := hcd.1; dsimp only at this; rw [hcap] at this; exact of_decide_eq_false this
    obtain ⟨hrsp', hc', he', hdf'⟩ := pt_cl hpre h.pt hwf hm' c1
    obtain ⟨r, hL⟩ := pfxS (d := m.dmem) (p := pM m) (n := nM m) h.lt hc0
    have hrdi : reg st'.data .rdi = ptrOf m.dmem (el m i) := (hm'.regs .rdi _ rdi1).trans (ld rfl hem hes (by omega))
    refine free_step hfree hpre hL hc' he' hrsp' hrdi hdf' rfl hpc' fun st2 hpc2 hcs hpt => .done _ ⟨hpc2, ?_, h.lt,
      (hcs _ rfl).trans ((hm'.regs .r15 _ r151).trans h.r15), (hcs _ rfl).trans ((hm'.regs .r12 _ r121).trans he12)⟩
    rw [buf_ne hc0]; exact hpt

/-- **After the string**: the inner count, then the inner head or the end of the inner loop. -/
theorem sstep [Host] {k : Nat} (hp : Placed code k) (hpre : Pre m) {i : Nat} {st : MachineState} (h : Sd k m i st) :
    Eventually (step1 Host.exe) (fun st' => Td k m i st' ∨ Id k m i 0 st') st := by
  obtain ⟨hwf, hem, hes⟩ := env1 hpre h.pt h.lt (vars := fun _ => 0) (ret := 0)
  have hm : Match (Env.ofMachine st.data [(F m, 72), (el m i, 48)] (fun _ => 0) 0) sS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.pt.rsp.trans (eval_ptr rfl 8).symm, h.r12.trans (ptr10 rfl).symm, trivial⟩
      trivial trivial trivial
  ok_split wS_ok with m0 m1 r120 r121 r150 r151 r131 rbp1 rg0 rg1
  have hlen := az_eval (Env.ofMachine st.data [(F m, 72), (el m i, 48)] (fun _ => 0) 0) (.load 1 40 8)
  have hl40 : (Sym.load 1 40 8).eval (Env.ofMachine st.data [(F m, 72), (el m i, 48)] (fun _ => 0) 0) =
      word m.dmem (vv (el m i) + BitVec.ofNat 64 16) := by
    show (Env.ofMachine st.data [(F m, 72), (el m i, 48)] (fun _ => 0) 0).load 1 40 8 = _
    rw [ld (m := m) rfl hem hes (by omega)]; unfold vv; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hl40] at hlen
  have hln : ln2 m i = (word m.dmem (vv (el m i) + BitVec.ofNat 64 16)).toNat := rfl
  have hpt0 : Pt m st.data (pre m i ++ (bufB m.dmem (el m i) ++ ins m.dmem (el m i) 0)) := by
    rw [show ins m.dmem (el m i) 0 = [] from rfl, List.append_nil]; exact h.pt
  refine walk_then hp wS hwf (by walk_ret) h.pc hm ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hl0 : ln2 m i = 0 := by
      have := hcd.1; dsimp only at this; rw [hlen] at this; rw [hln]; exact of_decide_eq_true this
    refine ⟨hpc', ?_, h.lt, (hm'.regs .r15 _ r150).trans h.r15, (hm'.regs .r12 _ r120).trans (ptr10 rfl)⟩
    rw [hl0]; exact pt_mid hpre hpt0 hwf hm' m0
  · have hl0 : ln2 m i ≠ 0 := by
      have := hcd.1; dsimp only at this; rw [hlen] at this; rw [hln]; exact of_decide_eq_false this
    refine ⟨hpc', pt_mid hpre hpt0 hwf hm' m1, h.lt, (hm'.regs .r15 _ r151).trans h.r15,
      (hm'.regs .r12 _ r121).trans (ptr10 rfl), by omega, ?_, ?_⟩
    · refine (hm'.regs .rbp _ rbp1).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8)
        ((Env.ofMachine st.data [(F m, 72), (el m i, 48)] (fun _ => 0) 0).load 1 32 8) = _
      rw [ld (m := m) rfl hem hes (by omega)]
      simp only [BinOp.apply, low_W64, ext_W64, inr, iAt, ptrOf, vv, Nat.mul_zero, BitVec.add_zero]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm]
    · refine (hm'.regs .r13 _ r131).trans ?_
      show (Env.ofMachine st.data [(F m, 72), (el m i, 48)] (fun _ => 0) 0).load 1 40 8 = _
      rw [ld (m := m) rfl hem hes (by omega), Nat.sub_zero, hln, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      unfold vv; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **The inner head**: the inner vector's capacity, then nothing or `free` on its buffer. -/
theorem istep [Host] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hpre : Pre m) {i j : Nat} {st : MachineState} (h : Id k m i j st) :
    Eventually (step1 Host.exe) (Bd k m i j) st := by
  obtain ⟨hwf, him, his⟩ := env2 hpre h.pt h.lt (Nat.le_of_lt h.jl) h.jl (vars := fun _ => 0)
    (ret := (Host.addrOf (k + 32)).toBitVec)
  have hm : Match (Env.ofMachine st.data [(F m, 72), (el m i, 48), (inr m i j, 24)] (fun _ => 0)
      (Host.addrOf (k + 32)).toBitVec) iS st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨h.pt.rsp.trans (eval_ptr rfl 8).symm, h.r12.trans (ptr10 rfl).symm,
      h.rbp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wI_ok with m0 c1 r120 r121 r150 r151 r130 r131 rbp0 rbp1 rdi1 rg0 rg1
  have hcap := cz_eval (Env.ofMachine st.data [(F m, 72), (el m i, 48), (inr m i j, 24)] (fun _ => 0)
    (Host.addrOf (k + 32)).toBitVec) 2 0
  rw [ld (m := m) rfl him his (by omega), BitVec.add_zero] at hcap
  refine walk_then hp wI hwf (by walk_ret) h.pc hm ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hcd, hpc'⟩ => ?_, trivial⟩
  · have hc0 : capOf m.dmem (inr m i j) = 0 := by
      have := hcd.1; dsimp only at this; rw [hcap] at this; exact of_decide_eq_true this
    have hpt := pt_mid hpre h.pt hwf hm' m0
    refine ⟨hpc', ?_, h.lt, (hm'.regs .r15 _ r150).trans h.r15, (hm'.regs .r12 _ r120).trans (ptr10 rfl), h.jl,
      (hm'.regs .rbp _ rbp0).trans (eval_ptr rfl 8), (hm'.regs .r13 _ r130).trans h.r13⟩
    rw [ins_succ, buf_zero (s := iAt m.dmem (el m i) j) hc0, List.append_nil]; exact hpt
  · have hc0 : capOf m.dmem (inr m i j) ≠ 0 := by
      have := hcd.1; dsimp only at this; rw [hcap] at this; exact of_decide_eq_false this
    obtain ⟨hrsp', hc', he', hdf'⟩ := pt_cl hpre h.pt hwf hm' c1
    obtain ⟨r, hL⟩ := pfxI (d := m.dmem) (p := pM m) (n := nM m) h.lt h.jl hc0
    have hrdi : reg st'.data .rdi = ptrOf m.dmem (inr m i j) :=
      (hm'.regs .rdi _ rdi1).trans (ld rfl him his (by omega))
    refine free_step hfree hpre hL hc' he' hrsp' hrdi hdf' rfl hpc' fun st2 hpc2 hcs hpt => .done _ ⟨hpc2, ?_, h.lt,
      (hcs _ rfl).trans ((hm'.regs .r15 _ r151).trans h.r15),
      (hcs _ rfl).trans ((hm'.regs .r12 _ r121).trans (ptr10 rfl)),
      h.jl, (hcs _ rfl).trans ((hm'.regs .rbp _ rbp1).trans (eval_ptr rfl 8)),
      (hcs _ rfl).trans ((hm'.regs .r13 _ r131).trans h.r13)⟩
    rw [ins_succ, buf_ne (s := iAt m.dmem (el m i) j) hc0]
    have hpt' := hpt
    simp only [List.append_assoc] at hpt'
    exact hpt'

/-- **After an inner vector**: the next inner head, or the end of the inner loop. -/
theorem bstep [Host] {k : Nat} (hp : Placed code k) (hpre : Pre m) {i j : Nat} {st : MachineState}
    (h : Bd k m i j st) : Eventually (step1 Host.exe) (fun st' => Id k m i (j + 1) st' ∨ Td k m i st') st := by
  obtain ⟨hwf, -, -⟩ := env2 hpre h.pt h.lt h.jl h.jl (vars := fun _ => 0) (ret := 0)
  have hm : Match (Env.ofMachine st.data [(F m, 72), (el m i, 48), (inr m i j, 24)] (fun _ => 0) 0) iS st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨h.pt.rsp.trans (eval_ptr rfl 8).symm, h.r12.trans (ptr10 rfl).symm,
      h.rbp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wB_ok with m0 r120 r150 r130 rbp0 rg0
  have hlt : ln2 m i < 2 ^ 64 := (word m.dmem (vv (el m i) + BitVec.ofNat 64 16)).isLt
  have hcnt := cnt_eval (E := Env.ofMachine st.data [(F m, 72), (el m i, 48), (inr m i j, 24)] (fun _ => 0) 0)
    h.r13 h.jl hlt
  refine walk_then hp wB hwf (by walk_ret) h.pc hm ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hne : j + 1 ≠ ln2 m i := by have := hcd.1; dsimp only at this; rw [hcnt] at this; simpa using this
    refine ⟨hpc', pt_mid hpre h.pt hwf hm' m0, h.lt, (hm'.regs .r15 _ r150).trans h.r15,
      (hm'.regs .r12 _ r120).trans (ptr10 rfl), by have := h.jl; omega, ?_, ?_⟩
    · refine (hm'.regs .rbp _ rbp0).trans ((eval_ptr rfl 32).trans ?_)
      unfold inr iAt
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        show 24 * j + 32 = 24 * (j + 1) + 8 by omega]
    · refine (hm'.regs .r13 _ r130).trans ?_
      show BinOp.apply .sub .W64 (reg st.data .r13) (BitVec.ofNat 64 1) = _
      have := h.jl
      have h1 : BitVec.ofNat 64 (ln2 m i - j) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (ln2 m i - (j + 1)) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      rw [h.r13]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact h1
  · have heq : j + 1 = ln2 m i := by have := hcd.1; dsimp only at this; rw [hcnt] at this; simpa using this
    refine ⟨hpc', ?_, h.lt, (hm'.regs .r15 _ r150).trans h.r15, (hm'.regs .r12 _ r120).trans (ptr10 rfl)⟩
    rw [← heq]; exact pt_mid hpre h.pt hwf hm' m0

end

end

end X86.Pilot.Drop5
