module

public import X86.Pilot.Drop4Walks

/-!
# `<Vec<(u32, Vec<RHint>)> as Drop>::drop`: the points and the inner steps

The values, the prefixes of the blocks each point has freed, the walks' environments, the points (`Hd` at the outer
head, `Id` at the inner head, `Bd q` after an `RHint` at 24 or at `free`'s return 41, `Td` after the inner loop, `Ud`
after the outer buffer) and the steps `head`, `istep` (the dispatch, every tag at once), `jstep`, `bstep`.
-/

namespace X86.Pilot.Drop4

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall X86.Code.F.Drop_4
open X86.Pilot.DropCoord (capOf ptrOf lenOf szOf bufB SameB same_off mem_buf)
open X86.Pilot.DropSeq (K pM nM W OwnB Core Com Pt F nums F_eq own_later same_apart wmap fmap eff_walk pt_mid pt_cl
  free_step nw ld ptr_eval cz_eval az_eval cnt_eval dec_eval saves com savesOk mid cl mid_spec cl_spec)

@[expose] public section

/-! ## Values -/

theorem shl5_eval [Labels] {E : Env} {i : Nat} (h15 : E.regs .r15 = BitVec.ofNat 64 i) :
    r12S.eval E = BitVec.ofNat 64 (32 * i) := by
  show BinOp.apply .shl .W64 (E.regs .r15) (BitVec.ofNat 64 5) = _
  rw [h15]
  have hs : shiftCount .W64 (BitVec.ofNat 64 5) = 5 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
  omega

theorem eT_eval [Labels] {E : Env} {p : BitVec 64} {i : Nat} (h14 : E.regs .r14 = p)
    (h15 : E.regs .r15 = BitVec.ofNat 64 i) : eT.eval E = eAt p i := by
  show BinOp.apply .add .W64 (E.regs .r14) (r12S.eval E) = _
  rw [h14, shl5_eval h15]
  simp only [BinOp.apply, low_W64, ext_W64, eAt]

theorem tT_eval [Labels] {E : Env} {p : BitVec 64} {i : Nat} (h14 : E.regs .r14 = p)
    (h12 : E.regs .r12 = BitVec.ofNat 64 (32 * i)) : tT.eval E = eAt p i := by
  show BinOp.apply .add .W64 (E.regs .r14) (E.regs .r12) = _
  rw [h14, h12]
  simp only [BinOp.apply, low_W64, ext_W64, eAt]

/-- A tag's bytes. -/
theorem tag_bytes {d : DataMem} {h : BitVec 64} (hm : Mapped d h 4) :
    ∀ i < 4, d.get? (h + BitVec.ofNat 64 i) = some (byteOf (BitVec.ofNat 64 (tg d h)) i) := by
  intro i hi
  have hl : (Env.ofMachine ({ dmem := d } : MachineData) [(h, 4)]).load 0 0 4 = wordN d (h + BitVec.ofNat 64 0) 4 :=
    load_eqN (m := ({ dmem := d } : MachineData)) (R := [(h, 4)]) (r := 0) rfl hm (by decide)
  rw [BitVec.add_zero] at hl
  have hb := byteOf_load (env := Env.ofMachine ({ dmem := d } : MachineData) [(h, 4)]) (r := 0) (off := 0) hi
    (by decide)
  rw [hl, Nat.zero_add, show (Env.ofMachine ({ dmem := d } : MachineData) [(h, 4)]).base 0 = h from rfl] at hb
  have ht : BitVec.ofNat 64 (tg d h) = wordN d h 4 := by unfold tg; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [ht, hb]
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm i hi)
  show d.get? (h + BitVec.ofNat 64 i) = some ((d.get? (h + BitVec.ofNat 64 i)).getD 0)
  rw [hy]
  rfl

theorem keeps_spec {S : SState} (h : keeps S = true) :
    S.reg .r12 = some (.reg .r12) ∧ S.reg .r13 = some (.reg .r13) ∧ S.reg .r15 = some (.reg .r15) := by
  simp only [keeps, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem iLeaf_spec {c : Option Nat} {lf : Leaf} (h : iLeaf c lf = true) :
    lf.S.reg .rbp = some (.ptr 1 16) ∧ keeps lf.S = true ∧
      ((lf.stop = .at 24 ∧ mid lf.S = true ∧ ∀ o, c = some o → (zc o, true) ∈ lf.conds) ∨
       (lf.stop = .call "free" 41 ∧ cl lf.S = true ∧ ∃ o, c = some o ∧ (zc o, false) ∈ lf.conds ∧
         lf.S.reg .rdi = some (.load 1 (o + 8) 8))) := by
  unfold iLeaf at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, -⟩, h4⟩ := h
  refine ⟨h1, h2, ?_⟩
  split at h4
  · simp only [Bool.and_eq_true] at h4
    refine .inl ⟨by assumption, h4.1, fun o ho => ?_⟩
    have := h4.2
    rw [ho] at this
    simpa only [Option.all_some, List.contains_iff_mem] using this
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
    obtain ⟨⟨h5, h6⟩, h7⟩ := h4
    refine .inr ⟨h5, h6, ?_⟩
    cases c with
    | none => exact absurd h7 Bool.false_ne_true
    | some o =>
      simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h7
      exact ⟨o, rfl, h7.1, h7.2⟩

theorem cls_le {t o : Nat} (h : cls t = some o) : o ≤ 16 := by
  rcases cls_cases t with hc | hc | hc <;> rw [hc] at h <;> cases h <;> omega

/-! ## Prefixes -/

section
variable [AllocModel]

theorem buf_ne {d : DataMem} {s : BitVec 64} (hc : capOf d s ≠ 0) :
    bufB d s = [(ptrOf d s, szOf d (ptrOf d s))] := by unfold bufB; simp only [hc, ↓reduceIte]

theorem buf_zero {d : DataMem} {s : BitVec 64} (hc : capOf d s = 0) : bufB d s = [] := by
  unfold bufB; simp only [hc, ↓reduceIte]

theorem splitE {d : DataMem} {p : BitVec 64} {n i : Nat} (hi : i < n) :
    ∃ r, blks d p n = blks d p i ++ (ins d (eAt p i) (lenOf d (vv (eAt p i))) ++ (bufB d (vv (eAt p i)) ++ r)) := by
  obtain ⟨r, hr⟩ := blks_le d p (show i + 1 ≤ n by omega)
  exact ⟨r, by rw [hr, blks_succ]; unfold eblk; simp only [List.append_assoc]⟩

theorem pfxI {d : DataMem} {p : BitVec 64} {n i j : Nat} (hi : i < n) (hj : j < lenOf d (vv (eAt p i)))
    {b : BitVec 64 × Nat} (hb : rblk d (rAt d (eAt p i) j) = [b]) :
    ∃ r, blks d p n = (blks d p i ++ ins d (eAt p i) j) ++ b :: r := by
  obtain ⟨r, hr⟩ := splitE (d := d) (p := p) hi
  obtain ⟨r', hr'⟩ := ins_le d (eAt p i) (show j + 1 ≤ lenOf d (vv (eAt p i)) by omega)
  rw [hr', ins_succ, hb] at hr
  refine ⟨r' ++ (bufB d (vv (eAt p i)) ++ r), ?_⟩
  rw [hr]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem pfxT {d : DataMem} {p : BitVec 64} {n i : Nat} (hi : i < n) (hc : capOf d (vv (eAt p i)) ≠ 0) :
    ∃ r, blks d p n = (blks d p i ++ ins d (eAt p i) (lenOf d (vv (eAt p i)))) ++
      (ptrOf d (vv (eAt p i)), szOf d (ptrOf d (vv (eAt p i)))) :: r := by
  obtain ⟨r, hr⟩ := splitE (d := d) (p := p) hi
  rw [buf_ne hc] at hr
  refine ⟨r, ?_⟩
  rw [hr]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem pfxB {d : DataMem} {p : BitVec 64} {n i j : Nat} (hi : i < n) (hj : j ≤ lenOf d (vv (eAt p i)))
    (hc : capOf d (vv (eAt p i)) ≠ 0) :
    ∃ r, blks d p n = (blks d p i ++ ins d (eAt p i) j) ++ r ∧
      (ptrOf d (vv (eAt p i)), szOf d (ptrOf d (vv (eAt p i)))) ∈ r := by
  obtain ⟨r, hr⟩ := splitE (d := d) (p := p) hi
  obtain ⟨r', hr'⟩ := ins_le d (eAt p i) hj
  rw [hr', buf_ne hc] at hr
  refine ⟨r' ++ ((ptrOf d (vv (eAt p i)), szOf d (ptrOf d (vv (eAt p i)))) :: r), ?_,
    List.mem_append_right _ (List.mem_cons_self ..)⟩
  rw [hr]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-! ## Environments -/

variable {m : MachineData}

def el (m : MachineData) (i : Nat) : BitVec 64 := eAt (pM m) i
def ln (m : MachineData) (i : Nat) : Nat := lenOf m.dmem (vv (el m i))
def rh (m : MachineData) (i j : Nat) : BitVec 64 := rAt m.dmem (el m i) j
/-- The first `i` elements' blocks. -/
def pre (m : MachineData) (i : Nat) : List (BitVec 64 × Nat) := blks m.dmem (pM m) i

theorem el_nat [Labels] (hpre : Pre m) {i : Nat} (hi : i < nM m) : (el m i).toNat = (pM m).toNat + 32 * i := by
  have := hpre.core.tNw; unfold NoWrap N at this
  exact toNat_add_ofNat _ _ (by omega)

theorem env0 [Labels] (hpre : Pre m) {d : MachineData} {L : List (BitVec 64 × Nat)} (hp : Pt N blkM m d L)
    {vars : Nat → BitVec 64} {ret : BitVec 64} : (Env.ofMachine d [(F m, 72)] vars ret).WF := by
  obtain ⟨r, hL⟩ := hp.pfx
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre.core
  have := hpre.core.sp
  exact Env.wf_of ⟨⟨fmap hpre.core hL hp.eff, nw (a := F m) (n := 72) (by omega)⟩, trivial⟩
    (List.pairwise_singleton _ _)

theorem env1 [Labels] (hpre : Pre m) {d : MachineData} {L : List (BitVec 64 × Nat)} (hp : Pt N blkM m d L) {i : Nat}
    (hi : i < nM m) {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (Env.ofMachine d [(F m, 72), (el m i, 32)] vars ret).WF ∧ Mapped d.dmem (el m i) 32 ∧
      SameB m.dmem d.dmem (el m i) 32 := by
  obtain ⟨r, hL⟩ := hp.pfx
  have hF := fmap hpre.core hL hp.eff
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre.core
  have hsp := hpre.core.sp; have t0 := hpre.core.tNw; have tW := hpre.core.tW
  unfold NoWrap N at t0; unfold Apart N at tW
  have he := el_nat hpre hi
  have hes : SameB m.dmem d.dmem (el m i) 32 := same_off hp.com.elems (o := 32 * i) (by unfold N; omega)
  have hem : Mapped d.dmem (el m i) 32 := fun j hj => by
    rw [hes j hj]; exact hpre.core.tMap.shift (o := 32 * i) (by unfold N; omega) j hj
  refine ⟨Env.wf_of ⟨⟨hF, nw (a := F m) (n := 72) (by omega)⟩, ⟨hem, nw (a := el m i) (n := 32) (by omega)⟩, trivial⟩
    ?_, hem, hes⟩
  have h01 : Apart (F m) 72 (el m i) 32 := by unfold Apart; omega
  exact List.Pairwise.cons (fun a ha => by rw [List.mem_singleton] at ha; subst ha; exact h01)
    (List.pairwise_singleton _ _)

/-- The `RHint`'s and the table's facts at a point inside the inner loop. -/
theorem env2 [Labels] (hpre : Pre m) {d : MachineData} {i j j' : Nat}
    (hp : Pt N blkM m d (pre m i ++ ins m.dmem (el m i) j')) (hi : i < nM m) (hj' : j' ≤ ln m i) (hj : j < ln m i)
    {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (Env.ofMachine d [(F m, 72), (rh m i j, 40), (jtT, 128)] vars ret).WF ∧ Mapped d.dmem (rh m i j) 40 ∧
      SameB m.dmem d.dmem (rh m i j) 40 ∧ Mapped d.dmem jtT 128 ∧ SameB m.dmem d.dmem jtT 128 := by
  have c := hpre.core
  obtain ⟨r0, hL0⟩ := hp.pfx
  have hF := fmap c hL0 hp.eff
  have hg := hpre.good i hi
  have hc0 : capOf m.dmem (vv (el m i)) ≠ 0 := fun h => by
    have h' : ln m i = 0 := hg.1 h
    omega
  have h40 : 40 * ln m i ≤ szOf m.dmem (ptrOf m.dmem (vv (el m i))) := hg.2.1 hc0
  obtain ⟨r, hL, hbv⟩ := pfxB (d := m.dmem) (p := pM m) (n := nM m) hi hj' hc0
  obtain ⟨-, hbm0, hbs0⟩ := own_later c hL hp.eff hbv
  have hbB : (ptrOf m.dmem (vv (el m i)), szOf m.dmem (ptrOf m.dmem (vv (el m i)))) ∈ blkM m := by
    show _ ∈ blks m.dmem (pM m) (nM m); rw [hL]; exact List.mem_append_right _ hbv
  obtain ⟨-, -, -, hn0, -, hwb0, -⟩ := c.own _ hbB
  have hjb0 := hpre.jB _ hbB
  have hbm : Mapped d.dmem (ptrOf m.dmem (vv (el m i))) (szOf m.dmem (ptrOf m.dmem (vv (el m i)))) := hbm0
  have hbs : SameB m.dmem d.dmem (ptrOf m.dmem (vv (el m i))) (szOf m.dmem (ptrOf m.dmem (vv (el m i)))) := hbs0
  have hn : (ptrOf m.dmem (vv (el m i))).toNat + szOf m.dmem (ptrOf m.dmem (vv (el m i))) ≤ 2 ^ 64 := hn0
  have hwb : Apart (ptrOf m.dmem (vv (el m i))) (szOf m.dmem (ptrOf m.dmem (vv (el m i)))) (W m) (K + 8) := hwb0
  have hjb : Apart jtT 128 (ptrOf m.dmem (vv (el m i))) (szOf m.dmem (ptrOf m.dmem (vv (el m i)))) := hjb0
  have hjs : SameB m.dmem d.dmem jtT 128 := same_apart c hL0 hp.eff hpre.jNw hpre.jB hpre.jG hpre.jW
  have hjm : Mapped d.dmem jtT 128 := fun q hq => by rw [hjs q hq]; exact hpre.jMap q hq
  obtain ⟨hFn, hW, hr, hK⟩ := nums c
  have hsp := c.sp; have j0 := hpre.jNw; have jW := hpre.jW
  unfold NoWrap at j0; unfold Apart at hwb hjb jW
  have hin : (rh m i j).toNat = (ptrOf m.dmem (vv (el m i))).toNat + 40 * j :=
    toNat_add_ofNat _ _ (by omega)
  have his : SameB m.dmem d.dmem (rh m i j) 40 := same_off hbs (o := 40 * j) (by omega)
  have him : Mapped d.dmem (rh m i j) 40 := hbm.shift (o := 40 * j) (by omega)
  refine ⟨Env.wf_of ⟨⟨hF, nw (a := F m) (n := 72) (by omega)⟩, ⟨him, nw (a := rh m i j) (n := 40) (by omega)⟩,
    ⟨hjm, nw (a := jtT) (n := 128) (by omega)⟩, trivial⟩ ?_, him, his, hjm, hjs⟩
  have h01 : Apart (F m) 72 (rh m i j) 40 := by unfold Apart; omega
  have h02 : Apart (F m) 72 jtT 128 := by unfold Apart; omega
  have h12 : Apart (rh m i j) 40 jtT 128 := by unfold Apart; omega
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
  pt : Pt N blkM m st.data (pre m i)
  lt : i < nM m
  r15 : reg st.data .r15 = BitVec.ofNat 64 i

/-- The inner head at `RHint` `j` of element `i`. -/
structure Id [Host] (k : Nat) (m : MachineData) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 21)
  pt : Pt N blkM m st.data (pre m i ++ ins m.dmem (el m i) j)
  lt : i < nM m
  r15 : reg st.data .r15 = BitVec.ofNat 64 i
  r12 : reg st.data .r12 = BitVec.ofNat 64 (32 * i)
  jl : j < ln m i
  rbp : reg st.data .rbp = rh m i j + BitVec.ofNat 64 16
  r13 : reg st.data .r13 = BitVec.ofNat 64 (ln m i - j)

/-- After `RHint` `j` of element `i`, at `q`. -/
structure Bd [Host] (k q : Nat) (m : MachineData) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + q)
  pt : Pt N blkM m st.data (pre m i ++ ins m.dmem (el m i) (j + 1))
  lt : i < nM m
  r15 : reg st.data .r15 = BitVec.ofNat 64 i
  r12 : reg st.data .r12 = BitVec.ofNat 64 (32 * i)
  jl : j < ln m i
  rbp : reg st.data .rbp = rh m i j + BitVec.ofNat 64 16
  r13 : reg st.data .r13 = BitVec.ofNat 64 (ln m i - j)

/-- After element `i`'s inner loop. -/
structure Td [Host] (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 42)
  pt : Pt N blkM m st.data (pre m i ++ ins m.dmem (el m i) (ln m i))
  lt : i < nM m
  r15 : reg st.data .r15 = BitVec.ofNat 64 i
  r12 : reg st.data .r12 = BitVec.ofNat 64 (32 * i)

/-- After element `i`'s outer buffer. -/
structure Ud [Host] (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 48)
  pt : Pt N blkM m st.data (pre m (i + 1))
  lt : i < nM m
  r15 : reg st.data .r15 = BitVec.ofNat 64 i

/-- The inner head's environment. -/
noncomputable abbrev EI [Host] (k : Nat) (m : MachineData) (i j : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(F m, 72), (rh m i j, 40), (jtT, 128)] (fun _ => 0) (Host.addrOf (k + 41)).toBitVec

/-! ## The steps -/

/-- **The outer head**: the inner count, then the inner head or the end of the inner loop. -/
theorem head [Host] {k : Nat} (hp : Placed code k) (hpre : Pre m) {i : Nat} {st : MachineState} (h : Hd k m i st) :
    Eventually (step1 Host.exe) (fun st' => Td k m i st' ∨ Id k m i 0 st') st := by
  obtain ⟨hwf, hem, hes⟩ := env1 hpre h.pt h.lt (vars := fun _ => 0) (ret := 0)
  have he12 : eT.eval (Env.ofMachine st.data [(F m, 72), (el m i, 32)] (fun _ => 0) 0) = el m i :=
    eT_eval h.pt.com.r14 h.r15
  have hm : Match (Env.ofMachine st.data [(F m, 72), (el m i, 32)] (fun _ => 0) 0) hS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.pt.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial
      ⟨he12.trans (ptr_eval rfl).symm, trivial⟩
  ok_split wH_ok with m0 m1 r150 r151 r120 r121 r131 rbp1 rg0 rg1
  have hlen := az_eval (Env.ofMachine st.data [(F m, 72), (el m i, 32)] (fun _ => 0) 0) (.load 1 24 8)
  have hl24 : (Sym.load 1 24 8).eval (Env.ofMachine st.data [(F m, 72), (el m i, 32)] (fun _ => 0) 0) =
      word m.dmem (vv (el m i) + BitVec.ofNat 64 16) := by
    show (Env.ofMachine st.data [(F m, 72), (el m i, 32)] (fun _ => 0) 0).load 1 24 8 = _
    rw [ld (m := m) rfl hem hes (by omega)]; unfold vv; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hl24] at hlen
  have hln : ln m i = (word m.dmem (vv (el m i) + BitVec.ofNat 64 16)).toNat := rfl
  have hpt0 : Pt N blkM m st.data (pre m i ++ ins m.dmem (el m i) 0) := by
    rw [show ins m.dmem (el m i) 0 = [] from rfl, List.append_nil]; exact h.pt
  refine walk_then hp wH hwf (by walk_ret) h.pc hm ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hl0 : ln m i = 0 := by
      have := hcd.1; dsimp only at this; rw [hlen] at this; rw [hln]; exact of_decide_eq_true this
    refine ⟨hpc', ?_, h.lt, (hm'.regs .r15 _ r150).trans h.r15, (hm'.regs .r12 _ r120).trans (shl5_eval h.r15)⟩
    rw [hl0]; exact pt_mid hpre.core hpt0 hwf hm' m0
  · have hl0 : ln m i ≠ 0 := by
      have := hcd.1; dsimp only at this; rw [hlen] at this; rw [hln]; exact of_decide_eq_false this
    refine ⟨hpc', pt_mid hpre.core hpt0 hwf hm' m1, h.lt, (hm'.regs .r15 _ r151).trans h.r15,
      (hm'.regs .r12 _ r121).trans (shl5_eval h.r15), by omega, ?_, ?_⟩
    · refine (hm'.regs .rbp _ rbp1).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16)
        ((Env.ofMachine st.data [(F m, 72), (el m i, 32)] (fun _ => 0) 0).load 1 16 8) = _
      rw [ld (m := m) rfl hem hes (by omega)]
      simp only [BinOp.apply, low_W64, ext_W64, rh, rAt, ptrOf, vv, Nat.mul_zero, BitVec.add_zero]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm]
    · refine (hm'.regs .r13 _ r131).trans ?_
      show (Env.ofMachine st.data [(F m, 72), (el m i, 32)] (fun _ => 0) 0).load 1 24 8 = _
      rw [ld (m := m) rfl hem hes (by omega), Nat.sub_zero, hln, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      unfold vv; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- An `RHint` with nothing to free. -/
theorem rblk_nil {d : DataMem} {h : BitVec 64} (hc : ∀ o, cls (tg d h) = some o → capOf d (h + BitVec.ofNat 64 o) = 0) :
    rblk d h = [] := by
  unfold rblk
  rcases cls_cases (tg d h) with h0 | h0 | h0 <;> simp only [h0]
  · exact buf_zero (hc 16 h0)
  · exact buf_zero (hc 8 h0)

/-- **From `free`'s return to after the `RHint`.** -/
theorem jstep [Host] {k : Nat} (hp : Placed code k) (hpre : Pre m) {i j : Nat} {st : MachineState}
    (h : Bd k 41 m i j st) : Eventually (step1 Host.exe) (Bd k 24 m i j) st := by
  have hwf := env0 hpre h.pt (vars := fun _ => 0) (ret := 0)
  have hm : Match (Env.ofMachine st.data [(F m, 72)] (fun _ => 0) 0) uS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h.pt.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wJ_ok with m0 k0 rbp0 rg0
  obtain ⟨k12, k13, k15⟩ := keeps_spec k0
  refine walk_then hp wJ hwf (by walk_ret) h.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  exact ⟨hpc', pt_mid hpre.core h.pt hwf hm' m0, h.lt, (hm'.regs .r15 _ k15).trans h.r15,
    (hm'.regs .r12 _ k12).trans h.r12, h.jl, (hm'.regs .rbp _ rbp0).trans h.rbp, (hm'.regs .r13 _ k13).trans h.r13⟩

/-- **The inner head**: the dispatch on the tag, then nothing or `free` on the `RHint`'s buffer. -/
theorem istep [Host] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hpre : Pre m) {i j : Nat} {st : MachineState} (h : Id k m i j st) :
    Eventually (step1 Host.exe) (Bd k 24 m i j) st := by
  obtain ⟨hwf, him, his, hjm, hjs⟩ := env2 hpre h.pt h.lt (Nat.le_of_lt h.jl) h.jl (vars := fun _ => 0)
    (ret := (Host.addrOf (k + 41)).toBitVec)
  have ht : tg m.dmem (rh m i j) < 16 := (hpre.good i h.lt).2.2 j h.jl
  have hmm : Mapped m.dmem (rh m i j) 4 := fun q hq => by rw [← his q (by omega)]; exact him q (by omega)
  have htb := tag_bytes hmm
  generalize htd : tg m.dmem (rh m i j) = t at ht htb
  have h0 : Match (EI k m i j st.data) (init [72, 40, 128] [(.rsp, .ptr 0 8), (.rbp, .ptr 1 16)] [(jtL, 2)])
      st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨h.pt.rsp.trans (eval_ptr rfl 8).symm, h.rbp.trans (eval_ptr rfl 16).symm,
      trivial⟩ ⟨rfl, trivial⟩ trivial trivial
  have hm : Match (EI k m i j st.data) (SI t) st.data := by
    refine (h0.withKnownBytes fun q hq => ?_).withKnownBytes fun q hq => ?_
    · rw [Env.base_eq (b := rh m i j) (n := 40) rfl, Nat.zero_add]
      show st.data.dmem.get? _ = some (byteOf (BitVec.ofNat 64 t) q)
      rw [his q (by omega)]; exact htb q hq
    · have hj8 : Mapped st.data.dmem (jtT + BitVec.ofNat 64 (8 * t)) 8 := hjm.shift (by omega)
      show st.data.dmem.get? _ = _
      rw [Env.base_eq (b := jtT) (n := 128) rfl, add_ofNat_add, get?_of_word hj8 hq,
        word_congr (same_off hjs (o := 8 * t) (w := 8) (by omega)), hpre.jt t ht]
      rfl
  have hok0 := wI_ok t ht
  rcases hw0 : wI t with _ | lv
  · rw [hw0] at hok0; exact absurd hok0 Bool.false_ne_true
  rw [hw0] at hok0
  have hok : ∀ lf ∈ lv, iLeaf (cls t) lf = true := List.all_eq_true.mp hok0
  have hpre16 : ∀ o, cls t = some o → o ≤ 16 := fun o ho => cls_le ho
  have hcap : ∀ o, cls t = some o → (Sym.load 1 o 8).eval (EI k m i j st.data) =
      capOf m.dmem (rh m i j + BitVec.ofNat 64 o) := fun o ho => by
    have := hpre16 o ho
    exact ld (m := m) rfl him his (by omega)
  refine walk_cases hp hw0 hwf (fun lf hlf => ?_) h.pc hm fun lf hlf st' ⟨hm', hcd, hpc'⟩ => ?_
  · rcases (iLeaf_spec (hok lf hlf)).2.2 with ⟨hs, -⟩ | ⟨hs, -⟩ <;> rw [hs]
    · trivial
    · rfl
  obtain ⟨hrbp, hk, hl⟩ := iLeaf_spec (hok lf hlf)
  obtain ⟨k12, k13, k15⟩ := keeps_spec hk
  rcases hl with ⟨hs, hmid, hc⟩ | ⟨hs, hcl, o, hco, hcd0, hrdi⟩
  · rw [hs] at hpc'
    have hnil : rblk m.dmem (rh m i j) = [] := rblk_nil fun o ho => by
      rw [htd] at ho
      have := hcd.of_mem (hc o ho)
      rw [zc, cz_eval] at this
      rw [← hcap o ho]; exact of_decide_eq_true this
    refine .done _ ⟨hpc', ?_, h.lt, (hm'.regs .r15 _ k15).trans h.r15, (hm'.regs .r12 _ k12).trans h.r12, h.jl,
      (hm'.regs .rbp _ hrbp).trans (eval_ptr rfl 16), (hm'.regs .r13 _ k13).trans h.r13⟩
    have hpt := pt_mid hpre.core h.pt hwf hm' hmid
    rw [ins_succ]
    show Pt N blkM m st'.data (pre m i ++ (ins m.dmem (el m i) j ++ rblk m.dmem (rh m i j)))
    rw [hnil, List.append_nil]; exact hpt
  · rw [hs] at hpc'
    have hc0 : capOf m.dmem (rh m i j + BitVec.ofNat 64 o) ≠ 0 := by
      have := hcd.of_mem hcd0
      rw [zc, cz_eval] at this
      rw [← hcap o hco]; exact of_decide_eq_false this
    have hb : rblk m.dmem (rh m i j) = [(ptrOf m.dmem (rh m i j + BitVec.ofNat 64 o),
        szOf m.dmem (ptrOf m.dmem (rh m i j + BitVec.ofNat 64 o)))] := by
      unfold rblk; rw [htd, hco]; exact buf_ne hc0
    obtain ⟨hrsp', hc', he', hdf'⟩ := pt_cl hpre.core h.pt hwf hm' hcl
    obtain ⟨r, hL⟩ := pfxI (d := m.dmem) (p := pM m) (n := nM m) h.lt h.jl hb
    have hrdi' : reg st'.data .rdi = ptrOf m.dmem (rh m i j + BitVec.ofNat 64 o) := by
      refine (hm'.regs .rdi _ hrdi).trans ?_
      have := hpre16 o hco
      show (EI k m i j st.data).load 1 (o + 8) 8 = _
      rw [ld (m := m) rfl him his (by omega)]
      unfold ptrOf
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine free_step hfree hpre.core hL hc' he' hrsp' hrdi' hdf' rfl hpc' fun st2 hpc2 hcs hpt => jstep hp hpre
      ⟨hpc2, ?_, h.lt, (hcs _ rfl).trans ((hm'.regs .r15 _ k15).trans h.r15),
        (hcs _ rfl).trans ((hm'.regs .r12 _ k12).trans h.r12), h.jl,
        (hcs _ rfl).trans ((hm'.regs .rbp _ hrbp).trans (eval_ptr rfl 16)),
        (hcs _ rfl).trans ((hm'.regs .r13 _ k13).trans h.r13)⟩
    rw [ins_succ]
    show Pt N blkM m st2.data (pre m i ++ (ins m.dmem (el m i) j ++ rblk m.dmem (rh m i j)))
    rw [hb]
    have hpt' := hpt
    simp only [List.append_assoc] at hpt'
    exact hpt'

/-- **After an `RHint`**: the next inner head, or the end of the inner loop. -/
theorem bstep [Host] {k : Nat} (hp : Placed code k) (hpre : Pre m) {i j : Nat} {st : MachineState}
    (h : Bd k 24 m i j st) : Eventually (step1 Host.exe) (fun st' => Id k m i (j + 1) st' ∨ Td k m i st') st := by
  have hwf := env0 hpre h.pt (vars := fun _ => 0) (ret := 0)
  have hm : Match (Env.ofMachine st.data [(F m, 72)] (fun _ => 0) 0) uS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h.pt.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wB_ok with m0 r120 r150 r130 rbp0 rg0
  have hlt : ln m i < 2 ^ 64 := (word m.dmem (vv (el m i) + BitVec.ofNat 64 16)).isLt
  have hcnt := cnt_eval (E := Env.ofMachine st.data [(F m, 72)] (fun _ => 0) 0) h.r13 h.jl hlt
  refine walk_then hp wB hwf (by walk_ret) h.pc hm ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hne : j + 1 ≠ ln m i := by have := hcd.1; dsimp only at this; rw [hcnt] at this; simpa using this
    refine ⟨hpc', pt_mid hpre.core h.pt hwf hm' m0, h.lt, (hm'.regs .r15 _ r150).trans h.r15,
      (hm'.regs .r12 _ r120).trans h.r12, by have := h.jl; omega, ?_, ?_⟩
    · refine (hm'.regs .rbp _ rbp0).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 40) (reg st.data .rbp) = _
      rw [h.rbp]
      simp only [BinOp.apply, low_W64, ext_W64, rh, rAt]
      rw [Nat.mul_succ, BitVec.ofNat_add]
      ac_rfl
    · refine (hm'.regs .r13 _ r130).trans ?_
      show BinOp.apply .sub .W64 (reg st.data .r13) (BitVec.ofNat 64 1) = _
      rw [h.r13]; exact dec_eval h.jl
  · have heq : j + 1 = ln m i := by have := hcd.1; dsimp only at this; rw [hcnt] at this; simpa using this
    refine ⟨hpc', ?_, h.lt, (hm'.regs .r15 _ r150).trans h.r15, (hm'.regs .r12 _ r120).trans h.r12⟩
    rw [← heq]; exact pt_mid hpre.core h.pt hwf hm' m0

end

end

end X86.Pilot.Drop4
