module

public import X86.Pilot.DropPgmKit

/-!
# The drop glue of `Program`: the steps before the tag

The prefixes of the blocks freed at each point (`L13` to `L52`, `L28 i` in the loop over the vector at 48), the entry
(the pushes, the string), `Drop4` on the `Vec<(u32, Vec<RHint>)>` (`s13`), its buffer (`s18`), the loop over the
vector at 48 (`s22`, `s28`, `s33`) and the buffers at 48, 72 and 104 (`s37`, `s42`, `s47`).
-/

namespace X86.Pilot.DropPgm

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall X86.Code.F.Ptr_drop_glue_10
open X86.Pilot.DropCoord (capOf ptrOf lenOf szOf bufB SameB same_off mem_buf notIn_apart)
open X86.Pilot.DropSeq (F F_ret saves savesOk saves_off savesOk_spec nw ld ptr_eval cz_eval az_eval dec_eval)
open X86.Pilot.DropSeq2 (K pM W Core Com Pt nums F_eq own_later wmap fmap eff_app pt_mid pt_cl com_eff free_step
  mid cl mid_spec)
open X86.Pilot.Drop4 (buf_ne buf_zero)

@[expose] public section

theorem ptr_fa (d : DataMem) (s : BitVec 64) (o : Nat) : ptrOf d (fa s o) = word d (fa s (o + 8)) := by
  unfold ptrOf; rw [fa_add]; rfl

theorem len_fa (d : DataMem) (s : BitVec 64) (o : Nat) : lenOf d (fa s o) = (word d (fa s (o + 16))).toNat := by
  unfold lenOf; rw [fa_add]; rfl

section
variable [AllocModel] {m : MachineData}

/-! ## The prefixes -/

def L13 (m : MachineData) : List (BitVec 64 × Nat) := bufB m.dmem (pM m)
def L18 (m : MachineData) : List (BitVec 64 × Nat) := L13 m ++ d4B m.dmem (pM m)
def L22 (m : MachineData) : List (BitVec 64 × Nat) := L18 m ++ bufB m.dmem (fa (pM m) 24)
def len48 (m : MachineData) : Nat := lenOf m.dmem (fa (pM m) 48)
def p48 (m : MachineData) : BitVec 64 := ptrOf m.dmem (fa (pM m) 48)
def e48 (m : MachineData) (i : Nat) : BitVec 64 := elt m.dmem (fa (pM m) 48) 32 i
def L28 (m : MachineData) (i : Nat) : List (BitVec 64 × Nat) := L22 m ++ strs m.dmem (pM m) i
def L42 (m : MachineData) : List (BitVec 64 × Nat) := L28 m (len48 m) ++ bufB m.dmem (fa (pM m) 48)
def L47 (m : MachineData) : List (BitVec 64 × Nat) := L42 m ++ bufB m.dmem (fa (pM m) 72)
def L52 (m : MachineData) : List (BitVec 64 × Nat) := L47 m ++ bufB m.dmem (fa (pM m) 104)

/-- The registers at 18 to 52: the `Program` in R12, a pointer in R14. -/
def rsA (m : MachineData) (v : BitVec 64) : List (Reg64 × BitVec 64) := [(.r12, pM m), (.r14, v)]
/-- ... and in the loop over the vector at 48: the count left in R15, element `i`'s pointer field in RBX. -/
def rs28 (m : MachineData) (i : Nat) : List (Reg64 × BitVec 64) :=
  [(.r12, pM m), (.r14, p48 m), (.r15, BitVec.ofNat 64 (len48 m - i)), (.rbx, e48 m i + BitVec.ofNat 64 8)]

/-- The blocks after the vector at 48's strings. -/
def T48 (m : MachineData) : List (BitVec 64 × Nat) :=
  bufB m.dmem (fa (pM m) 48) ++ (bufB m.dmem (fa (pM m) 72) ++ (bufB m.dmem (fa (pM m) 104) ++ tailB m.dmem (pM m)))

theorem blk_eq (m : MachineData) : blkM m = L22 m ++ (strs m.dmem (pM m) (len48 m) ++ T48 m) := by
  unfold blkM blks headB L22 L18 L13 len48 T48; simp only [List.append_assoc]

theorem blk13 (m : MachineData) :
    blkM m =
      L13 m ++ (d4B m.dmem (pM m) ++ (bufB m.dmem (fa (pM m) 24) ++ (strs m.dmem (pM m) (len48 m) ++ T48 m))) := by
  rw [blk_eq]; unfold L22 L18; simp only [List.append_assoc]

theorem blk52 (m : MachineData) : blkM m = L52 m ++ tailB m.dmem (pM m) := rfl

theorem sp28 (m : MachineData) {i : Nat} (hi : i < len48 m) (hc : capOf m.dmem (fa (pM m) 48) ≠ 0) :
    ∃ q, blkM m = L28 m i ++ (bufB m.dmem (e48 m i) ++ q) ∧
      (ptrOf m.dmem (fa (pM m) 48), szOf m.dmem (ptrOf m.dmem (fa (pM m) 48))) ∈ q := by
  obtain ⟨r, hr⟩ := cat_split (fun i => bufB m.dmem (elt m.dmem (fa (pM m) 48) 32 i)) hi
  refine ⟨r ++ T48 m, ?_, List.mem_append_right _ ?_⟩
  · rw [blk_eq]; unfold L28 strs; rw [hr]; simp only [List.append_assoc]; rfl
  · unfold T48; rw [buf_ne hc]; exact List.mem_cons_self ..

/-! ## Helpers -/

section
variable [Labels]

omit [AllocModel] in
theorem matchS {d : MachineData} {ret : BitVec 64} (hrsp : rspOf d = F m + BitVec.ofNat 64 8)
    (h12 : reg d .r12 = pM m) : Match (Env.ofMachine d [(F m, 72), (pM m, 232)] (fun _ => 0) ret) sS d :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrsp.trans (eval_ptr rfl 8).symm, h12.trans (ptr_eval rfl).symm, trivial⟩
    trivial trivial trivial

omit [AllocModel] in
theorem ldS {d : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} (hem : Mapped d.dmem (pM m) 232)
    (hes : SameB m.dmem d.dmem (pM m) 232) (o : Nat) (ho : o + 8 ≤ 232) :
    (Sym.load 1 o 8).eval (Env.ofMachine d [(F m, 72), (pM m, 232)] vars ret) = word m.dmem (fa (pM m) o) :=
  ld rfl hem hes ho

end

/-- **A capacity step from the `Program`'s fields.** -/
theorem capS [Host] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hpre : Pre m) {c c' o : Nat} {rdi : Sym} {L : List (BitVec 64 × Nat)} {rs' : List (Reg64 × BitVec 64)}
    {st : MachineState} (h : At k c m L ((.r12, pM m) :: rs') false st)
    (hok : allL (run code jumps cuts c sS) (capLeaf sS c' 1 o rdi (Reg64.r12 :: rs'.map Prod.fst)) = true)
    (hcs : (Reg64.r12 :: rs'.map Prod.fst).all calleeSaved = true) (ho : o + 8 ≤ 232)
    (hrdi : rdi.eval (Env.ofMachine st.data [(F m, 72), (pM m, 232)] (fun _ => 0) (Host.addrOf (k + c')).toBitVec) =
      ptrOf m.dmem (fa (pM m) o))
    (hL : ∃ q, blkM m = L ++ (bufB m.dmem (fa (pM m) o) ++ q)) :
    Eventually (step1 Host.exe) (At k c' m (L ++ bufB m.dmem (fa (pM m) o)) ((.r12, pM m) :: rs') false) st := by
  obtain ⟨hwf, hem, hes⟩ := envS hpre h.pt (vars := fun _ => 0) (ret := (Host.addrOf (k + c')).toBitVec)
  exact capStep hp hfree hpre h hwf (matchS h.pt.rsp h.regs.1) hok hcs (ldS hem hes o ho) hrdi hL

/-! ## The entry -/

theorem entry_com [Labels] (hpre : Pre m) {S : SState} {d' : MachineData} {ret : BitVec 64}
    (hwf : (Env.ofMachine m [(F m, 72), (pM m, 232)] (fun _ => 0) ret).WF)
    (hm : Match (Env.ofMachine m [(F m, 72), (pM m, 232)] (fun _ => 0) ret) S d')
    (hww : writesWithin S [(0, 0, 64)] = true) (hsv : savesOk S = true) (hrg : S.regions = [72, 232]) :
    Com N m d' ∧ Eff m d' [] (W m) K := by
  have c := hpre.core
  obtain ⟨hFn, hW, hr, hK⟩ := nums c
  have hsp := c.sp; have w0 := c.wNw; have t0 := c.tNw; have tW := c.tW
  have hN : N m = 232 := rfl
  unfold NoWrap at w0 t0; unfold Apart at tW
  have hF : Mapped m.dmem (F m) 72 := by rw [F_eq c]; exact c.wMap.shift (by omega)
  have hs := hm.sameOutside_range hwf hww (r := 0) (sz := 72) (lo := 0) (hi := 64) rfl
    (nw (a := F m) (n := 64) (by omega)) (by decide)
  refine ⟨⟨fun q hq => ?_, fun i hi => hs _ ?_, fun i hi => hs _ ?_⟩, Eff.none (c.wNw.mono (by omega))
    (c.wG.mono (by omega) (Nat.le_refl _)) (hs.mono fun q h => ?_) (hm.kept hwf) hm.df⟩
  · obtain ⟨h1, h2⟩ := saves_off q hq
    rw [hm.word hwf (r := 0) (sz := 72) (by rw [hrg]; rfl) rfl (by omega), savesOk_spec hsv q hq]
    rfl
  · range_omega
  · range_omega
  · revert h; range_omega

/-- **The entry**: the pushes, then the string's buffer freed if any. -/
theorem entry [Host] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hpre : Pre m) : Eventually (step1 Host.exe) (At k 13 m (L13 m) [(.r12, pM m)] false) ⟨m, Host.addrOf k⟩ := by
  have c := hpre.core
  obtain ⟨hFn, hW, hr, hK⟩ := nums c
  have hsp := c.sp; have w0 := c.wNw; have t0 := c.tNw; have tW := c.tW
  have hN : N m = 232 := rfl
  unfold NoWrap at w0 t0; unfold Apart at tW
  have hF : Mapped m.dmem (F m) 72 := by rw [F_eq c]; exact c.wMap.shift (by omega)
  have hT : Mapped m.dmem (pM m) 232 := c.tMap
  have hS : SameB m.dmem m.dmem (pM m) 232 := fun _ _ => rfl
  have hwf : (Env.ofMachine m [(F m, 72), (pM m, 232)] (fun _ => 0) (Host.addrOf (k + 13)).toBitVec).WF := by
    refine Env.wf_of ⟨⟨hF, nw (a := F m) (n := 72) (by omega)⟩, ⟨hT, nw (a := pM m) (n := 232) (by omega)⟩, trivial⟩ ?_
    have h01 : Apart (F m) 72 (pM m) 232 := by unfold Apart; omega
    exact List.Pairwise.cons (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact h01)
      (List.pairwise_singleton _ _)
  have hm : Match (Env.ofMachine m [(F m, 72), (pM m, 232)] (fun _ => 0) (Host.addrOf (k + 13)).toBitVec) eS m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 64).trans (F_ret m)).symm, (ptr_eval rfl).symm, trivial⟩
      trivial trivial trivial
  ok_split wE_ok with sp0 r120 ww0 sv0 sp1 r121 rdi1 ww1 sv1 rg0 rg1
  have hz := cz_eval (Env.ofMachine m [(F m, 72), (pM m, 232)] (fun _ => 0) (Host.addrOf (k + 13)).toBitVec) 1 0
  rw [ld (m := m) rfl hT hS (by omega), BitVec.add_zero] at hz
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hcd, hpc'⟩ => ?_,
    fun st' ⟨hm', hcd, hpc'⟩ => ?_, trivial⟩
  · obtain ⟨hc, he⟩ := entry_com hpre hwf hm' ww0 sv0 rg0
    have hc0 : capOf m.dmem (pM m) = 0 := by
      have := hcd.1; dsimp only at this; rw [hz] at this; exact of_decide_eq_true this
    refine .done _ ⟨hpc', ⟨(hm'.regs .rsp _ sp0).trans (eval_ptr rfl 8), hc, ⟨_, blk13 m⟩, ?_⟩,
      ⟨(hm'.regs .r12 _ r120).trans (ptr_eval rfl), trivial⟩, fun h => nomatch h⟩
    show Eff m st'.data (bufB m.dmem (pM m)) (W m) K
    rw [buf_zero hc0]; exact he
  · obtain ⟨hc, he⟩ := entry_com hpre hwf hm' ww1 sv1 rg1
    have hc0 : capOf m.dmem (pM m) ≠ 0 := by
      have := hcd.1; dsimp only at this; rw [hz] at this; exact of_decide_eq_false this
    have hL : blkM m = [] ++ (ptrOf m.dmem (pM m), szOf m.dmem (ptrOf m.dmem (pM m))) ::
        (d4B m.dmem (pM m) ++ (bufB m.dmem (fa (pM m) 24) ++ (strs m.dmem (pM m) (len48 m) ++ T48 m))) := by
      rw [blk13]; unfold L13; rw [buf_ne hc0]; rfl
    have hrdi : reg st'.data .rdi = ptrOf m.dmem (pM m) :=
      (hm'.regs .rdi _ rdi1).trans (ld (m := m) rfl hT hS (by omega))
    refine free_step hfree c hL hc he ((hm'.regs .rsp _ sp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)))
      hrdi (hm'.df.trans c.df) rfl hpc' fun st2 hpc2 hcs hpt _ => .done _ ⟨hpc2, ?_,
        ⟨(hcs .r12 rfl).trans ((hm'.regs .r12 _ r121).trans (ptr_eval rfl)), trivial⟩, fun h => nomatch h⟩
    rw [List.nil_append] at hpt
    unfold L13; rw [buf_ne hc0]; exact hpt

/-! ## `Drop4` -/

theorem foot_ok [Labels] (hpre : Pre m) : ∀ x ∈ Drop4.foot (d4m m), NoWrap x.1 x.2 ∧ Apart x.1 x.2 base size ∧
    Apart x.1 x.2 (W m) (K + 8) ∧ ∀ b ∈ bufB m.dmem (pM m), NoWrap b.1 b.2 ∧ Apart x.1 x.2 b.1 b.2 := by
  intro x hx
  have hown : ∀ b ∈ bufB m.dmem (pM m), b ∈ blkM m := fun b hb => by
    rw [blk13]; exact List.mem_append_left _ hb
  have hnb : ∀ b ∈ bufB m.dmem (pM m), NoWrap b.1 b.2 := fun b hb => (hpre.core.own b (hown b hb)).2.2.2.1
  simp only [Drop4.foot, List.mem_cons] at hx
  rcases hx with rfl | rfl | hx
  · have e1 : DropSeq.pM (d4m m) = ptrOf m.dmem (fa (pM m) 24) := d4m_rdi m
    have e2 : Drop4.N (d4m m) = 32 * lenOf m.dmem (fa (pM m) 24) := by
      unfold Drop4.N DropSeq.nM lenOf; rw [d4m_rsi]
    refine ⟨hpre.d4.core.tNw, hpre.d4.core.tG, ?_, fun b hb => ⟨hnb b hb, ?_⟩⟩
    · show Apart (DropSeq.pM (d4m m)) (Drop4.N (d4m m)) _ _
      rw [e1, e2]; exact hpre.eW
    · show Apart (DropSeq.pM (d4m m)) (Drop4.N (d4m m)) _ _
      rw [e1, e2]; exact hpre.eS b hb
  · exact ⟨hpre.d4.jNw, hpre.d4.jG, hpre.jW, fun b hb => ⟨hnb b hb, hpre.jS b hb⟩⟩
  · rw [d4m_blk] at hx
    have hxm : x ∈ blkM m := by rw [blk13]; exact List.mem_append_right _ (List.mem_append_left _ hx)
    obtain ⟨-, -, -, hn, hg, hw, -⟩ := hpre.core.own x hxm
    refine ⟨hn, hg, hw, fun b hb => ⟨hnb b hb, ?_⟩⟩
    have hd := hpre.core.dist
    rw [blk13, List.pairwise_append] at hd
    exact (hd.2.2 b hb x (List.mem_append_left _ hx)).2.symm

/-- `Drop4`'s precondition at the call, its blocks the model's. -/
theorem d4_pre [Labels] (hpre : Pre m) {d : MachineData} (hrsp : rspOf d = F m)
    (hrdi : reg d .rdi = ptrOf m.dmem (fa (pM m) 24)) (hrsi : reg d .rsi = word m.dmem (fa (pM m) 40))
    (hdf : d.df = false) (he : Eff m d (L13 m) (W m) K) : Drop4.Pre d ∧ Drop4.blkM d = d4B m.dmem (pM m) := by
  have c := hpre.core
  obtain ⟨hFn, hW, hr, hK⟩ := nums c
  have hW4 : rspOf (d4m m) - BitVec.ofNat 64 DropSeq.K = W m := by
    rw [d4m_rsp, F_eq c, DropSeq.K_eq]; exact BitVec.add_sub_cancel _ _
  have hd := c.dist
  rw [blk13, List.pairwise_append] at hd
  obtain ⟨hq, hb, -⟩ := Drop4.stable hpre.d4 (d' := d) (hrsp.trans (d4m_rsp m).symm) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [d4m_rdi]; exact hrdi
      · rw [d4m_rsi, hrsi, fa_add]; rfl)
    (hdf.trans ((d4m_df m).trans c.df).symm) (fun x hx i hi => by
      rw [d4m_dmem]
      obtain ⟨hn, hg, hw, hbb⟩ := foot_ok hpre x hx
      exact he.2.2.1 _ (notIn_apart hn hbb hg (c.wNw.mono (by omega)) (hw.mono (Nat.le_refl _) (by omega)) hi))
    (fun b hb => by
      rw [d4m_dmem]
      rw [d4m_blk] at hb
      exact he.2.1 _ fun b' hb' => (hd.2.2 b' hb' b (List.mem_append_left _ hb)).1.symm)
    (by rw [hW4]; exact (wmap c (blk13 m) he).mono (by rw [DropSeq.K_eq]; omega))
  exact ⟨hq, hb.trans (d4m_blk m)⟩

/-- **`Drop4` on the `Vec<(u32, Vec<RHint>)>`'s elements.** -/
theorem s13 [Host] {k : Nat} (hp : Placed code k)
    (hd4 : Spec (Labels.label X86.Code.F.Drop_4.sym) Drop4.Pre Drop4.Post) (hpre : Pre m) {st : MachineState}
    (h : At k 13 m (L13 m) [(.r12, pM m)] false st) :
    Eventually (step1 Host.exe) (At k 18 m (L18 m) (rsA m (ptrOf m.dmem (fa (pM m) 24))) false) st := by
  have c := hpre.core
  obtain ⟨hFn, hW, hr, hK⟩ := nums c
  have hsp := c.sp
  obtain ⟨hwf, hem, hes⟩ := envS hpre h.pt (vars := fun _ => 0) (ret := (Host.addrOf (k + 18)).toBitVec)
  ok_split w13_ok with c0 rdi0 rsi0 r120 r140 rg0
  refine walk_then hp w13 hwf (by walk_ret) h.pc (matchS h.pt.rsp h.regs.1) ⟨fun st' ⟨hm', _, hpc'⟩ => ?_, trivial⟩
  obtain ⟨hrsp', hc', he', hdf', -⟩ := pt_cl c h.pt hwf hm' c0
  have h14 : reg st'.data .r14 = ptrOf m.dmem (fa (pM m) 24) :=
    (hm'.regs .r14 _ r140).trans ((ldS hem hes 32 (by omega)).trans (ptr_fa _ _ _).symm)
  obtain ⟨hq4, hb4⟩ := d4_pre hpre hrsp' ((hm'.regs .rdi _ rdi0).trans ((ldS hem hes 32 (by omega)).trans
    (ptr_fa _ _ _).symm)) ((hm'.regs .rsi _ rsi0).trans (ldS hem hes 40 (by omega))) hdf' he'
  refine call_leaf hpc' hd4 hq4 fun st2 hpc2 hsp2 ⟨hpost, hcs⟩ => .done _ ?_
  have hpost' : Eff st'.data st2.data (d4B m.dmem (pM m)) (W m) DropSeq.K := by
    have h' := hpost
    rw [hb4, hrsp', F_eq c, DropSeq.K_eq, BitVec.add_sub_cancel] at h'
    rw [DropSeq.K_eq]; exact h'
  have hL := blk13 m
  have hbs : ∀ b ∈ d4B m.dmem (pM m), b ∈ blkM m := fun b hb => by
    rw [hL]; exact List.mem_append_right _ (List.mem_append_left _ hb)
  obtain ⟨hc2, -⟩ := com_eff c hbs hc' (WB := W m) (WN := DropSeq.K) (Nat.le_refl _)
    (by rw [DropSeq.K_eq]; omega) hpost'.2.2.1
  refine ⟨hpc2, ⟨by rw [hsp2, hrsp'], hc2, ⟨bufB m.dmem (fa (pM m) 24) ++ (strs m.dmem (pM m) (len48 m) ++ T48 m), by
      rw [hL]; unfold L18; simp only [List.append_assoc]⟩,
    eff_app c hL he' hpost' fun q hq => hq.mono (by rw [DropSeq.K_eq]; omega)⟩,
    ⟨(hcs .r12 rfl).trans ((hm'.regs .r12 _ r120).trans (ptr_eval rfl)), (hcs .r14 rfl).trans h14, trivial⟩,
    fun h => nomatch h⟩

/-! ## The buffers and the loop over the vector at 48 -/

theorem s18 [Host] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hpre : Pre m) {st : MachineState} (h : At k 18 m (L18 m) (rsA m (ptrOf m.dmem (fa (pM m) 24))) false st) :
    Eventually (step1 Host.exe) (At k 22 m (L22 m) (rsA m (ptrOf m.dmem (fa (pM m) 24))) false) st :=
  capS hp hfree hpre h c18_ok rfl (by omega) h.regs.2.1
    ⟨strs m.dmem (pM m) (len48 m) ++ T48 m, by rw [blk13]; unfold L18; simp only [List.append_assoc]⟩

/-- **The vector at 48**: nothing, or its first element. -/
theorem s22 [Host] {k : Nat} (hp : Placed code k) (hpre : Pre m) {st : MachineState} {v : BitVec 64}
    (h : At k 22 m (L22 m) (rsA m v) false st) :
    Eventually (step1 Host.exe) (fun st' => At k 28 m (L28 m 0) (rs28 m 0) false st' ∧ 0 < len48 m ∨
      At k 37 m (L28 m (len48 m)) (rsA m (p48 m)) false st') st := by
  obtain ⟨hwf, hem, hes⟩ := envS hpre h.pt (vars := fun _ => 0) (ret := 0)
  ok_split w22_ok with m0 m1 r120 r121 r140 r141 r151 rbx1 rg0 rg1
  have hlen := az_eval (Env.ofMachine st.data [(F m, 72), (pM m, 232)] (fun _ => 0) 0) (.load 1 64 8)
  rw [ldS hem hes 64 (by omega)] at hlen
  have hln : len48 m = (word m.dmem (fa (pM m) 64)).toNat := len_fa _ _ _
  have h14 : ∀ {d}, reg d .r14 = (Sym.load 1 56 8).eval (Env.ofMachine st.data [(F m, 72), (pM m, 232)]
      (fun _ => 0) 0) → reg d .r14 = p48 m := fun h => h.trans ((ldS hem hes 56 (by omega)).trans (ptr_fa _ _ _).symm)
  have h0 : L28 m 0 = L22 m := by unfold L28; rw [show strs m.dmem (pM m) 0 = [] from rfl, List.append_nil]
  refine walk_then hp w22 hwf (by walk_ret) h.pc (matchS h.pt.rsp h.regs.1) ⟨fun st' ⟨hm', hcd, hpc'⟩ =>
    .done _ (.inr ?_), fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have hl0 : len48 m = 0 := by
      have := hcd.1; dsimp only at this; rw [hlen] at this; rw [hln]; exact of_decide_eq_true this
    obtain ⟨hpt, -⟩ := pt_mid hpre.core h.pt hwf hm' m0
    refine ⟨hpc', ?_, ⟨(hm'.regs .r12 _ r120).trans (ptr_eval rfl), h14 (hm'.regs .r14 _ r140), trivial⟩,
      fun h => nomatch h⟩
    rw [hl0, h0]; exact hpt
  · have hl0 : len48 m ≠ 0 := by
      have := hcd.1; dsimp only at this; rw [hlen] at this; rw [hln]; exact of_decide_eq_false this
    obtain ⟨hpt, -⟩ := pt_mid hpre.core h.pt hwf hm' m1
    refine ⟨⟨hpc', h0 ▸ hpt, ⟨(hm'.regs .r12 _ r121).trans (ptr_eval rfl), h14 (hm'.regs .r14 _ r141), ?_, ?_,
      trivial⟩, fun h => nomatch h⟩, by omega⟩
    · refine (hm'.regs .r15 _ r151).trans ?_
      rw [show (Sym.load 1 64 8).eval (Env.ofMachine st.data [(F m, 72), (pM m, 232)] (fun _ => 0) 0) = _ from
        ldS hem hes 64 (by omega), Nat.sub_zero, hln, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · refine (hm'.regs .rbx _ rbx1).trans ?_
      show BinOp.apply .add .W64 ((Sym.load 1 56 8).eval (Env.ofMachine st.data [(F m, 72), (pM m, 232)]
        (fun _ => 0) 0)) (BitVec.ofNat 64 8) = _
      rw [ldS hem hes 56 (by omega), ← ptr_fa]
      simp only [BinOp.apply, low_W64, ext_W64, e48, elt, Nat.mul_zero, BitVec.add_zero]

/-- **An element of the vector at 48**: its string's buffer freed if any. -/
theorem s28 [Host] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hpre : Pre m) {i : Nat} (hi : i < len48 m) {st : MachineState} (h : At k 28 m (L28 m i) (rs28 m i) false st) :
    Eventually (step1 Host.exe) (At k 33 m (L28 m (i + 1)) (rs28 m i) false) st := by
  have hg := hpre.g48
  have hc0 : capOf m.dmem (fa (pM m) 48) ≠ 0 := fun h0 => by have := hg.1 h0; unfold len48 at hi; omega
  have h32 := hg.2 hc0
  obtain ⟨q, hq, hb⟩ := sp28 m hi hc0
  obtain ⟨hwf, hem, hes⟩ := envB hpre h.pt hq (List.mem_append_right _ hb) (o := 32 * i) (n := 32)
    (by unfold len48 at hi; dsimp only; omega) (a := e48 m i) rfl (vars := fun _ => 0)
    (ret := (Host.addrOf (k + 33)).toBitVec)
  have hm : Match (Env.ofMachine st.data [(F m, 72), (e48 m i, 32)] (fun _ => 0) (Host.addrOf (k + 33)).toBitVec)
      (eltS 8) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.pt.rsp.trans (eval_ptr rfl 8).symm,
      h.regs.2.2.2.1.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hc := capStep hp hfree hpre h hwf hm c28_ok rfl (s := e48 m i)
    (by rw [ld (m := m) rfl hem hes (by omega), BitVec.add_zero]; rfl) (ld (m := m) rfl hem hes (by omega)) ⟨q, hq⟩
  exact Eventually.mono hc fun st' h' => h'.congrL (by unfold L28 strs; rw [cat_succ, List.append_assoc]; rfl)

/-- **After an element**: the next, or the vector's buffer. -/
theorem s33 [Host] {k : Nat} (hp : Placed code k) (hpre : Pre m) {i : Nat} (hi : i < len48 m) {st : MachineState}
    (h : At k 33 m (L28 m (i + 1)) (rs28 m i) false st) :
    Eventually (step1 Host.exe) (fun st' => At k 28 m (L28 m (i + 1)) (rs28 m (i + 1)) false st' ∧ i + 1 < len48 m ∨
      At k 37 m (L28 m (len48 m)) (rsA m (p48 m)) false st') st := by
  have hwf := env0 hpre h.pt (vars := fun _ => 0) (ret := 0)
  have hm : Match (Env.ofMachine st.data [(F m, 72)] (fun _ => 0) 0) fS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h.pt.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w33_ok with m0 s0 r150 rbx0 rg0
  have hs := same_spec s0
  have hlt : len48 m < 2 ^ 64 := (word m.dmem (fa (pM m) 48 + BitVec.ofNat 64 16)).isLt
  have hcnt := cntR_eval (E := Env.ofMachine st.data [(F m, 72)] (fun _ => 0) 0) (q := .r15) h.regs.2.2.1 hi hlt
  refine walk_then hp w33 hwf (by walk_ret) h.pc hm ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hne : i + 1 ≠ len48 m := by have := hcd.1; dsimp only at this; rw [hcnt] at this; simpa using this
    obtain ⟨hpt, -⟩ := pt_mid hpre.core h.pt hwf hm' m0
    refine ⟨⟨hpc', hpt, ⟨(hm'.regs .r12 _ (hs .r12 (by simp))).trans h.regs.1,
      (hm'.regs .r14 _ (hs .r14 (by simp))).trans h.regs.2.1, ?_, ?_, trivial⟩, fun h => nomatch h⟩, by omega⟩
    · refine (hm'.regs .r15 _ r150).trans ?_
      show BinOp.apply .sub .W64 (reg st.data .r15) (BitVec.ofNat 64 1) = _
      rw [h.regs.2.2.1]; exact dec_eval hi
    · refine (hm'.regs .rbx _ rbx0).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (reg st.data .rbx) = _
      rw [h.regs.2.2.2.1]
      simp only [BinOp.apply, low_W64, ext_W64, e48, elt]
      rw [Nat.mul_succ, BitVec.ofNat_add]
      ac_rfl
  · have heq : i + 1 = len48 m := by have := hcd.1; dsimp only at this; rw [hcnt] at this; simpa using this
    obtain ⟨hpt, -⟩ := pt_mid hpre.core h.pt hwf hm' m0
    refine ⟨hpc', heq ▸ hpt, ⟨(hm'.regs .r12 _ (hs .r12 (by simp))).trans h.regs.1,
      (hm'.regs .r14 _ (hs .r14 (by simp))).trans h.regs.2.1, trivial⟩, fun h => nomatch h⟩

theorem s37 [Host] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hpre : Pre m) {st : MachineState} (h : At k 37 m (L28 m (len48 m)) (rsA m (p48 m)) false st) :
    Eventually (step1 Host.exe) (At k 42 m (L42 m) (rsA m (p48 m)) false) st :=
  capS hp hfree hpre h c37_ok rfl (by omega) h.regs.2.1
    ⟨bufB m.dmem (fa (pM m) 72) ++ (bufB m.dmem (fa (pM m) 104) ++ tailB m.dmem (pM m)), by
      rw [blk_eq]; unfold L28 T48; simp only [List.append_assoc]⟩

theorem s42 [Host] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hpre : Pre m) {st : MachineState} (h : At k 42 m (L42 m) (rsA m (p48 m)) false st) :
    Eventually (step1 Host.exe) (At k 47 m (L47 m) (rsA m (p48 m)) false) st := by
  obtain ⟨-, hem, hes⟩ := envS hpre h.pt (vars := fun _ => 0) (ret := (Host.addrOf (k + 47)).toBitVec)
  exact capS hp hfree hpre h c42_ok rfl (by omega) ((ldS hem hes 80 (by omega)).trans (ptr_fa _ _ _).symm)
    ⟨bufB m.dmem (fa (pM m) 104) ++ tailB m.dmem (pM m), by
      rw [blk_eq]; unfold L42 L28 T48; simp only [List.append_assoc]⟩

theorem s47 [Host] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hpre : Pre m) {st : MachineState} (h : At k 47 m (L47 m) (rsA m (p48 m)) false st) :
    Eventually (step1 Host.exe) (At k 52 m (L52 m) (rsA m (p48 m)) false) st := by
  obtain ⟨-, hem, hes⟩ := envS hpre h.pt (vars := fun _ => 0) (ret := (Host.addrOf (k + 52)).toBitVec)
  exact capS hp hfree hpre h c47_ok rfl (by omega) ((ldS hem hes 112 (by omega)).trans (ptr_fa _ _ _).symm)
    ⟨tailB m.dmem (pM m), by rw [blk_eq]; unfold L47 L42 L28 T48; simp only [List.append_assoc]⟩

end

end

end X86.Pilot.DropPgm
