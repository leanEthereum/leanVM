module

public import X86.Pilot.DropPgmTail

/-!
# The drop glue of `Program`: the tag 0 loops and the exit

The outer head (`s75`), an inner element (`s82`) and the next (`s87`), a vector's own buffer (`s91`) and the next
vector (`s97`), and the vector at 160's buffer: nothing then the return, or a tail jump to `free` (`s101`).
-/

namespace X86.Pilot.DropPgm

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall X86.Code.F.Ptr_drop_glue_10
open X86.Pilot.DropCoord (capOf ptrOf lenOf szOf bufB SameB same_off mem_buf)
open X86.Pilot.DropSeq (F F_ret saves saves_off exit_cs6 nw ld ptr_eval cz_eval az_eval dec_eval inc_eval)
open X86.Pilot.DropSeq2 (K pM W Core Com Pt nums F_eq own_later wmap fmap eff_walk eff_app pt_mid)
open X86.Pilot.Drop4 (buf_ne buf_zero)

@[expose] public section

section
variable [AllocModel] {m : MachineData}

/-- The vector at 160's buffer is a block when it has elements. -/
theorem cap160 [Labels] (hpre : Pre m) (ht : tagOf m.dmem (pM m) = 0) {i : Nat} (hi : i < len160 m) :
    capOf m.dmem (fa (pM m) 160) ≠ 0 ∧ 24 * len160 m ≤ szOf m.dmem (p160 m) := by
  have hg := (hpre.g160 ht).1
  have hc : capOf m.dmem (fa (pM m) 160) ≠ 0 := fun h0 => by have := hg.1 h0; unfold len160 at hi; omega
  exact ⟨hc, hg.2 hc⟩

/-- Vector `i`'s environment. -/
theorem envO [Labels] (hpre : Pre m) (ht : tagOf m.dmem (pM m) = 0) {i : Nat} (hi : i < len160 m) {d : MachineData}
    {L q : List (BitVec 64 × Nat)} (hp : Pt N blkM m d L) (hL : blkM m = L ++ q)
    (hb : ∀ b ∈ bufB m.dmem (fa (pM m) 160), b ∈ q) {ret : BitVec 64} :
    (Env.ofMachine d [(F m, 72), (oe m i, 24)] (fun _ => 0) ret).WF ∧ Mapped d.dmem (oe m i) 24 ∧
      SameB m.dmem d.dmem (oe m i) 24 := by
  obtain ⟨hc, h24⟩ := cap160 hpre ht hi
  have hbq := hb _ (by rw [buf_ne hc]; exact List.mem_singleton_self _)
  exact envB hpre hp hL hbq (o := 24 * i) (n := 24) (by unfold len160 p160 at *; dsimp only; omega) rfl

theorem s75 [Host] {k : Nat} (hp : Placed code k) (hpre : Pre m) (ht : tagOf m.dmem (pM m) = 0) {i : Nat}
    (hi : i < len160 m) {st : MachineState} (h : At k 75 m (L75 m i) (rs75 m i) true st) :
    Eventually (step1 Host.exe) (fun st' => At k 82 m (L82 m i 0) (rs82 m i 0) true st' ∧ 0 < ilen m i ∨
      At k 91 m (L75 m i ++ inner m.dmem (oe m i) (ilen m i)) (rs91 m i) true st') st := by
  obtain ⟨q, hq, hb⟩ := sp91 m ht hi
  obtain ⟨hwf, hem, hes⟩ := envO hpre ht hi h.pt (q := inner m.dmem (oe m i) (ilen m i) ++ (bufB m.dmem (oe m i) ++ q))
    (by rw [hq]; simp only [List.append_assoc]) (fun b h => List.mem_append_right _ (List.mem_append_right _ (hb b h)))
    (ret := 0)
  have hm : Match (Env.ofMachine st.data [(F m, 72), (oe m i, 24)] (fun _ => 0) 0) (oS a75) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.pt.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial
      ⟨(a75_eval h.regs.2.1 h.regs.1).trans (ptr_eval rfl).symm, trivial⟩
  ok_split w75_ok with m0 m1 s0 s1 r130 r131 rbp1 rbx1 rg0 rg1
  have hs0 := same_spec s0; have hs1 := same_spec s1
  have hlen := az_eval (Env.ofMachine st.data [(F m, 72), (oe m i, 24)] (fun _ => 0) 0) (.load 1 16 8)
  rw [show (Sym.load 1 16 8).eval (Env.ofMachine st.data [(F m, 72), (oe m i, 24)] (fun _ => 0) 0) = _ from
    ld (m := m) rfl hem hes (by omega)] at hlen
  have hln : ilen m i = (word m.dmem (oe m i + BitVec.ofNat 64 16)).toNat := rfl
  have h13 := r13_eval (E := Env.ofMachine st.data [(F m, 72), (oe m i, 24)] (fun _ => 0) 0) h.regs.1
  refine walk_then hp w75 hwf (by walk_ret) h.pc hm ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have hl0 : ilen m i = 0 := by
      have := hcd.1; dsimp only at this; rw [hlen] at this; rw [hln]; exact of_decide_eq_true this
    obtain ⟨hpt, ht'⟩ := pt_mid hpre.core h.pt hwf hm' m0
    refine ⟨hpc', ?_, ⟨(hm'.regs .r12 _ (hs0 .r12 (by simp))).trans h.regs.1, (hm'.regs .r13 _ r130).trans h13,
      (hm'.regs .r14 _ (hs0 .r14 (by simp))).trans h.regs.2.1,
      (hm'.regs .r15 _ (hs0 .r15 (by simp))).trans h.regs.2.2.1, trivial⟩, slot_keep h.slot ht'⟩
    rw [hl0, show inner m.dmem (oe m i) 0 = [] from rfl, List.append_nil]; exact hpt
  · have hl0 : ilen m i ≠ 0 := by
      have := hcd.1; dsimp only at this; rw [hlen] at this; rw [hln]; exact of_decide_eq_false this
    obtain ⟨hpt, ht'⟩ := pt_mid hpre.core h.pt hwf hm' m1
    refine ⟨⟨hpc', ?_, ⟨(hm'.regs .r12 _ (hs1 .r12 (by simp))).trans h.regs.1, (hm'.regs .r13 _ r131).trans h13,
      (hm'.regs .r14 _ (hs1 .r14 (by simp))).trans h.regs.2.1,
      (hm'.regs .r15 _ (hs1 .r15 (by simp))).trans h.regs.2.2.1, ?_, ?_, trivial⟩, slot_keep h.slot ht'⟩,
      by omega⟩
    · unfold L82; rw [show inner m.dmem (oe m i) 0 = [] from rfl, List.append_nil]; exact hpt
    · refine (hm'.regs .rbx _ rbx1).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16)
        ((Env.ofMachine st.data [(F m, 72), (oe m i, 24)] (fun _ => 0) 0).load 1 8 8) = _
      rw [ld (m := m) rfl hem hes (by omega)]
      simp only [BinOp.apply, low_W64, ext_W64, ie, elt, ptrOf, Nat.mul_zero, BitVec.add_zero]
      exact BitVec.add_comm _ _
    · refine (hm'.regs .rbp _ rbp1).trans ?_
      show (Env.ofMachine st.data [(F m, 72), (oe m i, 24)] (fun _ => 0) 0).load 1 16 8 = _
      rw [ld (m := m) rfl hem hes (by omega), Nat.sub_zero, hln, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem s82 [Host] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hpre : Pre m) (ht : tagOf m.dmem (pM m) = 0) {i j : Nat} (hi : i < len160 m) (hj : j < ilen m i)
    {st : MachineState} (h : At k 82 m (L82 m i j) (rs82 m i j) true st) :
    Eventually (step1 Host.exe) (At k 87 m (L82 m i (j + 1)) (rs82 m i j) true) st := by
  have hg := (hpre.g160 ht).2 i hi
  have hc : capOf m.dmem (oe m i) ≠ 0 := fun h0 => by have := hg.1 h0; unfold ilen oe at hj; omega
  have h32 := hg.2 hc
  obtain ⟨q, hq, hbo, -⟩ := sp82 m ht hi hj
  have hbq := hbo _ (by rw [buf_ne hc]; exact List.mem_singleton_self _)
  obtain ⟨hwf, hem, hes⟩ := envB hpre h.pt hq (List.mem_append_right _ hbq) (o := 32 * j) (n := 32)
    (by unfold ilen oe at hj; unfold oe; dsimp only; omega) (a := ie m i j) rfl (vars := fun _ => 0)
    (ret := (Host.addrOf (k + 87)).toBitVec)
  have hm : Match (Env.ofMachine st.data [(F m, 72), (ie m i j, 32)] (fun _ => 0) (Host.addrOf (k + 87)).toBitVec)
      (eltS 16) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.pt.rsp.trans (eval_ptr rfl 8).symm,
      h.regs.2.2.2.2.1.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  have hc' := capStep hp hfree hpre h hwf hm c82_ok rfl (s := ie m i j + BitVec.ofNat 64 8)
    (ld (m := m) rfl hem hes (by omega)) (by
      rw [show (Sym.load 1 16 8).eval _ = _ from ld (m := m) rfl hem hes (by omega)]
      unfold ptrOf; rw [BitVec.add_assoc, ← BitVec.ofNat_add]) ⟨q, hq⟩
  exact Eventually.mono hc' fun st' h' => h'.congrL (by unfold L82 inner; rw [cat_succ, List.append_assoc]; rfl)

theorem s87 [Host] {k : Nat} (hp : Placed code k) (hpre : Pre m) {i j : Nat} (hj : j < ilen m i)
    {st : MachineState} (h : At k 87 m (L82 m i (j + 1)) (rs82 m i j) true st) :
    Eventually (step1 Host.exe) (fun st' => At k 82 m (L82 m i (j + 1)) (rs82 m i (j + 1)) true st' ∧
      j + 1 < ilen m i ∨ At k 91 m (L75 m i ++ inner m.dmem (oe m i) (ilen m i)) (rs91 m i) true st') st := by
  have hwf := env0 hpre h.pt (vars := fun _ => 0) (ret := 0)
  have hm : Match (Env.ofMachine st.data [(F m, 72)] (fun _ => 0) 0) fS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h.pt.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w87_ok with m0 s0 rbp0 rbx0 rg0
  have hs := same_spec s0
  have hlt : ilen m i < 2 ^ 64 := (word m.dmem (oe m i + BitVec.ofNat 64 16)).isLt
  have hcnt := cntR_eval (E := Env.ofMachine st.data [(F m, 72)] (fun _ => 0) 0) (q := .rbp)
    h.regs.2.2.2.2.2.1 hj hlt
  have hr : ∀ {d}, Match (Env.ofMachine st.data [(F m, 72)] (fun _ => 0) 0) w87.S0 d →
      reg d .r12 = BitVec.ofNat 64 i ∧ reg d .r13 = BitVec.ofNat 64 (3 * i) ∧ reg d .r14 = p160 m ∧
        reg d .r15 = BitVec.ofNat 64 (len160 m) := fun hm' =>
    ⟨(hm'.regs .r12 _ (hs .r12 (by simp))).trans h.regs.1, (hm'.regs .r13 _ (hs .r13 (by simp))).trans h.regs.2.1,
      (hm'.regs .r14 _ (hs .r14 (by simp))).trans h.regs.2.2.1,
      (hm'.regs .r15 _ (hs .r15 (by simp))).trans h.regs.2.2.2.1⟩
  refine walk_then hp w87 hwf (by walk_ret) h.pc hm ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hne : j + 1 ≠ ilen m i := by have := hcd.1; dsimp only at this; rw [hcnt] at this; simpa using this
    obtain ⟨hpt, ht'⟩ := pt_mid hpre.core h.pt hwf hm' m0
    obtain ⟨r12, r13, r14, r15⟩ := hr hm'
    refine ⟨⟨hpc', hpt, ⟨r12, r13, r14, r15, ?_, ?_, trivial⟩, slot_keep h.slot ht'⟩, by omega⟩
    · refine (hm'.regs .rbx _ rbx0).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (reg st.data .rbx) = _
      rw [h.regs.2.2.2.2.1]
      simp only [BinOp.apply, low_W64, ext_W64, ie, elt]
      rw [Nat.mul_succ, BitVec.ofNat_add]
      ac_rfl
    · refine (hm'.regs .rbp _ rbp0).trans ?_
      show BinOp.apply .sub .W64 (reg st.data .rbp) (BitVec.ofNat 64 1) = _
      rw [h.regs.2.2.2.2.2.1]; exact dec_eval hj
  · have heq : j + 1 = ilen m i := by have := hcd.1; dsimp only at this; rw [hcnt] at this; simpa using this
    obtain ⟨hpt, ht'⟩ := pt_mid hpre.core h.pt hwf hm' m0
    obtain ⟨r12, r13, r14, r15⟩ := hr hm'
    refine ⟨hpc', ?_, ⟨r12, r13, r14, r15, trivial⟩, slot_keep h.slot ht'⟩
    have hpt' : Pt N blkM m st'.data (L82 m i (ilen m i)) := heq ▸ hpt
    exact hpt'

theorem s91 [Host] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hpre : Pre m) (ht : tagOf m.dmem (pM m) = 0) {i : Nat} (hi : i < len160 m) {st : MachineState}
    (h : At k 91 m (L75 m i ++ inner m.dmem (oe m i) (ilen m i)) (rs91 m i) true st) :
    Eventually (step1 Host.exe) (At k 97 m (L75 m (i + 1)) (rs91 m i) true) st := by
  obtain ⟨q, hq, hb⟩ := sp91 m ht hi
  obtain ⟨hwf, hem, hes⟩ := envO hpre ht hi h.pt (q := bufB m.dmem (oe m i) ++ q) hq
    (fun b h => List.mem_append_right _ (hb b h)) (ret := (Host.addrOf (k + 97)).toBitVec)
  have hm : Match (Env.ofMachine st.data [(F m, 72), (oe m i, 24)] (fun _ => 0) (Host.addrOf (k + 97)).toBitVec)
      (oS a91) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.pt.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial
      ⟨(a91_eval h.regs.2.2.1 h.regs.2.1).trans (ptr_eval rfl).symm, trivial⟩
  have hc' := capStep hp hfree hpre h hwf hm c91_ok rfl (s := oe m i)
    (by rw [ld (m := m) rfl hem hes (by omega), BitVec.add_zero]; rfl) (ld (m := m) rfl hem hes (by omega)) ⟨q, hq⟩
  exact Eventually.mono hc' fun st' h' => h'.congrL (L75_succ m i)

theorem s97 [Host] {k : Nat} (hp : Placed code k) (hpre : Pre m) {i : Nat} (hi : i < len160 m) {st : MachineState}
    (h : At k 97 m (L75 m (i + 1)) (rs91 m i) true st) :
    Eventually (step1 Host.exe) (fun st' => At k 75 m (L75 m (i + 1)) (rs75 m (i + 1)) true st' ∧ i + 1 < len160 m ∨
      At k 101 m (L75 m (len160 m)) [(.r14, p160 m)] true st') st := by
  have hwf := env0 hpre h.pt (vars := fun _ => 0) (ret := 0)
  have hm : Match (Env.ofMachine st.data [(F m, 72)] (fun _ => 0) 0) fS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h.pt.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w97_ok with m0 s0 r120 rg0
  have hs := same_spec s0
  have hlt : len160 m < 2 ^ 64 := (word m.dmem (fa (pM m) 160 + BitVec.ofNat 64 16)).isLt
  have hcnt := nextR_eval (E := Env.ofMachine st.data [(F m, 72)] (fun _ => 0) 0) (a := .r15) (b := .r12)
    h.regs.2.2.2.1 h.regs.1 hi hlt
  refine walk_then hp w97 hwf (by walk_ret) h.pc hm ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hne : i + 1 ≠ len160 m := by have := hcd.1; dsimp only at this; rw [hcnt] at this; simpa using this
    obtain ⟨hpt, ht'⟩ := pt_mid hpre.core h.pt hwf hm' m0
    refine ⟨⟨hpc', hpt, ⟨?_, (hm'.regs .r14 _ (hs .r14 (by simp))).trans h.regs.2.2.1,
      (hm'.regs .r15 _ (hs .r15 (by simp))).trans h.regs.2.2.2.1, trivial⟩, slot_keep h.slot ht'⟩, by omega⟩
    refine (hm'.regs .r12 _ r120).trans ?_
    show BinOp.apply .add .W64 (reg st.data .r12) (BitVec.ofNat 64 1) = _
    rw [h.regs.1]; exact inc_eval i
  · have heq : i + 1 = len160 m := by have := hcd.1; dsimp only at this; rw [hcnt] at this; simpa using this
    obtain ⟨hpt, ht'⟩ := pt_mid hpre.core h.pt hwf hm' m0
    exact ⟨hpc', heq ▸ hpt, ⟨(hm'.regs .r14 _ (hs .r14 (by simp))).trans h.regs.2.2.1, trivial⟩, slot_keep h.slot ht'⟩

/-- **The vector at 160's buffer**: nothing then the return, or a tail jump to `free` on it. -/
theorem s101 [Host] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hpre : Pre m) (ht : tagOf m.dmem (pM m) = 0) {st : MachineState}
    (h : At k 101 m (L75 m (len160 m)) [(.r14, p160 m)] true st) : Eventually (step1 Host.exe) (Ret m) st := by
  have c := hpre.core
  obtain ⟨hFn, hW, hr, hK⟩ := nums c
  have hsp := c.sp
  obtain ⟨r0, hL0⟩ := h.pt.pfx
  have hF := fmap c hL0 h.pt.eff
  obtain ⟨hwf, hem, hes⟩ := envS hpre h.pt (vars := fun _ => 0) (ret := 0)
  have hsl : (Sym.load 0 8 8).eval (Env.ofMachine st.data [(F m, 72), (pM m, 232)] (fun _ => 0) 0) = pM m :=
    (load_eq rfl hF (by omega)).trans (h.slot rfl)
  have hm : Match (Env.ofMachine st.data [(F m, 72), (pM m, 232)] (fun _ => 0) 0) xS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.pt.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial
      ⟨hsl.trans (ptr_eval rfl).symm, trivial⟩
  ok_split wX_ok with sp0 mem0 pop0 sp1 mem1 pop1 rdi1 rg0 rg1
  have hz := cz_eval (Env.ofMachine st.data [(F m, 72), (pM m, 232)] (fun _ => 0) 0) 1 160
  rw [ld (m := m) rfl hem hes (by omega)] at hz
  have hL1 : blkM m = L75 m (len160 m) ++ bufB m.dmem (fa (pM m) 160) := by
    rw [tail0 m ht]; unfold L75; simp only [List.append_assoc]
  refine walk_then hp wX hwf (by walk_ret) h.pc hm ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hcd, hpc'⟩ => ?_, trivial⟩
  · have hc0 : capOf m.dmem (fa (pM m) 160) = 0 := by
      have := hcd.1; dsimp only at this; rw [hz] at this; exact of_decide_eq_true this
    exact exitRet hpre h.pt (by rw [hL1, buf_zero hc0, List.append_nil]) hwf hm' sp0 mem0 pop0 hpc'
  · have hc0 : capOf m.dmem (fa (pM m) 160) ≠ 0 := by
      have := hcd.1; dsimp only at this; rw [hz] at this; exact of_decide_eq_false this
    obtain ⟨d', pc⟩ := st'
    simp only at hpc'
    subst hpc'
    have hd : d'.dmem = st.data.dmem := hm'.dmem_eq hwf mem1
    have he' : Eff m d' (L75 m (len160 m)) (W m) K :=
      eff_walk c hL0 h.pt.eff (SameOutside.of_eq hd _) (fun p hp' => by rw [hd]; exact hp') hm'.df
    have hsp' : rspOf d' = rspOf m := (hm'.regs .rsp _ sp1).trans ((eval_ptr rfl 64).trans (F_ret m))
    have hrdi : reg d' .rdi = p160 m := (hm'.regs .rdi _ rdi1).trans h.regs.1
    have hL : blkM m = L75 m (len160 m) ++ [(p160 m, szOf m.dmem (p160 m))] := by rw [hL1, buf_ne hc0]; rfl
    obtain ⟨hl, hmp, -⟩ := own_later c hL he' (List.mem_singleton_self _)
    obtain ⟨h0, -, -, hn, hg, hwb, -⟩ := c.own _ (by rw [hL]; exact List.mem_append_right _ (List.mem_singleton_self _))
    dsimp only at h0 hn hg hwb
    have w0 := c.wNw; have wg := c.wG
    unfold NoWrap at w0 hn; unfold Apart at wg hwb
    have hwin : win d' = W m + BitVec.ofNat 64 128 := by
      apply BitVec.eq_of_toNat_eq
      unfold win
      rw [hsp', toNat_add_ofNat _ _ (by omega), BitVec.toNat_sub, BitVec.toNat_ofNat, hW]
      omega
    have hwn : (win d').toNat = (W m).toNat + 128 := by rw [hwin]; exact toNat_add_ofNat _ _ (by omega)
    have hwm := wmap c hL0 he'
    have hpreF : FreePre d' := by
      refine ⟨⟨by rw [hsp']; omega, ?_, ?_, ?_, hm'.df.trans (h.pt.eff.2.2.2.2.trans c.df)⟩,
        .inr ⟨szOf m.dmem (p160 m), ?_⟩⟩
      · rw [hwin]; exact hwm.shift (by omega)
      · unfold NoWrap; omega
      · unfold Apart; omega
      · unfold Owned; rw [hrdi]
        exact ⟨hl, hmp, by unfold NoWrap; omega, hg, by unfold Apart; omega⟩
    refine Eventually.mono (hfree d' hpreF) fun st3 ⟨hpc3, hsp3, hq⟩ => ?_
    have hl' : live d'.dmem (reg d' .rdi) = some (szOf m.dmem (p160 m)) := by rw [hrdi]; exact hl
    have h0' : reg d' .rdi ≠ 0 := by rw [hrdi]; exact h0
    have hef := Eff.ofFree hq hl' h0'
    rw [hwin, hrdi] at hef
    have hcs := (hq.2 _ hl' h0').2.2.2.2.1
    have hsv := exit_saved hm' (r := 0) rfl hF pop1 (fun p hp' => ⟨by have := saves_off p hp'; omega,
      h.pt.com.sv p hp'⟩) fun q hq hn => absurd (exit_cs6 hq) hn
    refine ⟨?_, by rw [hsp3, hsp'], ?_, fun r hr => (hcs r hr).trans (hsv r hr)⟩
    · have k2 : ∀ i < 8, d'.dmem.get? (rspOf m + BitVec.ofNat 64 i) = m.dmem.get? (rspOf m + BitVec.ofNat 64 i) :=
        fun i hi => by rw [hd]; exact h.pt.com.ret i hi
      rw [hpc3]; unfold retOf; rw [hsp', loadInt_congr k2]
    · show Eff m st3.data (blkM m) (W m) K
      rw [hL]
      exact eff_app c (bs := [_]) (r := []) (by rw [hL]; rfl) he' hef fun q hq => by revert hq; range_omega

end

end

end X86.Pilot.DropPgm
