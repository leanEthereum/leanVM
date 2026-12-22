module

public import ProverAsm.Commit.X64.StandardScale

/-!
# `standard`'s scaling loop

- `frob_along`, `invPre_call`: `F64::inv`'s precondition at its call from the frame;
- `b41_ok`: the scaling's set-up, to row `0`;
- `sch_ok`: a row's bounds check, `F64::inv` on its first, the product's constants (`b42` to `b44`);
- `sci_ok`: one word times the inverse (`b45`); after the row's last, `b46`: the next row or the tables;
- `scale_ok`: from the rows written (`AtB41`) to the tables' `malloc` (`AtB47`).
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Commit.X64 ProverAsm.FieldE
open ProverX64V3Clmul.Field.Inv


public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {dim : Nat} {m0 : MachineData}

/-- **`FROBENIUS` along the run**: no write of the run reaches it. -/
theorem frob_along (c : Env0 rt S σ0 dim m0) (hf : FrobEntry σ0 S m0) {d : DataMem} (ht : Traj rt S σ0 m0 σ d) :
    FrobeniusAt d (addrOf frobLabel) := by
  obtain ⟨hF, ⟨hM, hW, hA⟩, hown, hout⟩ := hf
  have hr := c.rsp
  have hS := c.hS
  have hoN : NoWrap (reg m0 .rdi) nttBytes := c.entry.out.1.1
  have hsN : NoWrap (stackOf m0 S) (S + 8) := by
    unfold NoWrap stackOf; rw [toNat_sub_of_le hr.1]; omega
  have hkeep : ∀ i < 6144, d.get? (addrOf frobLabel + BitVec.ofNat 64 i) =
      m0.dmem.get? (addrOf frobLabel + BitVec.ofNat 64 i) := fun i hi => ht.same _ fun hal => by
    rcases hal with h | h | h | h
    · exact hown i hi h
    · refine Apart.not_inRange hA hW hsN hi ?_
      unfold scratch InRange at h
      unfold InRange stackOf
      omega
    · exact Apart.not_inRange (Or.symm hout) hW hoN hi h
    · have := hM i hi
      simp_all
  intro j hj i hi t ht'
  simp only [List.length_map, List.length_range] at ht'
  have := hF j hj i hi t (by simpa using ht')
  rw [addr_add, addr_add] at this ⊢
  rw [hkeep _ (by omega)]
  exact this

/-- A region apart from the entry's stack is apart from `F64::inv`'s at a call from the frame. -/
theorem apart_below (c : Env0 rt S σ0 dim m0) {d : MachineData} (hrsp : rspOf d = frameLo m0)
    (hSi : 6648 + invStack ≤ S) {a : BitVec 64} {n : Nat} (hA : Apart a n (stackOf m0 S) (S + 8)) :
    Apart (stackBelow d invStack) (invStack + 8) a n := by
  have hr := c.rsp
  have hlo := c.frameLo_toNat
  unfold Apart stackOf at hA
  unfold Apart stackBelow
  have hi : invStack = 184 := rfl
  rw [hrsp, toNat_sub_of_le (by rw [hlo]; omega), hlo]
  rw [toNat_sub_of_le hr.1] at hA
  omega

omit [Kraken.Labels] in
theorem spill_mem : (".LCPI747_0", nibbleReduceBytes) ∈ standardTables := by decide

/-- **`F64::inv`'s precondition** at its call from the frame. -/
theorem invPre_call (c : Env0 rt S σ0 dim m0) (hf : FrobEntry σ0 S m0) {d : MachineData}
    (ht : Traj rt S σ0 m0 σ d.dmem) (hrsp : rspOf d = frameLo m0) (hSi : 6648 + invStack ≤ S) : InvPre d := by
  have hlo := c.frameLo_toNat
  have hr := c.rsp
  have ha := c.align
  have hS := c.hS
  have hi : invStack = 184 := rfl
  obtain ⟨-, ⟨-, -, hAs⟩, -⟩ := c.pre.2.2.1 _ spill_mem
  obtain ⟨hB, -, hWs, -, hal, -⟩ := c.table ht spill_mem
  exact ⟨(rtPre_call ht c.entry (S' := invStack) (c := 6640) (by omega) (by omega) hrsp).1,
    by rw [hrsp, hlo]; omega, frob_along c hf ht, hf.2.1.2.1, apart_below c hrsp hSi hf.2.1.2.2, hB,
    by rw [show tableAlign ".LCPI747_0" = 16 by decide] at hal; exact hal, hWs, apart_below c hrsp hSi hAs⟩

/-- Lanes `0` and `1` the literals, the others the register's. -/
theorem vecOk_lanes2 {env : Env} {r : RegMm} {x : BitVec 512} {a b : Nat} (hx : env.zmms r = x)
    (h0 : lane64 x 0 = BitVec.ofNat 64 a) (h1 : lane64 x 1 = BitVec.ofNat 64 b) : VecOk env (lanes2 r a b) x := by
  intro j hj
  have hj : j < 8 := by have : 64 * j < 512 := hj; omega
  match j, hj with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | j + 2, hj =>
    have e : vlaneAt (lanes2 r a b) (j + 2) = Sym.vreg r (j + 2) := by
      simp [lanes2, vlaneAt, mkLanes, List.getD_eq_getElem?_getD, show j + 2 < 8 from hj]
    rw [e]
    show _ = lane64 (env.zmms r) (j + 2)
    rw [hx]

/-- **`RowsSt` across writes to a window of the vector.** -/
theorem RowsSt.window (c : Env0 rt S σ0 dim m0) {B P : BitVec 64} {d d' : MachineData}
    (h : RowsSt rt S σ0 dim m0 σ B P d) {o n : Nat} (hn : o + n ≤ 8 * nOf dim)
    (hs : SameOutside d.dmem d'.dmem (InRange (P + BitVec.ofNat 64 o) n)) (hk : Kept d.dmem d'.dmem)
    (hrsp : rspOf d' = fbase m0) (hdf : d'.df = d.df) : RowsSt rt S σ0 dim m0 σ B P d' where
  rsp := hrsp
  traj := traj_write h.traj c.entry hs hk fun p hp => .inr (.inr (window_bytes h.blkP hn hp))
  hdim := W_keep_window h.blkP hn (by simpa using h.hdim) hs (by simpa using c.frame_word (o := 0) (by omega))
  pushed := ⟨W_keep_window h.blkP hn h.pushed.rbx hs (c.frame_word (by omega)),
    W_keep_window h.blkP hn h.pushed.r12 hs (c.frame_word (by omega)),
    W_keep_window h.blkP hn h.pushed.r13 hs (c.frame_word (by omega)),
    W_keep_window h.blkP hn h.pushed.r14 hs (c.frame_word (by omega)),
    W_keep_window h.blkP hn h.pushed.r15 hs (c.frame_word (by omega)),
    W_keep_window h.blkP hn h.pushed.rbp hs (c.frame_word (by omega))⟩
  df := hdf.trans h.df
  blkB := h.blkB
  blkP := h.blkP
  live := h.live

/-- Frame words kept by writes to a window of a block. -/
theorem Slots.keep_window (c : Env0 rt S σ0 dim m0) {P : BitVec 64} {N : Nat} (hb : Blk σ0 m0 σ P N)
    {d d' : DataMem} {o n : Nat} (hn : o + n ≤ N) (hs : SameOutside d d' (InRange (P + BitVec.ofNat 64 o) n))
    {os : List Nat} {xs : List (BitVec 64)} (hos : ∀ o ∈ os, o + 8 ≤ 6640) (h : Slots d m0 os xs) :
    Slots d' m0 os xs := fun p hp =>
  W_keep_window hb hn (h p hp) hs (c.frame_word (hos _ (List.of_mem_zip hp).1))

end

end

/-! ## The blocks -/

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {dim : Nat} {m0 : MachineData} {σ : RtState}
  {B P : BitVec 64}

/-- **The scaling's set-up** (`b41`): `27` at `32(%rsp)`, row `0`. -/
theorem b41_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {st : MachineState}
    (h : AtB41 k rt S σ0 dim m0 σ B P st) : Eventually (step1 Host.exe) (ScHead k rt S σ0 dim m0 σ B P 0) st := by
  have hl := c.dim_le
  have hn := nOf_ge dim (by omega) hl.1
  have hwf := frame_wf c h.traj
  have hnw : (frameLo m0).toNat + 6648 ≤ 2 ^ 64 := (c.frame_ok h.traj).2
  have hm : Match (frameEnv m0 st.data) sclFS st.data :=
    match_ofMachine (m := st.data) (regions := [(frameLo m0, 6648)]) (sregions := [6648])
      (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [alignFactAt 0 40 16]) (aliases := [])
      ⟨rfl, trivial⟩ ⟨h.rsp.trans (by rw [fbase_eq]; rfl), trivial⟩ trivial
      ⟨frame_alignAt c rfl (by decide) (by decide), trivial⟩ trivial
  refine exec_at (b41_in_code.trans hp.1 (by simp [b41])) c41.run hwf (fun _ h => by rw [c41_exit] at h; cases h)
    h.pc hm fun s hm' hpc => ?_
  obtain ⟨hbx, hdx, hsp, hk, hmem⟩ := c41_out
  have hrsp : rspOf s.data = fbase m0 := (hm'.regs .rsp _ hsp).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
  obtain ⟨hst, hrows⟩ := h.toRowsSt.frame_step c hm' hrsp (by rw [hmem]; decide) (i := dim) (j := 0)
    (by rw [aOf_self dim (by omega)]; omega) h.rows
  rw [c41_exit] at hpc
  refine .done _ { hst with
    pc := by simp only [PcOk] at hpc; rw [hpc, Nat.add_assoc, b41_next]
    sl := fun p hp' => by
      simp only [sclOffs, sclVals, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
        or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact W_frame_block hm' hwf.toWFRo rfl hnw (o := 8) (by omega) (by rw [hmem]; decide) h.slotB
      · exact W_frame_write hm' (o := 32) (by omega) (v := .lit 27) (by rw [hmem]; decide) rfl
      · exact W_frame_write hm' (o := 40) (by omega) (v := .lit 0) (by rw [hmem]; decide) rfl
      · exact W_frame_block hm' hwf.toWFRo rfl hnw (o := 200) (by omega) (by rw [hmem]; decide) h.s200
      · exact W_frame_block hm' hwf.toWFRo rfl hnw (o := 440) (by omega) (by rw [hmem]; decide) h.s440
      · exact W_frame_block hm' hwf.toWFRo rfl hnw (o := 448) (by omega) (by rw [hmem]; decide) h.s448
      · exact W_frame_block hm' hwf.toWFRo rfl hnw (o := 456) (by omega) (by rw [hmem]; decide) h.s456
    sc := Scaled.of_rows hrows
    lt := by omega
    rbx := hm'.regs .rbx _ hbx
    rdx := (hm'.regs .rdx _ hdx).trans (frame_load (o := 0) (by simpa using h.hdim))
    rcx := ((hm'.regs .rcx _ (hk .rcx (by simp))).trans h.rcx).trans (by
      rw [show 8 * aOf dim 0 = 0 from rfl, BitVec.add_zero])
    r12 := ((hm'.regs .r12 _ (hk .r12 (by simp))).trans h.r12).trans (by rw [Nat.sub_zero])
    r13 := ((hm'.regs .r13 _ (hk .r13 (by simp))).trans h.r13).trans (by
      rw [show aOf dim 0 = 0 from rfl, Nat.sub_zero]) }

/-- **One word times the inverse** (`b45`); after the row's last, `b46`: the next row, or the tables. -/
theorem sci_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {i t : Nat} {st : MachineState}
    (h : ScIn k rt S σ0 dim m0 σ B P i t st) :
    Eventually (step1 Host.exe) (fun s => ScIn k rt S σ0 dim m0 σ B P i (t + 1) s ∨
      ScHead k rt S σ0 dim m0 σ B P (i + 1) s ∨ AtB47 k rt S σ0 dim m0 σ B P s) st := by
  have hl := c.dim_le
  have hn := nOf_ge dim (by omega) hl.1
  have hlt := h.lt
  have htl := h.tlt
  have h1 := aOf_succ dim i
  have h3 := aOf_mono dim (show i + 1 ≤ dim by omega)
  rw [aOf_self dim (by omega)] at h3
  have hP := h.blkP
  have hPw := hP.nowrap
  unfold NoWrap at hPw
  set x := P + BitVec.ofNat 64 (8 * (aOf dim i + t)) with hx
  have hwf := window_wf hP h.traj (o := 8 * (aOf dim i + t)) (n := 8) (by omega)
  have hm0 : Match (Env.ofMachine st.data [(x, 8)]) (init [8] [] [] [] [(x45, 0, 0)]) st.data :=
    match_ofMachine (sregions := [8]) (known := []) (labels := []) (bounds := []) (aliases := [(x45, 0, 0)])
      ⟨rfl, trivial⟩ trivial trivial trivial ⟨by
        show BinOp.apply .add .W64 (reg st.data .rdx) (reg st.data .rax) = x + BitVec.ofInt 64 0
        rw [ap_add, h.rdx, h.rax, addr_add, ← Nat.mul_add, show BitVec.ofInt 64 0 = 0#64 from rfl,
          BitVec.add_zero], trivial⟩
  have hm : Match (Env.ofMachine st.data [(x, 8)]) scaleS st.data :=
    ((hm0.withVReg .mm0 (vecOk_vin' rfl)).withVReg .mm4 (vecOk_lanes2 rfl h.mm4.1 h.mm4.2)).withVReg .mm5
      (vecOk_lanes2 rfl h.mm5.1 h.mm5.2)
  refine exec_at (b45_in_code.trans hp.1 (by simp [b45])) c45.run hwf (fun _ h => by rw [c45_exit] at h; cases h)
    h.pc hm fun s hm' hpc => ?_
  obtain ⟨hax, hk, hmem⟩ := c45_out
  obtain ⟨hv0, hv4, hv5⟩ := c45_vregs
  have hreg : ∀ r ∈ [Reg64.rbx, .rcx, .rdx, .rsp, .r12, .r13], reg s.data r = reg st.data r :=
    fun r hr => hm'.regs r _ (hk r hr)
  have hrsp : rspOf s.data = fbase m0 := (hreg .rsp (by simp)).trans h.rsp
  have hs := same_window hm' hwf.toWFRo rfl (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega)
    (by rw [hmem]; decide)
  have hst := h.toRowsSt.window c (o := 8 * (aOf dim i + t)) (n := 8) (by omega) hs (hm'.kept_ro hwf.toWFRo) hrsp
    hm'.df
  have hsl := Slots.keep_window c hP (o := 8 * (aOf dim i + t)) (n := 8) (by omega) hs (fun o ho => by
    simp only [sclOffs, List.mem_cons, List.not_mem_nil, or_false] at ho; omega) h.sl
  have hword : W s.data.dmem x ((evW dim i).getD t 0) := by
    have := W_of_findWrite hm' (r := 0) (n := 8) (b := x) rfl (off := 0) (by omega)
      (v := mulT (.load 0 0 8) (.vreg .mm0 0)) (by rw [hmem]; decide)
    rw [eval_mulT, show (Sym.load 0 0 8).eval (Env.ofMachine st.data [(x, 8)]) = (rawW dim i).getD t 0 from
        load_word rfl (h.sc.raw hlt (Nat.le_refl t) htl),
      show (Sym.vreg .mm0 0).eval (Env.ofMachine st.data [(x, 8)]) = _ from h.mm0, ← evW_getD htl,
      BitVec.add_zero] at this
    exact this
  have hsc : Scaled s.data.dmem P dim i (t + 1) := h.sc.write hlt htl (fun j u hj hu hne y hy =>
    W_keep hy hs fun q hq hin => by
      have := aOf_lt (show dim < 64 by omega) hj hu
      exact Apart.not_inRange (hP.apart_words (o := 8 * (aOf dim j + u)) (n := 8) (o' := 8 * (aOf dim i + t))
        (n' := 8) (by omega) (by omega) (Nat.succ_pos _) (Nat.succ_pos _) (by omega))
        (by unfold NoWrap; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega)
        (by unfold NoWrap; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega) hq hin) hword
  have hmm4 := lane_lit hm' hv4 (j := 0) (by decide)
  have hmm4' := lane_lit hm' hv4 (j := 1) (by decide)
  have hmm5 := lane_lit hm' hv5 (j := 0) (by decide)
  have hmm5' := lane_lit hm' hv5 (j := 1) (by decide)
  rw [c45_exit] at hpc
  simp only [PcOk] at hpc
  rw [show (SBool.not (.cmp .eq .W64 (.reg .r12) (.bin .add .W64 (.lit 8) (.reg .rax)))).eval
      (Env.ofMachine st.data [(x, 8)]) = !decide (8 * (dim - i) = 8 + 8 * t) by
    show (!CmpOp.apply .eq .W64 (reg st.data .r12) (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (reg st.data .rax))) = _
    rw [h.r12, ap_add, h.rax, add_ofNat, eq_ofNat (by omega) (by omega)]] at hpc
  by_cases hend : t + 1 = dim - i
  · simp only [show 8 * (dim - i) = 8 + 8 * t by omega, decide_true, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] at hpc
    -- `b46`: the next row, or the tables.
    have hwf2 := frame_wf c hst.traj
    refine exec_at (b46_in_code.trans hp.1 (by simp [b46])) c46.run hwf2 (fun _ h => by rw [c46_exit] at h; cases h)
      (by rw [hpc, Nat.add_assoc, b45_next]) (frame_match hrsp) fun s2 hm2 hpc2 => ?_
    obtain ⟨hdx2, hsp2, h12, hk2, hmem2⟩ := c46_out
    have hd2 : s2.data.dmem = s.data.dmem := hm2.dmem_eq hwf2 hmem2
    have hrsp2 : rspOf s2.data = fbase m0 := (hm2.regs .rsp _ hsp2).trans (by
      show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
    have hst2 := hst.same hd2 hrsp2 hm2.df
    have hdim : (frameEnv m0 s.data).load 0 8 8 = BitVec.ofNat 64 dim := frame_load (o := 0) (by simpa using hst.hdim)
    have hbx : reg s.data .rbx = BitVec.ofNat 64 (i + 1) := (hreg .rbx (by simp)).trans h.rbx
    have hnext : Scaled s.data.dmem P dim (i + 1) 0 := (hend ▸ hsc : Scaled s.data.dmem P dim i (dim - i)).next
    rw [c46_exit] at hpc2
    simp only [PcOk] at hpc2
    rw [show (SBool.not (.cmp .eq .W64 (.reg .rbx) (.load 0 8 8))).eval (frameEnv m0 s.data) =
        !decide (i + 1 = dim) by
      show (!CmpOp.apply .eq .W64 (reg s.data .rbx) (Env.load _ 0 8 8)) = _
      rw [hbx, hdim, eq_ofNat (by omega) (by omega)]] at hpc2
    by_cases hlast : i + 1 = dim
    · simp only [hlast, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc2
      exact .done _ (.inr (.inr { hst2 with
        pc := by rw [hpc2, Nat.add_assoc, b46_next]
        sl := hd2 ▸ hsl
        sc := hd2 ▸ hlast ▸ hnext
        rdx := (hm2.regs .rdx _ hdx2).trans hdim }))
    · simp only [hlast, decide_false, Bool.not_false, ↓reduceIte] at hpc2
      exact .done _ (.inr (.inl { hst2 with
        pc := hpc2.trans (hp.label label_37_at)
        sl := hd2 ▸ hsl
        sc := hd2 ▸ hnext
        lt := by omega
        rbx := ((hm2.regs .rbx _ (hk2 .rbx (by simp))).trans hbx)
        rdx := (hm2.regs .rdx _ hdx2).trans hdim
        rcx := (hm2.regs .rcx _ (hk2 .rcx (by simp))).trans ((hreg .rcx (by simp)).trans h.rcx)
        r12 := (hm2.regs .r12 _ h12).trans (by
          show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (reg s.data .r12) = _
          rw [ap_add, (hreg .r12 (by simp)).trans h.r12, BitVec.add_comm,
            add_neg_ofNat (c := 8) (by norm_num) (by omega) (by omega)]
          exact congrArg (BitVec.ofNat 64) (by omega))
        r13 := (hm2.regs .r13 _ (hk2 .r13 (by simp))).trans ((hreg .r13 (by simp)).trans h.r13) }))
  · simp only [show ¬ 8 * (dim - i) = 8 + 8 * t by omega, decide_false, Bool.not_false, ↓reduceIte] at hpc
    exact .done _ (.inl { hst with
      pc := hpc.trans (hp.label label_40_at)
      sl := hsl
      sc := hsc
      lt := hlt
      tlt := by omega
      rax := (hm'.regs .rax _ hax).trans (by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (reg st.data .rax) = _
        rw [ap_add, h.rax, add_ofNat]
        exact congrArg (BitVec.ofNat 64) (by omega))
      rbx := (hreg .rbx (by simp)).trans h.rbx
      rcx := (hreg .rcx (by simp)).trans h.rcx
      rdx := (hreg .rdx (by simp)).trans h.rdx
      r12 := (hreg .r12 (by simp)).trans h.r12
      r13 := (hreg .r13 (by simp)).trans h.r13
      mm0 := (lane_kept hm' hv0 (by decide)).trans h.mm0
      mm4 := ⟨hmm4, hmm4'⟩
      mm5 := ⟨hmm5, hmm5'⟩ })

/-- A frame word is none of `F64::inv`'s stack at its call from the frame. -/
theorem not_below (c : Env0 rt S σ0 dim m0) {d : MachineData} (hrsp : rspOf d = frameLo m0)
    (hSi : 6648 + invStack ≤ S) {o : Nat} (ho : o + 8 ≤ 6640) :
    ∀ j < 8, ¬ InRange (stackBelow d invStack) invStack (fbase m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  intro j hj hin
  have hr := c.rsp
  have hlo := c.frameLo_toNat
  have hi : invStack = 184 := rfl
  unfold stackBelow at hin
  rw [addr_add, ← frame_addr, hrsp, inRange_iff (by rw [toNat_sub_of_le (by omega), hlo]; omega),
    toNat_sub_of_le (by omega), hlo, Sym.toNat_add_ofNat _ _ (by omega), hlo] at hin
  omega

/-- **A row's head** (`b42` to `b44`): the bounds check, `F64::inv` on the row's first, the product's constants. -/
theorem sch_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) (hinv : Spec (Kraken.label! invLabel) InvPre InvPost) (hf : FrobEntry σ0 S m0)
    (hSi : 6648 + invStack ≤ S) {i : Nat} {st : MachineState} (h : ScHead k rt S σ0 dim m0 σ B P i st) :
    Eventually (step1 Host.exe) (ScIn k rt S σ0 dim m0 σ B P i 0) st := by
  have hl := c.dim_le
  have hn := nOf_ge dim (by omega) hl.1
  have hlt := h.lt
  have h1 := aOf_succ dim i
  have h3 := aOf_mono dim (show i + 1 ≤ dim by omega)
  rw [aOf_self dim (by omega)] at h3
  have hr := c.rsp
  have hS := c.hS
  have hlo := c.frameLo_toNat
  have hP := h.blkP
  have hPw := hP.nowrap
  unfold NoWrap at hPw
  have hnw : (frameLo m0).toNat + 6648 ≤ 2 ^ 64 := (c.frame_ok h.traj).2
  have hwf := frame_wf c h.traj
  -- `b42`: the row's length is at most what is left of the vector.
  refine exec_at (b42_in_code.trans hp.1 (by simp [b42])) c42.run hwf (fun _ h => by rw [c42_exit] at h; cases h)
    h.pc (frame_match h.rsp) fun s1 hm1 hpc1 => ?_
  obtain ⟨h13, hsp1, hk1, hmem1⟩ := c42_out
  have hd1 : s1.data.dmem = st.data.dmem := hm1.dmem_eq hwf hmem1
  have hreg1 : ∀ r ∈ [Reg64.rbx, .rcx, .rdx, .r12], reg s1.data r = reg st.data r := fun r hr => hm1.regs r _ (hk1 r hr)
  have hrsp1 : rspOf s1.data = fbase m0 := (hm1.regs .rsp _ hsp1).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
  rw [c42_exit] at hpc1
  simp only [PcOk] at hpc1
  rw [show (SBool.cmp .ult .W64 (.reg .r13) (.bin .sub .W64 (.reg .rdx) (.reg .rbx))).eval (frameEnv m0 st.data) =
      false by
    show CmpOp.apply .ult .W64 (reg st.data .r13) (BinOp.apply .sub .W64 (reg st.data .rdx) (reg st.data .rbx)) = false
    rw [h.r13, ap_sub, h.rdx, h.rbx, sub_ofNat (by omega) (by omega), ult_ofNat (by omega) (by omega),
      decide_eq_false (by omega)]] at hpc1
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc1
  have ht1 : Traj rt S σ0 m0 σ s1.data.dmem := hd1 ▸ h.traj
  -- `b43`: the row's first, the call.
  set ret := (Host.addrOf (k + b43Offset + b43.length)).toBitVec
  set E := Env.ofMachine s1.data [(frameLo m0, 6648), (P + BitVec.ofNat 64 (8 * (aOf dim i + 0)), 8)] (fun _ => 0) ret
  have hw1 := hP.wrOk (hP.mapped ht1) (o := 8 * (aOf dim i + 0)) (n := 8) (by omega) (Nat.succ_pos _)
  have hwf2 : E.WF := Env.wf_of ⟨c.frame_ok ht1, ⟨hw1.1, hw1.2.1⟩, trivial⟩
    (List.Pairwise.cons (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      exact hP.apart_frame c (by omega) (Nat.succ_pos _)) (List.pairwise_singleton _ _))
  have hm2 : Match E firstS s1.data :=
    match_ofMachine (ret := ret) (sregions := [6648, 8]) (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
      (aliases := [(.reg .rcx, 1, 0)]) ⟨rfl, rfl, trivial⟩ ⟨hrsp1.trans (by rw [fbase_eq]; rfl), trivial⟩ trivial
      trivial ⟨by
        show reg s1.data .rcx = P + BitVec.ofNat 64 (8 * (aOf dim i + 0)) + BitVec.ofInt 64 0
        rw [(hreg1 .rcx (by simp)).trans h.rcx, Nat.add_zero, show BitVec.ofInt 64 0 = 0#64 from rfl,
          BitVec.add_zero], trivial⟩
  refine exec_at (b43_in_code.trans hp.1 (by simp [b43])) c43.run hwf2 (fun _ _ => rfl)
    (by rw [hpc1, Nat.add_assoc, b42_next]) hm2 fun s2 hm2' hpc2 => ?_
  obtain ⟨hdi, hsp2, h14, hk2, hmem2⟩ := c43_out
  have hrsp2 : rspOf s2.data = frameLo m0 := (hm2'.regs .rsp _ hsp2).trans (by
    show frameLo m0 + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  have hsame2 := same_of_writes hm2' hwf2.toWFRo (L := 6640) rfl (by omega) (by rw [hmem2]; decide)
  have ht2 : Traj rt S σ0 m0 σ s2.data.dmem :=
    traj_write ht1 c.entry hsame2 (hm2'.kept hwf2) fun p hp => .inl (by
      unfold frameLo at hp
      exact inRange_sub_mono (by omega) (by omega) (by omega) hp)
  have hdi2 : reg s2.data .rdi = (rawW dim i).getD 0 0 :=
    (hm2'.regs .rdi _ hdi).trans (load_word rfl (by
      have := h.sc.raw hlt (Nat.zero_le 0) (show 0 < dim - i by omega)
      rw [← hd1] at this
      exact this))
  have hpre := invPre_call c hf ht2 hrsp2 hSi
  have hdf2 : s2.data.df = st.data.df := hm2'.df.trans hm1.df
  rw [c43_exit] at hpc2
  refine call_then hpc2 hinv hpre fun s3 hpc3 hrsp3 ⟨hax3, hs3, hsv3, hdf3⟩ => ?_
  have hrsp3' : rspOf s3.data = fbase m0 := by rw [hrsp3, hrsp2, fbase_eq]
  have ht3 : Traj rt S σ0 m0 σ s3.data.dmem :=
    traj_write ht2 c.entry hs3 hsv3.2 fun p hp => .inl (scratch_sub (S' := invStack) (c := 6640) (by omega)
      (by omega) hrsp2 hr.1 hp)
  -- Words kept from `st` to `s3`.
  have kf : ∀ o, o + 8 ≤ 6640 → ∀ x, W st.data.dmem (fbase m0 + BitVec.ofNat 64 o) x →
      W s3.data.dmem (fbase m0 + BitVec.ofNat 64 o) x := fun o ho x hx =>
    W_keep (W_frame_block hm2' hwf2.toWFRo rfl hnw ho (fun w hw => by
      rw [hmem2] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      exact ⟨rfl, .inl (by simp)⟩) (show W s1.data.dmem _ _ by rw [hd1]; exact hx)) hs3 (not_below c hrsp2 hSi ho)
  have kh : ∀ n < nOf dim, ∀ x, W st.data.dmem (P + BitVec.ofNat 64 (8 * n)) x →
      W s3.data.dmem (P + BitVec.ofNat 64 (8 * n)) x := fun n hn' x hx =>
    W_keep (W_keep (show W s1.data.dmem _ _ by rw [hd1]; exact hx) hsame2 fun j hj hin => hP.word_not_frame c (o := 8 * n) (by omega) j hj (by
        unfold InRange at hin ⊢; omega)) hs3
      fun j hj hin => fresh_not_scratch c hrsp2 hSi (by rw [addr_add]; exact hP.fresh _ (by omega)) hin
  have hst3 : RowsSt rt S σ0 dim m0 σ B P s3.data :=
    { rsp := hrsp3'
      traj := ht3
      hdim := by simpa using kf 0 (by omega) _ (by simpa using h.hdim)
      pushed := Pushed.keep h.pushed fun o _ h2 x hx => kf o h2 x hx
      df := hdf3.trans (hdf2.trans h.df)
      blkB := h.blkB
      blkP := hP
      live := h.live }
  have hsl3 : Slots s3.data.dmem m0 sclOffs (sclVals dim B P (reg m0 .rdi)) := fun p hp' =>
    kf p.1 (by
      have := (List.of_mem_zip hp').1
      simp only [sclOffs, List.mem_cons, List.not_mem_nil, or_false] at this
      omega) _ (h.sl p hp')
  have hsv : ∀ r, calleeSaved r = true → reg s3.data r = reg s2.data r := hsv3.1
  -- `b44`: the inverse in XMM0, `27` and the lookup.
  have hal : (Kraken.label! ".LCPI615_15").toBitVec.toNat % 16 = 0 := by
    have := (c.table ht3 lut_mem).2.2.2.2.1
    simpa only [lut_align] using this
  have hwf4 : (roEnv s3.data [(frameLo m0, 6648)] lutTables).WFRo :=
    roEnv_wf c ht3 (fun _ ht => List.mem_of_mem_drop (List.mem_of_mem_take ht)) (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      exact c.frame_wrOk ht3) (List.pairwise_singleton _ _)
  have hm40 : Match (roEnv s3.data [(frameLo m0, 6648)] lutTables)
      (initRo [1] [6648, 16] [(.rsp, .ptr 0 8)] [(".LCPI615_15", 1)] [alignFactAt 0 40 16, alignFact 1 16])
      s3.data :=
    match_ofMachine_ro (m := s3.data) (regions := [(frameLo m0, 6648)] ++ tableRegions lutTables)
      (vars := fun _ => 0) (ret := 0) (ro := [1]) (sregions := [6648, 16]) (known := [(.rsp, .ptr 0 8)])
      (labels := [(".LCPI615_15", 1)]) (bounds := [alignFactAt 0 40 16, alignFact 1 16]) (aliases := [])
      (regionsOk_tables (ws := [6648]) rfl (by decide +kernel))
      ⟨hrsp3'.trans (by rw [fbase_eq]; rfl), trivial⟩ ⟨rfl, trivial⟩
      ⟨frame_alignAt c rfl (by decide) (by decide), align16_bound hal, trivial⟩ trivial
  have hm4 : Match (roEnv s3.data [(frameLo m0, 6648)] lutTables) lutS s3.data :=
    match_kw (r := 1) (ws := [lutLo, lutHi])
      ((hm40.withKnownBytes (r := 0) (off := 40) (n := 8) (v := .lit 27)
        (frame_bytes (o := 32) (hsl3.get (x := BitVec.ofNat 64 27) (by simp [sclOffs, sclVals])))).withKnownBytes
        (r := 0) (off := 48) (n := 8) (v := .lit 0) (frame_bytes (o := 40) (hsl3.get (x := 0#64)
          (by simp [sclOffs, sclVals]))))
      rfl (c.table ht3 lut_mem).1 (by decide +kernel)
  refine exec_at_ro (b44_in_code.trans hp.1 (by simp [b44])) c44.run hwf4 (fun _ h => by rw [c44_exit] at h; cases h)
    (by rw [hpc3, Nat.add_assoc, b43_next]) hm4 fun s4 hm4' hpc4 => ?_
  obtain ⟨hax, hbx, hcx, hdx, hsp4, hk4, hmem4⟩ := c44_out
  obtain ⟨hv0, hv4, hv5⟩ := c44_vregs
  have hd4 : s4.data.dmem = s3.data.dmem := hm4'.dmem_eq_ro hwf4 hmem4
  have hrsp4 : rspOf s4.data = fbase m0 := (hm4'.regs .rsp _ hsp4).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
  have hr14 : reg s3.data .r14 = P + BitVec.ofNat 64 (8 * aOf dim i) :=
    (hsv .r14 rfl).trans ((hm2'.regs .r14 _ h14).trans ((hreg1 .rcx (by simp)).trans h.rcx))
  have hr12 : reg s3.data .r12 = BitVec.ofNat 64 (8 * (dim - i)) :=
    (hsv .r12 rfl).trans ((hm2'.regs .r12 _ (hk2 .r12 (by simp))).trans ((hreg1 .r12 (by simp)).trans h.r12))
  rw [c44_exit] at hpc4
  exact .done _ { hst3.same hd4 hrsp4 hm4'.df with
    pc := by simp only [PcOk] at hpc4; rw [hpc4, Nat.add_assoc, b44_next]
    sl := hd4 ▸ hsl3
    sc := hd4 ▸ (h.sc.keep (by omega) kh)
    lt := hlt
    tlt := by omega
    rax := hm4'.regs .rax _ hax
    rbx := (hm4'.regs .rbx _ hbx).trans (by
      show BinOp.apply .add .W64 (reg s3.data .rbx) (BitVec.ofNat 64 1) = _
      rw [ap_add, (hsv .rbx rfl).trans ((hm2'.regs .rbx _ (hk2 .rbx (by simp))).trans
        ((hreg1 .rbx (by simp)).trans h.rbx)), add_ofNat])
    rcx := (hm4'.regs .rcx _ hcx).trans (by
      show BinOp.apply .add .W64 (reg s3.data .r14) (reg s3.data .r12) = _
      rw [ap_add, hr14, hr12, addr_add, h1]
      exact congrArg (P + BitVec.ofNat 64 ·) (by omega))
    rdx := (hm4'.regs .rdx _ hdx).trans hr14
    r12 := (hm4'.regs .r12 _ (hk4 .r12 (by simp))).trans hr12
    r13 := (hm4'.regs .r13 _ (hk4 .r13 (by simp))).trans ((hsv .r13 rfl).trans ((hm2'.regs .r13 _
      (hk2 .r13 (by simp))).trans ((hm1.regs .r13 _ h13).trans (by
        show BinOp.apply .sub .W64 (reg st.data .r13) (BinOp.apply .sub .W64 (reg st.data .rdx) (reg st.data .rbx)) = _
        rw [h.r13, ap_sub, ap_sub, h.rdx, h.rbx, sub_ofNat (by omega) (by omega), sub_ofNat (by omega) (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)))))
    mm0 := (lane_lit hm4' hv0 (j := 0) (by decide)).trans (hax3.trans (by rw [hdi2]))
    mm4 := ⟨lane_lit hm4' hv4 (j := 0) (by decide), lane_lit hm4' hv4 (j := 1) (by decide)⟩
    mm5 := ⟨lane_lit hm4' hv5 (j := 0) (by decide), lane_lit hm4' hv5 (j := 1) (by decide)⟩ }

/-- **The scaling** from the rows written to the tables' `malloc`. -/
theorem scale_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) (hinv : Spec (Kraken.label! invLabel) InvPre InvPost)
    (hf : FrobEntry σ0 S m0) (hSi : 6648 + invStack ≤ S) {st : MachineState} (h : AtB41 k rt S σ0 dim m0 σ B P st) :
    Eventually (step1 Host.exe) (AtB47 k rt S σ0 dim m0 σ B P) st := by
  have hl := c.dim_le
  refine (b41_ok hp c h).bind fun s hs => (sch_ok hp c hinv hf hSi hs).bind fun s hs => ?_
  refine Sym.loop (fun n s => ∃ i t, n = nOf dim - (aOf dim i + t) ∧ ScIn k rt S σ0 dim m0 σ B P i t s)
    (fun n s ⟨i, t, hn, hI⟩ => ?_) ⟨0, 0, rfl, hs⟩
  have hlt := hI.lt
  have htl := hI.tlt
  have h1 := aOf_succ dim i
  have hb := aOf_lt (show dim < 64 by omega) hlt htl
  refine (sci_ok hp c hI).bind fun s hs => ?_
  rcases hs with hs | hs | hs
  · exact .done _ (.inr ⟨_, by omega, i, t + 1, rfl, hs⟩)
  · exact (sch_ok hp c hinv hf hSi hs).mono fun s hs' =>
      .inr ⟨_, by have := aOf_lt (show dim < 64 by omega) hs'.lt hs'.tlt; omega, i + 1, 0, rfl, hs'⟩
  · exact .done _ (.inl hs)

end

end

end ProverAsm.Commit.X64.Standard
