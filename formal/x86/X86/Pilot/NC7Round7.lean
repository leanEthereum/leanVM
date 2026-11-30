module

public import X86.Pilot.NC7Round2
public import X86.Pilot.NC7Leaves

/-!
# `New_call_7`: χ (446 to 484)

`q446` (lane `l`'s head: `along(64 l, 1)` and `along(64 l, 2)` by two calls, the neighbours' rows of `u`), `q469`
(the word turn: the state's word `512 l + j` is `chi` of `u`), `q477` (the lane's end: the next lane, or 484 with
R10 the round, `I484`), joined by `qj` and `ql`.
-/

namespace X86.Pilot.NC7Round7

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3
  X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps12
  X86.Pilot.NC7Steps19 X86.Pilot.NC7Steps23 X86.Pilot.NC7Leaves X86.Pilot.NC7Round1 X86.Pilot.NC7Round2

@[expose] public section

variable [Host] [AllocModel]

/-- `along`'s symbol. -/
def alongL : Label := "_RNvNtCshHhTsIzsM6C_17stable_keccak_gkr7kernels5along"

/-- **χ, the lane's end** (477): lanes through `l` written. -/
structure Q477 (k : Nat) (m : MachineData) (g : Nat) (sP uP oP : BitVec 64) (r l : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 477)
  rb : RB m g sP uP oP r st.data
  l25 : l < 25
  r15 : reg st.data .r15 = BitVec.ofNat 64 (l + 1)
  rbx : reg st.data .rbx = uP + BitVec.ofNat 64 (4096 * l)
  rbp : reg st.data .rbp = sP + BitVec.ofNat 64 (4096 * l)
  u : UDone m g uP r st.data.dmem
  cv : ChiAt m g sP r (l + 1) 0 st.data.dmem

/-- **χ done** (484): R10 the round, `u` complete, every state word χ of `u`. -/
structure I484 (k : Nat) (m : MachineData) (g : Nat) (sP uP oP : BitVec 64) (r : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 484)
  rb : RB m g sP uP oP r st.data
  r10 : reg st.data .r10 = BitVec.ofNat 64 r
  u : UDone m g uP r st.data.dmem
  cv : ∀ k < 12800, word st.data.dmem (sP + BitVec.ofNat 64 (8 * k)) = chi (linear (stateAt (inpOf m) g (r - 1))) k

omit [Host] [AllocModel] in
theorem along_eq {l : Nat} (c : Nat) : Along.along (64 * l) c = 64 * ((l % 5 + c) % 5 + 5 * (l / 5)) := by
  unfold Along.along
  rw [show 64 * l / 64 = l by omega, show 64 * l % 64 = 0 by omega, Nat.add_zero]

omit [Host] [AllocModel] in
theorem cntL_ne [Labels] {E : Env} {x : Sym} {a c d : Nat}
    (h : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit d) x) (.lit c))).eval E = true)
    (hx : x.eval E = BitVec.ofNat 64 a) : d + a ≠ c := by
  have h1 := NC7Conds.toNat_ne (NC7Conds.neq_t h)
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  omega

omit [Host] [AllocModel] in
theorem cntL_eq [Labels] {E : Env} {x : Sym} {a c d : Nat}
    (h : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit d) x) (.lit c))).eval E = false)
    (hx : x.eval E = BitVec.ofNat 64 a) (ha : d + a < 2 ^ 64) (hc : c < 2 ^ 64) : d + a = c := by
  have h1 := congrArg BitVec.toNat (NC7Conds.neq_f h)
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  omega

/-- A word of a block allocated since the entry, through a change at one frame range. -/
theorem blk_wordF {m : MachineData} (hP : Pre m) {d d' : DataMem} {p : BitVec 64} {n : Nat} (hb : Blk m d p n)
    {lo len : Nat} (hf : SameOutside d d' (InRange (G m + BitVec.ofNat 64 lo) len)) (hle : lo + len ≤ 41712)
    {j : Nat} (hj : 8 * j + 8 ≤ n) : word d' (p + BitVec.ofNat 64 (8 * j)) = word d (p + BitVec.ofNat 64 (8 * j)) :=
  blk_word hP hb hf (fun _ h => fr_in0 hP h hle) hj

omit [Host] [AllocModel] in
theorem toN64 {n : Nat} (h : n < 1537) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]
  omega

/-- **Lane `l`'s head** (446 to 469): the two `along` calls. -/
theorem q446 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m)
    (hal : Spec (Labels.label alongL) Along.Pre Along.Post) {g : Nat} {sP uP oP : BitVec 64} {r l : Nat}
    (st : MachineState) (hQ : Q446 k m g sP uP oP r l st) :
    Eventually (step1 Host.exe) (Q469 k m g sP uP oP r l 0) st := by
  have hP := hpre.toPre
  have htf := hQ.rb.rf.tf
  have hcf := htf.cf
  have hl := hQ.l25
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  have hA1 := along_eq (l := l) 1
  have hA2 := along_eq (l := l) 2
  have hb1 : Along.along (64 * l) 1 < 1537 := by rw [hA1]; omega
  have hb2 : Along.along (64 * l) 2 < 1537 := by rw [hA2]; omega
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) (Host.addrOf (k + 453)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [htf.rsp]
  walk_leaves hp xQ hwf hQ.pc hm [] as st1 hm1 hc1 hpc1
  ok_split xQ_0 with di si r12 sp k1 ra ww rg
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 0) (8 - 0)) :=
    hm1.sameOutside_range hwf ww (r := 0) (sz := 41720) (lo := 0) (hi := 8) rfl (by unfold NoWrap; omega)
      (by decide)
  have hcf1 : CallFrame m (G m) (wsR m g sP uP oP) st1.data := by cf_walk hcf hm1 hwf ww
  have hsp1 : rspOf st1.data = G m := by reg_auto []
  have h64 : st1.data.regs.get64 .rdi = BitVec.ofNat 64 (64 * l) := by
    rw [reg_of hm1 di]
    simp only [Sym.eval]
    rw [shl_eq _ rfl, show E.regs .r15 = _ from hQ.r15, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h12 : st1.data.regs.get64 .r12 = BitVec.ofNat 64 (64 * l) := by
    rw [reg_of hm1 r12]
    simp only [Sym.eval]
    rw [shl_eq _ rfl, show E.regs .r15 = _ from hQ.r15, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsi1 : st1.data.regs.get64 .rsi = BitVec.ofNat 64 1 := by rw [reg_of hm1 si]; rfl
  obtain ⟨hmG1, hnG1⟩ := mapG hP hcf1.kept
  have hpre1 : Along.Pre st1.data := ⟨by rw [hsi1]; decide, by rw [hsp1]; exact hmG1.mono (by decide),
    by rw [hsp1]; exact hnG1.mono (by decide)⟩
  refine CallFrame.step (env := E) hcf1 hpc1 hal hpre1 (X := fun _ => False)
    (fun d' hq => ⟨fun p _ => by rw [hq.2.1], hq.2.2⟩) (fun _ _ _ _ h => h) fun st2 hpc2 hsp2 hq2 hcf2 hcs2 => ?_
  have hd2 : st2.data.dmem = st1.data.dmem := hq2.2.1
  have hax2 : st2.data.regs.get64 .rax = BitVec.ofNat 64 (Along.along (64 * l) 1) := by
    have t64 : (BitVec.ofNat 64 (64 * l)).toNat = 64 * l := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have t1 : (BitVec.ofNat 64 1).toNat = 1 := rfl
    rw [hq2.1, h64, hsi1, t64, t1]
  -- At 453: the second call.
  have hsp2' : rspOf st2.data = G m + BitVec.ofNat 64 8 := by rw [hsp2, hsp1]
  obtain ⟨hmG2, hnG2⟩ := mapG hP hcf2.kept
  unfold NoWrap at hnG2
  let E2 := Env.ofMachine st2.data [(G m, 41720)] (fun _ => 0) (Host.addrOf (k + 457)).toBitVec
  have hwf2 : E2.WF := by env_auto
  have hm2 : Match E2 SF st2.data := by match_auto using [SF] [hsp2']
  walk_leaves hp xQ2 hwf2 hpc2 hm2 [] as st3 hm3 hc3 hpc3
  ok_split xQ2_0 with di3 si3 r133 sp3 k3 ra3 ww3 rg3
  have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (G m + BitVec.ofNat 64 0) (8 - 0)) :=
    hm3.sameOutside_range hwf2 ww3 (r := 0) (sz := 41720) (lo := 0) (hi := 8) rfl (by unfold NoWrap; omega)
      (by decide)
  have hcf3 : CallFrame m (G m) (wsR m g sP uP oP) st3.data := by cf_walk hcf2 hm3 hwf2 ww3
  have hsp3 : rspOf st3.data = G m := by reg_auto []
  have h12' : st2.data.regs.get64 .r12 = BitVec.ofNat 64 (64 * l) := (hcs2 .r12 rfl).trans h12
  have hdi3 : st3.data.regs.get64 .rdi = BitVec.ofNat 64 (64 * l) := (reg_of hm3 di3).trans h12'
  have hsi3 : st3.data.regs.get64 .rsi = BitVec.ofNat 64 2 := by rw [reg_of hm3 si3]; rfl
  have h13 : st3.data.regs.get64 .r13 = BitVec.ofNat 64 (Along.along (64 * l) 1) := (reg_of hm3 r133).trans hax2
  obtain ⟨hmG3, hnG3⟩ := mapG hP hcf3.kept
  have hpre3 : Along.Pre st3.data := ⟨by rw [hsi3]; decide, by rw [hsp3]; exact hmG3.mono (by decide),
    by rw [hsp3]; exact hnG3.mono (by decide)⟩
  refine CallFrame.step (env := E2) hcf3 hpc3 hal hpre3 (X := fun _ => False)
    (fun d' hq => ⟨fun p _ => by rw [hq.2.1], hq.2.2⟩) (fun _ _ _ _ h => h) fun st4 hpc4 hsp4 hq4 hcf4 hcs4 => ?_
  have hd4 : st4.data.dmem = st3.data.dmem := hq4.2.1
  have hax4 : st4.data.regs.get64 .rax = BitVec.ofNat 64 (Along.along (64 * l) 2) := by
    have t64 : (BitVec.ofNat 64 (64 * l)).toNat = 64 * l := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have t2 : (BitVec.ofNat 64 2).toNat = 2 := rfl
    rw [hq4.1, hdi3, hsi3, t64, t2]
  have h134 : st4.data.regs.get64 .r13 = BitVec.ofNat 64 (Along.along (64 * l) 1) := (hcs4 .r13 rfl).trans h13
  -- At 457: the bounds checks.
  have hsp4' : rspOf st4.data = G m + BitVec.ofNat 64 8 := by rw [hsp4, hsp3]
  obtain ⟨hmG4, hnG4⟩ := mapG hP hcf4.kept
  unfold NoWrap at hnG4
  let E4 := Env.ofMachine st4.data [(G m, 41720)] (fun _ => 0) 0
  have hwf4 : E4.WF := by env_auto
  have hm4 : Match E4 SF st4.data := by match_auto using [SF] [hsp4']
  have hr13 : ((Sym.reg .r13).eval E4).toNat = Along.along (64 * l) 1 := by
    show (st4.data.regs.get64 .r13).toNat = _
    rw [h134]
    exact toN64 hb1
  have hrax : ((Sym.reg .rax).eval E4).toNat = Along.along (64 * l) 2 := by
    show (st4.data.regs.get64 .rax).toNat = _
    rw [hax4]
    exact toN64 hb2
  have h1537 : ((Sym.lit 1537).eval E4).toNat = 1537 := rfl
  walk_leaves hp xQ3 hwf4 hpc4 hm4 [] as st5 hm5 hc5 hpc5
  all_goals first
    | (exfalso; have h := NC7Conds.nult_t hc5.1; rw [hr13, h1537] at h; omega)
    | (exfalso; have h := NC7Conds.nult_t hc5.1; rw [hrax, h1537] at h; omega)
    | skip
  ok_split xQ3_2 with r135 ax5 cx5 r155 sp5 k5 mm5 rg5
  have hd5 : st5.data.dmem = st4.data.dmem := hm5.dmem_eq hwf4 mm5
  have hf : SameOutside st.data.dmem st5.data.dmem (InRange (G m + BitVec.ofNat 64 0) (8 - 0)) := fun p hp' => by
    rw [hd5, hd4, hf3 p hp', hd2, hf1 p hp']
  have hk : Kept st.data.dmem st5.data.dmem := fun p hp' => by
    rw [hd5, hd4]
    exact hm3.kept hwf2 p (by show (st2.data.dmem.get? p).isSome = true; rw [hd2]; exact hm1.kept hwf p hp')
  have hcf5 : CallFrame m (G m) (wsR m g sP uP oP) st5.data :=
    hcf4.keep (X := fun _ => False) (fun p _ => by rw [hd5]) (fun _ _ _ _ h => h) hm5.df
      (fun p h => by rw [hd5]; exact h)
  have hsp5 : rspOf st5.data = G m + BitVec.ofNat 64 8 := by reg_auto []
  have hrf5 : RF m g sP uP oP st5.data := RF.step hP hQ.rb.rf hcf5 hsp5 hf
    (fun q h => .inl (fr_in0 hP h (by decide))) hk (notIn_fr2 hP (by decide) (by decide) (by decide))
  have hrg : ∀ q, q ∈ [Reg64.rbx, .rbp, .r14] → st5.data.regs.get64 q = st.data.regs.get64 q := by
    intro q hq
    have h5 : st5.data.regs.get64 q = st4.data.regs.get64 q := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> (refine reg_all hm5 k5 ?_; simp)
    have h3 : st3.data.regs.get64 q = st2.data.regs.get64 q := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> (refine reg_all hm3 k3 ?_; simp)
    have h1 : st1.data.regs.get64 q = st.data.regs.get64 q := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> (refine reg_all hm1 k1 ?_; simp)
    have hcq : calleeSaved q = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> rfl
    rw [h5, hcs4 q hcq, h3, hcs2 q hcq, h1]
  have hr15 : st4.data.regs.get64 .r15 = BitVec.ofNat 64 l := by
    rw [hcs4 .r15 rfl, show st3.data.regs.get64 .r15 = st2.data.regs.get64 .r15 from reg_all hm3 k3 (by simp),
      hcs2 .r15 rfl, show st1.data.regs.get64 .r15 = st.data.regs.get64 .r15 from reg_all hm1 k1 (by simp)]
    exact hQ.r15
  have l40 : E4.load 0 40 8 = uP :=
    (load_eq (r := 0) rfl hmG4 (by decide)).trans (hcf4.word_at (by simp [wsR, wsB]))
  have hfw : ∀ o, 8 ≤ o → o + 8 ≤ 41712 →
      word st5.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => fw_keep hP hf (by omega) (by decide) (by omega)
  refine .done _ ⟨hpc5, RB.next hQ.rb hrf5 (hfw 80 (by decide) (by decide)) (hfw 96 (by decide) (by decide))
    (hrg .r14 (by simp)) (OutAt.keepF hP hQ.rb.rf.oB hQ.rb.out hf fun q h => fr_in0 hP h (by decide)), hl,
    by decide, ?_, ?_, ?_, ?_, ?_, ?_, fun k hk => ?_, fun k hk hc => ?_⟩
  · show st5.data.regs.get64 .r15 = _
    rw [reg_of hm5 r155]
    exact add1_val hr15
  · exact (hrg .rbx (by simp)).trans hQ.rbx
  · exact (hrg .rbp (by simp)).trans hQ.rbp
  · show st5.data.regs.get64 .r13 = _
    rw [reg_of hm5 r135]
    simp only [Sym.eval]
    rw [shl_eq _ rfl, l40, show E4.regs .r13 = _ from h134, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64]
    all_goals rfl
  · show st5.data.regs.get64 .rax = _
    rw [reg_of hm5 ax5]
    simp only [Sym.eval]
    rw [shl_eq _ rfl, l40, show E4.regs .rax = _ from hax4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64]
    all_goals rfl
  · show st5.data.regs.get64 .rcx = _
    rw [reg_of hm5 cx5]
    rfl
  · rw [blk_wordF hP htf.uB hf (by decide) (by omega)]
    exact hQ.u k hk
  · rw [blk_wordF hP htf.sB hf (by decide) (by omega)]
    exact hQ.chi k hk hc

omit [Host] [AllocModel] in
theorem notIn_blk7 {p : BitVec 64} {n : Nat} (hnw : NoWrap p n) {o len a : Nat} (h0 : 0 < len) (h1 : o + len ≤ n)
    (h2 : a < n) (h : a < o ∨ o + len ≤ a) : ¬InRange (p + BitVec.ofNat 64 o) len (p + BitVec.ofNat 64 a) := by
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

omit [Host] [AllocModel] in
theorem litadd_val [Labels] {E : Env} {x : Sym} {a d : Nat} (hx : x.eval E = BitVec.ofNat 64 a) :
    (Sym.bin .add .W64 (.lit d) x).eval E = BitVec.ofNat 64 (d + a) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **The word turn** (469): the state's word `512 l + j` is `chi`, to the next word or the lane's end. -/
theorem q469 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) {g : Nat} {sP uP oP : BitVec 64}
    {r l j : Nat} (st : MachineState) (hQ : Q469 k m g sP uP oP r l j st) :
    Eventually (step1 Host.exe)
      (fun st' => Q469 k m g sP uP oP r l (j + 1) st' ∨ Q477 k m g sP uP oP r l st') st := by
  have hP := hpre.toPre
  have htf := hQ.rb.rf.tf
  have hcf := htf.cf
  have hl := hQ.l25
  have hj := hQ.j512
  have hA1 := along_eq (l := l) 1
  have hA2 := along_eq (l := l) 2
  have hb1 : Along.along (64 * l) 1 < 1537 := by rw [hA1]; omega
  have hb2 : Along.along (64 * l) 2 < 1537 := by rw [hA2]; omega
  have hsB := htf.sB
  have huB := htf.uB
  have hsnw := hsB.nw
  have hunw := huB.nw
  have hsu := htf.su
  unfold NoWrap at hsnw hunw
  unfold Apart at hsu
  have hc0 : (uP + BitVec.ofNat 64 (4096 * l + 8 * j)).toNat = uP.toNat + (4096 * l + 8 * j) :=
    toNat_add_ofNat _ _ (by omega)
  have hc1 : (uP + BitVec.ofNat 64 (64 * Along.along (64 * l) 1 + 8 * j)).toNat =
      uP.toNat + (64 * Along.along (64 * l) 1 + 8 * j) := toNat_add_ofNat _ _ (by omega)
  have hc2 : (uP + BitVec.ofNat 64 (64 * Along.along (64 * l) 2 + 8 * j)).toNat =
      uP.toNat + (64 * Along.along (64 * l) 2 + 8 * j) := toNat_add_ofNat _ _ (by omega)
  have hc3 : (sP + BitVec.ofNat 64 (4096 * l + 8 * j)).toNat = sP.toNat + (4096 * l + 8 * j) :=
    toNat_add_ofNat _ _ (by omega)
  have hmA : Mapped st.data.dmem (uP + BitVec.ofNat 64 (4096 * l + 8 * j)) 8 := huB.map.shift (by omega)
  have hmB : Mapped st.data.dmem (uP + BitVec.ofNat 64 (64 * Along.along (64 * l) 1 + 8 * j)) 8 :=
    huB.map.shift (by omega)
  have hmC : Mapped st.data.dmem (uP + BitVec.ofNat 64 (64 * Along.along (64 * l) 2 + 8 * j)) 8 :=
    huB.map.shift (by omega)
  have hmD : Mapped st.data.dmem (sP + BitVec.ofNat 64 (4096 * l + 8 * j)) 8 := hsB.map.shift (by omega)
  let E := Env.ofMachine st.data [(uP + BitVec.ofNat 64 (4096 * l + 8 * j), 8),
    (uP + BitVec.ofNat 64 (64 * Along.along (64 * l) 1 + 8 * j), 8),
    (uP + BitVec.ofNat 64 (64 * Along.along (64 * l) 2 + 8 * j), 8),
    (sP + BitVec.ofNat 64 (4096 * l + 8 * j), 8)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SQ st.data := by
    have h0 : Match E (init [8, 8, 8, 8] []) st.data := by match_auto []
    have hcx : E.regs .rcx = BitVec.ofNat 64 (8 * j) := hQ.rcx
    unfold SQ
    refine (((h0.withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show E.regs .rbx = _ from hQ.rbx, hcx, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero,
        BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [Env.base_eq rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show E.regs .r13 = _ from hQ.r13, hcx, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero,
        BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [Env.base_eq rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show E.regs .rax = _ from hQ.rax, hcx, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero,
        BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [Env.base_eq rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show E.regs .rbp = _ from hQ.rbp, hcx, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero,
        BitVec.add_assoc, ← BitVec.ofNat_add]
  let s := stateAt (inpOf m) g (r - 1)
  have hr : (Sym.reg .rcx).eval E = BitVec.ofNat 64 (8 * j) := hQ.rcx
  walk_leaves hp xQt hwf hQ.pc hm [] as st1 hm1 hc1 hpc1
  all_goals
    ok_split xQt_0 with hwv cx k1 ww rg
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (sP + BitVec.ofNat 64 (4096 * l + 8 * j)) 8) := by
      have h := hm1.sameOutside_range hwf ww (r := 3) (sz := 8) (lo := 0) (hi := 8) rfl
        (by unfold NoWrap; omega) (by decide)
      rwa [BitVec.add_zero, Nat.sub_zero] at h
    have hXs : ∀ q, InRange (sP + BitVec.ofNat 64 (4096 * l + 8 * j)) 8 q → InRange sP 102400 q :=
      fun q h => h.widen (by omega) hsB.nw (by decide)
    have hk1 := hm1.kept hwf
    have hnF : ∀ o, o < 41720 → ¬InRange (sP + BitVec.ofNat 64 (4096 * l + 8 * j)) 8 (G m + BitVec.ofNat 64 o) :=
      fun o ho h => frame_notS hP hsB ho (hXs _ h)
    have hcf1 : CallFrame m (G m) (wsR m g sP uP oP) st1.data :=
      hcf.keep hf1 (fun p hp j' hj' h => hnF (p.1 + j')
        (by have := inFrame_of (ws := wsR m g sP uP oP) (by simp [wsR, wsB, wsG, wsE, wsX]) p hp; omega)
        (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h)) hm1.df hk1
    have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 := by reg_auto [htf.rsp]
    have hrf1 : RF m g sP uP oP st1.data := RF.step hP hQ.rb.rf hcf1 hsp1 hf1
      (fun q h => .inr (.inl (hXs q h))) hk1 (hnF 23 (by decide))
    have h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 := by reg_auto []
    have hrb : RB m g sP uP oP r st1.data := RB.next hQ.rb hrf1
      (hf1.word fun i hi h => hnF (80 + i) (by omega) (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h))
      (hf1.word fun i hi h => hnF (96 + i) (by omega) (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h))
      h14 (fun j' hj' => by
        rw [hf1.word fun i hi h => not_inRange_of_apart hQ.rb.rf.os hQ.rb.rf.oB.nw hsB.nw (i := 8 * j' + i)
          (by omega) (hXs _ (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h))]
        exact hQ.rb.out j' hj')
    have hu : UDone m g uP r st1.data.dmem := fun k hk => by
      rw [hf1.word fun i hi h => not_inRange_of_apart htf.su.symm huB.nw hsB.nw (i := 8 * k + i) (by omega)
        (hXs _ (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h))]
      exact hQ.u k hk
    have hv : word st1.data.dmem (sP + BitVec.ofNat 64 (8 * (512 * l + j))) = chi (linear s) (512 * l + j) := by
      rw [show sP + BitVec.ofNat 64 (8 * (512 * l + j)) =
          sP + BitVec.ofNat 64 (4096 * l + 8 * j) + BitVec.ofNat 64 0 by
        rw [BitVec.add_zero]
        congr 2
        omega]
      rw [hm1.word hwf (r := 3) (sz := 8) (o := 0) (by rw [rg]; rfl) rfl (by decide), hwv]
      simp only [Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64]
      rw [load_eq (r := 0) rfl hmA (by decide), load_eq (r := 1) rfl hmB (by decide),
        load_eq (r := 2) rfl hmC (by decide), BitVec.add_zero, BitVec.add_zero, BitVec.add_zero,
        show 4096 * l + 8 * j = 8 * (512 * l + j) by omega,
        show 64 * Along.along (64 * l) 1 + 8 * j = 8 * (8 * Along.along (64 * l) 1 + j) by omega,
        show 64 * Along.along (64 * l) 2 + 8 * j = 8 * (8 * Along.along (64 * l) 2 + j) by omega,
        hQ.u _ (by omega), hQ.u _ (by omega), hQ.u _ (by omega)]
      have hk1' : (512 * l + j) / 512 = l := by omega
      have hk2' : (512 * l + j) % 512 = j := by omega
      simp only [chi, hk1', hk2']
      exact BitVec.xor_comm _ _
    have hcv : ChiAt m g sP r l (j + 1) st1.data.dmem := fun k hk hc => by
      by_cases he : k = 512 * l + j
      · subst he
        exact hv
      · rw [hf1.word fun i hi h => notIn_blk7 hsB.nw (o := 4096 * l + 8 * j) (len := 8) (a := 8 * k + i)
          (by decide) (by omega) (by omega) (by omega) (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h)]
        exact hQ.chi k hk (by omega)
  · -- the next word
    have hj1 : 8 + 8 * j ≠ 4096 := cntL_ne hc1.1 hr
    refine .done _ (.inl ⟨hpc1, hrb, hl, by omega, ?_, ?_, ?_, ?_, ?_, ?_, hu, hcv⟩)
    · show st1.data.regs.get64 .r15 = _
      reg_auto [hQ.r15]
    · show st1.data.regs.get64 .rbx = _
      reg_auto [hQ.rbx]
    · show st1.data.regs.get64 .rbp = _
      reg_auto [hQ.rbp]
    · show st1.data.regs.get64 .r13 = _
      reg_auto [hQ.r13]
    · show st1.data.regs.get64 .rax = _
      reg_auto [hQ.rax]
    · show st1.data.regs.get64 .rcx = _
      rw [reg_of hm1 cx, show 8 * (j + 1) = 8 + 8 * j by omega]
      exact litadd_val hr
  · -- the lane's end
    have hj1 : 8 + 8 * j = 4096 := cntL_eq hc1.1 hr (by omega) (by decide)
    refine .done _ (.inr ⟨hpc1, hrb, hl, ?_, ?_, ?_, hu, fun k hk hc => hcv k hk (by omega)⟩)
    · show st1.data.regs.get64 .r15 = _
      reg_auto [hQ.r15]
    · show st1.data.regs.get64 .rbx = _
      reg_auto [hQ.rbx]
    · show st1.data.regs.get64 .rbp = _
      reg_auto [hQ.rbp]

/-- **The words of lane `l`** (469 to 477). -/
theorem qj {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) {g : Nat} {sP uP oP : BitVec 64}
    {r l j : Nat} (st : MachineState) (hQ : Q469 k m g sP uP oP r l j st) :
    Eventually (step1 Host.exe) (Q477 k m g sP uP oP r l) st :=
  Sym.loop (Q := Q477 k m g sP uP oP r l) (fun n st => ∃ j, Q469 k m g sP uP oP r l j st ∧ n = 512 - j)
    (fun _ st ⟨j, hQ, hn⟩ => Eventually.mono (q469 hp hpre st hQ) fun _ h => h.elim
      (fun h' => .inr ⟨512 - (j + 1), by have := h'.j512; have := hQ.j512; omega, j + 1, h', rfl⟩) .inl)
    ⟨j, hQ, rfl⟩

/-- **The lane's end** (477): the next lane, or 484. -/
theorem q477 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) {g : Nat} {sP uP oP : BitVec 64}
    {r l : Nat} (st : MachineState) (hQ : Q477 k m g sP uP oP r l st) :
    Eventually (step1 Host.exe)
      (fun st' => Q446 k m g sP uP oP r (l + 1) st' ∨ I484 k m g sP uP oP r st') st := by
  have hP := hpre.toPre
  have htf := hQ.rb.rf.tf
  have hcf := htf.cf
  have hl := hQ.l25
  have hrl := hQ.rb.rl
  have hl24 := NC7Steps20.last_le m
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [htf.rsp]
  have l80 : E.load 0 80 8 = BitVec.ofNat 64 r := (load_eq (r := 0) rfl hmG (by decide)).trans hQ.rb.w80
  have hr15 : (Sym.reg .r15).eval E = BitVec.ofNat 64 (l + 1) := hQ.r15
  walk_leaves hp xQe hwf hQ.pc hm [] as st1 hm1 hc1 hpc1
  all_goals first
    | (exfalso
       have h := NC7Conds.and_t hc1.1
       rw [show ((Sym.lit 24).eval E).toNat = 24 from rfl, show (Sym.load 0 80 8).eval E = E.load 0 80 8 from rfl,
         l80, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
       omega)
    | skip
  · -- the next lane
    ok_split xQe_0 with bx bp sp k1 mm rg
    have hl1 : l + 1 ≠ 25 := val_ne hc1.1 hr15
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mm
    have hrf1 : RF m g sP uP oP st1.data := RF.of_eq hQ.rb.rf hd hm1.df (by reg_auto [htf.rsp])
    have h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 := by reg_auto []
    refine .done _ (.inl ⟨hpc1, RB.next hQ.rb hrf1 (by rw [hd]) (by rw [hd]) h14 (hd ▸ hQ.rb.out), by omega, ?_,
      ?_, ?_, hd ▸ hQ.u, hd ▸ hQ.cv⟩)
    · show st1.data.regs.get64 .r15 = _
      reg_auto [hQ.r15]
    · show st1.data.regs.get64 .rbx = _
      reg_auto [hQ.rbx]
    · show st1.data.regs.get64 .rbp = _
      reg_auto [hQ.rbp]
  · -- to ι
    ok_split xQe_1 with r10 sp k1 mm rg
    have hl1 : l + 1 = 25 := val_eq hc1.2.1 hr15 (by omega) (by decide)
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mm
    have hrf1 : RF m g sP uP oP st1.data := RF.of_eq hQ.rb.rf hd hm1.df (by reg_auto [htf.rsp])
    have h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 := by reg_auto []
    refine .done _ (.inr ⟨hpc1, RB.next hQ.rb hrf1 (by rw [hd]) (by rw [hd]) h14 (hd ▸ hQ.rb.out), ?_,
      hd ▸ hQ.u, fun k hk => ?_⟩)
    · show st1.data.regs.get64 .r10 = _
      rw [reg_of hm1 r10]
      exact l80
    · rw [hd]
      exact hQ.cv k hk (.inl (by omega))

/-- **χ** (446 to 484). -/
theorem ql {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m)
    (hal : Spec (Labels.label alongL) Along.Pre Along.Post) {g : Nat} {sP uP oP : BitVec 64} {r l : Nat}
    (st : MachineState) (hQ : Q446 k m g sP uP oP r l st) :
    Eventually (step1 Host.exe) (I484 k m g sP uP oP r) st :=
  Sym.loop (Q := I484 k m g sP uP oP r) (fun n st => ∃ l, Q446 k m g sP uP oP r l st ∧ n = 25 - l)
    (fun _ st ⟨l, hQ, hn⟩ => Eventually.bind (q446 hp hpre hal st hQ) fun s1 h1 =>
      Eventually.bind (qj hp hpre s1 h1) fun s2 h2 =>
      Eventually.mono (q477 hp hpre s2 h2) fun _ h => h.elim
        (fun h' => .inr ⟨25 - (l + 1), by have := h'.l25; have := hQ.l25; omega, l + 1, h', rfl⟩) .inl)
    ⟨l, hQ, rfl⟩

end

end X86.Pilot.NC7Round7
