module

public import X86.Pilot.LayS174
public import X86.Pilot.TransformCacheKit

/-!
# `AdditiveNttF64::layers`: a pair's twiddle

From the call leaf of 72's walk: `twiddle(self, layer + i, j >> (g - i) | index << i)` (`tw72`, to 86), the
twiddle the entry's (`tw`): `self` and the rows lie outside what the pair loops may change.
-/

namespace X86.Pilot.Lay

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Layers_5895b2a7

@[expose] public section

def twL : Label := X86.Code.F.Twiddle_df208b16.sym

theorem shr_i (x : BitVec 64) {i : Nat} (hi : i < 64) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 i) = x >>> i := by
  simp only [BinOp.apply, ext_W64, shiftCount, shiftMask, low, Width.bits]
  have : (BitVec.setWidth 8 (BitVec.ofNat 64 i)).toNat = i := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [this, Nat.and_two_pow_sub_one_of_lt_two_pow (n := 6) hi]
  rfl

theorem or_eq (x y : BitVec 64) : BinOp.apply .or .W64 x y = x ||| y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem apart_sub {a W b : BitVec 64} {n N w : Nat} (h : Apart a n W N) (h1 : W.toNat ≤ b.toNat)
    (h2 : b.toNat + w ≤ W.toNat + N) : Apart a n b w :=
  (apartIn h.symm h1 h2).symm

theorem avoid_pw {m : MachineData} {len r sz : Nat} {lim : List (Nat × Nat × Nat)}
    (h : wordsAvoid [(8, (0 : BitVec 64)), (16, 0), (24, 0), (80, 0), (88, 0), (96, 0)] r sz lim = true) :
    wordsAvoid (pw m len) r sz lim = true := h

theorem lay_add (m : MachineData) (i : Nat) :
    reg m .rcx + BitVec.ofNat 64 i = BitVec.ofNat 64 (layOf m + i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  unfold layOf
  omega

theorem pij_len {m : MachineData} {i j : Nat} (hi : i < gOf m) (hj : j ≤ 2 ^ gOf m) :
    (pij m i j).length ≤ capOf m := by
  have h1 := preP_len (tw m) (gOf m) (layOf m) (idxOf m) i
  have h2 := pairsI_len (tw m) (gOf m) (layOf m) (idxOf m) i j
  have h3 : i * 2 ^ gOf m + 2 ^ gOf m ≤ gOf m * 2 ^ gOf m := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  unfold pij capOf
  rw [List.length_append]
  omega

section
variable [AllocModel] [XHostV]

/-- 72's environment: the frame, `runs[0]`. -/
abbrev E72 (m : MachineData) (k : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(B m, 168), (rsOf m, 16)] (fun _ => 0) (Host.addrOf (k + 86)).toBitVec

/-- Bytes data memory at the entry, apart from the registry and the stack, are no bytes the pair loops change. -/
theorem notFr {m : MachineData} (h : Pre m) {a : BitVec 64} {n : Nat} (hm : Mapped m.dmem a n) (hn : NoWrap a n)
    (hg : Apart a n base size) (hw : Apart a n (W m) (stack + 200)) : ∀ q < n, ¬Fr m (a + BitVec.ofNat 64 q) := by
  rintro q hq (hx | hx | hx)
  · exact not_inRange_of_apart hg hn base_nw hq hx
  · exact not_inRange_of_apart (hw.mono (Nat.le_refl _) (by omega)) hn (h.stk.wNw.mono (by omega)) hq hx
  · have := hm q hq
    rw [hx] at this
    exact absurd this (by decide)

/-- Back from `twiddle` (86): layer `i`'s pair at `j`, its twiddle in RAX. -/
structure At86 (k : Nat) (m : MachineData) (pb : BitVec 64) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 86)
  lt : i < gOf m
  jlt : j < 2 ^ gOf m
  hb : j &&& hf (gOf m) i = 0
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  rax : reg st.data .rax = tw m (layOf m + i) (BitVec.ofNat 64 j >>> (gOf m - i) ||| idxOf m <<< i)
  rbx : reg st.data .rbx = BitVec.ofNat 64 j
  r15 : reg st.data .r15 = BitVec.ofNat 64 (j + 1)
  rbp : reg st.data .rbp = BitVec.ofNat 64 i
  r13 : reg st.data .r13 = BitVec.ofNat 64 (hf (gOf m) i)
  r12 : reg st.data .r12 = pb
  r14 : reg st.data .r14 = rsOf m
  wds : WordsAt st.data.dmem (B m) (pw m (pij m i j).length)
  w32 : word st.data.dmem (B m + BitVec.ofNat 64 32) = idxOf m <<< i
  w40 : word st.data.dmem (B m + BitVec.ofNat 64 40) = reg m .rcx + BitVec.ofNat 64 i
  w48 : word st.data.dmem (B m + BitVec.ofNat 64 48) = BitVec.ofNat 64 (gOf m - i)
  pf : SameOutside m.dmem st.data.dmem (Fr m)
  mem : Mem m pb st.data
  vs : VecAt st.data.dmem pb (pij m i j)

/-- **A pair's twiddle**: the call leaf of 72's walk to 86. -/
theorem tw72 {k : Nat} (htw : Spec (Labels.label twL) Twiddle.Pre Twiddle.Post) {m : MachineData} (h : Pre m)
    {pb : BitVec 64} {i j : Nat} {st : MachineState} (hA : At72 k m pb i j st) (hwf : (E72 m k st.data).WF)
    (hj : j < 2 ^ gOf m) (hb : j &&& hf (gOf m) i = 0) {st1 : MachineState}
    (hm1 : Match (E72 m k st.data) w72.S4 st1.data) (hpc1 : Stop.Ok (E72 m k st.data) k st1 (.call twL 86)) :
    Eventually (stepX) (At86 k m pb i j) st1 := by
  have hi := hA.lt
  have hg32 := h.g32
  have hk := hA.mem.cf.kept
  ok_split w72_s4 with s4sp s4kp s4dx s4di s4bx s4r15 s4ret s4w40 s4w32 s4w48 s4ww s4rg
  have kp : ∀ q ∈ [Reg64.rcx, .rsi, .rbp, .r12, .r13, .r14], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp s4kp q hq))
  have hcf1 := hA.mem.cf.walk hm1 hwf s4ww (r := 0) (sz := 168) rfl (avoid_ws m (by decide)) fun q hq hne => absurd (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> rfl) hne
  have hf1 := walk_fr h hm1 hwf s4ww (lo := 0) (hi := 56) (by decide) (by decide) (by decide)
  have hX1 : ∀ q, InRange (B m + BitVec.ofNat 64 0) (56 - 0) q → InRange (W m) (stack + 192) q :=
    fun q hq => inW h (by decide) (by decide) hq
  have hM1 : Mem m pb st1.data := hA.mem.walk h hm1 hwf s4ww (lo := 0) (hi := 56) (by decide) (by decide)
    (by decide) (by decide)
  have hpf1 := pf_frame hA.pf hf1 hX1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = B m := (reg_of hm1 s4sp).trans ((eval_ptr rfl 0).trans (add_ofNat_zero _))
  have hd : ∀ o, o + 8 ≤ 168 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym w72.S4.mem 0 o 8).eval (E72 m k st.data) :=
    fun o ho => hm1.word hwf (r := 0) (sz := 168) (o := o) (by rw [s4rg]; rfl) rfl ho
  obtain ⟨rst, rly, rM, rN, rb, rk⟩ := h.rows i hi
  have hL : layOf m + i < 2 ^ 64 := Nat.lt_of_le_of_lt rly (BitVec.isLt _)
  have hdi1 : st1.data.regs.get64 .rdi = selfOf m := (reg_of hm1 s4di).trans
    ((load_eq (r := 0) rfl (hwf.mapped 0 _ _ rfl) (by decide)).trans (vec104 hA.mem.vec))
  have hsi1 : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (layOf m + i) :=
    (kp .rsi (by simp)).trans (hA.rsi.trans (lay_add m i))
  have hdx1 : st1.data.regs.get64 .rdx = BitVec.ofNat 64 j >>> (gOf m - i) ||| idxOf m <<< i :=
    (reg_of hm1 s4dx).trans (by
      show BinOp.apply .or .W64 (BinOp.apply .shr .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .r8))
        (st.data.regs.get64 .rdi) = _
      rw [show st.data.regs.get64 .r15 = _ from hA.r15, show st.data.regs.get64 .r8 = _ from hA.r8,
        show st.data.regs.get64 .rdi = _ from hA.rdi, shr_i _ (by omega), or_eq])
  have g := h.geo
  have gw := g.w
  have gb := g.b
  have gl := g.lo
  have gt := g.top
  have nS : ∀ q < 32, ¬Fr m (selfOf m + BitVec.ofNat 64 q) := notFr h h.sMap h.sNw h.sG h.sW
  have nR : ∀ q < 8 * (layOf m + i), ¬Fr m (TransformCache.rowAt m.dmem (selfOf m) (layOf m + i) +
      BitVec.ofNat 64 q) := notFr h rM rN rk rb
  have aRB : Apart (TransformCache.rowAt m.dmem (selfOf m) (layOf m + i)) (8 * (layOf m + i)) (B m) 8 :=
    apart_sub rb (by omega_only [gw, gb, gl]) (by omega_only [gw, gb, gl])
  have aSB : Apart (selfOf m) 32 (B m) 8 := apart_sub h.sW (by omega_only [gw, gb, gl]) (by omega_only [gw, gb, gl])
  have hrow1 : TransformCache.TwRow st1.data.dmem (selfOf m) (layOf m + i) (B m) 8 (B m) 8 :=
    TransformCache.TwRow.congr hpf1 (hk.trans hk1) nS ⟨rst, rly, rM, rN, rb, rk⟩ aRB aRB
  obtain ⟨e1, -, -⟩ := TransformCache.rowAt_congr hpf1 nS (layOf m + i)
  obtain ⟨fM, fN, -, -, -, -⟩ := h.frame
  have hP : Twiddle.Pre st1.data := TransformCache.twPre hdi1 hsi1 (h.sMap.of_kept (hk.trans hk1)) h.sNw
    (by rw [hsp1]; exact (fM.mono (by decide)).of_kept (hk.trans hk1)) (by rw [hsp1]; exact fN.mono (by decide))
    hrow1 (by rw [hsp1, e1]; exact aRB) (by rw [hsp1]; exact aSB)
  refine CallFrame.step hcf1 hpc1 htw hP (X := fun _ => False) (fun d' hq => ⟨SameOutside.of_eq hq.2.1 _, hq.2.2⟩)
    (fun _ _ _ _ h => h) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax2, hd2, hsv2⟩ := hq
  refine ⟨hpc2, hi, hj, hb, by rw [hsp2, hsp1], ?_, (hcs2 .rbx rfl).trans ((reg_of hm1 s4bx).trans hA.r15),
    (hcs2 .r15 rfl).trans ((reg_of hm1 s4r15).trans ?_), (hcs2 .rbp rfl).trans ((kp .rbp (by simp)).trans hA.rbp),
    (hcs2 .r13 rfl).trans ((kp .r13 (by simp)).trans hA.r13), (hcs2 .r12 rfl).trans ((kp .r12 (by simp)).trans hA.r12),
    (hcs2 .r14 rfl).trans ((kp .r14 (by simp)).trans hA.r14), ?_, ?_, ?_, ?_, by rw [hd2]; exact hpf1,
    hM1.congr hd2 hsv2.2.2, by rw [hd2]; exact hA.vs.frame h hA.mem.blk (pij_len hi hA.jle) hf1 hX1⟩
  · refine hax2.trans ?_
    rw [TransformCache.twAcc hdi1 hsi1 hdx1 hL]
    exact TransformCache.twv_congr hpf1 nS nR _
  · show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1) = _
    rw [show st.data.regs.get64 .r15 = _ from hA.r15, addN]
  · rw [hd2]
    exact WordsAt.walk hA.wds hm1 hwf s4ww (r := 0) (sz := 168) rfl (avoid_pw (by decide)) fun q hq hne => absurd (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> rfl) hne
  · rw [hd2, hd 32 (by decide), s4w32]
    exact hA.rdi
  · rw [hd2, hd 40 (by decide), s4w40]
    exact hA.rsi
  · rw [hd2, hd 48 (by decide), s4w48]
    exact hA.r8

end

end

end X86.Pilot.Lay
