module

public import X86.Pilot.NewCall0SSteps7
public import X86.Pilot.NewCall0SKit20
public import X86.Pilot.Memset
import all X86.Pilot.NewCall0SW782
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): layer `l`'s key and `Enc`'s `memset`

`X801`: the heights' sum's end (a cut of the walks, between `X782`/`X790` and `XE`). `s801`: the walk `w801` stores
the layer's key (the tree and leaf from the index, `key_tr`, `key_lf`; the layer and the next) and `Enc`'s address,
reads the counter from the layer's signature (region 1), then `memset` zeroes the hasher at 1216 (831).
-/

namespace X86.Pilot.NewCall0SSteps36

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model X86.Pilot.ADCallees
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SKit3 X86.Pilot.HasherModel
  X86.Pilot.NewCall0SBytes X86.Pilot.NewCall0SKit20 X86.Pilot.NewCall0SW782 X86.Pilot.NewCall0SSteps7

@[expose] public section

theorem adrs_tail (l t f : Nat) : (adrs l t 7 f 0 0).drop 4 =
    [0, 0, 0, 0] ++ (be64 t ++ (be32 7 ++ (be32 f ++ (be32 0 ++ be32 0)))) := by
  simp only [adrs, be32, List.cons_append, List.nil_append, List.append_assoc, List.drop_succ_cons, List.drop_zero]

theorem z4 : (List.range 4).map (byteOf (BitVec.ofNat 64 0)) = [0, 0, 0, 0] := by decide
theorem t7 : (List.range 4).map (byteOf (BitVec.ofNat 64 117440512)) = be32 7 := by decide
theorem z8 : lo8 (BitVec.ofNat 64 0) = be32 0 ++ be32 0 := by decide

variable [AllocModel] [XHost]

/-- **The heights' sum's end** (801) at layer `l`: RCX the heights below, RAX the layer's height, RSI the index, RDI
`l`; R14 208, R15 `4656 + 1028 l`, RBP 1, R12 1216, RBX 2240. -/
structure X801 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 801)
  sh : SH m i d0 (hsOf m i l) st
  lf : LF m i l st.data.dmem
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (sL l)
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (hL l)
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (ixS m i)
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 l
  r14 : st.data.regs.get64 .r14 = SP m + BitVec.ofNat 64 208
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (4656 + 1028 * l)
  rbp : st.data.regs.get64 .rbp = 1
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  rbx : st.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 2240

/-- **Layer `l`'s key and `Enc`'s `memset`** (801 to 831). -/
theorem s801 {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    {m : MachineData} (hpre : Pre m) (hP : PS m) {i : Nat} {d0 : DataMem} {l : Nat} {st : MachineState}
    (hX : X801 k m i d0 l st) : Eventually (stepX) (XE k m i d0 l 831 0 0) st := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hkm := hX.sh.sb.cf.kept
  obtain ⟨hmR, hnR⟩ := mapR hpre hkm
  have hl3 := hX.lf.lt
  obtain ⟨tM, tN, tZ, -, -⟩ := hP.tM i hX.sh.sb.rng.1 hX.sh.sb.rng.2
  unfold Apart at tZ
  have hoL : 4720 + 1028 * l + 1028 ≤ 7804 := by omega
  have hLn : (lyA (sT m i) l).toNat = (sT m i).toNat + (4720 + 1028 * l) := by
    unfold lyA
    rw [toNat_add_ofNat _ _ (by omega)]
  have hmL : Mapped st.data.dmem (lyA (sT m i) l) 1028 :=
    (mapped_shift tM (o := 4720 + 1028 * l) (k := 1028) hoL).of_kept hkm
  have hnL : NoWrap (lyA (sT m i) l) 1028 := by
    unfold NoWrap
    omega_only [hLn, tN, hoL]
  have aRL : Apart (R m) 3392 (lyA (sT m i) l) 1028 := by
    unfold Apart
    omega_only [tZ, hLn, hoL, g0, g2, g3, hK]
  let E := Env.ofMachine st.data [(R m, 3392), (lyA (sT m i) l, 1028)] (fun _ => 0)
    (Host.addrOf (k + 831)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmR, hnR⟩, ⟨hmL, hnL⟩, trivial⟩ (List.pairwise_pair.mpr aRL)
  have h96 : E.load 0 96 8 = lyA (sT m i) l := by
    rw [load_eq (r := 0) rfl hmR (by decide), show R m + BitVec.ofNat 64 96 = SP m + BitVec.ofNat 64 80 from
      (sp_r m 80).symm]
    exact hX.lf.ws (80, _) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hm : Match E S801 st.data := by
    have h0 : Match E (init [3392, 1028] [(.r12, .ptr 0 1232), (.r14, .ptr 0 224), (.rbx, .ptr 0 2256),
        (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨(hX.r12.trans (sp_r m 1216)).trans (eval_ptr rfl 1232).symm,
        (hX.r14.trans (sp_r m 208)).trans (eval_ptr rfl 224).symm,
        (hX.rbx.trans (sp_r m 2240)).trans (eval_ptr rfl 2256).symm,
        hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5]))
      |>.withAlias ?_
    show E.load 0 96 8 = _
    rw [h96, Env.base_eq (b := lyA (sT m i) l) (n := 1028) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
  -- The key's values.
  have hix : ixS m i < 2 ^ 32 := Nat.lt_trans (idxS_lt26 _ _) (by decide)
  have hlfl : lfS m i l < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mod_le _ _) (Nat.div_le_self _ _)) hix
  have htrl : trS m i l < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)) (Nat.lt_trans hix (by decide))
  have hlf : lf801.eval E = BitVec.ofNat 64 (lfS m i l) := by
    show BinOp.apply .bzhi .W32 (BinOp.apply .shr .W64 (st.data.regs.get64 .rsi) (st.data.regs.get64 .rcx))
      (BinOp.apply .and .W32 (st.data.regs.get64 .rax) (BitVec.ofNat 64 63)) = _
    rw [hX.rsi, hX.rcx, hX.rax, key_lf hix hl3]
    rfl
  have htr : tr801.eval E = BitVec.ofNat 64 (trS m i l) := by
    show BinOp.apply .shr .W64 (BinOp.apply .shr .W64 (st.data.regs.get64 .rsi) (st.data.regs.get64 .rcx))
      (st.data.regs.get64 .rax) = _
    rw [hX.rsi, hX.rcx, hX.rax, key_tr hix hl3]
    rfl
  have hw4 : wordN st.data.dmem (lyA (sT m i) l + BitVec.ofNat 64 1024) 4 =
      wordN m.dmem (lyA (sT m i) l + BitVec.ofNat 64 1024) 4 := wordN_congr fun j hj => by
    rw [show lyA (sT m i) l + BitVec.ofNat 64 1024 + BitVec.ofNat 64 j =
        sT m i + BitVec.ofNat 64 (4720 + 1028 * l + (1024 + j)) by
      unfold lyA
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]]
    exact tuple_get hpre hP hX.sh.sb (by omega)
  have hct : E.load 1 1024 4 = BitVec.ofNat 64 (ctS m i l) := by
    rw [load_eqN (r := 1) rfl hmL (by decide), hw4]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show ctS m i l < 2 ^ 64 from BitVec.isLt _)]
    rfl
  ok_split w801_ok with kp bx dx si di sp r12 r13 r14 r15 ra l248 l104 l472 l32 l244 l240 l232 l228 l88 l144 l224
    l464 ww rg
  walk_open hp w801 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem
      (WY m [(0, 8, 16), (0, 32, 40), (0, 88, 92), (0, 104, 108), (0, 144, 152), (0, 224, 256), (0, 464, 480)]) :=
    frR hm1 hwf ww (r := 0) rfl (by decide)
  have hkm1 := hkm.trans hk1
  have hM1 := (mapR hpre hkm1).1
  have W : ∀ o, o + 8 ≤ 3392 → word st1.data.dmem (R m + BitVec.ofNat 64 o) =
      (loadSym w801.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 3392) (by rw [rg]; rfl) rfl ho
  have B8 : ∀ o, o + 8 ≤ 3392 → bytesOf st1.data.dmem (R m + BitVec.ofNat 64 o) 8 =
      lo8 ((loadSym w801.S0.mem 0 o 8).eval E) := fun o ho => by
    rw [bytes8 (mapped_shift hM1 ho), W o ho]
  have B4 : ∀ o, o + 4 ≤ 3392 → bytesOf st1.data.dmem (R m + BitVec.ofNat 64 o) 4 =
      (List.range 4).map (byteOf ((loadSym w801.S0.mem 0 o 4).eval E)) := fun o ho => by
    rw [bytes_wordN (by decide) (mapped_shift hM1 ho),
      match_wordN hm1 hwf (r := 0) (o := o) (sz := 3392) (by rw [rg]; rfl) rfl ho (by decide)]
  -- The key and the address, after the walk.
  have b16 : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 16) 8 = be64 (trS m i l) := by
    rw [sp_r, B8 32 (by decide), l32]
    show lo8 (UnOp.apply .bswap .W64 (tr801.eval E)) = _
    rw [htr, be64_bswap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htrl]
  have b72 : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 72) 4 = be32 l := by
    rw [sp_r, B4 88 (by decide), l88]
    show (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32
      (UnOp.apply .trunc .W32 (st.data.regs.get64 .rdi))))) = _
    rw [be32_bswap, hX.rdi, trunc_small l hl3]
  have b88 : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 88) 4 = be32 (lfS m i l) := by
    rw [sp_r, B4 104 (by decide), l104]
    show (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 (lf801.eval E)))) = _
    rw [be32_bswap, hlf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show lfS m i l < 2 ^ 64 by omega_only [hlfl])]
  have b208 : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 208) 4 = be32 l := by
    rw [sp_r, B4 224 (by decide), l224]
    show (List.range 4).map (byteOf (UnOp.apply .byteSwap .W32 (st.data.regs.get64 .rdi))) = _
    rw [be32_swap, hX.rdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show l < 2 ^ 64 by omega_only [hl3])]
  have ad1 : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 212) 28 = (adrs l (trS m i l) 7 (lfS m i l) 0 0).drop 4 := by
    rw [adrs_tail, show 28 = 4 + (8 + (4 + (4 + 8))) from rfl, bytesOf_add, bytesOf_add, bytesOf_add, bytesOf_add]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, sp_r]
    rw [B4 228 (by decide), B8 232 (by decide), B4 240 (by decide), B4 244 (by decide), B8 248 (by decide), l228,
      l232, l240, l244, l248]
    show (List.range 4).map (byteOf (BitVec.ofNat 64 0)) ++ (lo8 (UnOp.apply .byteSwap .W64 (tr801.eval E)) ++
      ((List.range 4).map (byteOf (BitVec.ofNat 64 117440512)) ++
      ((List.range 4).map (byteOf (UnOp.apply .byteSwap .W32 (lf801.eval E))) ++ lo8 (BitVec.ofNat 64 0)))) = _
    rw [htr, hlf, be64_swap, be32_swap, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htrl,
      Nat.mod_eq_of_lt (show lfS m i l < 2 ^ 64 by omega_only [hlfl]), z4, t7, z8]
  have kf1 : KF m i l st1.data.dmem := by
    refine ⟨b16, b72, b88, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> dsimp only
    · rw [sp_r, W 144 (by decide), l144]
      exact hX.rdi
    · rw [sp_r, W 464 (by decide), l464]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BitVec.ofNat 64 1) = _
      rw [hX.rdi]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.ofNat_add]
    · rw [sp_r, W 472 (by decide), l472]
      exact hlf
  have lf1 : LF m i l st1.data.dmem :=
    ⟨hX.lf.lt, hX.lf.ok, ws_walk hpre hX.lf.ws hf1 (by simp [tblLim]),
      by rw [bytes_walk hpre hf1 (by decide)]; exact hX.lf.sg⟩
  -- `memset` of the hasher at 1216.
  have hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8 := (reg_of hm1 sp).trans (eval_ptr rfl 8)
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hdst : Memset.dst st1.data = SP m + BitVec.ofNat 64 1216 :=
    (reg_of hm1 di).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm)
  have hlen : Memset.len st1.data = 344 := by
    show (st1.data.regs.get64 .rdx).toNat = 344
    rw [reg_of hm1 dx]
    rfl
  have hbyte : Memset.byte st1.data = 0 := by
    show byteOf (st1.data.regs.get64 .rsi) 0 = 0
    rw [reg_of hm1 si]
    show byteOf (BitVec.ofNat 64 0) 0 = 0
    decide
  have hD : (SP m + BitVec.ofNat 64 1216).toNat = (R m).toNat + 1232 := by rw [sp_r]; exact r_off hpre (by decide)
  have hzone : (Memset.zone st1.data).toNat = (R m).toNat - 32 := by
    unfold Memset.zone
    rw [hsp1, BitVec.toNat_sub, hR8, BitVec.toNat_ofNat]
    omega
  have hpre1 : Memset.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hm1.df.trans (hX.sh.sb.cf.df.trans hpre.df)⟩
    · rw [hdst, hlen]
      exact (part_ok hpre.kMap hpre.kNw hkm1 (by omega) (by omega)).1
    · rw [hdst, hlen]
      unfold NoWrap
      omega
    · exact (part_ok hpre.kMap hpre.kNw hkm1 (by omega) (by omega)).1
    · unfold NoWrap
      omega
    · rw [hdst, hlen]
      unfold Apart
      omega
    · rw [hsp1, hR8]
      omega
  refine call_leaf hpc1 hms hpre1 fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hb, -, hf2, hsv⟩ := hQ
  rw [hdst, hlen, hbyte] at hb
  rw [hdst, hlen] at hf2
  have hsp : rspOf st2.data = SP m := by
    rw [hsp2, hsp1, BitVec.add_assoc]
    rfl
  have hY2 : ∀ q, (InRange (SP m + BitVec.ofNat 64 1216) 344 q ∨ InRange (Memset.zone st1.data) 40 q) →
      Lo m q := by
    intro q hq
    unfold Lo
    rcases hq with hq | hq
    · rw [inRange_iff (by omega), hD] at hq
      omega
    · rw [inRange_iff (by omega), hzone] at hq
      omega
  have hkeep : Kept st.data.dmem st2.data.dmem := hk1.trans hsv.2.1
  refine ⟨hpc2, sh_stack hpre hX.sh (hf1.trans hf2) (fun q hq => ?_) hkeep (hsv.2.2.trans hm1.df) hsp,
    ⟨lf_lo hpre hf2 hY2 lf1, kf_lo hpre hf2 hY2 kf1,
      (hsv.1 .r14 rfl).trans ((reg_of hm1 r14).trans ((eval_ptr rfl 224).trans (sp_r m 208).symm)),
      (hsv.1 .r15 rfl).trans ((reg_of hm1 r15).trans ?_),
      (hsv.1 .rbp rfl).trans ((reg_all hm1 kp (q := .rbp) (by simp)).trans hX.rbp),
      (hsv.1 .r12 rfl).trans ((reg_of hm1 r12).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm)),
      (hsv.1 .rbx rfl).trans ((reg_of hm1 bx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm))⟩,
    by rw [bytes_lo hpre hf2 hY2 (by decide)]; exact ad1,
    fun _ => by rw [bytes_lo hpre hf2 hY2 (by decide)]; exact b208,
    fun _ => (hsv.1 .r13 rfl).trans ((reg_of hm1 r13).trans hct), fun h => absurd h (by decide), ?_,
    fun h => absurd h (by decide)⟩
  · rcases hq with hq | hq | hq
    · exact stk_wy hpre (by decide) (by decide) hq
    · rw [inRange_iff (by omega), hD] at hq
      refine ⟨by omega, by omega, by omega, fun o ho => ?_⟩
      have : 832 ≤ o ∧ (o + 8 ≤ 1184 ∨ 3336 ≤ o) := by
        simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho
        omega
      omega
    · rw [inRange_iff (by omega), hzone] at hq
      refine ⟨by omega, by omega, by omega, fun o ho => ?_⟩
      have : 832 ≤ o := by
        simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho
        omega
      omega
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 1028) (st.data.regs.get64 .r15) = _
    rw [hX.r15, show 4656 + 1028 * (l + 1) = 1028 + (4656 + 1028 * l) by omega_only [hl3]]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
  · show HVs st2.data.dmem (SP m + BitVec.ofNat 64 1216) ((encI m i l).take 0)
    rw [List.take_zero]
    exact HasherModel.HasherVal.zero hb (fun j hj => by
      have := (part_ok hpre.kMap hpre.kNw (hkm1.trans hsv.2.1) (b := SP m + BitVec.ofNat 64 1216) (n := 344)
        (by omega) (by omega)).1
      exact this j hj)

end

end X86.Pilot.NewCall0SSteps36
