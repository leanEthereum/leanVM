module

public import X86.Pilot.NC7Steps4
public meta import X86.Code.F.New_call_7
public meta import X86.Pilot.NC7Walks
public meta import X86.Sym

/-!
# `New_call_7`: a task's head to its first `calloc`

From the head (58): `depth` to frame word 112, the inputs' second word to 24, `keep`'s byte to 23, then
`calloc(102400, 1)` for the state (`A74`, at 74 with the block at RAX).
-/

namespace X86.Pilot.NC7Steps5

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Inv1
  X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4

@[expose] public section

/-! The head's walk again, with `keep`'s byte. -/

sym_walk yT := run code jumps [] 58 ST

theorem yT_0 : (yT.S0.reg .rdi == some (.lit 102400) && yT.S0.reg .rsi == some (.lit 1) &&
    yT.S0.reg .rsp == some (.ptr 0 0) && yT.S0.reg .r13 == some (.load 2 0 8) &&
    yT.S0.reg .r14 == some (.load 2 16 8) && yT.S0.reg .r12 == some (.load 2 24 8) &&
    loadSym yT.S0.mem 0 112 8 == .load 1 0 8 && loadSym yT.S0.mem 0 24 8 == .load 2 8 8 &&
    [Reg64.rbx, .rbp, .r15].all (fun q => yT.S0.reg q == some (.reg q)) &&
    writesWithin yT.S0 [(0, 0, 8), (0, 23, 32), (0, 112, 120)] && yT.S0.regions == [41720, 8, 32, 1]) = true := by
  decide +kernel

theorem yT_23 : findWrite 0 23 yT.S0.mem = some (.un .trunc .W8 (.un (.zext .W8) .W32 (.load 3 0 1)), 0) := by
  decide +kernel

/-- A byte stored by `movzbl` then `movb`. -/
theorem byte_tz (x : BitVec 64) : byteOf (UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 x)) 0 = byteOf x 0 := by
  unfold byteOf
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat', UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
  omega

variable [Host] [AllocModel]

/-! ## Places -/

theorem len_pos {m : MachineData} (hpre : Pre m) : 0 < lenOf m := by
  have h1 := hpre.d1
  have h2 := hpre.d24
  unfold lenOf NC7Model.outLen
  split
  · decide
  · exact Nat.mul_pos (by decide) (Nat.div_pos h2 (by omega))

/-- The frame's bytes below the return address are the windows'. -/
theorem fr_in0 {m : MachineData} (hpre : Pre m) {lo n : Nat} {q : BitVec 64}
    (h : InRange (G m + BitVec.ofNat 64 lo) n q)
    (hle : lo + n ≤ 41712) : InRange (WB m) (WIN + 41712) q := by
  obtain ⟨e, hG, -⟩ := nums hpre
  have hGl := toNat_add_ofNat (G m) lo (by omega)
  have hi1 := @inRange_iff (G m + BitVec.ofNat 64 lo) q n
  have hi2 := @inRange_iff (WB m) q (WIN + 41712)
  generalize (G m + BitVec.ofNat 64 lo).toNat = a8 at *
  generalize (G m).toNat = a at *
  generalize (WB m).toNat = b at *
  generalize q.toNat = x at *
  generalize WIN = w at *
  subst hGl
  simp only [← Nat.add_assoc] at hi1 hi2 ⊢
  exact (hi2 (by omega)).mpr (by have := (hi1 (by omega)).mp h; omega)

/-- The callees' window is the windows'. -/
theorem win_in {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = G m) {q : BitVec 64}
    (h : InRange (win d) stack q) : InRange (WB m) (WIN + 41712) q := by
  obtain ⟨e, hG, -⟩ := nums hpre
  have hw : win d = G m - BitVec.ofNat 64 stack := by unfold win; rw [hsp]
  have ht : (G m - BitVec.ofNat 64 stack).toNat = (G m).toNat - stack := toNat_below (by unfold WIN at e; omega)
  have hi1 := @inRange_iff (G m - BitVec.ofNat 64 stack) q stack
  have hi2 := @inRange_iff (WB m) q (WIN + 41712)
  rw [hw] at h
  unfold WIN at e hi2 ⊢
  generalize (G m - BitVec.ofNat 64 stack).toNat = c at *
  generalize (G m).toNat = a at *
  generalize (WB m).toNat = b at *
  generalize q.toNat = x at *
  generalize stack = s at *
  subst ht
  simp only [← Nat.add_assoc] at hi1 hi2 e ⊢
  exact (hi2 (by omega)).mpr (by have := (hi1 (by omega)).mp h; omega)

theorem ax_xt {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) (hsp : rspOf d = G m) {g : Nat}
    {q : BitVec 64} (h : AX d q) : XT m g q := by
  rcases h with h | h | h
  · refine .inr (.inr (.inr ?_))
    rcases hm : m.dmem.get? q with _ | x
    · rfl
    · have := hk q (by rw [hm]; rfl)
      rw [h] at this
      exact absurd this (by decide)
  · exact .inr (.inr (.inl h))
  · exact .inl (win_in hpre hsp h)

theorem ax_out {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = G m) {q : BitVec 64} (h : AX d q) :
    Out m d.dmem q := by
  rcases h with h | h | h
  · exact .inr (.inr h)
  · exact .inr (.inl h)
  · exact .inl (win_in hpre hsp h)

/-- Bytes the entry maps apart from the frame and windows, the slots and the registry are not `XT`. -/
theorem notXT {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hm : Mapped m.dmem a n) (hn : NoWrap a n)
    (hW : Apart (WB m) (WIN + 41720) a n) (hO : Apart (slot m (sOf m)) (24 * (eOf m - sOf m)) a n)
    (hR : Apart base size a n) {g : Nat} (hg : g ≤ eOf m) : ∀ i < n, ¬XT m g (a + BitVec.ofNat 64 i) := by
  intro i hi h
  rcases h with h | h | h | h
  · exact not_inRange_of_apart hW.symm hn hpre.fNw hi (h.mono (by omega))
  · exact not_inRange_of_apart hO.symm hn hpre.oNw hi (h.mono (Nat.mul_le_mul_left _ (by omega)))
  · exact not_inRange_of_apart hR.symm hn base_nw hi h
  · have := hm i hi
    rw [h] at this
    exact absurd this (by decide)

omit [Host] [AllocModel] in
theorem inFrame_of {ws : List (Nat × BitVec 64)} (h : (ws.map Prod.fst).all (· + 8 ≤ 41720) = true) : InFrame ws :=
  fun _ hp => of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_map_of_mem hp))

/-- A frame byte is not `AX`. -/
theorem frame_notAX {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) (hsp : rspOf d = G m) {o : Nat}
    (ho : o < 41720) : ¬AX d (G m + BitVec.ofNat 64 o) := by
  have hw : win d = G m - BitVec.ofNat 64 stack := by unfold win; rw [hsp]
  obtain ⟨h1, h2, h3⟩ := frame_byte hpre hk ho
  rintro (h | h | h)
  · rw [h] at h1
    exact absurd h1 (by decide)
  · exact h2 h
  · rw [hw] at h
    exact h3 h

/-- The registry's bytes are not the frame's. -/
theorem reg_notG {m : MachineData} (hpre : Pre m) {lo n : Nat} (hle : lo + n ≤ 41712) :
    ∀ i < size, ¬InRange (G m + BitVec.ofNat 64 lo) n (base + BitVec.ofNat 64 i) := fun i hi h =>
  not_inRange_of_apart hpre.fR.symm base_nw hpre.fNw hi ((fr_in0 hpre h hle).mono (by omega))

/-- A done slot's words through a change at `Out` bytes. -/
theorem slot_word {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hkm : Kept m.dmem d) {g' : Nat}
    (h1 : sOf m ≤ g') (h2 : g' < eOf m) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → Out m d q) {o : Nat} (ho : o + 8 ≤ 24) :
    word d' (slot m g' + BitVec.ofNat 64 o) = word d (slot m g' + BitVec.ofNat 64 o) :=
  hf.word fun i hi h => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, slot_add h1] at h
    exact slot_out hpre hkm (by
      have : 24 * (g' - sOf m) + 24 ≤ 24 * (eOf m - sOf m) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega) (hX _ h)

/-! ## The first `calloc` -/

/-- The task's words past the head: `depth` at 112, the inputs' second word at 24. -/
def ws74 (m : MachineData) (g : Nat) : List (Nat × BitVec 64) :=
  wsG m g ++ [(112, BitVec.ofNat 64 (depthOf m)), (24, inW m 1)]

/-- **After the first `calloc`** (74): the state's block `sP` at RAX, zero, apart from the done slots' blocks. -/
structure A74 (k : Nat) (m : MachineData) (g : Nat) (sP : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 74)
  lo : sOf m ≤ g
  hi : g < eOf m
  cf : CallFrame m (G m) (ws74 m g) st.data
  rsp : rspOf st.data = G m + BitVec.ofNat 64 8
  rax : reg st.data .rax = sP
  rbx : reg st.data .rbx = BitVec.ofNat 64 (4096 * g)
  r12 : reg st.data .r12 = inW m 3
  r13 : reg st.data .r13 = inW m 0
  r14 : reg st.data .r14 = inW m 2
  done : ∀ g', sOf m ≤ g' → g' < g → Done m g' st.data.dmem
  frame : SameOutside m.dmem st.data.dmem (XT m g)
  keep : st.data.dmem.get? (G m + BitVec.ofNat 64 23) = some (keepB m)
  sB : Blk m st.data.dmem sP 102400
  sZ : ∀ i < 102400, st.data.dmem.get? (sP + BitVec.ofNat 64 i) = some 0
  sD : ∀ g', sOf m ≤ g' → g' < g →
    Apart sP 102400 (word st.data.dmem (slot m g' + BitVec.ofNat 64 8)) (8 * lenOf m)

/-- **The head to the first `calloc`**. -/
theorem t58 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} (st : MachineState)
    (hT : TH k m g st) (hca : Spec (Labels.label "calloc") CallocPre (MallocKit.NonNull CallocPost)) :
    Eventually (step1 Host.exe) (fun st => ∃ sP, A74 k m g sP st) st := by
  have hP := hpre.toPre
  have hcf := hT.cf
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  have hmD := hP.dMap.of_kept hcf.kept
  have hmI := hP.iMap.of_kept hcf.kept
  have hmK := hP.kMap.of_kept hcf.kept
  have hnD := hP.dNw
  have hnI := hP.iNw
  have hnK := hP.kNw
  have hge : g ≤ eOf m := Nat.le_of_lt hT.hi
  have xD := notXT hP hP.dMap hnD hP.fD hP.oD hP.rD hge
  have xI := notXT hP hP.iMap hnI hP.fI hP.oI hP.rI hge
  have xK := notXT hP hP.kMap hnK hP.fK hP.oK hP.rK hge
  have w144 : word st.data.dmem (G m + BitVec.ofNat 64 144) = depthP m := hcf.word_at (by simp [wsG, wsE])
  have w136 : word st.data.dmem (G m + BitVec.ofNat 64 136) = inpP m := hcf.word_at (by simp [wsG, wsE])
  have w128 : word st.data.dmem (G m + BitVec.ofNat 64 128) = keepP m := hcf.word_at (by simp [wsG, wsE])
  have hiw : ∀ i, i < 4 → word st.data.dmem (inpP m + BitVec.ofNat 64 (8 * i)) = inW m i := fun i hi =>
    hT.frame.word fun j hj h => xI (8 * i + j) (by omega) (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h; exact h)
  have hdw : word st.data.dmem (depthP m + BitVec.ofNat 64 0) = BitVec.ofNat 64 (depthOf m) := by
    rw [BitVec.add_zero, hT.frame.word fun j hj h => xD j hj h]
    exact toN _
  have hkb : st.data.dmem.get? (keepP m) = m.dmem.get? (keepP m) := by
    have := hT.frame (keepP m + BitVec.ofNat 64 0) (xK 0 (by decide))
    rwa [BitVec.add_zero] at this
  have aD := apartG hP hP.fD hnD (by decide)
  have aI := apartG hP hP.fI hnI (by decide)
  have aK := apartG hP hP.fK hnK (by decide)
  have dI := hpre.dI
  have dK := hpre.dK
  have iK := hpre.iK
  unfold Apart at aD aI aK dI dK iK
  unfold NoWrap at hnG hnD hnI hnK
  let E := Env.ofMachine st.data [(G m, 41720), (depthP m, 8), (inpP m, 32), (keepP m, 1)] (fun _ => 0)
    (Host.addrOf (k + 74)).toBitVec
  have hwf : E.WF := by env_auto
  have l144 : E.load 0 144 8 = depthP m := (load_eq (r := 0) rfl hmG (by decide)).trans w144
  have l136 : E.load 0 136 8 = inpP m := (load_eq (r := 0) rfl hmG (by decide)).trans w136
  have l128 : E.load 0 128 8 = keepP m := (load_eq (r := 0) rfl hmG (by decide)).trans w128
  have hm : Match E NC7Walks.ST st.data := by match_auto using [NC7Walks.ST] [hT.rsp, l144, l136, l128]
  ok_split yT_0 with di si sp r13 r14 r12 w112 w24 kr ww rg
  walk_leaves hp yT hwf hT.pc hm [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 0) (120 - 0)) :=
    hm1.sameOutside_range hwf ww (r := 0) (sz := 41720) (lo := 0) (hi := 120) rfl (by unfold NoWrap; omega)
      (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hw1 : ∀ o, o + 8 ≤ 41720 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
      (loadSym yT.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 41720) (by rw [rg]; rfl) rfl ho
  have hsp1 : rspOf st1.data = G m := by reg_auto []
  have hcf0 : CallFrame m (G m) (wsG m g) st1.data := by cf_walk hcf hm1 hwf ww
  have hcf1 : CallFrame m (G m) (ws74 m g) st1.data := by
    refine ⟨fun p hp => ?_, hcf0.df, hcf0.kept⟩
    simp only [ws74, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | rfl | rfl
    · exact hcf0.words p hp
    · rw [hw1 112 (by decide), w112]
      exact (load_eq (r := 1) rfl hmD (by decide)).trans hdw
    · rw [hw1 24 (by decide), w24]
      exact (load_eq (r := 2) rfl hmI (by decide)).trans (hiw 1 (by decide))
  have hws : InFrame (ws74 m g) := inFrame_of (by simp [ws74, wsG, wsE, wsX])
  have hdi : reg st1.data .rdi = BitVec.ofNat 64 102400 := by show st1.data.regs.get64 .rdi = _; reg_auto []
  have hsi : reg st1.data .rsi = BitVec.ofNat 64 1 := by show st1.data.regs.get64 .rsi = _; reg_auto []
  have hb23 : st1.data.dmem.get? (G m + BitVec.ofNat 64 23) = some (keepB m) := by
    rw [hm1.mem 0 (G m) 41720 rfl 23 (by decide)]
    unfold memByte
    rw [yT_23]
    dsimp only
    rw [show (Sym.un .trunc .W8 (.un (.zext .W8) .W32 (.load 3 0 1))).eval E =
      UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 (E.load 3 0 1)) from rfl, byte_tz,
      load_eqN (r := 3) rfl hmK (by decide),
      BitVec.add_zero, byte1 (hmK.mono (by decide)), hkb]
    rfl
  refine calloc_step (env := E) hP hcf1 hws hpc1 hca hsp1 fun st2 hpc2 hsp2 hq hcf2 hf2 hcs =>
    .done _ ⟨reg st2.data .rax, ?_⟩
  obtain ⟨hB, hZ, hF, hL⟩ := calloc_blk hcf1.kept hq (n := 102400) (by rw [hdi, hsi]; rfl)
  have hk2 : Kept st1.data.dmem st2.data.dmem := hq.1.2.2.2.1
  have hkm1 : Kept m.dmem st1.data.dmem := hcf1.kept
  have hD1 : ∀ g', sOf m ≤ g' → g' < g → Done m g' st1.data.dmem := fun g' h1 h2 =>
    Done.keep hP hcf.kept (hT.done g' h1 h2) h1 (by omega) hf1 (fun q h => .inl (fr_in0 hP h (by decide))) hk1
      (MallocKit.live_eq hf1 (reg_notG hP (by decide)) _)
  have hne : ∀ g', sOf m ≤ g' → g' < g →
      word st1.data.dmem (slot m g' + BitVec.ofNat 64 8) ≠ reg st2.data .rax :=
    fun g' h1 h2 he => by
      have h0 := (hD1 g' h1 h2).blk.map 0 (by have := len_pos hP; omega)
      rw [he, hF.2.1 0 (by decide)] at h0
      exact absurd h0 (by decide)
  have hD2 : ∀ g', sOf m ≤ g' → g' < g → Done m g' st2.data.dmem := fun g' h1 h2 =>
    Done.keep hP hkm1 (hD1 g' h1 h2) h1 (by omega) hf2 (fun q h => ax_out hP hsp1 h) hk2 (hL _ (hne g' h1 h2))
  have i0 : (Sym.load 2 0 8).eval E = inW m 0 := (load_eq (r := 2) rfl hmI (by decide)).trans (hiw 0 (by decide))
  have i2 : (Sym.load 2 16 8).eval E = inW m 2 := (load_eq (r := 2) rfl hmI (by decide)).trans (hiw 2 (by decide))
  have i3 : (Sym.load 2 24 8).eval E = inW m 3 := (load_eq (r := 2) rfl hmI (by decide)).trans (hiw 3 (by decide))
  refine ⟨hpc2, hT.lo, hT.hi, hcf2, hsp2, rfl, ?_, ?_, ?_, ?_, hD2, ?_, ?_, hB, hZ, fun g' h1 h2 => ?_⟩
  · rw [show reg st2.data .rbx = reg st1.data .rbx from hcs .rbx rfl]
    show st1.data.regs.get64 .rbx = _
    reg_auto [hT.rbx]
  · rw [show reg st2.data .r12 = reg st1.data .r12 from hcs .r12 rfl,
      show reg st1.data .r12 = _ from reg_of hm1 r12]
    exact i3
  · rw [show reg st2.data .r13 = reg st1.data .r13 from hcs .r13 rfl,
      show reg st1.data .r13 = _ from reg_of hm1 r13]
    exact i0
  · rw [show reg st2.data .r14 = reg st1.data .r14 from hcs .r14 rfl,
      show reg st1.data .r14 = _ from reg_of hm1 r14]
    exact i2
  · refine (hT.frame.trans (hf1.trans hf2)).mono fun q h => ?_
    rcases h with h | h | h
    · exact h
    · exact .inl (fr_in0 hP h (by decide))
    · exact ax_xt hP hkm1 hsp1 h
  · rw [hf2 _ (frame_notAX hP hkm1 hsp1 (by decide))]
    exact hb23
  · rw [slot_word hP hkm1 h1 (by omega) hf2 (fun q h => ax_out hP hsp1 h) (by decide)]
    exact AllocZeroed.fresh_apart hF (by decide) (hD1 g' h1 h2).blk.map (by have := len_pos hP; omega)
      (hD1 g' h1 h2).blk.nw

end

end X86.Pilot.NC7Steps5
