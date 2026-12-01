module

public import X86.Pilot.UnpackTurn

/-!
# Pilot: `constraints::unpack`

The pushes and the alignment (`entry`, to `At10`); the size's checks and, for `n = 0`, the dangling vector's return
(`ret0`); else `posix_memalign(32, 128 n)` with success assumed (`RustAllocNN.PmOk`), the traps on failure excluded,
then the loop's head past its first `DIV` (`fromB`), and the turns (`loop`).
-/

namespace X86.Pilot.Unpack

open X86.Sym X86.Code.F.Constraints_unpack_f164af3b X86.Alloc X86.AllocModel X86.Pilot.UnpackWalks

@[expose] public section

/-! ## The size's check -/

theorem low8_merge (x y : BitVec 64) : low .W8 (BinOp.apply .merge .W8 x y) = low .W8 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BinOp.apply, BitVec.replaceLow, low, Width.bits] at hi ⊢
  simp [hi]
  rw [BitVec.getLsbD_append]
  simp [hi]

theorem or8_merge (x y x' y' : BitVec 64) :
    BinOp.apply .or .W8 (BinOp.apply .merge .W8 x y) (BinOp.apply .merge .W8 x' y') = BinOp.apply .or .W8 y y' := by
  show ext .W8 (low .W8 (BinOp.apply .merge .W8 x y) ||| low .W8 (BinOp.apply .merge .W8 x' y')) =
    ext .W8 (low .W8 y ||| low .W8 y')
  rw [low8_merge, low8_merge]

theorem ovf_x (x : BitVec 64) (hn : x.toNat < 2 ^ 57) (hb : 128 * x.toNat ≤ 9223372036854775776) :
    CmpOp.apply .eq .W8 (BinOp.apply .or .W8
      (if (!CmpOp.apply .ult .W64 (BinOp.apply .shl .W64 x 7#64) 9223372036854775776#64 &&
          !CmpOp.apply .eq .W64 (BinOp.apply .shl .W64 x 7#64) 9223372036854775776#64) = true then 1#64 else 0#64)
      (if (!CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 x 57#64) 0#64) = true then 1#64 else 0#64)) 0#64 = true := by
  have e1 : BinOp.apply .shl .W64 x 7#64 = BitVec.ofNat 64 (128 * x.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      show shiftCount Width.W64 7#64 = 7 from rfl, Nat.shiftLeft_eq]
    omega
  have e2 : BinOp.apply .shr .W64 x 57#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount Width.W64 57#64 = 57 from rfl]
    rw [show x.ushiftRight 57 = x >>> 57 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt hn]
    rfl
  have c1 : (CmpOp.apply .ult .W64 (BitVec.ofNat 64 (128 * x.toNat)) 9223372036854775776#64 ||
      CmpOp.apply .eq .W64 (BitVec.ofNat 64 (128 * x.toNat)) 9223372036854775776#64) = true := by
    simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    rw [BitVec.toNat_ofNat, show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl, Nat.mod_eq_of_lt (by omega),
      show (9223372036854775776#64).toNat = 9223372036854775776 from rfl]
    by_cases h : 128 * x.toNat = 9223372036854775776
    · exact .inr (by rw [h])
    · exact .inl (by omega)
  rw [e1, e2]
  revert c1
  cases CmpOp.apply .ult .W64 (BitVec.ofNat 64 (128 * x.toNat)) 9223372036854775776#64 <;>
    cases CmpOp.apply .eq .W64 (BitVec.ofNat 64 (128 * x.toNat)) 9223372036854775776#64 <;>
    intro c1 <;> first | exact absurd c1 (by decide) | decide

/-- **The size's check passes** for `n < 2 ^ 57` and `128 n ≤ isize::MAX - 31`. -/
theorem cBig_true [Labels] (E : Env) (hn : (nS.eval E).toNat < 2 ^ 57)
    (hb : 128 * (nS.eval E).toNat ≤ 9223372036854775776) : cBig.eval E = true := by
  simp only [cBig, ovf, bS, SBool.eval, Sym.eval, or8_merge]
  exact ovf_x _ hn hb

/-! ## Frames -/

section
variable [AllocModel]

/-- Writes within the stack below the return address keep the registry. -/
theorem liveT {m : MachineData} (hpre : Pre m) {d d' : DataMem}
    (hf : SameOutside d d' (InRange (T m) (stack + 304))) : ∀ q, live d' q = live d q :=
  MallocKit.live_eq hf fun i hi hx => by
    have kG := hpre.kG
    have b0 := base_nw (self := ‹AllocModel›)
    have tn := hpre.kNw
    unfold NoWrap at b0 tn
    unfold Apart at kG
    rw [inRange_iff (hpre.kNw.mono (Nat.add_le_add_left (by decide) _)), toNat_add_ofNat _ _ (by omega)] at hx
    omega

/-- The regions of the walks before the loop: the frame, the pushes, `out`, the header. -/
abbrev RA (m : MachineData) : List (BitVec 64 × Nat) := [(L m, 224), (PB m, 56), (outOf m, 24), (hdr m, 24)]

/-- A write of those walks to the frame or `out`: in the stack below the return address or in `out`. -/
theorem frameA {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat × Nat)}
    (hlim : ∀ pr ∈ lim, (pr.1 = 0 ∧ pr.2.2 ≤ 224) ∨ (pr.1 = 2 ∧ pr.2.2 ≤ 24)) {q : BitVec 64}
    (h : ∃ pr ∈ lim, ∃ b sz, (RA m)[pr.1]? = some (b, sz) ∧ b.toNat + pr.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + pr.2.2) :
    InRange (T m) (stack + 304) q ∨ InRange (outOf m) 24 q := by
  obtain ⟨pr, hpr, b, sz, hb, h1, h2⟩ := h
  have g := hpre.geo
  have hl := hpre.kLo
  have gl := g.l
  have gt := g.t
  rcases hlim pr hpr with ⟨h0, hle⟩ | ⟨h0, hle⟩ <;> rw [h0] at hb <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  · exact .inl ((inRange_iff (hpre.kNw.mono (Nat.add_le_add_left (by decide) _))).mpr ⟨by omega, by omega⟩)
  · exact .inr ((inRange_iff hpre.oNw).mpr ⟨by omega, by omega⟩)

end

/-! ## The entry -/

section
variable [XHostV] [AllocModel]

/-- At directive 10: the pushes made, RSP aligned. -/
structure At10 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 10)
  rsp : rspOf st.data = L m + BitVec.ofNat 64 32
  rbp : reg st.data .rbp = PB m + BitVec.ofNat 64 40
  rdi : reg st.data .rdi = reg m .rdi
  rsi : reg st.data .rsi = reg m .rsi
  rdx : reg st.data .rdx = reg m .rdx
  rcx : reg st.data .rcx = reg m .rcx
  cf : CallFrame m (PB m) (ws m) st.data
  frame : SameOutside m.dmem st.data.dmem (InRange (T m) (stack + 304))

theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (At10 k m) ⟨m, Host.addrOf k⟩ := by
  have g := hpre.geo
  have hl := hpre.kLo
  have gpb := g.pb
  have gt := g.t
  have gtop := g.top
  obtain ⟨hPm, hPn⟩ := stk hpre (fun _ h => h) (b := PB m) (n := 56) (by omega) (by omega)
  let EE := Env.ofMachine m [(PB m, 56)] (fun _ => 0) 0
  have hwf : EE.WF := Env.wf_of ⟨⟨hPm, hPn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match EE SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (below_add _ _)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with hsp0 hbp0 hregs hpush h48 hww0 hreg0
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hreg : ∀ q ∈ [Reg64.rdi, .rsi, .rdx, .rcx], reg st1.data q = reg m q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hregs q hq))
  have hW : ∀ o, o + 8 ≤ 56 → word st1.data.dmem (PB m + BitVec.ofNat 64 o) = (loadSym wE.S0.mem 0 o 8).eval EE :=
    fun o ho => hm1.word hwf (r := 0) (sz := 56) (by rw [hreg0]; rfl) rfl ho
  have hpu : ∀ i < 6, word st1.data.dmem (PB m + BitVec.ofNat 64 (8 * i)) = reg m (pushed.getD i .rax) :=
    fun i hi => (hW (8 * i) (by omega)).trans (by
      rw [beq_iff_eq.mp (List.all_eq_true.mp hpush i (List.mem_range.mpr hi))]
      rfl)
  have hf : SameOutside m.dmem st1.data.dmem (InRange (T m) (stack + 304)) := by
    have h := hm1.sameOutside_range hwf hww0 (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl (hPn.mono (by decide))
      (by decide)
    refine h.mono fun q hq => ?_
    simp only [BitVec.add_zero, Nat.sub_zero] at hq
    rw [inRange_iff (hPn.mono (by decide))] at hq
    rw [inRange_iff (hpre.kNw.mono (Nat.add_le_add_left (by decide) _))]
    omega
  refine ⟨hpc1, ?_, (hm1.regs .rbp _ hbp0).trans (eval_ptr rfl 40), hreg .rdi (by simp), hreg .rsi (by simp),
    hreg .rdx (by simp), hreg .rcx (by simp), ⟨fun pr hpr => ?_, hm1.df, hm1.kept hwf⟩, hf⟩
  · refine (hm1.regs .rsp _ hsp0).trans ?_
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval EE) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 192) = _
    rw [ptr0 rfl]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact (below_add (A m) 32).symm
  · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpu 0 (by decide)
    · exact hpu 1 (by decide)
    · exact hpu 2 (by decide)
    · exact hpu 3 (by decide)
    · exact hpu 4 (by decide)
    · exact hpu 5 (by decide)
    · refine (hW 48 (by decide)).trans ?_
      rw [h48]
      show EE.load 0 48 8 = _
      rw [load_eq rfl hPm (by decide)]
      exact congrArg _ (below_add _ _)

/-- `wA`'s environment from `At10`. -/
abbrev EA (k : Nat) (m d : MachineData) : Env := Env.ofMachine d (RA m) (fun _ => 0) (Host.addrOf (k + 35)).toBitVec

omit [XHostV] in
theorem RA_wf {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) {ret : BitVec 64} :
    (Env.ofMachine d (RA m) (fun _ => 0) ret).WF := by
  have g := hpre.geo
  have hl := hpre.kLo
  have gpb := g.pb
  have gt := g.t
  have gtop := g.top
  have gl := g.l
  have ok := hpre.ok
  have oh := hpre.oh
  have hk' := hpre.hk
  have onw := hpre.oNw
  have hnw := hpre.hNw
  unfold Apart at ok oh hk'
  unfold NoWrap at onw hnw
  obtain ⟨m0, -⟩ := stk hpre hk (b := L m) (n := 224) (by omega) (by omega)
  obtain ⟨m1, -⟩ := stk hpre hk (b := PB m) (n := 56) (by omega) (by omega)
  have m2 := hpre.oMap.of_kept hk
  have m3 := hpre.hMap.of_kept hk
  env_wf

/-- **The empty vector's return**, `n = 0`: `out` is `(0, 32, 0)`. -/
theorem ret0 {k : Nat} {m : MachineData} (hpre : Pre m) {st st' : MachineState} (h10 : At10 k m st)
    (hn : nOf m = 0) (hm' : Match (EA k m st.data) wA.S0 st'.data)
    (hpc' : st'.pc = Int64.ofBitVec ((Sym.load 1 48 8).eval (EA k m st.data))) : Ret m st' := by
  have hwf : (EA k m st.data).WF := RA_wf hpre h10.cf.kept
  ok_split wA_ok with hsp0 hpop0 ho0 ho8 ho16 hww0 hreg0 hdi2 hsi2 hdx2 hsp2 hbx2 hbp2 h122 h132 h142 h152 hww2
    hreg2
  have g := hpre.geo
  have hl := hpre.kLo
  have gpb := g.pb
  have gt := g.t
  have gtop := g.top
  obtain ⟨hPm, -⟩ := stk hpre h10.cf.kept (b := PB m) (n := 56) (by omega) (by omega)
  have hWo : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym wA.S0.mem 2 o 8).eval (EA k m st.data) := fun o ho =>
    hm'.word hwf (r := 2) (sz := 24) (by rw [hreg0]; rfl) rfl ho
  have hf : SameOutside st.data.dmem st'.data.dmem (fun q => InRange (T m) (stack + 304) q ∨ InRange (outOf m) 24 q) :=
    (hm'.sameOutside_within hwf hww0).mono fun q h => frameA hpre (by decide) h
  have hb : blk m st'.data = BitVec.ofNat 64 32 := by unfold blk; rw [hWo 8 (by decide), ho8]; rfl
  have hft := h10.frame.trans hf
  refine ⟨exit_ret (r := 1) rfl hPm (o := 48) (by decide) (h10.cf.word_at (by simp [ws])) hpc',
    exit_rsp hm' (r := 1) rfl hsp0 (k := 56) (pb_ret g (by omega)), ?_, ?_, fun _ => ⟨hb, ?_⟩, fun h => absurd hn h,
    ?_, exit_saved hm' (r := 1) rfl hPm hpop0 (fun p hp => ?_) (fun q hq hq' => ?_), h10.cf.kept.trans (hm'.kept hwf),
    hm'.df.trans h10.cf.df⟩
  · have h := hWo 0 (by decide)
    rw [BitVec.add_zero] at h
    rw [h, ho0, hn]
    rfl
  · rw [hWo 16 (by decide), ho16, hn]
    rfl
  · refine MallocKit.live_eq hft fun i hi hx => ?_
    have b0 := base_nw (self := ‹AllocModel›)
    have kG := hpre.kG
    have oG := hpre.oG
    have onw := hpre.oNw
    unfold NoWrap at b0 onw
    unfold Apart at kG oG
    rcases hx with hx | hx | hx
    · rw [inRange_iff (hpre.kNw.mono (Nat.add_le_add_left (by decide) _)), toNat_add_ofNat _ _ (by omega)] at hx
      omega
    · rw [inRange_iff (hpre.kNw.mono (Nat.add_le_add_left (by decide) _)), toNat_add_ofNat _ _ (by omega)] at hx
      omega
    · rw [inRange_iff hpre.oNw, toNat_add_ofNat _ _ (by omega)] at hx
      omega
  · refine hft.mono fun q hq => ?_
    rcases hq with hq | hq | hq
    · exact .inr (.inr (.inr hq))
    · exact .inr (.inr (.inr hq))
    · exact .inl hq
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, h10.cf.word_at (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pops]) hq'

omit [XHostV] in
/-- Writes in the stack below the return address or in `out` keep the registry. -/
theorem liveTO {m : MachineData} (hpre : Pre m) {d d' : DataMem}
    (hf : SameOutside d d' (fun q => InRange (T m) (stack + 304) q ∨ InRange (outOf m) 24 q)) :
    ∀ q, live d' q = live d q :=
  MallocKit.live_eq hf fun i hi hx => by
    have b0 := base_nw (self := ‹AllocModel›)
    have kG := hpre.kG
    have oG := hpre.oG
    have onw := hpre.oNw
    unfold NoWrap at b0 onw
    unfold Apart at kG oG
    rcases hx with hx | hx
    · rw [inRange_iff (hpre.kNw.mono (Nat.add_le_add_left (by decide) _)), toNat_add_ofNat _ _ (by omega)] at hx
      omega
    · rw [inRange_iff hpre.oNw, toNat_add_ofNat _ _ (by omega)] at hx
      omega

omit [XHostV] in
/-- A word of the header: the caller's while nothing in `Wr` covers it. -/
theorem hdr_word {m : MachineData} (hpre : Pre m) {p : BitVec 64} {d : DataMem} (hf : SameOutside m.dmem d (Wr m p))
    (hF : Fresh m.dmem d p (128 * nOf m)) {o : Nat} (ho : o + 8 ≤ 24) :
    word d (hdr m + BitVec.ofNat 64 o) = word m.dmem (hdr m + BitVec.ofNat 64 o) := by
  refine hf.word fun i hi hx => ?_
  have hnw := hpre.hNw
  unfold NoWrap at hnw
  have ha : (hdr m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (hdr m).toNat + o + i := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  have oh := hpre.oh
  have hk := hpre.hk
  have hG := hpre.hG
  have b0 := base_nw (self := ‹AllocModel›)
  have tn := hpre.kNw
  have fn := hF.1
  unfold NoWrap at b0 tn fn
  unfold Apart at oh hk hG
  rcases hx with hx | hx | hx | hx
  · rw [inRange_iff hpre.oNw, ha] at hx; omega
  · exact RustAlloc.not_fresh hF (hpre.hMap (o + i) (by omega))
      (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx; exact hx)
  · rw [inRange_iff base_nw, ha] at hx; omega
  · rw [inRange_iff (hpre.kNw.mono (Nat.add_le_add_left (by decide) _)), ha] at hx; omega

/-- Back from `posix_memalign` (directive 35): `p` the block at the frame's slot. -/
structure AtB (k : Nat) (m : MachineData) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 35)
  rsp : rspOf st.data = L m + BitVec.ofNat 64 32
  rbp : reg st.data .rbp = PB m + BitVec.ofNat 64 40
  rbx : reg st.data .rbx = outOf m
  r15 : reg st.data .r15 = hdr m
  r12 : reg st.data .r12 = reg m .rcx
  r13 : reg st.data .r13 = BitVec.ofNat 64 (nOf m)
  r14 : reg st.data .r14 = reg m .rdx
  rax : (reg st.data .rax).toNat % 2 ^ 32 = 0
  n0 : nOf m ≠ 0
  cf : CallFrame m (PB m) (ws m) st.data
  l64 : word st.data.dmem (L m + BitVec.ofNat 64 64) = p
  p0 : p ≠ 0
  al : p.toNat % 32 = 0
  fresh : Fresh m.dmem st.data.dmem p (128 * nOf m)
  adds : Adds m.dmem st.data.dmem p (128 * nOf m)
  frame : SameOutside m.dmem st.data.dmem (Wr m p)

/-- **From the call's return**: the traps excluded, the loop's head for element 0, then the loop. -/
theorem fromB {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {p : BitVec 64} {st : MachineState}
    (hB : AtB k m p st) : Eventually (stepX) (Ret m) st := by
  have hk := hB.cf.kept
  have hwf : (Env.ofMachine st.data (RA m) (fun _ => 0) 0).WF := RA_wf hpre hk
  have g := hpre.geo
  have hl := hpre.kLo
  have gl := g.l
  have gt := g.t
  have gpb := g.pb
  have gtop := g.top
  obtain ⟨hLm, -⟩ := stk hpre hk (b := L m) (n := 224) (by omega) (by omega)
  have hal0 : (L m).toNat % 2 ^ 5 = 0 := by omega
  have h0 : Match (Env.ofMachine st.data (RA m) (fun _ => 0) 0) (init [224, 56, 24, 24] [(.rsp, .ptr 0 32),
      (.rbp, .ptr 1 40), (.rbx, .ptr 2 0), (.r15, .ptr 3 0)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 32).symm,
      hB.rbp.trans (eval_ptr rfl 40).symm, hB.rbx.trans (ptr0 rfl).symm, hB.r15.trans (ptr0 rfl).symm, trivial⟩
      trivial trivial trivial
  have hm : Match (Env.ofMachine st.data (RA m) (fun _ => 0) 0) SB st.data := h0.withAlign (by align_omega)
  ok_split wB_ok with hsp2 hpop2 hdx3 hr143 hdv
  obtain ⟨S, hS, hbd⟩ : ∃ S, divState .W64 .r14 wB.S3 = some S ∧ bDiv S = true := by
    revert hdv
    split
    next S hS => exact fun h => ⟨S, hS, h⟩
    next => exact fun h => absurd h (by decide)
  have hw64 : wOf m < 2 ^ 64 := (reg m .rdx).isLt
  have hw := hpre.w0
  refine walk_then hp wB hwf (by walk_ret) hB.pc hm ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun _ ⟨_, hc, _⟩ => ?_, fun ⟨d3, pc3⟩ ⟨hm3, hc, hpc3⟩ => ?_, trivial⟩
  · -- `posix_memalign` failed: excluded.
    exfalso
    have h : (SBool.not (SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rax) (.reg .rax)) (.lit 0))).eval
      (Env.ofMachine st.data (RA m) (fun _ => 0) 0) = true := hc.1
    have hr : (st.data.regs.get64 .rax).toNat % 4294967296 = 0 := hB.rax
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, Env.ofMachine_regs, Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq, BitVec.and_self] at h
    apply h
    apply BitVec.eq_of_toNat_eq
    simp only [low, ext, BitVec.toNat_setWidth, BitVec.toNat_ofNat, show Width.W32.bits = 32 from rfl]
    omega
  · -- A null block: excluded.
    exfalso
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 64 8) (.load 0 64 8)) (.lit 0)).eval
      (Env.ofMachine st.data (RA m) (fun _ => 0) 0) = true := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
    rw [show (Env.ofMachine st.data (RA m) (fun _ => 0) 0).load 0 64 8 = _ from load_eq rfl hLm (by decide),
      hB.l64] at h
    exact hB.p0 h
  · -- No rows: excluded, `n ≠ 0`.
    exfalso
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r12) (.reg .r12)) (.lit 0)).eval
      (Env.ofMachine st.data (RA m) (fun _ => 0) 0) = true := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq,
      Env.ofMachine_regs] at h
    have h' : rowsOf m = 0 := by
      unfold rowsOf
      rw [← hB.r12, show reg st.data .r12 = _ from h]
      rfl
    exact hB.n0 (by unfold nOf; rw [h', Nat.zero_mul])
  · -- The first `DIV`, then the loop.
    simp only [Stop.Ok] at hpc3
    subst hpc3
    have hdp : (divD .W64 .r14 :: code.drop 65).IsInfixAt Host.prog (k + 64) :=
      List.IsInfixAt.trans (show (divD .W64 .r14 :: code.drop 65).IsInfixAt code 64 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    refine Eventually.bind (div_ok rfl hdp hwf hm3 hS ?_ ?_) fun st4 ⟨hm4, hpc4⟩ => loop hp hpre (p := p) _ 0 st4 rfl ?_
    · rw [get_low64, hm3.regs .rdx _ hdx3]
      rfl
    · rw [get_low64, hm3.regs .r14 _ hr143]
      show (reg st.data .r14).toNat ≠ 0
      rw [hB.r14]
      exact Nat.pos_iff_ne_zero.mp hw
    have hbd' := hbd
    unfold bDiv headOk at hbd'
    ok_split hbd' with h9 hsp hbp hbx h13 h14 hmm hax hcx h11 h10 hsi hdi h8 hw40 hw48 hww hreg
    have hf : SameOutside st.data.dmem st4.data.dmem
        (fun q => InRange (T m) (stack + 304) q ∨ InRange (outOf m) 24 q) :=
      (hm4.sameOutside_within hwf hww).mono fun q h => frameA hpre (by decide) h
    have hlv := liveTO hpre hf
    have hk4 := hm4.kept hwf
    have hF := hB.fresh
    have hW : ∀ o, o + 8 ≤ 224 → word st4.data.dmem (L m + BitVec.ofNat 64 o) =
        (loadSym S.mem 0 o 8).eval (Env.ofMachine st.data (RA m) (fun _ => 0) 0) := fun o ho =>
      hm4.word hwf (r := 0) (sz := 224) (by rw [hreg]; rfl) rfl ho
    refine ⟨hpc4.trans (congrArg Host.addrOf (Nat.add_assoc k 64 1)), Nat.pos_of_ne_zero hB.n0, ?_, hm4.regs .rcx _ hcx,
      (hm4.regs .r11 _ h11).trans (by rw [Nat.zero_mod]; rfl), ?_, hm4.regs .r9 _ h9,
      (hm4.regs .r14 _ h14).trans hB.r14, (hm4.regs .r13 _ h13).trans hB.r13,
      (hm4.regs .r8 _ h8).trans ((load_eq rfl (hpre.hMap.of_kept hk) (by decide)).trans
        (hdr_word hpre hB.frame hF (by decide))),
      (hm4.regs .rdi _ hdi).trans ((load_eq rfl (hpre.hMap.of_kept hk) (by decide)).trans
        (hdr_word hpre hB.frame hF (by decide))), ?_,
      (hm4.regs .rbx _ hbx).trans (ptr0 rfl), (hm4.regs .rbp _ hbp).trans (eval_ptr rfl 40),
      (hm4.regs .rsp _ hsp).trans (eval_ptr rfl 32), (hm4.vregs .mm0 _ hmm).trans (zeroV_eval _ _),
      hB.cf.walk hm4 hwf hww (r := 1) (sz := 56) rfl rfl ?_,
      (hW 40 (by decide)).trans (by rw [hw40]; exact hB.r13),
      (hW 48 (by decide)).trans (by rw [hw48]; exact (load_eq rfl hLm (by decide)).trans hB.l64), hB.p0, hB.al,
      ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk4, hF.2.2.2⟩,
      ⟨by rw [hlv]; exact hB.adds.1, fun q hq => (hlv q).trans (hB.adds.2 q hq),
          hB.adds.3⟩, fun u hu => absurd hu (by omega),
      (hB.frame.trans hf).mono fun q h => ?_⟩
    · refine (hm4.regs .rax _ hax).trans ?_
      show BinOp.apply .udiv .W64 (BitVec.ofNat 64 0) (reg st.data .r14) = _
      rw [Nat.zero_div]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.zero_udiv
    · refine (hm4.regs .r10 _ h10).trans ?_
      show (if CmpOp.apply .eq .W64 (BitVec.ofNat 64 1) (reg st.data .r14) then BitVec.ofNat 64 0
        else BitVec.ofNat 64 1) = _
      rw [hB.r14]
      simp only [CmpOp.apply, low_W64]
      rw [bv_beq_ofNat (by decide)]
      show (if decide (1 = wOf m) = true then BitVec.ofNat 64 0 else BitVec.ofNat 64 1) = _
      by_cases h1 : 1 = wOf m
      · rw [← h1]
        rfl
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.mod_eq_of_lt (by omega)]
    · refine (hm4.regs .rsi _ hsi).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) ((Env.ofMachine st.data (RA m) (fun _ => 0) 0).load 0 64 8) = _
      rw [load_eq rfl hLm (by decide), hB.l64]
      simp only [BinOp.apply, low_W64, ext_W64, Nat.mul_zero, BitVec.add_zero]
      exact BitVec.add_comm _ _
    · intro q hq hne b sz' hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      unfold Apart
      dsimp only
      omega
    · rcases h with h | h | h
      · exact h
      · exact .inr (.inr (.inr h))
      · exact .inl h

omit [XHostV] [AllocModel] in
/-- `rows * width` as the binary multiplies it. -/
theorem mul_val (m : MachineData) : BinOp.apply .mul .W64 (reg m .rcx) (reg m .rdx) = BitVec.ofNat 64 (nOf m) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rfl

omit [XHostV] in
theorem n57 {m : MachineData} (hpre : Pre m) : nOf m < 2 ^ 57 := by
  have := hpre.nb
  omega

omit [XHostV] in
/-- `posix_memalign`'s window: 24 above the frame's base, `stack` below. -/
theorem win_nat {m : MachineData} (hpre : Pre m) {d : MachineData} (hsp : rspOf d = L m + BitVec.ofNat 64 24) :
    (win d).toNat = (L m).toNat + 24 - stack ∧ (L m).toNat + 24 ≥ stack ∧ (T m).toNat ≤ (L m).toNat + 24 - stack ∧
      (L m).toNat + 224 ≤ (PB m).toNat ∧ (PB m).toNat + 56 = (T m).toNat + (stack + 312) := by
  have g := hpre.geo
  have hl := hpre.kLo
  have gl := g.l
  have gt := g.t
  have gpb := g.pb
  have gtop := g.top
  have hL24 : (L m + BitVec.ofNat 64 24).toNat = (L m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  refine ⟨?_, by omega, by omega, by omega, by omega⟩
  unfold win
  rw [hsp, toNat_below (by omega), hL24]

omit [XHostV] in
theorem pm_pre {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hsp : rspOf d = L m + BitVec.ofNat 64 24) (hdi : reg d .rdi = L m + BitVec.ofNat 64 64) (hdf : d.df = false) :
    PosixMemalignPre d := by
  obtain ⟨hw, h1, h2, h3, h4⟩ := win_nat hpre hsp
  have hL64 : (L m + BitVec.ofNat 64 64).toNat = (L m).toNat + 64 := toNat_add_ofNat _ _ (by
    have := hpre.geo.top; omega)
  have kG := hpre.kG
  unfold Apart at kG
  obtain ⟨wm, wn⟩ := stk hpre hk (b := win d) (n := stack + 8) (by omega) (by omega)
  obtain ⟨pm, pn⟩ := stk hpre hk (b := L m + BitVec.ofNat 64 64) (n := 8) (by omega) (by omega)
  refine ⟨⟨by rw [hsp]; have := hpre.geo.top; rw [toNat_add_ofNat _ _ (by omega)]; omega, wm, wn, ?_, hdf⟩,
    by rw [hdi]; exact pm, by rw [hdi]; exact pn, ?_, ?_⟩
  · unfold Apart; omega
  · rw [hdi]; unfold Apart; omega
  · rw [hdi]; unfold Apart; omega

omit [XHostV] in
/-- `posix_memalign`'s frame misses the pushes and the return address. -/
theorem pm_avoid {m : MachineData} (hpre : Pre m) {d d' : MachineData} (hk : Kept m.dmem d.dmem)
    (hsp : rspOf d = L m + BitVec.ofNat 64 24) {p : BitVec 64} {n : Nat} (hF : Fresh d.dmem d'.dmem p n) :
    ∀ pr ∈ ws m, ∀ j < 8, ¬((InRange (L m + BitVec.ofNat 64 64) 8 (PB m + BitVec.ofNat 64 pr.1 + BitVec.ofNat 64 j) ∨
      InRange p n (PB m + BitVec.ofNat 64 pr.1 + BitVec.ofNat 64 j)) ∨
      InRange base size (PB m + BitVec.ofNat 64 pr.1 + BitVec.ofNat 64 j) ∨
      InRange (win d) stack (PB m + BitVec.ofNat 64 pr.1 + BitVec.ofNat 64 j)) := by
  intro pr hpr j hj hx
  obtain ⟨hw, h1, h2, h3, h4⟩ := win_nat hpre hsp
  have hL64 : (L m + BitVec.ofNat 64 64).toNat = (L m).toNat + 64 := toNat_add_ofNat _ _ (by
    have := hpre.geo.top; omega)
  have kG := hpre.kG
  have b0 := base_nw (self := ‹AllocModel›)
  have tn := hpre.kNw
  unfold NoWrap at b0 tn
  unfold Apart at kG
  obtain ⟨hPm, -⟩ := stk hpre hk (b := PB m) (n := 56) (by omega) (by omega)
  have ho : pr.1 ≤ 48 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have ha : (PB m + BitVec.ofNat 64 pr.1 + BitVec.ofNat 64 j).toNat = (PB m).toNat + pr.1 + j := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  have wn : NoWrap (win d) stack := by unfold NoWrap; omega
  have pn : NoWrap (L m + BitVec.ofNat 64 64) 8 := by unfold NoWrap; omega
  rcases hx with (hx | hx) | hx | hx
  · rw [inRange_iff pn, hL64, ha] at hx; omega
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    exact RustAlloc.not_fresh hF (hPm _ (by omega)) hx
  · rw [inRange_iff base_nw, ha] at hx; omega
  · rw [inRange_iff wn, hw, ha] at hx; omega

omit [XHostV] in
/-- `posix_memalign`'s frame lies in `Wr`. -/
theorem pm_wr {m : MachineData} (hpre : Pre m) {d : MachineData} (hsp : rspOf d = L m + BitVec.ofNat 64 24)
    {p : BitVec 64} {q : BitVec 64}
    (h : (InRange (L m + BitVec.ofNat 64 64) 8 q ∨ InRange p (128 * nOf m) q) ∨ InRange base size q ∨
      InRange (win d) stack q) : Wr m p q := by
  obtain ⟨hw, h1, h2, h3, h4⟩ := win_nat hpre hsp
  have hL64 : (L m + BitVec.ofNat 64 64).toNat = (L m).toNat + 64 := toNat_add_ofNat _ _ (by
    have := hpre.geo.top; omega)
  have wn : NoWrap (win d) stack := by unfold NoWrap; have := hpre.geo.top; omega
  have pn : NoWrap (L m + BitVec.ofNat 64 64) 8 := by unfold NoWrap; have := hpre.geo.top; omega
  rcases h with (h | h) | h | h
  · rw [inRange_iff pn, hL64] at h
    exact wr_T hpre _ (by omega) (by omega)
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · rw [inRange_iff wn, hw] at h
    exact wr_T hpre _ (by omega) (by omega)

/-- **`posix_memalign(32, 128 n)`**, then the head of the loop (`fromB`). -/
theorem pmCall {k : Nat} (hp : Placed code k)
    (hpm : Spec (Labels.label "posix_memalign") PosixMemalignPre RustAllocNN.PmOk) {m : MachineData} (hpre : Pre m)
    {st st1 : MachineState} (h10 : At10 k m st) (hn : nOf m ≠ 0) (hm1 : Match (EA k m st.data) wA.S2 st1.data)
    (hpc1 : Stop.Ok (EA k m st.data) k st1 (.call "posix_memalign" 35)) : Eventually (stepX) (Ret m) st1 := by
  have hwf : (EA k m st.data).WF := RA_wf hpre h10.cf.kept
  ok_split wA_ok with hsp0 hpop0 ho0 ho8 ho16 hww0 hreg0 hdi2 hsi2 hdx2 hsp2 hbx2 hbp2 h122 h132 h142 h152 hww2
    hreg2
  have hk01 : Kept m.dmem st1.data.dmem := h10.cf.kept.trans (hm1.kept hwf)
  have hf1 : SameOutside st.data.dmem st1.data.dmem
      (fun q => InRange (T m) (stack + 304) q ∨ InRange (outOf m) 24 q) :=
    (hm1.sameOutside_within hwf hww2).mono fun q h => frameA hpre (by decide) h
  have hrsp1 : rspOf st1.data = L m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ hsp2).trans (eval_ptr rfl 24)
  have hrdi1 : reg st1.data .rdi = L m + BitVec.ofNat 64 64 := (hm1.regs .rdi _ hdi2).trans (eval_ptr rfl 64)
  have hrsi1 : reg st1.data .rsi = BitVec.ofNat 64 32 := hm1.regs .rsi _ hsi2
  have hrdx1 : (reg st1.data .rdx).toNat = 128 * nOf m := by
    have h57 := n57 hpre
    rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx2]
    show (BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (reg st.data .rcx) (reg st.data .rdx))
      (BitVec.ofNat 64 7)).toNat = _
    rw [h10.rcx, h10.rdx, mul_val]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      show shiftCount Width.W64 7#64 = 7 from rfl, Nat.shiftLeft_eq]
    omega
  have cf1 : CallFrame m (PB m) (ws m) st1.data := h10.cf.walk hm1 hwf hww2 (r := 1) (sz := 56) rfl rfl
    fun q hq hne b sz' hb => by
      obtain ⟨-, -, -, h4, -⟩ := win_nat hpre hrsp1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb) <;> unfold Apart <;>
        dsimp only <;> omega
  refine call_leaf hpc1 hpm (pm_pre hpre hk01 hrsp1 hrdi1 (hm1.df.trans (h10.cf.df.trans hpre.df)))
    fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨⟨hok, -, hsv⟩, h32⟩ := hq
  obtain ⟨hp0, hF, hal, hadd, hfr⟩ := hok h32
  rw [hrdi1] at hp0 hF hal hadd hfr
  rw [hrdx1] at hF hadd hfr
  rw [hrsi1] at hal
  refine fromB hp hpre (p := word st2.data.dmem (L m + BitVec.ofNat 64 64)) ⟨hpc2, ?_,
    (hsv.1 .rbp rfl).trans ((hm1.regs .rbp _ hbp2).trans (eval_ptr rfl 40)),
    (hsv.1 .rbx rfl).trans ((hm1.regs .rbx _ hbx2).trans (ptr0 rfl)),
    (hsv.1 .r15 rfl).trans ((hm1.regs .r15 _ h152).trans (ptr0 rfl)),
    (hsv.1 .r12 rfl).trans ((hm1.regs .r12 _ h122).trans h10.rcx), ?_,
    (hsv.1 .r14 rfl).trans ((hm1.regs .r14 _ h142).trans h10.rdx), h32, hn,
    cf1.call hsv hfr (pm_avoid hpre hk01 hrsp1 hF), rfl, hp0, hal (by decide) (by decide),
    ⟨hF.1, fun i hi => ?_, hF.2.2.1, hF.2.2.2⟩,
    ⟨hadd.1, fun q hq => (hadd.2 q hq).trans ((liveTO hpre hf1 q).trans (liveT hpre h10.frame q)),
      ((liveTO hpre hf1 _).trans (liveT hpre h10.frame _)).symm.trans hadd.3⟩,
    ((h10.frame.trans hf1).trans hfr).mono fun q h => ?_⟩
  · rw [hsp2, hrsp1, BitVec.add_assoc]
    rfl
  · refine (hsv.1 .r13 rfl).trans ((hm1.regs .r13 _ h132).trans ?_)
    show BinOp.apply .mul .W64 (reg st.data .rcx) (reg st.data .rdx) = _
    rw [h10.rcx, h10.rdx, mul_val]
  · rcases hm : m.dmem.get? (word st2.data.dmem (L m + BitVec.ofNat 64 64) + BitVec.ofNat 64 i) with _ | x
    · rfl
    · have := hk01 _ (by rw [hm]; rfl)
      rw [hF.2.1 i hi] at this
      exact absurd this (by decide)
  · have tn := hpre.kNw.mono (n' := stack + 304) (Nat.add_le_add_left (by decide) _)
    rcases h with (h | h | h) | h
    · exact wr_T hpre _ ((inRange_iff tn).mp h).1 ((inRange_iff tn).mp h).2
    · exact wr_T hpre _ ((inRange_iff tn).mp h).1 ((inRange_iff tn).mp h).2
    · exact .inl h
    · exact pm_wr hpre hrsp1 h

/-- **From directive 10**: the size's checks, then the empty vector or `posix_memalign`. -/
theorem fromA {k : Nat} (hp : Placed code k)
    (hpm : Spec (Labels.label "posix_memalign") PosixMemalignPre RustAllocNN.PmOk) {m : MachineData} (hpre : Pre m)
    {st : MachineState} (h10 : At10 k m st) : Eventually (stepX) (Ret m) st := by
  have hwf : (EA k m st.data).WF := RA_wf hpre h10.cf.kept
  have g := hpre.geo
  have hl := hpre.kLo
  have gl := g.l
  have hal0 : (L m).toNat % 2 ^ 5 = 0 := by omega
  have h57 := n57 hpre
  have hw := hpre.w0
  have h0 : Match (EA k m st.data) (init [224, 56, 24, 24] [(.rsp, .ptr 0 32), (.rbp, .ptr 1 40), (.rdi, .ptr 2 0),
      (.rsi, .ptr 3 0)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨h10.rsp.trans (eval_ptr rfl 32).symm,
      h10.rbp.trans (eval_ptr rfl 40).symm, h10.rdi.trans (ptr0 rfl).symm, h10.rsi.trans (ptr0 rfl).symm, trivial⟩
      trivial trivial trivial
  have hm : Match (EA k m st.data) SA st.data := h0.withAlign (by align_omega)
  have hnS : nS.eval (EA k m st.data) = BitVec.ofNat 64 (nOf m) := by
    show BinOp.apply .mul .W64 (reg st.data .rcx) (reg st.data .rdx) = _
    rw [h10.rcx, h10.rdx, mul_val]
  have hbS : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 bS bS) (.lit 0)).eval (EA k m st.data) = b →
      (b = true ↔ nOf m = 0) := by
    intro b hb
    have e : bS.eval (EA k m st.data) = BitVec.ofNat 64 (128 * nOf m) := by
      show BinOp.apply .shl .W64 (nS.eval (EA k m st.data)) (BitVec.ofNat 64 7) = _
      rw [hnS]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        show shiftCount Width.W64 7#64 = 7 from rfl, Nat.shiftLeft_eq]
      omega
    have e2 : (SBool.cmp .eq .W64 (.bin .and .W64 bS bS) (.lit 0)).eval (EA k m st.data) =
        (BitVec.ofNat 64 (128 * nOf m) == BitVec.ofNat 64 0) := by
      show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (bS.eval _) (bS.eval _)) (BitVec.ofNat 64 0) = _
      rw [e]
      simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    rw [← hb, e2, bv_beq_ofNat (by omega)]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq]
    omega
  have hrows : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rcx) (.reg .rcx)) (.lit 0)).eval
      (EA k m st.data) = b → (b = true ↔ rowsOf m = 0) := by
    intro b hb
    have e2 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rcx) (.reg .rcx)) (.lit 0)).eval (EA k m st.data) =
        (reg m .rcx == BitVec.ofNat 64 0) := by
      show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .rcx) (reg st.data .rcx)) (BitVec.ofNat 64 0) = _
      rw [h10.rcx]
      simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    rw [← hb, e2]
    unfold rowsOf
    constructor
    · intro h
      rw [beq_iff_eq.mp h]
      rfl
    · intro h
      exact beq_iff_eq.mpr (BitVec.eq_of_toNat_eq h)
  refine walk_then hp wA hwf (by walk_ret) h10.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (ret0 hpre h10 ?_ hm' hpc'),
    fun _ ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => pmCall hp hpm hpre h10 ?_ hm1 hpc1,
    fun _ ⟨_, hc, _⟩ => ?_, trivial⟩
  · have h := (hrows _ hc.1).mp rfl
    unfold nOf
    rw [h, Nat.zero_mul]
  · exfalso
    have h1 : rowsOf m ≠ 0 := fun h => absurd ((hrows _ hc.1).mpr h) (by decide)
    have h2 := (hbS _ hc.2.1).mp rfl
    unfold nOf at h2
    rcases Nat.mul_eq_zero.mp h2 with h | h
    · exact h1 h
    · omega
  · exact fun h => absurd ((hbS _ hc.1).mpr h) (by decide)
  · exfalso
    have h : cBig.eval (EA k m st.data) = false := hc.1
    rw [cBig_true _ (by rw [hnS, BitVec.toNat_ofNat]; omega) (by rw [hnS, BitVec.toNat_ofNat]; have := hpre.nb; omega)]
      at h
    exact absurd h (by decide)

/-- **`constraints::unpack`**: libc's `posix_memalign` with success assumed. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hpm : Spec (Labels.label "posix_memalign") PosixMemalignPre RustAllocNN.PmOk) :
    Spec (Host.addrOf k) Pre Post := fun _ hpre =>
  Eventually.bind (entry hp hpre) fun _ h10 => fromA hp hpm hpre h10

end

end

end X86.Pilot.Unpack
