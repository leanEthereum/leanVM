module

public import X86.Pilot.StackOpenBasis479Defs
public import X86.Pilot.StackOpenBasis353C
public import X86.Pilot.StackOpenBasisKitW
public import X86.Pilot.StackOpenWalksO
public import X86.Pilot.NewCall0XChKit

/-!
# `stack_open::open`'s basis: the walk to claim `c`'s rows' `eq_part` (`walk479`)

Walk `StackOpenWalksO.w479` (`lambda_c` from the powers' element, region 1: frame 8 its low word, R15 its high word)
to cut 486, then `w486c` (a point claim: its slot and its `StackClaim`) or `w486o` (the OOD claim at frame 1056) to the
call. `C479` is the machine at the call: RDI frame 688, RSI:RDX the point, RCX the offset, R8:R9 `lane_vars..log_n`.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksO X86.Code.F.Stack_open_open X86.Pilot.StackOpenHead
  X86.Pilot.StackOpenBasis309

@[expose] public section

section
variable [XHost] [AllocModel]

/-- Claim `c`'s `lambda` in the powers' block: `16 (p + c)` bytes in. -/
def lamP (m : MachineData) (d : DataMem) (c : Nat) : BitVec 64 := at' (ptrAt d (at' (B m) 1128)) (16 * (nPts m + c))

/-- **The machine at claim `c`'s rows' `eq_part` call.** -/
structure C479 (K : Nat) (m : MachineData) (c : Nat) (st : MachineState) (d : MachineData) : Prop where
  rsp : rspOf d = G m + BitVec.ofNat 64 24
  rdi : reg d .rdi = at' (B m) 688
  rsi : reg d .rsi = ptrAt m.dmem (clE m c)
  rdx : reg d .rdx = word m.dmem (at' (clE m c) 16)
  rcx : reg d .rcx = word m.dmem (at' (clE m c) 24)
  r8 : reg d .r8 = BitVec.ofNat 64 (lvOf m)
  r9 : reg d .r9 = BitVec.ofNat 64 (logN m)
  r15 : reg d .r15 = word st.data.dmem (at' (lamP m st.data.dmem c) 8)
  cf : CallFrame (mE m) (B m) (svWs m) d
  kp : Kept st.data.dmem d.dmem
  fb : SameOutside st.data.dmem d.dmem fun q =>
    InRange (G m + BitVec.ofNat 64 24) 8 q ∨ InRange (G m + BitVec.ofNat 64 40) 8 q ∨
      InRange (G m + BitVec.ofNat 64 88) 8 q
  w8 : word d.dmem (at' (B m) 8) = word st.data.dmem (lamP m st.data.dmem c)
  w56 : word d.dmem (at' (B m) 56) = BitVec.ofNat 64 c
  df : d.df = st.data.df

/-- A stack byte is data memory in the erased entry. -/
theorem stk_mE {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {q : BitVec 64}
    (hs : InRange (Stack K m).1 (Stack K m).2 q) : ((mE m).dmem.get? q).isSome := by
  have hx : ¬OutX m q := fun hx => by
    have := hpre.stkX q hs
    exact hx.elim this.1 this.2
  rw [mE_out hx]
  exact stack_some hpre hs

/-- **Claim `c`'s `lambda`'s bytes**: mapped, not wrapping, none in the erased entry, apart from the registry. -/
theorem lam_blk {C : Callees} {K : Nat} {m : MachineData} {lam : V} {phi : List V} {st : MachineState}
    (fx : FixB C K m lam phi st) {c : Nat} (hc : c < clN m + 1) :
    Mapped st.data.dmem (lamP m st.data.dmem c) 16 ∧ NoWrap (lamP m st.data.dmem c) 16 ∧
      (∀ q, InRange (lamP m st.data.dmem c) 16 q → (mE m).dmem.get? q = none) ∧
      Apart (lamP m st.data.dmem c) 16 base size := by
  have hl : lenAt st.data.dmem (at' (B m) 1128) = nPts m + (clN m + 1) := by
    have := congrArg List.length fx.lams
    simp only [vecE, esAt, lamsOf, powersE, List.length_map, List.length_range, claimsOf_len, ringOf_len] at this
    exact this
  have hle := fx.lamO.vec.le
  have h0 : capAt st.data.dmem (at' (B m) 1128) ≠ 0 := by omega
  obtain ⟨-, -, oM, oN, oA, -⟩ := fx.lamO.vec.own h0
  have ho : 16 * (nPts m + c) + 16 ≤ capAt st.data.dmem (at' (B m) 1128) * 16 := by omega
  refine ⟨oM.shift ho, nw_sub oN ho, fun q hq => fx.lamO.fr h0 q (inR_shift hq ho), apart_sub oA oN ho⟩

/-- A walk's write `[o, e)` of the frame region is a range from `G`. -/
theorem inR_G {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {o e : Nat} (he : e ≤ 5456)
    {q : BitVec 64} (h1 : (G m).toNat + o ≤ q.toNat) (h2 : q.toNat < (G m).toNat + e) :
    InRange (G m + BitVec.ofNat 64 o) (e - o) q := by
  obtain ⟨-, hG, -, -, h0, h8⟩ := geo hpre
  rw [inRange_add_iff (by omega)]
  omega

/-- **Cut 486**: `lambda_c` loaded (R15 its high word, frame 8 its low word), RDX `c`. -/
structure D486 (K k : Nat) (m : MachineData) (c : Nat) (st st1 : MachineState) : Prop where
  pc : st1.pc = Host.addrOf (k + 486)
  rsp : st1.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32
  rdx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 c
  r15 : st1.data.regs.get64 .r15 = word st.data.dmem (at' (lamP m st.data.dmem c) 8)
  w8 : word st1.data.dmem (G m + BitVec.ofNat 64 40) = word st.data.dmem (lamP m st.data.dmem c)
  kp : Kept st.data.dmem st1.data.dmem
  fS : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 40) 8)
  cf : CallFrame (mE m) (B m) (svWs m) st1.data
  df : st1.data.df = st.data.df

/-- Frame 8's bytes are the stack's. -/
theorem stk40 {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {q : BitVec 64}
    (h : InRange (G m + BitVec.ofNat 64 40) 8 q) : InStk K m q :=
  stkR hpre (o := 8) (n := 8) (by decide) (by rw [aG hpre]; exact h)

/-- The frame words outside 8 to 16 at cut 486 are as at cut 479. -/
theorem D486.word {K k : Nat} {C : Callees} {m : MachineData} (hpre : Pre C K m) {c : Nat} {st st1 : MachineState}
    (d : D486 K k m c st st1) {o : Nat} (h1 : o + 8 ≤ 5424) (h2 : o + 8 ≤ 8 ∨ 16 ≤ o) :
    word st1.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) := by
  obtain ⟨-, hG, -, -, h0, h8⟩ := geo hpre
  obtain ⟨-, fN, -⟩ := frameP hpre (o := o) (n := 8) h1 (by decide)
  have e := frame_nat' hpre (o := o) (by omega)
  refine word_congr fun j hj => d.fS _ fun h => ?_
  have hj' := inRange_add fN hj
  rw [inRange_iff fN, e] at hj'
  rw [inRange_add_iff (by omega)] at h
  omega

/-- What the second walk keeps and writes, to `C479`. -/
theorem c479_of {C : Callees} {K k : Nat} {m : MachineData} (hpre : Pre C K m) {c : Nat}
    {st st1 st2 : MachineState} (d : D486 K k m c st st1)
    (hf2 : SameOutside st1.data.dmem st2.data.dmem fun q => ∃ p ∈ [((0 : Nat), (24 : Nat), (32 : Nat)), (0, 88, 96)],
      (G m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + p.2.2)
    (hk2 : Kept st1.data.dmem st2.data.dmem) (hdf : st2.data.df = st1.data.df)
    (hsp : rspOf st2.data = G m + BitVec.ofNat 64 24)
    (h56 : word st2.data.dmem (G m + BitVec.ofNat 64 88) = BitVec.ofNat 64 c)
    (hr15 : st2.data.regs.get64 .r15 = st1.data.regs.get64 .r15)
    (rdi : reg st2.data .rdi = at' (B m) 688) (rsi : reg st2.data .rsi = ptrAt m.dmem (clE m c))
    (rdx : reg st2.data .rdx = word m.dmem (at' (clE m c) 16))
    (rcx : reg st2.data .rcx = word m.dmem (at' (clE m c) 24))
    (r8 : reg st2.data .r8 = BitVec.ofNat 64 (lvOf m)) (r9 : reg st2.data .r9 = BitVec.ofNat 64 (logN m)) :
    C479 K m c st st2.data := by
  have hf2' : SameOutside st1.data.dmem st2.data.dmem fun q =>
      InRange (G m + BitVec.ofNat 64 24) 8 q ∨ InRange (G m + BitVec.ofNat 64 88) 8 q := fun q h =>
    hf2 q fun ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact h (.inl (inR_G hpre (o := 24) (e := 32) (by decide) h1 h2))
      · exact h (.inr (inR_G hpre (o := 88) (e := 96) (by decide) h1 h2))
  have hcf := cf_keepG hpre d.cf hf2 (by decide) hdf hk2
  have w40 : word st2.data.dmem (G m + BitVec.ofNat 64 40) = word st1.data.dmem (G m + BitVec.ofNat 64 40) := by
    obtain ⟨-, hG, -, -, h0, h8⟩ := geo hpre
    refine word_congr fun j hj => hf2' _ fun h => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    rcases h with h | h <;> rw [inRange_add_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h <;> omega
  refine ⟨hsp, rdi, rsi, rdx, rcx, r8, r9, hr15.trans d.r15, hcf, d.kp.trans hk2, fun q h =>
    (hf2' q fun h' => h (h'.elim .inl fun h'' => .inr (.inr h''))).trans (d.fS q fun h' => h (.inr (.inl h'))),
    ?_, ?_, hdf.trans d.df⟩
  · rw [aG hpre]; exact w40.trans d.w8
  · rw [aG hpre]; exact h56

/-- **A point claim's walk from cut 486 to `eq_part`.** -/
theorem walk486c {C : Callees} {K k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre C K m) {lam : V}
    {phi : List V} {c : Nat} {st st1 : MachineState} (a : At479 C K k m lam phi c st) (hc : c < clN m)
    (d : D486 K k m c st st1) {R : MachineState → Prop}
    (cont : ∀ st2, C479 K m c st st2.data →
      st2.pc = Labels.label NC36Model.eqPL ∧ retOf st2.data = Host.addrOf (k + 496) → Eventually stepX R st2) :
    Eventually stepX R st1 := by
  have fx := a.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, -⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept.trans d.kp
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  have hcl := clN_lt hpre
  have hb := fx.clv.blk
  have hbn := hb.nw
  unfold NoWrap at hbn
  have w296 := d.word hpre (o := 296) (by decide) (by decide)
  have eS : (at' (word st.data.dmem (at' (B m) 296)) (8 * c)).toNat =
      (word st.data.dmem (at' (B m) 296)).toNat + 8 * c := toNat_add_ofNat _ _ (by omega)
  obtain ⟨sM, sN⟩ := part_ok hb.map hb.nw d.kp (b := at' (word st.data.dmem (at' (B m) 296)) (8 * c))
    (n := 8) (by omega) (by omega)
  have hsl : ∀ q, InRange (at' (word st.data.dmem (at' (B m) 296)) (8 * c)) 8 q →
      InRange (word st.data.dmem (at' (B m) 296)) ((clN m + 1) * 8) q := fun q h => inR_shift (o := 8 * c) h (by omega)
  have oC : RO K m (clP m) (32 * clN m) := hpre.ro .claims trivial
  obtain ⟨cM, cN, cS, -, -⟩ := oC
  have cN' := cN
  unfold NoWrap at cN'
  have eC : (at' (clP m) (32 * c)).toNat = (clP m).toNat + 32 * c := toNat_add_ofNat _ _ (by omega)
  obtain ⟨tM0, tN⟩ := part_ok cM cN (Kept.refl _) (b := at' (clP m) (32 * c)) (n := 32) (by omega) (by omega)
  have hcin : ∀ q, InRange (at' (clP m) (32 * c)) 32 q → InRange (clP m) (32 * clN m) q :=
    fun q h => inR_shift (o := 32 * c) h (by omega)
  have hSn := stack_nw' hpre
  have tM : Mapped st1.data.dmem (at' (clP m) (32 * c)) 32 := fun i hi => by
    have hq := hcin _ (inRange_add tN hi)
    rw [d.fS _ fun h => notIn_of_apart cS cN hSn hq (inStk_stack hpre (stk40 hpre h)),
      roK_get hpre fx.bd (hpre.ro .claims trivial) (fun q hq => hpre.roX .claims trivial trivial q hq) hq]
    exact tM0 i hi
  have aG1 := apart_G hpre (a := at' (word st.data.dmem (at' (B m) 296)) (8 * c)) (n := 8) (by decide)
    fun q h hs => blk_stk hpre hb (hsl q h) (inStk_of hpre hs)
  have aG2 := apart_G hpre (a := at' (clP m) (32 * c)) (n := 32) (by decide) fun q h =>
    notIn_of_apart cS cN hSn (hcin q h)
  have a12 := apart_blk hb (by decide) (by decide) hsl tM0
  unfold Apart at aG1 aG2 a12
  have slot1 : word st1.data.dmem (at' (word st.data.dmem (at' (B m) 296)) (8 * c)) = at' (clP m) (32 * c) :=
    (word_congr fun j hj => d.fS _ fun h => blk_stk hpre hb (hsl _ (inRange_add sN hj)) (stk40 hpre h)).trans
      (fx.clv.el c hc)
  let E := Env.ofMachine st1.data [(G m, 5456), (at' (word st.data.dmem (at' (B m) 296)) (8 * c), 8),
    (at' (clP m) (32 * c), 32)] (fun _ => 0) (Host.addrOf (k + 496)).toBitVec
  have hwf : E.WF := by
    env_with [⟨gM.of_kept hk, gN⟩, ⟨sM, sN⟩, ⟨tM, tN⟩] [hG, h0, h8, eS, hbn, hcl, hc, eC, cN', aG1, aG2, a12]
  have hm : Match E S486c st1.data := by
    match_with using [S486c] [d.rsp, d.rdx] [hG, hal, h0, h8, hGa, eS, hbn, hcl, hc, eC, cN']
    · rw [show E.base 1 = at' (word st.data.dmem (at' (B m) 296)) (8 * c) from Env.base_eq rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      show BinOp.apply .add .W64 (E.load 0 328 8) (BinOp.apply .mul .W64 (E.regs .rdx) (BitVec.ofNat 64 8)) = _
      rw [load_eq rfl (gM.of_kept hk) (by decide), show G m + BitVec.ofNat 64 328 = at' (B m) 296 from
        (aG hpre 296).symm, w296, show E.regs .rdx = BitVec.ofNat 64 c from d.rdx]
      simp only [BinOp.apply, low_W64, ext_W64, at']
      rw [← BitVec.ofNat_mul, Nat.mul_comm]
    · rw [show E.base 2 = at' (clP m) (32 * c) from Env.base_eq rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero]
      show E.load 1 0 8 = _
      rw [load_eq rfl sM (by decide), BitVec.add_zero]
      exact slot1
  have hE : clE m c = at' (clP m) (32 * c) := by simp only [clE, hc, ite_true]
  have kC : ∀ o, o + 8 ≤ 32 → word st1.data.dmem (at' (clP m) (32 * c) + BitVec.ofNat 64 o) =
      word st.data.dmem (at' (clP m) (32 * c) + BitVec.ofNat 64 o) := fun o ho =>
    word_congr fun j hj => d.fS _ fun h => notIn_of_apart cS cN hSn (hcin _ (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_add tN (by omega))) (inStk_stack hpre (stk40 hpre h))
  have cw : ∀ o, o + 8 ≤ 32 → E.load 2 o 8 = word m.dmem (at' (clE m c) o) := fun o ho => by
    have e3 : at' (clP m) (32 * c) + BitVec.ofNat 64 o = clP m + BitVec.ofNat 64 (32 * c + o) := by
      simp only [at']; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [load_eq rfl tM ho, kC o ho, hE, at2, e3]
    exact ro_word hpre fx.bd (o := .claims) trivial trivial (off := 32 * c + o)
      (by show 32 * c + o + 8 ≤ 32 * clN m; omega)
  walk_keep hp w486c hwf d.pc hm as st2 hm2 hc2 hpc2
  ok_split w486c_ok with kp di si dx cx r8 r9 sp ra m88 ww rg
  have ld : ∀ o, o + 8 ≤ 5456 → E.load 0 o 8 = word st1.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl (gM.of_kept hk) ho
  refine cont st2 (c479_of hpre d (soG' hm2 hwf ww rfl (by decide) rfl) (hm2.kept hwf) hm2.df ?_ ?_
    (reg_all hm2 kp (q := .r15) (by simp)) ?_ ?_ ?_ ?_ ?_ ?_) hpc2
  · show st2.data.regs.get64 .rsp = _
    rw [reg_of hm2 sp]; exact eval_ptr rfl 24
  · rw [hm2.word hwf (r := 0) (sz := 5456) (by rw [rg]; rfl) rfl (by decide), m88]
    exact d.rdx
  · show st2.data.regs.get64 .rdi = _
    rw [reg_of hm2 di, aG hpre]; exact eval_ptr rfl 720
  · show st2.data.regs.get64 .rsi = _
    rw [reg_of hm2 si]; exact cw 8 (by decide)
  · show st2.data.regs.get64 .rdx = _
    rw [reg_of hm2 dx]; exact cw 16 (by decide)
  · show st2.data.regs.get64 .rcx = _
    rw [reg_of hm2 cx]; exact cw 24 (by decide)
  · show st2.data.regs.get64 .r8 = _
    rw [reg_of hm2 r8]
    show E.load 0 656 8 = _
    rw [ld 656 (by decide), show G m + BitVec.ofNat 64 656 = at' (B m) 624 from (aG hpre 624).symm,
      d.word hpre (by decide) (by decide)]
    exact fx.w624
  · show st2.data.regs.get64 .r9 = _
    rw [reg_of hm2 r9]
    show E.load 0 120 8 = _
    rw [ld 120 (by decide), show G m + BitVec.ofNat 64 120 = at' (B m) 88 from (aG hpre 88).symm,
      d.word hpre (by decide) (by decide),
      fx.ws (88, word m.dmem (at' (comP m) 96)) (List.mem_append_left _ (by simp [headWs]))]
    unfold logN
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The OOD claim's walk from cut 486 to `eq_part`**: its slot points at the copy at frame 1056. -/
theorem walk486o {C : Callees} {K k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre C K m) {lam : V}
    {phi : List V} {st st1 : MachineState} (a : At479 C K k m lam phi (clN m) st) (d : D486 K k m (clN m) st st1)
    {R : MachineState → Prop}
    (cont : ∀ st2, C479 K m (clN m) st st2.data →
      st2.pc = Labels.label NC36Model.eqPL ∧ retOf st2.data = Host.addrOf (k + 496) → Eventually stepX R st2) :
    Eventually stepX R st1 := by
  have fx := a.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, -⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept.trans d.kp
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  have hcl := clN_lt hpre
  have hb := fx.clv.blk
  have hbn := hb.nw
  unfold NoWrap at hbn
  have w296 := d.word hpre (o := 296) (by decide) (by decide)
  have eS : (at' (word st.data.dmem (at' (B m) 296)) (8 * clN m)).toNat =
      (word st.data.dmem (at' (B m) 296)).toNat + 8 * clN m := toNat_add_ofNat _ _ (by omega)
  obtain ⟨sM, sN⟩ := part_ok hb.map hb.nw d.kp
    (b := at' (word st.data.dmem (at' (B m) 296)) (8 * clN m)) (n := 8) (by omega) (by omega)
  have hsl : ∀ q, InRange (at' (word st.data.dmem (at' (B m) 296)) (8 * clN m)) 8 q →
      InRange (word st.data.dmem (at' (B m) 296)) ((clN m + 1) * 8) q :=
    fun q h => inR_shift (o := 8 * clN m) h (by omega)
  have aG1 := apart_G hpre (a := at' (word st.data.dmem (at' (B m) 296)) (8 * clN m)) (n := 8) (by decide)
    fun q h hs => blk_stk hpre hb (hsl q h) (inStk_of hpre hs)
  unfold Apart at aG1
  have slot1 : word st1.data.dmem (at' (word st.data.dmem (at' (B m) 296)) (8 * clN m)) = at' (B m) 1056 :=
    (word_congr fun j hj => d.fS _ fun h => blk_stk hpre hb (hsl _ (inRange_add sN hj)) (stk40 hpre h)).trans
      fx.clv.ood
  let E := Env.ofMachine st1.data [(G m, 5456), (at' (word st.data.dmem (at' (B m) 296)) (8 * clN m), 8)]
    (fun _ => 0) (Host.addrOf (k + 496)).toBitVec
  have hwf : E.WF := by
    env_with [⟨gM.of_kept hk, gN⟩, ⟨sM, sN⟩] [hG, h0, h8, eS, hbn, hcl, aG1]
  have hm : Match E S486o st1.data := by
    match_with using [S486o] [d.rsp, d.rdx] [hG, hal, h0, h8, hGa, eS, hbn, hcl]
    · rw [show E.base 1 = at' (word st.data.dmem (at' (B m) 296)) (8 * clN m) from Env.base_eq rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      show BinOp.apply .add .W64 (E.load 0 328 8) (BinOp.apply .mul .W64 (E.regs .rdx) (BitVec.ofNat 64 8)) = _
      rw [load_eq rfl (gM.of_kept hk) (by decide), show G m + BitVec.ofNat 64 328 = at' (B m) 296 from
        (aG hpre 296).symm, w296, show E.regs .rdx = BitVec.ofNat 64 (clN m) from d.rdx]
      simp only [BinOp.apply, low_W64, ext_W64, at']
      rw [← BitVec.ofNat_mul, Nat.mul_comm]
    · rw [show E.base 0 = G m from Env.base_eq rfl, show BitVec.ofInt 64 1088 = BitVec.ofNat 64 1088 from rfl]
      show E.load 1 0 8 = _
      rw [load_eq rfl sM (by decide), BitVec.add_zero, slot1, aG hpre]
  have hE : clE m (clN m) = at' (comP m) 64 := by simp only [clE, Nat.lt_irrefl, ite_false]
  have ld : ∀ o, o + 8 ≤ 5456 → E.load 0 o 8 = word st1.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl (gM.of_kept hk) ho
  have cw : ∀ o, o = 8 ∨ o = 16 ∨ o = 24 → E.load 0 (1088 + o) 8 = word m.dmem (at' (clE m (clN m)) o) :=
    fun o ho => by
    rw [ld (1088 + o) (by omega), hE, at2, show G m + BitVec.ofNat 64 (1088 + o) =
      at' (B m) (1056 + o) by rw [aG hpre, show 32 + (1056 + o) = 1088 + o by omega],
      d.word hpre (by omega) (by omega)]
    have hmem : ∀ x, (1056 + o, x) ∈ basWs m → word st.data.dmem (at' (B m) (1056 + o)) = x :=
      fun x hx => fx.ws _ hx
    rcases ho with rfl | rfl | rfl
    · exact hmem _ (List.mem_append_left _ (by simp [headWs]))
    · exact hmem _ (List.mem_append_left _ (by simp [headWs]))
    · exact hmem _ (List.mem_append_left _ (by simp [headWs]))
  walk_keep hp w486o hwf d.pc hm as st2 hm2 hc2 hpc2
  ok_split w486o_ok with kp di si dx cx r8 r9 sp ra m88 ww rg
  refine cont st2 (c479_of hpre d (soG' hm2 hwf ww rfl (by decide) rfl) (hm2.kept hwf) hm2.df ?_ ?_
    (reg_all hm2 kp (q := .r15) (by simp)) ?_ ?_ ?_ ?_ ?_ ?_) hpc2
  · show st2.data.regs.get64 .rsp = _
    rw [reg_of hm2 sp]; exact eval_ptr rfl 24
  · rw [hm2.word hwf (r := 0) (sz := 5456) (by rw [rg]; rfl) rfl (by decide), m88]
    exact d.rdx
  · show st2.data.regs.get64 .rdi = _
    rw [reg_of hm2 di, aG hpre]; exact eval_ptr rfl 720
  · show st2.data.regs.get64 .rsi = _
    rw [reg_of hm2 si]; exact cw 8 (by decide)
  · show st2.data.regs.get64 .rdx = _
    rw [reg_of hm2 dx]; exact cw 16 (by decide)
  · show st2.data.regs.get64 .rcx = _
    rw [reg_of hm2 cx]; exact cw 24 (by decide)
  · show st2.data.regs.get64 .r8 = _
    rw [reg_of hm2 r8]
    show E.load 0 656 8 = _
    rw [ld 656 (by decide), show G m + BitVec.ofNat 64 656 = at' (B m) 624 from (aG hpre 624).symm,
      d.word hpre (by decide) (by decide)]
    exact fx.w624
  · show st2.data.regs.get64 .r9 = _
    rw [reg_of hm2 r9]
    show E.load 0 120 8 = _
    rw [ld 120 (by decide), show G m + BitVec.ofNat 64 120 = at' (B m) 88 from (aG hpre 88).symm,
      d.word hpre (by decide) (by decide),
      fx.ws (88, word m.dmem (at' (comP m) 96)) (List.mem_append_left _ (by simp [headWs]))]
    unfold logN
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The walk to claim `c`'s rows' `eq_part`.** -/
theorem walk479 {C : Callees} {K k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre C K m) {lam : V}
    {phi : List V} {c : Nat} {st : MachineState} (a : At479 C K k m lam phi c st) {R : MachineState → Prop}
    (cont : ∀ st2, C479 K m c st st2.data →
      st2.pc = Labels.label NC36Model.eqPL ∧ retOf st2.data = Host.addrOf (k + 496) → Eventually stepX R st2) :
    Eventually stepX R st := by
  have fx := a.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, -⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  have hcl := clN_lt hpre
  have hlt := a.lt
  have hnt := nt_le hpre
  -- `lambda_c`
  obtain ⟨lM, lN, lE, -⟩ := lam_blk fx hlt
  have lN' := lN
  unfold NoWrap at lN'
  have hSn := stack_nw' hpre
  have aGL := apart_G hpre (a := lamP m st.data.dmem c) (n := 16) (by decide) fun q h hs => by
    have := stk_mE hpre hs; rw [lE q h] at this; exact absurd this (by decide)
  unfold Apart at aGL
  let E := Env.ofMachine st.data [(G m, 5456), (lamP m st.data.dmem c, 16)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩, ⟨lM, lN⟩] [hG, h0, h8, lN', aGL]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hrdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 c := a.rdx
  have hm : Match E S479 st.data := by
    match_with using [S479] [hrsp, hrdx] [hG, hal, h0, h8, hGa, lN', aGL]
    rw [show E.base 1 = lamP m st.data.dmem c from Env.base_eq rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
    show BinOp.apply .add .W64 (E.load 0 160 8) (BinOp.apply .shl .W64 (E.regs .rdx) (BitVec.ofNat 64 4)) = _
    rw [load_eq rfl (gM.of_kept hk) (by decide), show G m + BitVec.ofNat 64 160 = at' (B m) 128 from (aG hpre 128).symm,
      a.w128, show E.regs .rdx = BitVec.ofNat 64 c from hrdx, NewCall0XChKit.shlN _ (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64, lamP, at']
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * nPts m + c * 2 ^ 4 = 16 * (nPts m + c) by omega]
  walk_keep hp w479 hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w479_ok with kp0 ax0 cx0 si0 r150 sp0 m40 ww0 rg0
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 := soG' hm1 hwf ww0 rfl (by decide) rfl
  have hcf1 := cf_keepG hpre fx.bd.cf hf1 (by decide) hm1.df hk1
  have d1 : D486 K k m c st st1 := by
    refine ⟨hpc1, ?_, ?_, ?_, ?_, hk1, fun q h => hf1 q fun ⟨p, hp, h1, h2⟩ => h ?_, hcf1, hm1.df⟩
    · rw [reg_of hm1 sp0]; exact eval_ptr rfl 32
    · exact (reg_all hm1 kp0 (q := .rdx) (by simp)).trans hrdx
    · rw [reg_of hm1 r150]
      exact load_eq rfl lM (by decide)
    · rw [hm1.word hwf (r := 0) (sz := 5456) (by rw [rg0]; rfl) rfl (by decide), m40]
      show E.load 1 0 8 = _
      rw [load_eq rfl lM (by decide)]
      simp only [BitVec.add_zero]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact inR_G hpre (o := 40) (e := 48) (by decide) h1 h2
  by_cases hc : c < clN m
  · exact walk486c hp hpre a hc d1 cont
  · have e : c = clN m := by omega
    subst e
    exact walk486o hp hpre a d1 cont

end

end

end X86.Pilot.StackOpenBasis
