module

public import X86.Pilot.StackOpenBasis353Val
public import X86.Pilot.StackOpenBasis353Kit
public import X86.Pilot.StackOpenBasis309Cbs
public import X86.Pilot.StackOpenBasis309Dat2
public import X86.Pilot.NC36Call
public import X86.Pilot.StackOpenHead47a

/-!
# `stack_open::open`'s basis: the walk to claim `c`'s `eq_part` (`walk353`)

Walks `StackOpenWalksK.w353c` (a point claim: its slot of the `Vec<&StackClaim>` and its `StackClaim`) and `w353o`
(the OOD claim: its slot pointing at the copy at frame 1056). Both only push the return address; `C353` is the machine
at the call: RDI frame 688, RSI:RDX the point, RCX the offset (the entry's `StackClaim` words), R8:R9 `0..6`.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksK X86.Code.F.Stack_open_open X86.Pilot.StackOpenHead
  X86.Pilot.StackOpenBasis309

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The machine at claim `c`'s `eq_part` call.** -/
structure C353 (m : MachineData) (c : Nat) (st : MachineState) (d : MachineData) : Prop where
  rsp : rspOf d = G m + BitVec.ofNat 64 24
  rdi : reg d .rdi = at' (B m) 688
  rsi : reg d .rsi = ptrAt m.dmem (clE m c)
  rdx : reg d .rdx = word m.dmem (at' (clE m c) 16)
  rcx : reg d .rcx = word m.dmem (at' (clE m c) 24)
  r8 : reg d .r8 = BitVec.ofNat 64 0
  r9 : reg d .r9 = BitVec.ofNat 64 6
  rbx : reg d .rbx = reg st.data .rbx
  rbp : reg d .rbp = reg st.data .rbp
  r12 : reg d .r12 = reg st.data .r12
  cf : CallFrame (mE m) (B m) (svWs m) d
  kp : Kept st.data.dmem d.dmem
  fb : ∀ q, ¬InRange (G m + BitVec.ofNat 64 24) 8 q → d.dmem.get? q = st.data.dmem.get? q
  df : d.df = st.data.df

/-- The return slot's bytes are the only ones a walk writing `[(0, 24, 32)]` changes. -/
theorem fb_of {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {d d' : DataMem}
    (hf : SameOutside d d' fun q => ∃ p ∈ [((0 : Nat), (24 : Nat), (32 : Nat))],
      (G m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + p.2.2) :
    ∀ q, ¬InRange (G m + BitVec.ofNat 64 24) 8 q → d'.get? q = d.get? q := fun q h1 =>
  hf q fun ⟨p, hp, hp1, hp2⟩ => by
    obtain ⟨-, hG, -, -, h0, h8⟩ := geo hpre
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    dsimp only at hp1 hp2
    have e : (G m + BitVec.ofNat 64 24).toNat = (G m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
    exact h1 (by rw [inRange_iff (by rw [e]; omega), e]; omega)

/-- **A point claim's walk to `eq_part`.** -/
theorem walk353c {C : Callees} {K k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre C K m) {lam : V}
    {phi : List V} {c : Nat} {st : MachineState} (a : At353 C K k m lam phi c st) (hc : c < clN m)
    {R : MachineState → Prop}
    (cont : ∀ st1, C353 m c st st1.data →
      st1.pc = Labels.label NC36Model.eqPL ∧ retOf st1.data = Host.addrOf (k + 362) → Eventually stepX R st1) :
    Eventually stepX R st := by
  have fx := a.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, -⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  have hcl := clN_lt hpre
  have hb := fx.clv.blk
  have hbn := hb.nw
  unfold NoWrap at hbn
  have eS : (at' (word st.data.dmem (at' (B m) 296)) (8 * c)).toNat =
      (word st.data.dmem (at' (B m) 296)).toNat + 8 * c := toNat_add_ofNat _ _ (by omega)
  obtain ⟨sM, sN⟩ := part_ok hb.map hb.nw (Kept.refl _) (b := at' (word st.data.dmem (at' (B m) 296)) (8 * c))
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
  have tM : Mapped st.data.dmem (at' (clP m) (32 * c)) 32 := fun i hi => by
    rw [roK_get hpre fx.bd (hpre.ro .claims trivial) (fun q hq => hpre.roX .claims trivial trivial q hq)
      (hcin _ (inRange_add tN hi))]
    exact tM0 i hi
  have hSn := stack_nw' hpre
  have aG1 := apart_G hpre (a := at' (word st.data.dmem (at' (B m) 296)) (8 * c)) (n := 8) (by decide)
    fun q h hs => blk_stk hpre hb (hsl q h) (inStk_of hpre hs)
  have aG2 := apart_G hpre (a := at' (clP m) (32 * c)) (n := 32) (by decide) fun q h =>
    notIn_of_apart cS cN hSn (hcin q h)
  have a12 := apart_blk hb (by decide) (by decide) hsl tM0
  unfold Apart at aG1 aG2 a12
  let E := Env.ofMachine st.data [(G m, 5456), (at' (word st.data.dmem (at' (B m) 296)) (8 * c), 8),
    (at' (clP m) (32 * c), 32)] (fun _ => 0) (Host.addrOf (k + 362)).toBitVec
  have hwf : E.WF := by
    env_with [⟨gM.of_kept hk, gN⟩, ⟨sM, sN⟩, ⟨tM, tN⟩] [hG, h0, h8, eS, hbn, hcl, hc, eC, cN', aG1, aG2, a12]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hrbp : st.data.regs.get64 .rbp = at' (word st.data.dmem (at' (B m) 296)) (8 * c) := a.rbp
  have hm : Match E S353c st.data := by
    match_with using [S353c] [hrsp, hrbp] [hG, hal, h0, h8, hGa, eS, hbn, hcl, hc, eC, cN']
    rw [show E.base 2 = at' (clP m) (32 * c) from Env.base_eq rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
    show E.load 1 0 8 = _
    rw [load_eq rfl sM (by decide), BitVec.add_zero]
    exact fx.clv.el c hc
  have hE : clE m c = at' (clP m) (32 * c) := by simp only [clE, hc, ite_true]
  have cw : ∀ o, o + 8 ≤ 32 → E.load 2 o 8 = word m.dmem (at' (clE m c) o) := fun o ho => by
    have e3 : at' (clP m) (32 * c) + BitVec.ofNat 64 o = clP m + BitVec.ofNat 64 (32 * c + o) := by
      simp only [at']; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [load_eq rfl tM ho, hE, at2, e3]
    exact ro_word hpre fx.bd (o := .claims) trivial trivial (off := 32 * c + o)
      (by show 32 * c + o + 8 ≤ 32 * clN m; omega)
  walk_keep hp w353c hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w353c_ok with kp di si dx cx r8 r9 sp ra ww
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 := soG' hm1 hwf ww rfl (by decide) rfl
  refine cont st1 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, cf_keepG hpre fx.bd.cf hf1 (by decide) hm1.df hk1, hk1,
    fb_of hpre hf1, hm1.df⟩ hpc1
  · show st1.data.regs.get64 .rsp = _
    rw [reg_of hm1 sp]; exact eval_ptr rfl 24
  · show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 di, aG hpre]; exact eval_ptr rfl 720
  · show st1.data.regs.get64 .rsi = _
    rw [reg_of hm1 si]; exact cw 8 (by decide)
  · show st1.data.regs.get64 .rdx = _
    rw [reg_of hm1 dx]; exact cw 16 (by decide)
  · show st1.data.regs.get64 .rcx = _
    rw [reg_of hm1 cx]; exact cw 24 (by decide)
  · show st1.data.regs.get64 .r8 = _
    rw [reg_of hm1 r8]; rfl
  · show st1.data.regs.get64 .r9 = _
    rw [reg_of hm1 r9]; rfl
  · exact reg_all hm1 kp (q := .rbx) (by simp)
  · exact reg_all hm1 kp (q := .rbp) (by simp)
  · exact reg_all hm1 kp (q := .r12) (by simp)

/-- **The OOD claim's walk to `eq_part`**: its slot points at the copy at frame 1056. -/
theorem walk353o {C : Callees} {K k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre C K m) {lam : V}
    {phi : List V} {st : MachineState} (a : At353 C K k m lam phi (clN m) st) {R : MachineState → Prop}
    (cont : ∀ st1, C353 m (clN m) st st1.data →
      st1.pc = Labels.label NC36Model.eqPL ∧ retOf st1.data = Host.addrOf (k + 362) → Eventually stepX R st1) :
    Eventually stepX R st := by
  have fx := a.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, -⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  have hcl := clN_lt hpre
  have hb := fx.clv.blk
  have hbn := hb.nw
  unfold NoWrap at hbn
  have eS : (at' (word st.data.dmem (at' (B m) 296)) (8 * clN m)).toNat =
      (word st.data.dmem (at' (B m) 296)).toNat + 8 * clN m := toNat_add_ofNat _ _ (by omega)
  obtain ⟨sM, sN⟩ := part_ok hb.map hb.nw (Kept.refl _)
    (b := at' (word st.data.dmem (at' (B m) 296)) (8 * clN m)) (n := 8) (by omega) (by omega)
  have hsl : ∀ q, InRange (at' (word st.data.dmem (at' (B m) 296)) (8 * clN m)) 8 q →
      InRange (word st.data.dmem (at' (B m) 296)) ((clN m + 1) * 8) q :=
    fun q h => inR_shift (o := 8 * clN m) h (by omega)
  have aG1 := apart_G hpre (a := at' (word st.data.dmem (at' (B m) 296)) (8 * clN m)) (n := 8) (by decide)
    fun q h hs => blk_stk hpre hb (hsl q h) (inStk_of hpre hs)
  unfold Apart at aG1
  let E := Env.ofMachine st.data [(G m, 5456), (at' (word st.data.dmem (at' (B m) 296)) (8 * clN m), 8)]
    (fun _ => 0) (Host.addrOf (k + 362)).toBitVec
  have hwf : E.WF := by
    env_with [⟨gM.of_kept hk, gN⟩, ⟨sM, sN⟩] [hG, h0, h8, eS, hbn, hcl, aG1]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hrbp : st.data.regs.get64 .rbp = at' (word st.data.dmem (at' (B m) 296)) (8 * clN m) := a.rbp
  have hm : Match E S353o st.data := by
    match_with using [S353o] [hrsp, hrbp] [hG, hal, h0, h8, hGa, eS, hbn, hcl]
    rw [show E.base 0 = G m from Env.base_eq rfl, show BitVec.ofInt 64 1088 = BitVec.ofNat 64 1088 from rfl]
    show E.load 1 0 8 = _
    rw [load_eq rfl sM (by decide), BitVec.add_zero, fx.clv.ood, aG hpre]
  have hE : clE m (clN m) = at' (comP m) 64 := by simp only [clE, Nat.lt_irrefl, ite_false]
  have cw : ∀ o, o = 8 ∨ o = 16 ∨ o = 24 → E.load 0 (1088 + o) 8 = word m.dmem (at' (clE m (clN m)) o) :=
    fun o ho => by
    rw [load_eq rfl (gM.of_kept hk) (by omega), hE, at2, show G m + BitVec.ofNat 64 (1088 + o) =
      at' (B m) (1056 + o) by rw [aG hpre, show 32 + (1056 + o) = 1088 + o by omega]]
    have hmem : ∀ x, (1056 + o, x) ∈ basWs m → word st.data.dmem (at' (B m) (1056 + o)) = x :=
      fun x hx => fx.ws _ hx
    rcases ho with rfl | rfl | rfl
    · exact hmem _ (List.mem_append_left _ (by simp [headWs]))
    · exact hmem _ (List.mem_append_left _ (by simp [headWs]))
    · exact hmem _ (List.mem_append_left _ (by simp [headWs]))
  walk_keep hp w353o hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w353o_ok with kp di si dx cx r8 r9 sp ra ww
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 := soG' hm1 hwf ww rfl (by decide) rfl
  refine cont st1 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, cf_keepG hpre fx.bd.cf hf1 (by decide) hm1.df hk1, hk1,
    fb_of hpre hf1, hm1.df⟩ hpc1
  · show st1.data.regs.get64 .rsp = _
    rw [reg_of hm1 sp]; exact eval_ptr rfl 24
  · show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 di, aG hpre]; exact eval_ptr rfl 720
  · show st1.data.regs.get64 .rsi = _
    rw [reg_of hm1 si]; exact cw 8 (by decide)
  · show st1.data.regs.get64 .rdx = _
    rw [reg_of hm1 dx]; exact cw 16 (by decide)
  · show st1.data.regs.get64 .rcx = _
    rw [reg_of hm1 cx]; exact cw 24 (by decide)
  · show st1.data.regs.get64 .r8 = _
    rw [reg_of hm1 r8]; rfl
  · show st1.data.regs.get64 .r9 = _
    rw [reg_of hm1 r9]; rfl
  · exact reg_all hm1 kp (q := .rbx) (by simp)
  · exact reg_all hm1 kp (q := .rbp) (by simp)
  · exact reg_all hm1 kp (q := .r12) (by simp)

/-- **The walk to claim `c`'s `eq_part`.** -/
theorem walk353 {C : Callees} {K k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre C K m) {lam : V}
    {phi : List V} {c : Nat} {st : MachineState} (a : At353 C K k m lam phi c st) {R : MachineState → Prop}
    (cont : ∀ st1, C353 m c st st1.data →
      st1.pc = Labels.label NC36Model.eqPL ∧ retOf st1.data = Host.addrOf (k + 362) → Eventually stepX R st1) :
    Eventually stepX R st := by
  by_cases hc : c < clN m
  · exact walk353c hp hpre a hc cont
  · have e : c = clN m := by have := a.lt; omega
    subst e
    exact walk353o hp hpre a cont

end

end

end X86.Pilot.StackOpenBasis
