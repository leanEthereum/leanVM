module

public import X86.Pilot.GFrDefs
public import X86.Pilot.AddScalarAbs
public meta import X86.Code.F.Grind_from_836b3d50
public meta import X86.Sym

/-!
# `grind_from`: the entry and the state's copy

The pushes, `bits < 64` checked, `bits` nonzero, `bits` and `from` stored, and `memcpy` of the state's lanes to the
frame's copy (`w0`, `setup1`); back from it (`A23`).
-/

namespace X86.Pilot.GFr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Model.Keccak X86.Pilot.ProverTr
  X86.Pilot.GrindN X86.Pilot.GFrWalks X86.Code.F.Grind_from_836b3d50
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.AddScalar (selfOf keep_of)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The entry's words: `self + 24`, `from`, the pushes, the return address. -/
def wsE (m : MachineData) : List (Nat × BitVec 64) :=
  [(104, selfOf m + BitVec.ofNat 64 24), (112, reg m .rdx), (576, reg m .rbx), (584, reg m .r12), (592, reg m .r13),
    (600, reg m .r14), (608, reg m .r15), (616, reg m .rbp), (624, word m.dmem (rspOf m))]

/-- The setup's facts: the entry's words, `bits`' byte, every byte outside the stack window as at the entry, memory's
domain, DF. -/
structure SFix (K : Nat) (m d : MachineData) : Prop where
  ws : WordsAt d.dmem (G m) (wsE m)
  bt : wordN d.dmem (G m + BitVec.ofNat 64 36) 1 = BitVec.ofNat 64 (bitsOf m)
  fr : SameOutside m.dmem d.dmem (InRange (W K m) (stack + K))
  kept : Kept m.dmem d.dmem
  df : d.df = m.df

/-- Back from the first `memcpy` (23): the state's lanes at 168. -/
structure A23 (K k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 23)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = reg m .rdx
  rbp : reg st.data .rbp = reg m .rbp
  r12 : reg st.data .r12 = G m + BitVec.ofNat 64 168
  r13 : reg st.data .r13 = BitVec.ofNat 64 (bitsOf m)
  r14 : reg st.data .r14 = reg m .r14
  r15 : reg st.data .r15 = selfOf m
  ln : ∀ j < 25, word st.data.dmem (G m + BitVec.ofNat 64 (168 + 8 * j)) =
    word m.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j))
  fx : SFix K m st.data

/-- The frame from `G` and the return address: data memory, not wrapping. -/
theorem frm_ok {K D : Nat} {m : MachineData} (h : Pre K D m) : Mapped m.dmem (G m) 632 ∧ NoWrap (G m) 632 := by
  obtain ⟨hG, hW, h0, k6, ww, -, -, -, -, -⟩ := geo h
  exact part_ok h.gf.stk.wMap h.gf.stk.wNw (Kept.refl _) (by omega) (by omega)

omit [AllocModel] [XHostV] in
theorem g624 (m : MachineData) : G m + BitVec.ofNat 64 624 = rspOf m := below_add _ _

omit [AllocModel] [XHostV] in
/-- `bits` as ESI's low half. -/
theorem low32 {m : MachineData} : (BitVec.setWidth 32 (reg m .rsi)).toNat = bitsOf m := by
  simp [bitsOf, BitVec.toNat_setWidth]

omit [AllocModel] [XHostV] in
theorem byte_ofNat : ∀ b : Fin 64, UnOp.apply (.bytes 0 1) .W64 (BitVec.ofNat 64 b.val) = BitVec.ofNat 64 b.val := by
  decide +kernel

omit [AllocModel] [XHostV] in
theorem trunc32 (x : BitVec 64) : UnOp.apply .trunc .W32 x = BitVec.ofNat 64 (x.toNat % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp [UnOp.apply, ext, low, BitVec.toNat_setWidth]

omit [AllocModel] [XHostV] in
/-- A `wordN` of a region after a block. -/
theorem matchWordN [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) (hwf : env.WF)
    {r o n sz sz' : Nat} {b : BitVec 64} (hr : S.regions[r]? = some sz) (hb : env.regions[r]? = some (b, sz'))
    (hle : o + n ≤ sz) (hn : n ≤ 8) : wordN m.dmem (b + BitVec.ofNat 64 o) n = (loadSym S.mem r o n).eval env := by
  have h := hm.read hwf hr hle hn
  rw [Env.base_eq hb] at h
  unfold wordN
  rw [h, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The entry and the first `memcpy`.** -/
theorem setup1 {K D k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (h : Pre K D m) : Eventually stepX (A23 K k m) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hG, hW, h0, k6, ww, sN, sW, wG, sG, b0⟩ := geo h
  obtain ⟨fM, fN⟩ := frm_ok h
  have hb64 := bits64 h
  have hb0 := h.gf.bits0
  have al := h.gf.al
  have hrsp : rspOf m = G m + BitVec.ofNat 64 624 := (g624 m).symm
  let E := Env.ofMachine m [(G m, 632)] (fun _ => 0) (Host.addrOf (k + 23)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨fM, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S0 m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp.trans (eval_ptr rfl 624).symm, trivial⟩ trivial trivial trivial
  have hlo : (BitVec.setWidth 32 (E.regs .rsi)).toNat = bitsOf m := low32
  refine walk_then hp w0 hwf (by walk_ret) rfl hm ⟨fun st ⟨_, hc, _⟩ => ?_, fun st ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · exfalso
    walk_conds at hc
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hc
    have h64 : (low Width.W32 (64#64)).toNat = 64 := rfl
    rw [h64, show (low Width.W32 (E.regs .rsi)).toNat = bitsOf m from hlo] at hc
    omega
  · exfalso
    walk_conds at hc
    have h1 := congrArg BitVec.toNat hc.1
    simp only [low, ext, Width.bits, BitVec.and_self, BitVec.toNat_setWidth] at h1
    have h2 : (E.regs .rsi).toNat % 2 ^ 32 = bitsOf m := rfl
    simp at h1
    omega
  · ok_split w0_2 with hk hbx hdx hsi hdi hsp h12 h13 h15 l0 l104 l112 l36 l576 l584 l592 l600 l608 l616 hww hrg
      l36b l624
    have hW8 : ∀ o, o + 8 ≤ 632 →
        word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym w0.S2.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 632) (by rw [hrg]; rfl) rfl ho
    have hf1 : SameOutside m.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 0) (624 - 0)) :=
      hm1.sameOutside_range hwf hww (r := 0) (sz := 632) (lo := 0) (hi := 624) rfl (fN.mono (by omega)) (by decide)
    have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
    have hsp1 : rspOf st1.data = G m := (reg_of hm1 hsp).trans (ptr0 rfl)
    have hdi1 : reg st1.data .rdi = G m + BitVec.ofNat 64 168 := (reg_of hm1 hdi).trans (eval_ptr rfl 168)
    have hsi1 : reg st1.data .rsi = selfOf m + BitVec.ofNat 64 24 := (reg_of hm1 hsi).trans rfl
    have hdx1 : reg st1.data .rdx = BitVec.ofNat 64 200 := (reg_of hm1 hdx).trans rfl
    have hsl : ∀ i, i < 232 → ¬InRange (G m + BitVec.ofNat 64 0) (624 - 0) (selfOf m + BitVec.ofNat 64 i) :=
      fun i hi hr => by
        rw [BitVec.add_zero, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hr
        omega
    have z1 : (Memcpy.zone st1.data).toNat = (G m).toNat - 40 := by
      unfold Memcpy.zone; rw [hsp1, toNat_below (by omega)]
    have hd : Memcpy.dst st1.data = G m + BitVec.ofNat 64 168 := hdi1
    have hs : Memcpy.src st1.data = selfOf m + BitVec.ofNat 64 24 := hsi1
    have hl : Memcpy.len st1.data = 200 := by unfold Memcpy.len; rw [hdx1]; rfl
    have d0 : (G m + BitVec.ofNat 64 168).toNat = (G m).toNat + 168 := toNat_add_ofNat _ _ (by omega)
    have s0 : (selfOf m + BitVec.ofNat 64 24).toNat = (selfOf m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
    obtain ⟨dM, dN⟩ := part_ok fM fN hk1 (b := G m + BitVec.ofNat 64 168) (n := 200) (by omega) (by omega)
    obtain ⟨sM1, sN1⟩ := part_ok h.gf.sM h.gf.sN hk1 (b := selfOf m + BitVec.ofNat 64 24) (n := 200) (by omega)
      (by omega)
    obtain ⟨zM, zN⟩ := part_ok h.gf.stk.wMap h.gf.stk.wNw hk1 (b := Memcpy.zone st1.data) (n := 48)
      (by omega) (by omega)
    have hP : Memcpy.Pre st1.data :=
      ⟨by rw [hd, hl]; exact dM, by rw [hd, hl]; exact dN, by rw [hs, hl]; exact sM1, by rw [hs, hl]; exact sN1,
        by rw [hd, hs, hl]; unfold Apart; omega, zM, zN, by rw [hd, hl]; unfold Apart; omega,
        by rw [hs, hl]; unfold Apart; omega, by rw [hsp1]; omega, hm1.df.trans h.gf.stk.df⟩
    refine call_leaf (env := E) hpc1 hmc hP fun st2 hpc2 hsp2 hQ => .done _ ?_
    obtain ⟨hby, -, hfc, hcs, hkc, hdfc⟩ := hQ
    rw [hd, hs, hl] at hby
    rw [hd, hl] at hfc
    have hkw : ∀ o, 104 ≤ o → o + 8 ≤ 632 → (o + 8 ≤ 168 ∨ 368 ≤ o) →
        word st2.data.dmem (G m + BitVec.ofNat 64 o) = word st1.data.dmem (G m + BitVec.ofNat 64 o) :=
      fun o h1 h2 h3 => hfc.word fun i hi hr => by
        rw [← add_ofNat_add] at hr
        rcases hr with hr | hr
        · rw [inRange_iff (by omega), d0, toNat_add_ofNat _ _ (by omega)] at hr
          omega
        · rw [inRange_iff (by omega), z1, toNat_add_ofNat _ _ (by omega)] at hr
          omega
    have hw2 : ∀ p ∈ wsE m, word st2.data.dmem (G m + BitVec.ofNat 64 p.1) = p.2 := by
      intro p hp
      simp only [wsE, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hkw 104 (by omega) (by omega) (by omega)).trans ((hW8 104 (by omega)).trans (by rw [l104]; rfl))
      · exact (hkw 112 (by omega) (by omega) (by omega)).trans ((hW8 112 (by omega)).trans (by rw [l112]; rfl))
      · exact (hkw 576 (by omega) (by omega) (by omega)).trans ((hW8 576 (by omega)).trans (by rw [l576]; rfl))
      · exact (hkw 584 (by omega) (by omega) (by omega)).trans ((hW8 584 (by omega)).trans (by rw [l584]; rfl))
      · exact (hkw 592 (by omega) (by omega) (by omega)).trans ((hW8 592 (by omega)).trans (by rw [l592]; rfl))
      · exact (hkw 600 (by omega) (by omega) (by omega)).trans ((hW8 600 (by omega)).trans (by rw [l600]; rfl))
      · exact (hkw 608 (by omega) (by omega) (by omega)).trans ((hW8 608 (by omega)).trans (by rw [l608]; rfl))
      · exact (hkw 616 (by omega) (by omega) (by omega)).trans ((hW8 616 (by omega)).trans (by rw [l616]; rfl))
      · refine (hkw 624 (by omega) (by omega) (by omega)).trans ((hW8 624 (by omega)).trans ?_)
        rw [l624]
        show E.load 0 624 8 = word m.dmem (rspOf m)
        rw [load_eq (r := 0) rfl fM (by omega), g624]
    have hbt : wordN st2.data.dmem (G m + BitVec.ofNat 64 36) 1 = BitVec.ofNat 64 (bitsOf m) := by
      rw [hfc.wordN fun i hi hr => by
        rw [← add_ofNat_add] at hr
        rcases hr with hr | hr
        · rw [inRange_iff (by omega), d0, toNat_add_ofNat _ _ (by omega)] at hr
          omega
        · rw [inRange_iff (by omega), z1, toNat_add_ofNat _ _ (by omega)] at hr
          omega]
      rw [matchWordN hm1 hwf (r := 0) (sz := 632) (by rw [hrg]; rfl) rfl (by omega) (by omega), l36b]
      show UnOp.apply (.bytes 0 1) .W64 (UnOp.apply .trunc .W32 (E.regs .rsi)) = _
      rw [trunc32]
      exact byte_ofNat ⟨bitsOf m, hb64⟩
    refine ⟨hpc2, by rw [hsp2, hsp1], (hcs .rbx rfl).trans (reg_of hm1 hbx),
      (hcs .rbp rfl).trans (keep_of hm1 hk (by simp)), (hcs .r12 rfl).trans ((reg_of hm1 h12).trans (eval_ptr rfl 168)),
      (hcs .r13 rfl).trans ((reg_of hm1 h13).trans (trunc32 _)), (hcs .r14 rfl).trans (keep_of hm1 hk (by simp)),
      (hcs .r15 rfl).trans (reg_of hm1 h15), fun j hj => ?_, ⟨hw2, hbt, ?_, hk1.trans hkc, hdfc.trans hm1.df⟩⟩
    · have e1 := word_of_bytesOf hby sM1 (dM.of_kept hkc) (o := 8 * j) (by omega)
      rw [add_ofNat_add, e1, ← add_ofNat_add]
      exact hf1.word fun i hi => by rw [← add_ofNat_add]; exact hsl _ (by omega)
    · refine (hf1.trans hfc).mono fun q hq => ?_
      rcases hq with hq | hq | hq
      · rw [BitVec.add_zero, inRange_iff (by omega)] at hq
        rw [inRange_iff (by omega)]
        omega
      · rw [inRange_iff (by omega), d0] at hq
        rw [inRange_iff (by omega)]
        omega
      · rw [inRange_iff (by omega), z1] at hq
        rw [inRange_iff (by omega)]
        omega

end

end

end X86.Pilot.GFr
