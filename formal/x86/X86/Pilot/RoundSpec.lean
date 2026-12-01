module

public import X86.Pilot.RoundRet
public meta import X86.Code.F.Round_2cec2052
public meta import X86.Sym

/-!
# `Sumcheck::round`: the return and the contract

The pops and the return after the store (`store`), and the contract (`spec`): the prologue, `F128::inv` and
`field::mul` when `one` is `None`, `add_round_poly`, `sample`, `poly_eval`, `value` written, `grow_one` when `point` is
full, the store.
-/

namespace X86.Pilot.Round

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr
  X86.Pilot.RoundWalks X86.Code.F.Round_2cec2052
open X86.Pilot.AddScalar (keepM shl4)

@[expose] public section

variable [AllocModel] [XHostV]

/-- The frame mapped at the store. -/
theorem stBm {m : MachineData} (hpre : Pre m) {st : MachineState} (hS : St m st) : Mapped st.data.dmem (B m) 144 :=
  keepM hS.ko (frameS hpre).1 fun _ hj => frame_notBlk hpre hj

/-- A push's word at the store. -/
theorem St.wsAt {m : MachineData} {st : MachineState} (hS : St m st) {o : Nat} {v : BitVec 64} (hp : (o, v) ∈ ws m) :
    word st.data.dmem (B m + BitVec.ofNat 64 o) = v :=
  hS.words _ (List.mem_append_left _ hp)

/-- The callee-saved registers after the store's pops. -/
theorem stSaved {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hm' : Match (Es st m) wG.S0 st'.data) : ∀ q, calleeSaved q = true → reg st'.data q = reg m q := by
  ok_split wG_ok with hax hdx hsp hpop hw16 hw0 hw8 hww hr
  refine exit_saved (d := st.data) (R := [(B m, 144), (selfOf m, 40), (sl st.data.dmem m, 16)]) (b := B m)
    (sz := 144) hm' (r := 0) rfl (stBm hpre hS) hpop (fun p hp => ?_) (fun q hq hn => ?_)
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by decide, hS.wsAt (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact absurd (by simp [pops]) hn

/-- The contract's postcondition after the store. -/
theorem stPost {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hlt : lenP m < capAt st.data.dmem (selfOf m)) (hm' : Match (Es st m) wG.S0 st'.data) : Post m st'.data := by
  have hwf := stWf hpre hS hlt
  have hfw := stFrame hpre hS hlt hm'
  obtain ⟨hv8, hcap, hl, hlive, hV⟩ := stHdr hpre hS hlt hm'
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, -⟩ := stKeep hpre hS hlt hm'
  obtain ⟨n1, n2, n3, -, -, -⟩ := stNums hpre hS hlt
  have q0 := hpre.qN
  unfold NoWrap at q0
  ok_split wG_ok with hax hdx hsp hpop hw16 hw0 hw8 hww hr
  refine ⟨(reg_of hm' hax).trans hS.r14, (reg_of hm' hdx).trans hS.r15, k2, k1, k3, k4, k5, k6, k7, hV, hl,
    stElems hpre hS hlt hm', k8, fun i hi => ?_, fun q hq hb => (hlive q).trans (hS.live q hq hb), ?_,
    ⟨stSaved hpre hS hm', hS.ko.trans (hm'.kept hwf), hm'.df.trans hS.df⟩⟩
  · rw [hcap] at hi
    rw [hv8]
    exact hS.oldP i hi
  · refine (hS.fr.trans hfw).mono fun q h => ?_
    rcases h with h | h | h
    · exact h
    · exact .inr (.inl (AddScalar.in_below (o := 16) (toNat_add_ofNat _ _ (by omega_only [q0])) (by decide) h))
    · obtain ⟨i, hi, rfl⟩ := in_off (AddScalar.in_below (a := ptrAt st.data.dmem (selfOf m))
        (N := capAt st.data.dmem (selfOf m) * 16) n3 (by omega_only [n2]) h)
      rcases hS.oldP i hi with h1 | h1
      · exact .inr (.inr (.inl h1))
      · exact .inr (.inr (.inr (.inr (.inr h1))))

omit [AllocModel] [XHostV] in
theorem b120 (m : MachineData) : B m + BitVec.ofNat 64 120 = rspOf m + 8#64 := B_hi m 8

/-- **The store**: the challenge at the slot after `point`'s elements, the length incremented, the pops, the
return. -/
theorem store {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 68)) (hS : St m st) (hlt : lenP m < capAt st.data.dmem (selfOf m))
    (hrsp : rspOf st.data = B m + BitVec.ofNat 64 8) : Eventually (stepX) (Ret m) st := by
  have hrbx := hS.rbx
  have hr12 := hS.r12
  have hqM : Mapped st.data.dmem (selfOf m) 40 := keepM hS.ko hpre.qM fun j hj => q_notBlk hpre hj
  have hcp := hS.vecP.capOk
  have hl : lenP m < 2 ^ 64 := by omega_only [hlt, hcp]
  have hm : Match (Es st m) SG st.data := by
    match_with using [SG, slotS, Es] [hrsp, hrbx, hr12, sl] []
    show BinOp.apply .add .W64 ((Es st m).load 1 8 8)
      (BinOp.apply .shl .W64 (reg st.data .r12) (BitVec.ofNat 64 4)) = (Es st m).base 2 + BitVec.ofInt 64 0
    rw [load_eq (r := 1) rfl hqM (by decide), hr12, shl4 hl, Env.base_eq (r := 2) rfl,
      show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  ok_split wG_ok with hax hdx hsp hpop hw16 hw0 hw8 hww hr
  refine walk_then hp wG (stWf hpre hS hlt) (by walk_ret) hpc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  exact ⟨exit_ret (d := st.data) (R := [(B m, 144), (selfOf m, 40), (sl st.data.dmem m, 16)]) (b := B m) (sz := 144)
      (r := 0) rfl (stBm hpre hS) (o := 112) (by decide) (hS.wsAt (by simp [ws])) hpc',
    exit_rsp (d := st.data) (R := [(B m, 144), (selfOf m, 40), (sl st.data.dmem m, 16)]) (b := B m) (sz := 144) hm'
      (r := 0) rfl hsp (k := 120) (b120 m), stPost hpre hS hlt hm'⟩

/-- **The contract**: placed anywhere, with `F128::inv`'s, `field::mul`'s, `add_round_poly`'s, `sample`'s,
`poly_eval`'s and `grow_one`'s contracts at their labels, `round` sends the round's polynomial, samples the challenge,
sets `value` to the polynomial at it and pushes it on `point`. -/
theorem spec {k : Nat} (hp : Placed code k) (hinv : Spec (Labels.label invL) X86.Auto.FInv.Pre F128Inv.Post)
    (hmul : Spec (Labels.label mulL) FieldMul.Pre FieldMul.Post)
    (harp : Spec (Labels.label arpL) RoundPoly.Pre RoundPoly.Post)
    (hsmp : Spec (Labels.label smpL) Sample.Pre Sample.Post)
    (hpe : Spec (Labels.label peL) X86.Auto.PE.Pre X86.Auto.PE.Post)
    (hg : Spec (Labels.label AddScalar.growL) (GrowOne.PreNN 8 16) (GrowOne.Post 8 16)) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have kA : ∀ st', st'.pc = Labels.label arpL → retOf st'.data = Host.addrOf (k + 52) → Arp m st' →
      Eventually (stepX) (Ret m) st' := fun st' h1 h2 hA =>
    Eventually.bind (arpStep harp hpre h1 h2 hA) fun _ ⟨hpc1, h14, hM1⟩ =>
      Eventually.bind (smpStep hp hsmp hpre hpc1 h14 hM1) fun _ ⟨hpc2, hax, hdx, _, hM2⟩ =>
        Eventually.bind (peStep hp hpe hpre hpc2 hax hdx hM2) fun _ ⟨hpc3, hP⟩ =>
          Eventually.bind (fStep hp hg hpre hpc3 hP) fun _ ⟨hpc4, hS, hlt, hrsp⟩ => store hp hpre hpc4 hS hlt hrsp
  refine Eventually.bind (prologue hp hpre) fun st0 ⟨hc, hP⟩ => ?_
  rcases hc with ⟨hpc, hn⟩ | ⟨hpc, hs⟩
  · exact Eventually.bind (noneInv hp hinv hpre hn hpc hP) fun _ ⟨hpc1, hH⟩ =>
      Eventually.bind (mulStep hp hmul hpre hpc1 hH) fun _ ⟨hpc2, hHm⟩ => noneArp hp hpre hpc2 hHm kA
  · exact someArp hp hpre hs hpc hP kA

end

end X86.Pilot.Round
