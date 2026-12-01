module

public import X86.Pilot.MsoDefs

/-!
# `multilinear::stack_offsets`: to `vec![0; n]` and back

`toCall`: the entry walk `wA` to the call (`AtCall`); `preFE`: the callee's precondition there; `toB`: the call, then
the frame, `offsets`' header and the zero block (`Fix`, `AtB`).
-/

namespace X86.Pilot.Mso

open X86.Sym X86.Cfg X86.Code.F.Multilinear_stack_offsets_1bbfae70 X86.Alloc X86.AllocModel X86.Pilot.MallocKit
  X86.Pilot.ZeroedKit

@[expose] public section

def feL : Label := "_RINvNtCsaWpKMZoDXGk_5alloc3vec16from_elem_globalyECsfS5akGJsFWA_8verifier"

section
variable [AllocModel]

theorem fN {m : MachineData} (h : Pre m) {c : Nat} (hc : c < 72) :
    (F m + BitVec.ofNat 64 c).toNat = (rspOf m).toNat - 64 + c := by
  obtain ⟨-, -, eF, -, -, hE, -⟩ := nums h
  rw [toNat_add_ofNat _ _ (by omega), eF]

omit [AllocModel] in
theorem f64 (m : MachineData) : F m + BitVec.ofNat 64 64 = rspOf m := below_add _ _

theorem frameMap {m : MachineData} (h : Pre m) : Mapped m.dmem (F m) 72 ∧ NoWrap (F m) 72 := by
  obtain ⟨eW, -, eF, h1, -, hE, -⟩ := nums h
  have w0 := h.stk.wNw
  unfold NoWrap at w0
  exact ⟨mapped_sub h.stk.wMap h.stk.wNw (by omega) (by omega), by unfold NoWrap; omega⟩

/-- At `vec![0; n]`'s call. -/
structure AtCall (m : MachineData) (d : MachineData) : Prop where
  rsp : rspOf d = F m
  rdi : reg d .rdi = F m + BitVec.ofNat 64 8
  rsi : reg d .rsi = reg m .rdx
  rbx : reg d .rbx = outOf m
  r14 : reg d .r14 = szP m
  r15 : reg d .r15 = reg m .rdx
  cs : ∀ r ∈ [Reg64.rbp, .r13], reg d r = reg m r
  cf : CallFrame m (F m) (ws m) d
  frame : SameOutside m.dmem d.dmem (InRange (F m) 64)

variable [XHostV]

theorem toCall {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) {R : MachineState → Prop}
    (cont : ∀ st, Stop.Ok (Env.ofMachine m [(F m, 72)] (fun _ => 0) (Host.addrOf (k + 12)).toBitVec) k st
      (.call feL 12) → AtCall m st.data → Eventually (stepX) R st) :
    Eventually (stepX) R ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hFm, hFn⟩ := frameMap h
  obtain ⟨eW, eZ, eF, h1, h2, hE, hal⟩ := nums h
  let EA := Env.ofMachine m [(F m, 72)] (fun _ => 0) (Host.addrOf (k + 12)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨hFm, hFn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match EA SA m := match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 64).trans (f64 m)).symm, trivial⟩
    trivial trivial trivial
  ok_split wA_ok with hdi hsi hsp hbx h14 h15 hkk w32 w40 w48 w56 w64 hww hrg
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => cont st1 hpc1 ?_, trivial⟩
  have hW : ∀ o, o + 8 ≤ 72 → word st1.data.dmem (F m + BitVec.ofNat 64 o) = (loadSym wA.S0.mem 0 o 8).eval EA :=
    fun o ho => hm1.word hwf (r := 0) (sz := 72) (by rw [hrg]; rfl) rfl ho
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  refine ⟨(reg_of hm1 hsp).trans (ptr0 rfl), (reg_of hm1 hdi).trans (eval_ptr rfl 8), reg_of hm1 hsi,
    reg_of hm1 hbx, reg_of hm1 h14, reg_of hm1 h15, fun r hr => reg_all hm1 hkk (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp),
    ⟨fun p hp => ?_, hm1.df, hk1⟩, ?_⟩
  · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact (hW 32 (by decide)).trans (by rw [w32]; rfl)
    · exact (hW 40 (by decide)).trans (by rw [w40]; rfl)
    · exact (hW 48 (by decide)).trans (by rw [w48]; rfl)
    · exact (hW 56 (by decide)).trans (by rw [w56]; rfl)
    · refine (hW 64 (by decide)).trans ?_
      rw [w64]
      show EA.load 0 64 8 = word m.dmem (rspOf m)
      rw [load_eq (r := 0) rfl hFm (by decide), f64]
  · have hf := hm1.sameOutside_range hwf hww (r := 0) (sz := 72) (lo := 0) (hi := 64) rfl (hFn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at hf
    exact hf

omit [XHostV] in
theorem wzEq {m d : MachineData} (h : Pre m) (hsp : rspOf d = F m) : WZ 32 d = WZ 96 m ∧ ZZ 32 d = ZZ 96 m := by
  obtain ⟨eW, eZ, eF, h1, h2, hE, hal⟩ := nums h
  unfold WZ ZZ
  rw [hsp]
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩ <;>
    rw [toNat_below (by omega), toNat_below (by omega), eF] <;> omega

omit [XHostV] in
/-- `vec![0; n]`'s precondition at its call. -/
theorem preFE {m d : MachineData} (h : Pre m) (ha : AtCall m d) : FromElemU64.Pre d := by
  obtain ⟨eW, eZ, eF, h1, h2, hE, hal⟩ := nums h
  obtain ⟨e1, e2⟩ := wzEq h ha.rsp
  obtain ⟨hFm, hFn⟩ := frameMap h
  have hs := h.stk
  have hk := ha.cf.kept
  have w0 := hs.wNw
  have z0 := hs.zNw
  have wG := hs.wG
  unfold NoWrap at w0 z0
  unfold Apart at wG
  have hd : (rspOf d).toNat = (rspOf m).toNat - 64 := by rw [ha.rsp, eF]
  have ho : FromElemU64.outOf d = F m + BitVec.ofNat 64 8 := ha.rdi
  have hoN : (F m + BitVec.ofNat 64 8).toNat = (rspOf m).toNat - 56 := by rw [fN h (by decide)]; omega
  refine ⟨⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ha.cf.df.trans hs.df⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]; exact (hs.wMap.mono (by omega)).of_kept hk
  · rw [e1]; exact hs.wNw.mono (by omega)
  · rw [e1]; exact hs.wG.mono (by omega) (Nat.le_refl _)
  · rw [e2]; exact hs.zMap.of_kept hk
  · rw [e2]; exact hs.zNw
  · rw [e2]; exact hs.zG
  · show 8 * (reg d .rsi).toNat ≤ _
    rw [ha.rsi]
    exact h.n8
  · rw [ho]
    unfold NoWrap at hFn
    exact (mapped_sub hFm (by unfold NoWrap; omega) (by omega) (by omega)).of_kept hk
  · rw [ho]; unfold NoWrap; omega
  · rw [ho, e1]; unfold Apart; omega
  · rw [ho, e2]; unfold Apart; omega
  · rw [ho]; unfold Apart; omega

omit [XHostV] in
/-- **Back from `vec![0; n]`**: the frame, the header, the zero block. -/
theorem afterFE {m d d' : MachineData} (h : Pre m) (ha : AtCall m d) (hsp : rspOf d' = rspOf d + 8#64)
    (hq : FromElemU64.Post d d') :
    Fix m (word d'.dmem (F m + BitVec.ofNat 64 16)) d' ∧ reg d' .r15 = reg m .rdx ∧
      ∀ t < nOf m, word d'.dmem (word d'.dmem (F m + BitVec.ofNat 64 16) + BitVec.ofNat 64 (8 * t)) = 0 := by
  obtain ⟨eW, eZ, eF, h1, h2, hE, hal⟩ := nums h
  obtain ⟨e1, e2⟩ := wzEq h ha.rsp
  obtain ⟨hFm, hFn⟩ := frameMap h
  obtain ⟨q8, q24, hq0, hqn, hfr, hsv⟩ := hq
  have ho : FromElemU64.outOf d = F m + BitVec.ofNat 64 8 := ha.rdi
  have hn : FromElemU64.nOf d = nOf m := by show (reg d .rsi).toNat = _; rw [ha.rsi]; rfl
  have hb : FromElemU64.blk d d' = word d'.dmem (F m + BitVec.ofNat 64 16) := by
    unfold FromElemU64.blk; rw [ho, ← add_ofNat_add]
  rw [ho, hn, hb, e1, e2] at hfr
  rw [hn, hb] at hq0 hqn
  rw [ho] at q8 q24
  rw [← add_ofNat_add] at q24
  generalize hqd : word d'.dmem (F m + BitVec.ofNat 64 16) = q at hfr hq0 hqn ⊢
  have hs := h.stk
  have w0 := hs.wNw
  have wG := hs.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at w0 b0 hFn
  unfold Apart at wG
  have hk := ha.cf.kept
  have hl : ∀ a, live d.dmem a = live m.dmem a := live_eq ha.frame fun i hi hx => by revert hx; range_omega
  have hnq : ∀ a, (m.dmem.get? a).isSome → ¬InRange q (8 * nOf m) a := by
    intro a ha' hx
    by_cases h0 : nOf m = 0
    · rw [h0] at hx; unfold InRange at hx; omega
    · exact RustAlloc.not_fresh (hqn h0).2.2.1 (hk _ ha') hx
  have hfF : ∀ o, o < 72 → (m.dmem.get? (F m + BitVec.ofNat 64 o)).isSome := fun o ho => hFm o ho
  refine ⟨⟨by rw [hsp, ha.rsp], (hsv.1 .rbx rfl).trans ha.rbx, (hsv.1 .r14 rfl).trans ha.r14, fun r hr => ?_,
    ha.cf.call hsv hfr fun p hp i hi hx => ?_, q8.trans ha.rsi, hqd, q24.trans ha.rsi, ⟨fun h0 => (hq0 h0).1,
    fun h0 => ?_⟩, (ha.frame.trans hfr).mono fun a ha' => ?_⟩, (hsv.1 .r15 rfl).trans ha.r15, fun t ht => ?_⟩
  · have hc : calleeSaved r = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> rfl
    exact (hsv.1 r hc).trans (ha.cs r hr)
  · have ho' : 32 ≤ p.1 ∧ p.1 ≤ 64 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [← add_ofNat_add] at hx
    rcases hx with hx | hx | hx | hx | hx
    · revert hx; range_omega
    · exact hnq _ (hfF _ (by omega)) hx
    · revert hx; range_omega
    · revert hx; range_omega
    · revert hx; range_omega
  · obtain ⟨q0, qa, hF, -, hadd⟩ := hqn h0
    refine ⟨q0, qa, ⟨hF.1, fun i hi => ?_, hF.2.2.1, hF.2.2.2⟩,
      ⟨hadd.1, fun a ha' => (hadd.2 a ha').trans (hl a), (hl _).symm.trans hadd.3⟩⟩
    rcases hm : m.dmem.get? (q + BitVec.ofNat 64 i) with _ | x
    · rfl
    · have := hk _ (by rw [hm]; rfl)
      rw [hF.2.1 i hi] at this
      exact absurd this (by decide)
  · unfold Chg
    rcases ha' with ha' | ha' | ha' | ha' | ha' | ha'
    · exact .inr (.inr (.inl (by revert ha'; range_omega)))
    · exact .inr (.inr (.inl (by revert ha'; range_omega)))
    · exact .inl ha'
    · exact .inr (.inl ha')
    · exact .inr (.inr (.inl (by revert ha'; range_omega)))
    · exact .inr (.inr (.inr ha'))
  · have h0 : nOf m ≠ 0 := by omega
    obtain ⟨-, -, hF, hz, -⟩ := hqn h0
    refine FromElemUsize.word_zero (hF.2.2.1.shift (by omega)) fun i hi => ?_
    rw [← add_ofNat_add]
    exact hz _ (by omega)

/-- Back from `vec![0; n]` (12). -/
structure AtB (k : Nat) (m : MachineData) (q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 12)
  fix : Fix m q st.data
  r15 : reg st.data .r15 = reg m .rdx
  zero : ∀ t < nOf m, word st.data.dmem (q + BitVec.ofNat 64 (8 * t)) = 0

theorem toB {k : Nat} (hp : Placed code k) (hfe : Spec (Labels.label feL) FromElemU64.Pre FromElemU64.Post)
    {m : MachineData} (h : Pre m) :
    Eventually (stepX) (fun st => ∃ q, AtB k m q st) ⟨m, Host.addrOf k⟩ :=
  toCall hp h fun st1 hpc ha => call_leaf hpc hfe (preFE h ha) fun st2 hpc2 hsp2 hq => .done _ <| by
    obtain ⟨hfx, h15, hz⟩ := afterFE h ha hsp2 hq
    exact ⟨_, hpc2, hfx, h15, hz⟩

end

end

end X86.Pilot.Mso
