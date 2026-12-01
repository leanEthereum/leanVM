module

public import X86.Pilot.GFrLo
public meta import X86.Code.F.Grind_from_836b3d50
public meta import X86.Sym

/-!
# `grind_from`: the nonce absorbed and the challenge held

From `T76`: `absorb(self, n0, 0, 4)` (`w76`, `tail1`), `keccak_f(self + 24)` (`w82`, `tail2`), then the rate zeroed,
nothing pending, the challenge's tag and words, `Some(n0)` and the return (`w85`, `tail3`). `TailFix`: what the tail
keeps.
-/

namespace X86.Pilot.GFr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Model.Keccak X86.Pilot.ProverTr
  X86.Pilot.GrindN X86.Pilot.GFrWalks X86.Code.F.Grind_from_836b3d50
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.AddScalar (selfOf keep_of)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- What the tail keeps: the frame's words; every byte outside the stack window, the registry and `self` as at the
entry; the registry's entries; memory's domain; DF. -/
structure TailFix (K : Nat) (m d : MachineData) : Prop where
  ws : WordsAt d.dmem (G m) (wsF m)
  fr : SameOutside m.dmem d.dmem (fun q => InRange (W K m) (stack + K) q ∨ InRange base size q ∨
    InRange (selfOf m) 232 q)
  lv : ∀ q, live d.dmem q = live m.dmem q
  kept : Kept m.dmem d.dmem
  df : d.df = m.df

omit [XHostV] in
theorem Fix.tail {K : Nat} {m d : MachineData} (hF : Fix K m d) : TailFix K m d :=
  ⟨hF.ws, hF.fr.mono fun _ hq => hq.elim .inl fun h => .inr (.inl h), hF.lv, hF.kept, hF.df⟩

/-- **`TailFix` through writes** below the frame's words and in `self`. -/
theorem TailFix.call {K D : Nat} {m d d' : MachineData} (h : Pre K D m) (hT : TailFix K m d)
    {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ q, X q → Lo K m q ∨ InRange (selfOf m) 232 q) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) :
    TailFix K m d' := by
  obtain ⟨hG, hW, h0, k6, ww, sN, sW, wG, sG, b0⟩ := geo h
  have hs : ∀ o, o < 632 → ¬InRange (selfOf m) 232 (G m + BitVec.ofNat 64 o) := fun o ho hr => by
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hr
    omega
  refine ⟨fun p hp => ?_, (hT.fr.trans hf).mono fun q hq => ?_, fun q => ?_, hT.kept.trans hk, hdf.trans hT.df⟩
  · have ho : 8 ≤ p.1 ∧ p.1 + 8 ≤ 632 := by
      simp only [wsF, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    refine (hf.word fun i hi hx => ?_).trans (hT.ws p hp)
    rw [← add_ofNat_add] at hx
    rcases hX _ hx with hx | hx
    · exact not_lo h (by omega) (by omega) hx
    · exact hs _ (by omega) hx
  · rcases hq with hq | hq
    · exact hq
    · rcases hX q hq with hq | hq
      · exact .inl (lo_in h hq)
      · exact .inr (.inr hq)
  · rw [live_eq hf fun i hi hx => ?_]
    · exact hT.lv q
    · have hb : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega)
      rcases hX _ hx with hx | hx
      · unfold Lo at hx
        rw [inRange_iff (by omega), hb] at hx
        omega
      · rw [inRange_iff (by omega), hb] at hx
        omega

/-- A word of `self` at `o` under `TailFix`, outside what the tail wrote: as at the entry. -/
theorem Fix.self {K D : Nat} {m d : MachineData} (h : Pre K D m) (hF : Fix K m d) {o : Nat} (ho : o + 8 ≤ 232) :
    word d.dmem (selfOf m + BitVec.ofNat 64 o) = word m.dmem (selfOf m + BitVec.ofNat 64 o) := by
  obtain ⟨hG, hW, h0, k6, ww, sN, sW, wG, sG, b0⟩ := geo h
  refine hF.fr.word fun i hi hr => ?_
  rw [← add_ofNat_add] at hr
  rcases hr with hr | hr
  · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hr
    omega
  · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hr
    omega

/-- Back from `absorb(self, n0, 0, 4)` (82). -/
structure A82 (K k : Nat) (m : MachineData) (n0 : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 82)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 8
  rbp : reg st.data .rbp = BitVec.ofNat 64 n0
  r15 : reg st.data .r15 = selfOf m
  tAt : TAt st.data.dmem (selfOf m) (absorb (tIn m) (BitVec.ofNat 64 n0) 0 4)
  tf : TailFix K m st.data

/-- **The nonce absorbed.** -/
theorem tail1 {K D k : Nat} (hp : Placed code k) (hab : Spec (Labels.label absL) FsAbsorb.Pre FsAbsorb.Post)
    {m : MachineData} (h : Pre K D m) {n0 : Nat} {st : MachineState} (hH : T76 K k m n0 st) :
    Eventually stepX (A82 K k m n0) st := by
  obtain ⟨hG, hW, h0, k6, ww, sN, sW, wG, sG, b0⟩ := geo h
  obtain ⟨fM, fN⟩ := frm_ok h
  have hk0 := hH.fx.kept
  let E := Env.ofMachine st.data [(G m, 632)] (fun _ => 0) (Host.addrOf (k + 82)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨fM.of_kept hk0, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S76 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w76_0 with hcs0 hk hcx hdx hsi hdi hsp l0 hww hrg
  refine walk_then hp w76 hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 0) (8 - 0)) :=
    hm1.sameOutside_range hwf hww (r := 0) (sz := 632) (lo := 0) (hi := 8) rfl (fN.mono (by omega)) (by decide)
  have hlo : ∀ q, InRange (G m + BitVec.ofNat 64 0) (8 - 0) q → Lo K m q := fun q hq => by
    rw [BitVec.add_zero, inRange_iff (by omega)] at hq
    unfold Lo
    rw [inRange_iff (by omega)]
    omega
  have hF1 : Fix K m st1.data := hH.fx.call h hf1 (fun q hq => .inl (hlo q hq)) (hm1.kept hwf) hm1.df
    (live_eq hf1 fun i hi hx => by
      have := lo_in h (hlo _ hx)
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at this
      omega)
  have hsp1 : rspOf st1.data = G m := (reg_of hm1 hsp).trans (ptr0 rfl)
  have hsf : FsAbsorb.selfOf st1.data = selfOf m := (reg_of hm1 hdi).trans hH.r15
  have hF : (FsAbsorb.F st1.data).toNat = (G m).toNat - 336 := by
    unfold FsAbsorb.F; rw [hsp1, toNat_below (by omega)]
  obtain ⟨zM, zN⟩ := part_ok h.gf.stk.wMap h.gf.stk.wNw hF1.kept (b := FsAbsorb.F st1.data) (n := 344) (by omega)
    (by omega)
  have rcW := h.gf.rcW
  have rcS := h.gf.rcS
  unfold Apart at rcW rcS
  have ht : TAt st1.data.dmem (selfOf m) (tIn m) := by
    refine ⟨fun j hj => (hF1.self h (by omega)).trans ?_, (hF1.self h (by omega)).trans ?_⟩
    · unfold tIn tCut; simp [hj]
    · unfold tIn tCut; simp
  have n4 := h.gf.n4
  have hP : FsAbsorb.Pre st1.data := by
    refine ⟨?_, ?_, by rw [hsf]; exact h.gf.sM.of_kept hF1.kept, by rw [hsf]; exact h.gf.sN,
      by rw [hsp1]; omega, zM, zN, by rw [hsf]; unfold Apart; omega,
      hF1.tbl h.gf.rcAt (by rw [rcBytes_length]; exact h.gf.rcNw) (by rw [rcBytes_length]; exact h.gf.rcW)
        (by rw [rcBytes_length]; exact h.rcG) h.gf.stk.wNw, h.gf.rcNw, by rw [hsf]; exact h.gf.rcS,
      by unfold Apart; omega⟩
    · rw [hsf, ← BitVec.add_zero (selfOf m), hF1.self h (by omega), BitVec.add_zero]
      exact h.gf.ground
    · unfold FsAbsorb.nOf
      rw [hsf, ht.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
  refine call_leaf (env := E) hpc1 hab hP fun st2 hpc2 hsp2 hQ => .done _ ?_
  rw [← hsf] at ht
  have hT2 := fsAbsorb_tAt ht n4 hQ
  have hc : FsAbsorb.c0Of st1.data = BitVec.ofNat 64 n0 ∧ FsAbsorb.c1Of st1.data = 0 ∧
      FsAbsorb.tagOf st1.data = 4 := ⟨(reg_of hm1 hsi).trans hH.rbp, reg_of hm1 hdx, reg_of hm1 hcx⟩
  rw [hc.1, hc.2.1, hc.2.2, hsf] at hT2
  obtain ⟨-, -, hfa, hcs, hka, hdfa⟩ := hQ
  rw [hsf] at hfa
  refine ⟨hpc2, by rw [hsp2, hsp1], (hcs .rbp rfl).trans ((hm1.calleeSaved hcs0 .rbp rfl).trans hH.rbp),
    (hcs .r15 rfl).trans ((hm1.calleeSaved hcs0 .r15 rfl).trans hH.r15), hT2,
    hF1.tail.call h hfa (fun q hq => ?_) hka hdfa⟩
  rcases hq with hq | hq
  · refine .inr ?_
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hq
    rw [inRange_iff (by omega)]
    omega
  · refine .inl ?_
    rw [inRange_iff (by omega), hF] at hq
    unfold Lo
    rw [inRange_iff (by omega)]
    omega

end

end

end X86.Pilot.GFr
