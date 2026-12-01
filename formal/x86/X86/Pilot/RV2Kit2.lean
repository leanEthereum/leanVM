module

public import X86.Pilot.RV2Vals
public meta import X86.Code.F.Whir_replay_whir_ccdce52b
public meta import X86.Sym

/-!
# `whir::replay_whir`: step kit for the frame's locals

`OkCfg`: the admitted configuration every point after `derive_config` holds. A point through a walk writing the frame
below the pushes (`ptb_walk`, `PtB.same` for a walk writing nothing), a call after such a walk (`callFactsF`,
`ptb_callF`), a word a walk leaves (`wword`), the setup's words read (`w40`, ...).
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf)

@[expose] public section

theorem LOf_le {m : MachineData} (h : Shp m) : LOf m ≤ 6 := by
  unfold LOf WdcModel.rounds; have := h.2.2.2; omega

theorem lw_lt (l : Nat) : lw l < 2 ^ 64 := by
  cases l <;> simp [lw, WdcModel.foldAt]

variable [AllocModel] [XHostV]

/-- The admitted configuration: an admitted shape, the query counts' slice as long as the levels. -/
def OkCfg (m : MachineData) : Prop := Shp m ∧ qlOf m = LOf m

/-! ## The setup's words -/

omit [AllocModel] in
theorem wsC_len (m : MachineData) (c : Cfg) : (wsC m c).length = 15 := rfl

omit [AllocModel] in
theorem w40 {m : MachineData} {c : Cfg} {d : DataMem} (h : WordsAt d (B m) (ws m c)) :
    X86.word d (B m + BitVec.ofNat 64 40) = BitVec.ofNat 64 (LOf m - 1) := 
    h ((wsC m c)[2]'(by rw [wsC_len]; decide)) (List.mem_append_right _ (List.getElem_mem _))

omit [AllocModel] in
theorem w16 {m : MachineData} {c : Cfg} {d : DataMem} (h : WordsAt d (B m) (ws m c)) :
    X86.word d (B m + BitVec.ofNat 64 16) = qpOf m := 
    h ((wsC m c)[0]'(by rw [wsC_len]; decide)) (List.mem_append_right _ (List.getElem_mem _))

omit [AllocModel] in
theorem w24 {m : MachineData} {c : Cfg} {d : DataMem} (h : WordsAt d (B m) (ws m c)) :
    X86.word d (B m + BitVec.ofNat 64 24) = qlW m := 
    h ((wsC m c)[1]'(by rw [wsC_len]; decide)) (List.mem_append_right _ (List.getElem_mem _))

omit [AllocModel] in
theorem w144 {m : MachineData} {c : Cfg} {d : DataMem} (h : WordsAt d (B m) (ws m c)) :
    X86.word d (B m + BitVec.ofNat 64 144) = BitVec.ofNat 64 (LOf m) := 
    h ((wsC m c)[5]'(by rw [wsC_len]; decide)) (List.mem_append_right _ (List.getElem_mem _))

omit [AllocModel] in
theorem w136 {m : MachineData} {c : Cfg} {d : DataMem} (h : WordsAt d (B m) (ws m c)) :
    X86.word d (B m + BitVec.ofNat 64 136) = c.pF := 
    h ((wsC m c)[4]'(by rw [wsC_len]; decide)) (List.mem_append_right _ (List.getElem_mem _))

omit [AllocModel] in
theorem w152 {m : MachineData} {c : Cfg} {d : DataMem} (h : WordsAt d (B m) (ws m c)) :
    X86.word d (B m + BitVec.ofNat 64 152) = c.pL := 
    h ((wsC m c)[6]'(by rw [wsC_len]; decide)) (List.mem_append_right _ (List.getElem_mem _))

/-! ## Walks writing the frame -/

/-- A word a walk from a point leaves in the frame. -/
theorem wword {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) {ret : BitVec 64}
    {S : SState} {st1 : MachineState} (hm1 : Match (E1 m d ret) S st1.data) (hrg : S.regions = [280]) {o : Nat}
    (ho : o + 8 ≤ 280) :
    X86.word st1.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym S.mem 0 o 8).eval (E1 m d ret) :=
  hm1.word (E1_wf hpre hk ret) (by rw [hrg]; rfl) rfl ho

/-- **A point through a walk writing nothing.** -/
theorem PtB.same {m : MachineData} {c : Cfg} {st st1 : MachineState} (h : PtB m c st)
    (hd : st1.data.dmem = st.data.dmem) (h14 : reg st1.data .r14 = reg st.data .r14)
    (hsp : rspOf st1.data = B m + BitVec.ofNat 64 8) (hdf : st1.data.df = st.data.df) : PtB m c st1 :=
  ⟨h14.trans h.r14, hsp, by rw [hd]; exact h.words, hdf.trans h.df, by rw [hd]; exact h.fr, by rw [hd]; exact h.ko,
    by rw [hd]; exact h.lv, by rw [hd]; exact h.cfg⟩

/-- **A walk writing the frame below the pushes** and missing the setup's words. -/
theorem ptb_walk {m : MachineData} (hpre : Pre m) {c : Cfg} {st st1 : MachineState} {ret : BitVec 64} {S : SState}
    (h : PtB m c st) (hm1 : Match (E1 m st.data ret) S st1.data) {lim : List (Nat × Nat × Nat)}
    (hww : writesWithin S lim = true)
    (hl : lim.all (fun p => p.1 == 0 && decide (0 ≤ p.2.1) && decide (p.2.2 ≤ 272)) = true)
    (hl0 : lim.all (fun p => p.1 == 0) = true) (hav : wordsAvoid (ws m c) 0 280 lim = true) :
    SameOutside st.data.dmem st1.data.dmem (InRange (B m) 272) ∧ Kept st.data.dmem st1.data.dmem ∧
      WordsAt st1.data.dmem (B m) (ws m c) ∧ SameOutside m.dmem st1.data.dmem (Fr m) ∧
      Kept m.dmem st1.data.dmem ∧ Lv m st1.data.dmem ∧ CfgB m c st1.data.dmem := by
  have hwf := E1_wf hpre h.ko ret
  have hf := walk_frame hpre h.ko hm1 hww hl
  have hk := hm1.kept hwf
  obtain ⟨a, b, c', d'⟩ := frame_keep hpre h hf hk
  exact ⟨hf, hk, WordsAt.walk1 h.words hm1 hwf hww rfl hav hl0, a, b, c', d'⟩

/-- A point after such a walk: the point's fields. -/
theorem ptb_of_walk {m : MachineData} (hpre : Pre m) {c : Cfg} {st st1 : MachineState} {ret : BitVec 64}
    {S : SState} (h : PtB m c st) (hm1 : Match (E1 m st.data ret) S st1.data) {lim : List (Nat × Nat × Nat)}
    (hww : writesWithin S lim = true)
    (hl : lim.all (fun p => p.1 == 0 && decide (0 ≤ p.2.1) && decide (p.2.2 ≤ 272)) = true)
    (hl0 : lim.all (fun p => p.1 == 0) = true) (hav : wordsAvoid (ws m c) 0 280 lim = true)
    (h14 : S.reg .r14 = some (.reg .r14)) (hsp : S.reg .rsp = some (.ptr 0 8)) : PtB m c st1 := by
  obtain ⟨-, -, hw, hfr, hko, hlv, hcf⟩ := ptb_walk hpre h hm1 hww hl hl0 hav
  exact ⟨(reg_of hm1 h14).trans h.r14, (reg_of hm1 hsp).trans (eval_ptr rfl 8), hw, hm1.df.trans h.df, hfr, hko, hlv,
    hcf⟩

/-- A call after a walk: RDI the transcript, RSP the frame's base. -/
theorem callFactsF {m : MachineData} {c : Cfg} {st st1 : MachineState} {ret : BitVec 64} {S : SState}
    (hb : PtB m c st) (hm1 : Match (E1 m st.data ret) S st1.data) (hdi : S.reg .rdi = some (.reg .r14))
    (hsp : S.reg .rsp = some (.ptr 0 0)) :
    reg st1.data .rdi = selfOf m ∧ rspOf st1.data = B m ∧ st1.data.df = st.data.df :=
  ⟨(reg_of hm1 hdi).trans hb.r14, (reg_of hm1 hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), hm1.df⟩

/-- **A point through a walk writing the frame and a callee writing in `XT`.** -/
theorem ptb_callF {m : MachineData} (hpre : Pre m) {c : Cfg} {st st1 st2 : MachineState} (h : PtB m c st)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 272)) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hw1 : WordsAt st1.data.dmem (B m) (ws m c))
    (hsp1 : rspOf st1.data = B m) (hdf1 : st1.data.df = st.data.df) (h14 : reg st1.data .r14 = reg st.data .r14)
    {X : BitVec 64 → Prop} (hf2 : SameOutside st1.data.dmem st2.data.dmem X) (hX : ∀ q, X q → XT m q)
    (hsv : Saved st1.data st2.data) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64) : PtB m c st2 := by
  obtain ⟨hfr1, hko1, hlv1, hcf1⟩ := frame_keep hpre h hf1 hk1
  exact ⟨(hsv.1 .r14 rfl).trans (h14.trans h.r14), by rw [hsp2, hsp1], words_xt hpre (ws_off m c) hw1 hf2 hX,
    hsv.2.2.trans (hdf1.trans h.df), (hfr1.trans hf2).mono fun q hq => hq.elim id fun hq => xt_fr hpre (hX q hq),
    hko1.trans hsv.2.1, fun q hq => ((xt_keep hpre hf2 hX).2 q).trans (hlv1 q hq), hcf1.xt hpre hf2 hX hsv.2.1⟩

end

end X86.Pilot.RV2
