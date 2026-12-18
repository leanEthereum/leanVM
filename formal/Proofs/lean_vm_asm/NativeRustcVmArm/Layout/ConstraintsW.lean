module

public import Bridge.NativeRustcVmArm.Code.Vm.ConstraintsW.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import NativeRustcVmArm.Layout.ConstraintsW.Exec
public import NativeRustcVmArm.Layout.Frame
public import NativeRustcVmArm.Layout.FormBufAddTerm.Lemmas
public import NativeRustcVmArm.Transcript.Glue
/-! `constraints_w` copies the JUMP row's three selected entries into locals/registers before
writing either constraint. Short rows supply zero for missing entries. -/

namespace NativeRustcVmArm.Layout.ConstraintsW

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.ConstraintsW NativeVm.Model
open NativeRustcVmArm.Arrays (entry_match keepsAll wf_one pc_cond regs_eq_of)
open NativeRustcVmArm.Layout.Forms (Match.sameOutside_of inRange_of_written)
open NativeRustcVm (EWAt EWsAt ewOf ewsOf addr_add_add addr_add_zero)

public section

abbrev row (m : MachineData) : Array EW := slice m m.regs.X1 m.regs.X2
abbrev elt (m : MachineData) (i : Nat) : EW := (row m).getD i 0
abbrev N := constraintsWStack
abbrev fb (m : MachineData) := fbase m 144
abbrev loc (m : MachineData) (o : Nat) := fb m + BitVec.ofNat 64 o
abbrev out (m : MachineData) := m.regs.X3.toBitVec
abbrev rp (m : MachineData) := m.regs.X1.toBitVec
abbrev Fr (m0 m : MachineData) := Layout.Frame m0 144 N slots (InRange (out m0) 48) m
abbrev Post (m0 : MachineData) (s : MachineState) := s.pc = retOf m0 ∧ ConstraintsWPost m0 s.data

private theorem hF : 144 ≤ N := by decide
private theorem le_mul : 144 + ewMulStack ≤ N := by decide
private theorem slots_top : ∀ p ∈ slots, 96 ≤ p.1 ∧ p.1 + 8 ≤ 144 := by decide

private theorem constraints_jump (r : Array EW) : constraintsW 4 r =
    #[r.getD 13 0 + r.getD 5 0 * r.getD 12 0, r.getD 5 0 * (r.getD 13 0 + 1)] := by
  unfold constraintsW LeanVM.Protocol.Verifier.opJump
  rfl

private theorem constraints_other {op : Nat} (h : op ≠ 4) (r : Array EW) : constraintsW op r = #[] := by
  unfold constraintsW LeanVM.Protocol.Verifier.opJump
  simp [h]

private theorem row_getD {m : MachineData} {i : Nat} (h : i < m.regs.X2.toNat) :
    elt m i = ewOf m.dmem (rp m + BitVec.ofNat 64 (24 * i)) := by
  unfold elt Array.getD
  simp [slice, h, ewsOf]

private theorem row_zero {m : MachineData} {i : Nat} (h : m.regs.X2.toNat ≤ i) : elt m i = 0 := by
  unfold elt Array.getD
  simp [slice, ewsOf]
  omega

private theorem ptr0 [Labels] (env : Env) (r : Nat) : (Sym.ptr r 0).eval env = env.base r := by
  simp [Sym.eval]

private theorem frame_map {m0 st : MachineData} (h : ConstraintsWPre m0) (hf : Fr m0 st) :
    Readable st (fb m0) 144 := by
  obtain ⟨hm, hn, _⟩ := Arrays.frame_ok h.1 hF
  exact ⟨fun i hi ↦ hf.kept _ (hm i hi), hn⟩

private theorem frame_match [Labels] {m0 st : MachineData} (h : ConstraintsWPre m0) (hf : Fr m0 st) :
    (Env.ofMachine st [(fb m0, 144)]).WF ∧ Match (Env.ofMachine st [(fb m0, 144)]) frameS st := by
  have hr := frame_map h hf
  exact ⟨wf_one hr.1 hr.2, match_ofMachine ⟨rfl, fun _ ↦ Arrays.frame_aligned h.1 hF rfl, trivial⟩
    (by rw [hf.sp, ptr0]; rfl) trivial trivial trivial trivial⟩

private theorem out_match [Labels] {m0 st : MachineData} (h : ConstraintsWPre m0) (hf : Fr m0 st)
    (hx : st.regs.X19 = m0.regs.X3) :
    (Env.ofMachine st [(fb m0, 144), (out m0, 48)]).WF ∧
      Match (Env.ofMachine st [(fb m0, 144), (out m0, 48)]) outS st := by
  have hr := h.2.2.1
  have ha := h.2.2.2
  let env := Env.ofMachine st [(fb m0, 144), (out m0, 48)]
  have hwf : env.WF := Env.wf_of ⟨frame_map h hf, ⟨fun i hi ↦ hf.kept _ (hr.1 i hi), hr.2⟩, trivial⟩
    (List.pairwise_pair.mpr (Layout.apart_frame h.1 hF ha))
  refine ⟨hwf, match_ofMachine ⟨rfl, fun _ ↦ Arrays.frame_aligned h.1 hF rfl, rfl, nofun, trivial⟩
    (by rw [hf.sp, ptr0]; rfl) ⟨?_, trivial⟩ trivial trivial trivial⟩
  show _ = (Sym.ptr 1 0).eval env
  rw [ptr0]
  exact congrArg UInt64.toBitVec hx

private theorem region_writes [Labels] {env : Env} {T : SState} {st : MachineData}
    (hm : Match env T st) (hwf : env.WF) {r o n sz : Nat} {b : BitVec 64}
    (hb : env.regions[r]? = some (b, sz)) (hle : o + n ≤ sz)
    (hw : ∀ w ∈ T.mem, w.r = r ∧ o ≤ w.off ∧ w.off + w.n ≤ o + n) :
    SameOutside env.mem0 st.dmem (InRange (b + BitVec.ofNat 64 o) n) :=
  Match.sameOutside_of hm hwf _ fun _ ⟨w, hw', b', sz', hb', hp, hp'⟩ ↦ by
    obtain ⟨hr, ho, hn⟩ := hw w hw'
    rw [hr, hb] at hb'
    obtain ⟨rfl, rfl⟩ := Option.some.inj hb'
    exact inRange_of_written (hwf.noWrap _ _ _ hb) hle hp hp' ho hn

private theorem writeEW [Labels] {env : Env} {T : SState} {st : MachineData} {r o sz : Nat}
    {b : BitVec 64} {x : EW} {s0 s1 s2 : Sym}
    (hm : Match env T st) (hb : env.regions[r]? = some (b, sz)) (hle : o + 24 ≤ sz)
    (h0 : ∀ i < 8, findWrite r (o + i) T.mem = some (s0, i))
    (h1 : ∀ i < 8, findWrite r (o + 8 + i) T.mem = some (s1, i))
    (h2 : ∀ i < 8, findWrite r (o + 16 + i) T.mem = some (s2, i))
    (e0 : s0.eval env = x.c0.toBitVec) (e1 : s1.eval env = x.c1.toBitVec) (e2 : s2.eval env = x.c2.toBitVec) :
    EWAt st.dmem (b + BitVec.ofNat 64 o) x := by
  have w0 := Layout.Match.wordAt_write hm hb (by omega) h0
  have w1 := Layout.Match.wordAt_write hm hb (by omega) h1
  have w2 := Layout.Match.wordAt_write hm hb (by omega) h2
  rw [e0, UInt64.ofBitVec_toBitVec] at w0
  rw [e1, UInt64.ofBitVec_toBitVec] at w1
  rw [e2, UInt64.ofBitVec_toBitVec] at w2
  refine NativeRustcVm.ewAt_iff.mpr ⟨w0, ?_, ?_⟩
  · rw [addr_add_add]; exact w1
  · rw [addr_add_add]; exact w2

private theorem loadEW [Labels] {m : MachineData} {rs : List (BitVec 64 × Nat)} {r o n : Nat}
    {b : BitVec 64} (hr : rs[r]? = some (b,n)) {x : EW}
    (h : EWAt m.dmem (b + BitVec.ofNat 64 o) x) :
    let e := Env.ofMachine m rs
    (Sym.load r o 8).eval e = x.c0.toBitVec ∧ (Sym.load r (o+8) 8).eval e = x.c1.toBitVec ∧
    (Sym.load r (o+16) 8).eval e = x.c2.toBitVec := by
  obtain ⟨w0,w1,w2⟩ := NativeRustcVm.ewAt_iff.mp h
  rw [addr_add_add] at w1 w2
  exact ⟨Transcript.load_ofMachine hr w0, Transcript.load_ofMachine hr w1, Transcript.load_ofMachine hr w2⟩

private structure Ctx (m0 m : MachineData) : Prop where
  fr : Fr m0 m
  same : SameOutside m0.dmem m.dmem (InRange (fb m0) 144)
  x1 : m.regs.X1 = m0.regs.X1
  x2 : m.regs.X2 = m0.regs.X2
  x19 : m.regs.X19 = m0.regs.X3

private theorem Ctx.row_match [Labels] {m0 m : MachineData} (h : ConstraintsWPre m0) (hc : Ctx m0 m)
    {n : Nat} (hn : n ≤ 24 * m0.regs.X2.toNat) :
    (Env.ofMachine m [(fb m0, 144), (rp m0, n)]).WF ∧ Match (Env.ofMachine m [(fb m0, 144), (rp m0, n)]) (rowS n) m := by
  let env := Env.ofMachine m [(fb m0, 144), (rp m0, n)]
  have hap := Layout.apart_frame h.1 hF h.2.1.2
  have hap' : NativeRustcVm.Apart (fb m0) 144 (rp m0) n := by
    change NativeRustcVm.Apart (fb m0) 144 (rp m0) (24 * m0.regs.X2.toNat) at hap
    unfold NativeRustcVm.Apart at hap ⊢
    omega
  have hwf : env.WF := Env.wf_of ⟨frame_map h hc.fr, readable_prefix h.2.1.1 hc.fr.kept hn, trivial⟩
    (List.pairwise_pair.mpr hap')
  refine ⟨hwf, match_ofMachine ⟨rfl, fun _ ↦ Arrays.frame_aligned h.1 hF rfl, rfl, nofun, trivial⟩
    (by rw [hc.fr.sp, ptr0]; rfl) ⟨?_, trivial⟩ trivial trivial trivial⟩
  show _ = (Sym.ptr 1 0).eval env
  rw [ptr0]
  exact congrArg UInt64.toBitVec hc.x1

private theorem Ctx.eltAt {m0 m : MachineData} (h : ConstraintsWPre m0) (hc : Ctx m0 m)
    {i : Nat} (hi : i < m0.regs.X2.toNat) : EWAt m.dmem (rp m0 + BitVec.ofNat 64 (24 * i)) (elt m0 i) := by
  rw [row_getD hi]
  have hr := h.2.1.1
  have hmap : NativeRustcVm.Mapped m0.dmem (rp m0) (24 * m0.regs.X2.toNat) := hr.1
  have hm := NativeRustcVm.ewAt_of_mapped (hmap.sub (o := 24*i) (m := 24) (by omega))
  have hap := Layout.apart_frame h.1 hF h.2.1.2
  have hn := (Arrays.frame_ok h.1 hF).2.1
  exact NativeRustcVm.Layout.EWAt.of_same hm
    ((NativeRustcVm.Layout.Same.of_sameOutside hc.same fun _ hj ↦
      Arrays.not_inRange_of_apart hap.symm hr.2 hn hj).sub (k := 24) (by omega)) le_rfl

private theorem Ctx.step [Labels] {m0 m m' : MachineData} {rs : List (BitVec 64 × Nat)} {T S : SState}
    (h : ConstraintsWPre m0) (hc : Ctx m0 m) (hm : Match (Env.ofMachine m rs) S m)
    (hm' : Match (Env.ofMachine m rs) T m') (hwf : (Env.ofMachine m rs).WF)
    (hr : rs[0]? = some (fb m0, 144)) (hk : SetupOk S T = true)
    (hw : ∀ w ∈ T.mem, w.r = 0 ∧ w.off + w.n ≤ 96) : Ctx m0 m' := by
  simp only [SetupOk, Bool.and_eq_true] at hk
  have hs : SameOutside m.dmem m'.dmem (InRange (fb m0) 144) :=
    same_of_region hm' hwf (r := 0) hr (fun w h' ↦ ⟨(hw w h').1, by have := (hw w h').2; omega⟩)
  have hn : (fb m0).toNat + 144 ≤ 2 ^ 64 := (Arrays.frame_ok h.1 hF).2.1
  have he := regs_eq_of hm hm' _ hk.2
  refine ⟨Frame.of_block hc.fr h.1 hF hm hm' hwf hk.1 hs ?_, fun p hp ↦ (hs p hp).trans (hc.same p hp),
    (he .X1 (by simp)).trans hc.x1, (he .X2 (by simp)).trans hc.x2, (he .X19 (by simp)).trans hc.x19⟩
  intro p hp j hj
  refine hm'.get?_mem0 hwf (fun ⟨w, hw', b, sz, hb, h1, h2⟩ ↦ ?_)
  obtain ⟨h0, hil⟩ := hw w hw'
  rw [h0] at hb
  change rs[0]? = _ at hb
  rw [hr] at hb
  obtain ⟨rfl, rfl⟩ := Option.some.inj hb
  have := slots_top p hp
  have he : fbase m0 144 + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j =
      fb m0 + BitVec.ofNat 64 (p.1 + j) := addr_add_add _ _ _
  rw [he, Arrays.toNat_add_ofNat' (by omega)] at h2
  omega

private def flag (m : MachineData) : EW := ⟨m.regs.X20, m.regs.X21, m.regs.X22⟩

private structure Ready (m0 m : MachineData) : Prop where
  fr : Fr m0 m
  out_reg : m.regs.X19 = m0.regs.X3
  cond : EWAt m.dmem (loc m0 72) (elt m0 5)
  inv : EWAt m.dmem (loc m0 48) (elt m0 12)
  f : flag m = elt m0 13

variable [Host] {k : Nat}

private abbrev AtMul (k : Nat) (m0 : MachineData) (s : MachineState) :=
  s.pc = Host.addrOf (k + b8Offset) ∧ Ready m0 s.data

private theorem short_inv (hp : Placed code k) {m0 : MachineData} (h : ConstraintsWPre m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b7Offset)) (hc : Ctx m0 st.data)
    (h12 : st.data.regs.X2.toNat ≤ 12) (ha : EWAt st.data.dmem (loc m0 72) (elt m0 5)) :
    Eventually (step1 Host.exe) (AtMul k m0) st := by
  obtain ⟨hwf, hm⟩ := frame_match h hc.fr
  refine exec_at (infix_of b7_in_code (by simp [b7]) hp) run_b7 hwf hpc hm fun s hm' hpc' ↦ .done _ ?_
  obtain ⟨hk, hmem, hword⟩ := after_eq run_b7 ▸ b7_facts
  have hc' := hc.step h hm hm' hwf rfl hk (fun w hw ↦ ⟨(hmem w hw).1, by have := (hmem w hw).2.2; omega⟩)
  have hainv := writeEW hm' (o := 48) rfl (by decide) (hword 0 (by simp))
    (hword 8 (by simp)) (hword 16 (by simp)) (x := 0) rfl rfl rfl
  have ha' := NativeRustcVm.Layout.EWAt.of_same ha
    (Layout.Match.same_untouched hm' (r := 0) (o := 72) (len := 24) rfl (by decide) (by decide)) le_rfl
  have hz : flag s.data = 0 := by
    unfold flag
    rw [show s.data.regs.X20 = 0 from UInt64.toBitVec_inj.mp (hm'.regs .X20 _ rfl),
      show s.data.regs.X21 = 0 from UInt64.toBitVec_inj.mp (hm'.regs .X21 _ rfl),
      show s.data.regs.X22 = 0 from UInt64.toBitVec_inj.mp (hm'.regs .X22 _ rfl)]
    rfl
  rw [hc.x2] at h12
  simp only [PcOk] at hpc'
  exact ⟨hpc'.trans rfl, hc'.fr, hc'.x19, ha', (row_zero (i := 12) (by omega)) ▸ hainv,
    hz.trans (row_zero (i := 13) (by omega)).symm⟩

private theorem short_cond (hp : Placed code k) {m0 : MachineData} (h : ConstraintsWPre m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b6Offset)) (hc : Ctx m0 st.data)
    (h5 : m0.regs.X2.toNat ≤ 5) : Eventually (step1 Host.exe) (AtMul k m0) st := by
  obtain ⟨hwf, hm⟩ := frame_match h hc.fr
  refine exec_at (infix_of b6_in_code (by simp [b6]) hp) run_b6 hwf hpc hm fun s hm' hpc' ↦ ?_
  obtain ⟨hk, hmem, hword⟩ := after_eq run_b6 ▸ b6_facts
  have hc' := hc.step h hm hm' hwf rfl hk (fun w hw ↦ ⟨(hmem w hw).1, (hmem w hw).2.2⟩)
  have hcond := writeEW hm' (o := 72) rfl (by decide) (hword 0 (by simp))
    (hword 8 (by simp)) (hword 16 (by simp)) (x := 0) rfl rfl rfl
  simp only [PcOk] at hpc'
  exact short_inv hp h (hpc'.trans rfl) hc' (by rw [hc'.x2]; omega) ((row_zero (i := 5) (by omega)) ▸ hcond)

private theorem read_flag (hp : Placed code k) {m0 : MachineData} (h : ConstraintsWPre m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b11Offset)) (hc : Ctx m0 st.data)
    (hlen : 13 < m0.regs.X2.toNat) (ha : EWAt st.data.dmem (loc m0 72) (elt m0 5))
    (hb : EWAt st.data.dmem (loc m0 48) (elt m0 12)) : Eventually (step1 Host.exe) (AtMul k m0) st := by
  obtain ⟨hwf, hm⟩ := hc.row_match h (n := 336) (by omega)
  have hflag := hc.eltAt h hlen
  refine exec_at (infix_of b11_in_code (by simp [b11]) hp) run_b11 hwf hpc hm fun s hm' hpc' ↦ .done _ ?_
  have hd : s.data.dmem = st.data.dmem := hm'.dmem_eq hwf rfl
  have hc' := hc.step h hm hm' hwf rfl (by decide) (by decide)
  obtain ⟨w0,w1,w2⟩ := loadEW (rs := [(fb m0, 144), (rp m0, 336)]) (r := 1) (o := 312) (n := 336) rfl hflag
  have he : flag s.data = elt m0 13 := by
    unfold flag
    have h0 := UInt64.toBitVec_inj.mp ((hm'.regs .X20 _ rfl).trans w0)
    have h1 := UInt64.toBitVec_inj.mp ((hm'.regs .X21 _ rfl).trans w1)
    have h2 := UInt64.toBitVec_inj.mp ((hm'.regs .X22 _ rfl).trans w2)
    change s.data.regs.X20 = _ at h0
    change s.data.regs.X21 = _ at h1
    change s.data.regs.X22 = _ at h2
    rw [h0, h1, h2]
  simp only [PcOk] at hpc'
  exact ⟨hpc'.trans (hp.label (j := b8Offset) label_8_at), hc'.fr, hc'.x19, hd ▸ ha, hd ▸ hb, he⟩

private theorem zero_flag (hp : Placed code k) {m0 : MachineData} (h : ConstraintsWPre m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b4Offset)) (hc : Ctx m0 st.data)
    (hlen : m0.regs.X2.toNat ≤ 13) (ha : EWAt st.data.dmem (loc m0 72) (elt m0 5))
    (hb : EWAt st.data.dmem (loc m0 48) (elt m0 12)) : Eventually (step1 Host.exe) (AtMul k m0) st := by
  obtain ⟨hwf, hm⟩ := frame_match h hc.fr
  refine exec_at (infix_of b4_in_code (by simp [b4]) hp) run_b4 hwf hpc hm fun s hm' hpc' ↦ .done _ ?_
  have hd : s.data.dmem = st.data.dmem := hm'.dmem_eq hwf rfl
  have hc' := hc.step h hm hm' hwf rfl (by decide) (by decide)
  have hz : flag s.data = 0 := by
    unfold flag
    rw [show s.data.regs.X20 = 0 from UInt64.toBitVec_inj.mp (hm'.regs .X20 _ rfl),
      show s.data.regs.X21 = 0 from UInt64.toBitVec_inj.mp (hm'.regs .X21 _ rfl),
      show s.data.regs.X22 = 0 from UInt64.toBitVec_inj.mp (hm'.regs .X22 _ rfl)]
    rfl
  simp only [PcOk] at hpc'
  exact ⟨hpc'.trans (hp.label (j := b8Offset) label_8_at), hc'.fr, hc'.x19, hd ▸ ha, hd ▸ hb,
    hz.trans (row_zero hlen).symm⟩

private theorem read_inv (hp : Placed code k) {m0 : MachineData} (h : ConstraintsWPre m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b3Offset)) (hc : Ctx m0 st.data)
    (hlen : 12 < m0.regs.X2.toNat) (ha : EWAt st.data.dmem (loc m0 72) (elt m0 5)) :
    Eventually (step1 Host.exe) (AtMul k m0) st := by
  obtain ⟨hwf, hm⟩ := hc.row_match h (n := 312) (by omega)
  have hi := hc.eltAt h hlen
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) run_b3 hwf hpc hm fun s hm' hpc' ↦ ?_
  obtain ⟨hk, hmem, hw⟩ := after_eq run_b3 ▸ b3_facts
  have hc' := hc.step h hm hm' hwf rfl hk (fun w h' ↦ ⟨(hmem w h').1, by have := (hmem w h').2.2; omega⟩)
  obtain ⟨w0,w1,w2⟩ := loadEW (rs := [(fb m0, 144), (rp m0, 312)]) (r := 1) (o := 288) (n := 312) rfl hi
  have hbi := writeEW hm' (o := 48) rfl (by decide) (hw 0 (by simp)) (hw 8 (by simp)) (hw 16 (by simp)) w0 w1 w2
  have ha' := NativeRustcVm.Layout.EWAt.of_same ha
    (Layout.Match.same_untouched hm' (r := 0) (o := 72) (len := 24) rfl (by decide) (by decide)) le_rfl
  simp only [PcOk] at hpc'
  sym_simp at hpc'
  have he : ((Env.ofMachine st.data [(fb m0, 144), (rp m0, 312)]).regs .X2).toNat = m0.regs.X2.toNat :=
    congrArg UInt64.toNat hc.x2
  obtain ⟨ht, hf⟩ := Layout.pc_ne' hpc'
  by_cases hh : m0.regs.X2.toNat = 13
  · exact zero_flag hp h ((hf (he.trans hh)).trans rfl) hc' (by omega) ha' hbi
  · exact read_flag hp h ((ht (fun e ↦ hh (he.symm.trans e))).trans (hp.label (j := b11Offset) label_9_at))
      hc' (by omega) ha' hbi

omit [Host] in
private theorem ls_iff (x : BitVec 64) {n : Nat} (hn : n < 2 ^ 64) :
    (x.ult (BitVec.ofNat 64 n) || (x == BitVec.ofNat 64 n)) = true ↔ x.toNat ≤ n := by
  simp only [Bool.or_eq_true, BitVec.ult, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  omega

private theorem read_cond (hp : Placed code k) {m0 : MachineData} (h : ConstraintsWPre m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b2Offset)) (hc : Ctx m0 st.data)
    (hlen : 5 < m0.regs.X2.toNat) : Eventually (step1 Host.exe) (AtMul k m0) st := by
  obtain ⟨hwf, hm⟩ := hc.row_match h (n := 144) (by omega)
  have hi := hc.eltAt h hlen
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) run_b2 hwf hpc hm fun s hm' hpc' ↦ ?_
  obtain ⟨hk, hmem, hw⟩ := after_eq run_b2 ▸ b2_facts
  have hc' := hc.step h hm hm' hwf rfl hk (fun w h' ↦ ⟨(hmem w h').1, (hmem w h').2.2⟩)
  obtain ⟨w0,w1,w2⟩ := loadEW (rs := [(fb m0, 144), (rp m0, 144)]) (r := 1) (o := 120) (n := 144) rfl hi
  have ha := writeEW hm' (o := 72) rfl (by decide) (hw 0 (by simp)) (hw 8 (by simp)) (hw 16 (by simp)) w0 w1 w2
  simp only [PcOk] at hpc'
  sym_simp at hpc'
  let x := (Env.ofMachine st.data [(fb m0, 144), (rp m0, 144)]).regs .X2
  have he : x.toNat = m0.regs.X2.toNat := congrArg UInt64.toNat hc.x2
  obtain ⟨ht, hf⟩ := pc_cond hpc'
  by_cases hh : m0.regs.X2.toNat ≤ 12
  · exact short_inv hp h ((ht ((ls_iff x (by decide)).mpr (by rw [he]; exact hh))).trans
      (hp.label (j := b7Offset) label_7_at)) hc' (by rw [hc'.x2]; exact hh) ha
  · exact read_inv hp h ((hf (fun e ↦ hh (he ▸ (ls_iff x (by decide)).mp e))).trans rfl) hc' (by omega) ha

private theorem prologue (hp : Placed code k) {m0 : MachineData} (h : ConstraintsWPre m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b1Offset))
    {S : SState} (hr : exec b0 entryS = some (S, .cond (.not (.cmp .eq .W64 (.reg .X0) (.lit 4))) label_5))
    (hm : Match (Arrays.frameEnv m0 m0 144) S st.data) (hwf : (Arrays.frameEnv m0 m0 144).WF) :
    Eventually (step1 Host.exe) (AtMul k m0) st := by
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) (exec_after hr run_b1) hwf hpc hm fun s hm' hpc' ↦ ?_
  obtain ⟨hw, hmem, hregs⟩ := after_eq run_b1 ▸ b1_frame
  let hc : Ctx m0 s.data := ⟨Frame.of_entry h.1 hF hm' hwf rfl hw hregs hmem,
    same_of_region hm' hwf (r := 0) rfl hmem, UInt64.toBitVec_inj.mp (hm'.regs .X1 _ rfl),
    UInt64.toBitVec_inj.mp (hm'.regs .X2 _ rfl), UInt64.toBitVec_inj.mp (hm'.regs .X19 _ rfl)⟩
  simp only [PcOk] at hpc'
  sym_simp at hpc'
  obtain ⟨ht, hf⟩ := pc_cond hpc'
  by_cases hh : m0.regs.X2.toNat ≤ 5
  · exact short_cond hp h ((ht ((ls_iff _ (by decide)).mpr hh)).trans (hp.label (j := b6Offset) label_6_at)) hc hh
  · exact read_cond hp h ((hf fun he ↦ hh ((ls_iff _ (by decide)).mp he)).trans rfl) hc (by omega)

/-- The two products and the two cubic result stores. -/
private theorem tail (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {m0 : MachineData} (h : ConstraintsWPre m0) (h4 : m0.regs.X0.toNat = 4) {st : MachineState}
    (hr : AtMul k m0 st) : Eventually (step1 Host.exe) (Post m0) st := by
  obtain ⟨hpc, ha⟩ := hr
  obtain ⟨hwf, hm⟩ := frame_match h ha.fr
  refine exec_at (infix_of b8_in_code (by simp [b8]) hp) run_b8 hwf hpc hm fun s1 hm1 hpc1 ↦ ?_
  have hd1 : s1.data.dmem = st.data.dmem := hm1.dmem_eq hwf rfl
  have hf1 := Frame.of_block ha.fr h.1 hF hm hm1 hwf (by decide)
    (fun p _ ↦ by rw [hd1]) (fun _ _ _ _ ↦ by rw [hd1])
  have r10 : s1.data.regs.X0.toBitVec = loc m0 24 := hm1.regs .X0 _ rfl
  have r11 : s1.data.regs.X1.toBitVec = loc m0 72 := hm1.regs .X1 _ rfl
  have r12 : s1.data.regs.X2.toBitVec = loc m0 48 := hm1.regs .X2 _ rfl
  have hp1 := hf1.ewMulPre h.1 (by decide) le_mul (by decide) (by decide) (by decide) r10 r11 r12
  refine call_then hpc1 hmul hp1 fun s2 hpc2 ⟨ha2, hm2, hsv2⟩ ↦ ?_
  rw [r10] at hm2 ha2
  have hprod := ha2 (elt m0 5) (elt m0 12) (r11 ▸ hd1 ▸ ha.cond) (r12 ▸ hd1 ▸ ha.inv)
  have hf2 := hf1.call_local h.1 le_mul (o := 24) (n := 24) (by decide) (by decide) hm2 hsv2
  have hc2 : EWAt s2.data.dmem (loc m0 72) (elt m0 5) := by
    refine NativeRustcVm.Layout.EWAt.of_same (hd1 ▸ ha.cond)
      (NativeRustcVm.Layout.Same.of_sameOutside hm2 fun j hj hw ↦ ?_) le_rfl
    rw [addr_add_add] at hw
    rcases hw with hw | hw
    · have hfn : (fb m0).toNat + 144 ≤ 2 ^ 64 := (frame_map h hf1).2
      exact NativeRustcVm.not_inRange_sub hfn (o := 24) (m := 24) (i := 72 + j)
        (by decide) (by omega) (by omega) hw
    · exact callee_below h.1 hf1.sp le_mul (by omega) hw
  have hx19 : s2.data.regs.X19 = m0.regs.X3 := (hsv2.1 .X19 rfl).trans
    ((Match.reg_eq hm hm1 (r := .X19) rfl rfl).trans ha.out_reg)
  have hx20 : s2.data.regs.X20 = st.data.regs.X20 := (hsv2.1 .X20 rfl).trans (Match.reg_eq hm hm1 (r := .X20) rfl rfl)
  have hx21 : s2.data.regs.X21 = st.data.regs.X21 := (hsv2.1 .X21 rfl).trans (Match.reg_eq hm hm1 (r := .X21) rfl rfl)
  have hx22 : s2.data.regs.X22 = st.data.regs.X22 := (hsv2.1 .X22 rfl).trans (Match.reg_eq hm hm1 (r := .X22) rfl rfl)
  have hflag : flag s2.data = elt m0 13 := by
    unfold flag
    rw [hx20, hx21, hx22]
    exact ha.f
  obtain ⟨wf2, sm2⟩ := out_match h hf2 hx19
  refine exec_at (infix_of b9_in_code (by simp [b9]) hp) run_b9 wf2 hpc2 sm2 fun s3 hm3 hpc3 ↦ ?_
  obtain ⟨_, hw, ho0, ho1, ho2, hf0, hf1', hf2', hov⟩ := after_eq run_b9 ▸ b9_facts
  have hx₀ : s3.data.regs.X0.toBitVec = loc m0 0 := hm3.regs .X0 _ rfl
  have hx₁ : s3.data.regs.X1.toBitVec = loc m0 72 := hm3.regs .X1 _ rfl
  have hx₂ : s3.data.regs.X2.toBitVec = loc m0 24 := hm3.regs .X2 _ rfl
  have hch3 : SameOutside s2.data.dmem s3.data.dmem (fun p ↦ InRange (fb m0) 96 p ∨ InRange (out m0) 48 p) :=
    Match.sameOutside_of hm3 wf2 _ fun p ⟨w, wh, b, sz, hr, h1, h2⟩ ↦ by
      rcases hw w wh with ⟨hw, hhi⟩ | ⟨hw, hhi⟩
      · rw [hw] at hr
        change some (fb m0, 144) = some (b, sz) at hr
        obtain ⟨rfl, rfl⟩ := Option.some.inj hr
        have hs := inRange_of_written (o := 0) (k := 96) (frame_map h hf2).2 (by decide) h1 h2 (by omega) hhi
        rw [addr_add_zero] at hs
        exact .inl hs
      · rw [hw] at hr
        change some (out m0, 48) = some (b, sz) at hr
        obtain ⟨rfl, rfl⟩ := Option.some.inj hr
        have hs := inRange_of_written (o := 0) (k := 48) h.2.2.1.2 (by decide) h1 h2 (by omega) (by omega)
        rw [addr_add_zero] at hs
        exact .inr hs
  have fr3 : Fr m0 s3.data := hf2.call hch3 (Match.saved sm2 hm3 wf2 rfl (by decide)) (by
    intro p hp
    rcases hp with hp | hp
    · exact .inr (frame_in_stack h.1 hF (Arrays.inRange_mono (c := 0) (by rwa [addr_add_zero]) (by decide)))
    · exact .inl hp) (by
    intro p hp j hj hq
    have hl := slots_top p hp
    rw [addr_add_add] at hq
    have hn : (fb m0).toNat + 144 ≤ 2 ^ 64 := (frame_map h hf2).2
    rcases hq with hq | hq
    · have hq' := NativeRustcVm.not_inRange_sub hn (o := 0) (m := 96) (i := p.1 + j)
        (by decide) (by omega) (by omega)
      rw [addr_add_zero] at hq'
      exact hq' hq
    · exact Arrays.not_inRange_of_apart (Layout.apart_frame h.1 hF h.2.2.2) hn h.2.2.1.2 (by omega) hq)
  have hc3 := NativeRustcVm.Layout.EWAt.of_same hc2
    (Layout.Match.same_untouched hm3 (r := 0) (o := 72) (len := 24) rfl (by decide) hov) le_rfl
  let env := Env.ofMachine s2.data [(fb m0, 144), (out m0, 48)]
  obtain ⟨w0,w1,w2⟩ := loadEW (rs := [(fb m0, 144), (out m0, 48)]) (r := 0) (o := 24) rfl hprod
  have eo0 : (Sym.bin .eor .W64 (.load 0 24 8) (.reg .X20)).eval env =
      (elt m0 13 + elt m0 5 * elt m0 12).c0.toBitVec := by
    sym_simp
    change env.load 0 24 8 = _ at w0
    rw [w0, ← hflag]
    change (elt m0 5 * elt m0 12).c0.toBitVec ^^^ s2.data.regs.X20.toBitVec =
      (s2.data.regs.X20 ^^^ (elt m0 5 * elt m0 12).c0).toBitVec
    rw [UInt64.toBitVec_xor, BitVec.xor_comm]
  have eo1 : (Sym.bin .eor .W64 (.load 0 32 8) (.reg .X21)).eval env =
      (elt m0 13 + elt m0 5 * elt m0 12).c1.toBitVec := by
    sym_simp
    change env.load 0 32 8 = _ at w1
    rw [w1, ← hflag]
    change (elt m0 5 * elt m0 12).c1.toBitVec ^^^ s2.data.regs.X21.toBitVec =
      (s2.data.regs.X21 ^^^ (elt m0 5 * elt m0 12).c1).toBitVec
    rw [UInt64.toBitVec_xor, BitVec.xor_comm]
  have eo2 : (Sym.bin .eor .W64 (.load 0 40 8) (.reg .X22)).eval env =
      (elt m0 13 + elt m0 5 * elt m0 12).c2.toBitVec := by
    sym_simp
    change env.load 0 40 8 = _ at w2
    rw [w2, ← hflag]
    change (elt m0 5 * elt m0 12).c2.toBitVec ^^^ s2.data.regs.X22.toBitVec =
      (s2.data.regs.X22 ^^^ (elt m0 5 * elt m0 12).c2).toBitVec
    rw [UInt64.toBitVec_xor, BitVec.xor_comm]
  have ho := writeEW hm3 (r := 1) (o := 0) rfl (by decide) ho0 ho1 ho2 eo0 eo1 eo2
  rw [addr_add_zero] at ho
  have ec0 : (Sym.bin .eor .W64 (.reg .X20) (.lit 1)).eval env = (elt m0 13 + 1).c0.toBitVec := by
    sym_simp
    rw [← hflag]
    rfl
  have ec1 : (Sym.reg .X21).eval env = (elt m0 13 + 1).c1.toBitVec := by
    rw [← hflag]
    change s2.data.regs.X21.toBitVec = (s2.data.regs.X21 ^^^ 0).toBitVec
    rw [UInt64.xor_zero]
  have ec2 : (Sym.reg .X22).eval env = (elt m0 13 + 1).c2.toBitVec := by
    rw [← hflag]
    change s2.data.regs.X22.toBitVec = (s2.data.regs.X22 ^^^ 0).toBitVec
    rw [UInt64.xor_zero]
  have hflag3 := writeEW hm3 (r := 0) (o := 24) rfl (by decide) hf0 hf1' hf2' ec0 ec1 ec2
  have hp3 := fr3.ewMulPre h.1 (by decide) le_mul (by decide) (by decide) (by decide) hx₀ hx₁ hx₂
  refine call_then hpc3 hmul hp3 fun s4 hpc4 ⟨hmul4, hch4, hsv4⟩ ↦ ?_
  rw [hx₀] at hmul4 hch4
  have hprod4 := hmul4 (elt m0 5) (elt m0 13 + 1) (hx₁ ▸ hc3) (hx₂ ▸ hflag3)
  have fr4 := fr3.call_local h.1 le_mul (o := 0) (n := 24) (by decide) (by decide) hch4 hsv4
  have h19₄ := (hsv4.1 .X19 rfl).trans (UInt64.toBitVec_inj.mp ((hm3.regs .X19 _ rfl).trans (ptr0 env 1)))
  obtain ⟨wf4, sm4⟩ := out_match h fr4 h19₄
  have ho4 : EWAt s4.data.dmem (out m0) (elt m0 13 + elt m0 5 * elt m0 12) := by
    have hap := Layout.apart_frame_sub h.1 hF h.2.2.2 (o := 0) (k := 24) (by decide)
    have hnv := (Layout.frame_readable h.1 hF fr3 (o := 0) (k := 24) (by decide)).2
    refine NativeRustcVm.Layout.EWAt.of_same ho (NativeRustcVm.Layout.Same.of_sameOutside hch4 fun j hj hk ↦ ?_) le_rfl
    rcases hk with hk | hk
    · exact Arrays.not_inRange_of_apart hap.symm h.2.2.1.2 hnv (by omega) hk
    · exact Arrays.not_inRange_of_apart h.2.2.2 h.2.2.1.2 (Arrays.stack_noWrap h.1) (by omega)
        (callee_stack h.1 fr3.sp le_mul hk)
  refine exec_at (infix_of b10_in_code (by simp [b10]) hp) run_b10 wf4 hpc4 sm4 fun s5 hm5 hpc5 ↦ .done _ ?_
  obtain ⟨hres, hmem, hword, hkeep⟩ := after_eq run_b10 ▸ b10_facts
  obtain ⟨hsv5, hx30⟩ := fr4.saved hm5 wf4 (by simp [slots]) hres
  have ho5 := NativeRustcVm.Layout.EWAt.of_same ho4
    (by have he := Layout.Match.same_untouched hm5 (r := 1) (o := 0) (len := 24) rfl (by decide) hkeep
        rwa [addr_add_zero] at he) (by decide : 24 ≤ 24)
  obtain ⟨v0,v1,v2⟩ := loadEW (rs := [(fb m0, 144), (out m0, 48)]) (r := 0) (o := 0) rfl hprod4
  have hv := writeEW hm5 (r := 1) (o := 24) rfl (by decide) (hword 0 (by simp))
    (hword 8 (by simp)) (hword 16 (by simp)) v0 v1 v2
  have hs5 := same_of_region hm5 wf4 (r := 1) rfl hmem
  have hr' := constraints_jump (row m0)
  rw [← h4] at hr'
  refine ⟨?_, ?_, ?_, ?_, hsv5⟩
  · simp only [PcOk] at hpc5; rw [hpc5]; simp only [retOf, hx30]
  · show (s5.data.regs.getXReg .X0).toBitVec.toNat = (constraintsW m0.regs.X0.toNat (row m0)).size
    rw [hr', hm5.regs .X0 _ rfl]; rfl
  · show EWsAt _ _ (constraintsW m0.regs.X0.toNat (row m0)).toList
    rw [hr']
    change EWsAt _ _ ([_] ++ [_])
    rw [NativeRustcVm.ewsAt_append, NativeRustcVm.ewsAt_singleton, NativeRustcVm.ewsAt_singleton]
    exact ⟨ho5, hv⟩
  · intro p hp
    rw [hs5 p (fun h ↦ hp (.inl h))]
    exact fr4.same p hp

/-- **`constraints_w` meets its contract.** -/
theorem constraintsW_spec (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Labels.label NativeRustcVmArm.Vm.ConstraintsW.entryLabel) ConstraintsWPre ConstraintsWPost := by
  intro m0 hpre
  rw [hp.label (j := entryOffset) entry_at]
  obtain ⟨hwf, hm⟩ := entry_match (F := 144) hpre.1 (by decide) rfl
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf hm fun st1 hm1 hpc1 ↦ ?_
  simp only [PcOk, NativeRustcVmArm.Vm.ConstraintsW.b0_length, NativeRustcVmArm.Vm.ConstraintsW.b0Length] at hpc1
  sym_simp at hpc1
  obtain ⟨hy, hn⟩ := pc_cond hpc1
  have hx0 : (m0.regs.getXReg .X0).toBitVec.toNat = m0.regs.X0.toNat := rfl
  by_cases h4 : m0.regs.X0.toNat = 4
  · have hc : ¬((!((Arrays.frameEnv m0 m0 144).regs .X0 == 4#64)) = true) := by
      simp only [Env.ofMachine_regs, Bool.not_eq_true', Bool.not_eq_false]
      exact (beq_iff (by decide)).mpr (hx0.trans h4)
    exact Eventually.bind (prologue hp hpre (hn hc) run_b0 hm1 hwf)
      fun s hs ↦ tail hp hmul hpre h4 hs
  · have hc : (!((Arrays.frameEnv m0 m0 144).regs .X0 == 4#64)) = true := by
      simp only [Env.ofMachine_regs, Bool.not_eq_eq_eq_not, Bool.not_true]
      exact Bool.eq_false_iff.mpr fun h ↦ h4 (hx0.symm.trans ((beq_iff (by decide)).mp h))
    refine exec_at (infix_of b5_in_code (by simp [b5]) hp) (exec_after run_b0 run_b5) hwf
      ((hy hc).trans (hp.label (j := b5Offset) label_5_at)) hm1 fun st2 hm2 hpc2 ↦ .done _ ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [PcOk] at hpc2
      rw [hpc2]
      simp only [retOf]
      rw [show st2.data.regs.X30 = m0.regs.X30 from Match.reg_eq (r := .X30) hm hm2 rfl rfl]
    · show (st2.data.regs.getXReg .X0).toBitVec.toNat = (constraintsW m0.regs.X0.toNat (row m0)).size
      rw [constraints_other h4, hm2.regs .X0 _ rfl]
      rfl
    · show NativeRustcVm.EWsAt _ _ (constraintsW m0.regs.X0.toNat (row m0)).toList
      rw [constraints_other h4]
      intro i hi
      simp at hi
    · intro p _
      rw [hm2.dmem_eq hwf (after_eq run_b5 ▸ b5_keeps).2]
      rfl
    · exact Match.saved hm hm2 hwf rfl (after_eq run_b5 ▸ b5_keeps).1

end

end NativeRustcVmArm.Layout.ConstraintsW
