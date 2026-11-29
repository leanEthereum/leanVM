module

public import X86.Pilot.ExecErrorNewAlloc

/-!
# Pilot: `<ExecError>::new`

The entry (`wA`: the search's head, or the default name's `__rust_alloc` when `fn_ranges` is empty), the search
(`turn`), the copy (`allocPath`), then the source line (`wD`, `wE`: read only when `pc < src_lines.len()`, the line a
region of its own) and `out` (`wF`). Models and points in `ExecErrorNewSearch`.
-/

namespace X86.Pilot.ExecErrorNew

open X86.Sym X86.Code.F.New_2 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.FromElemUsize (zero_test)

@[expose] public section

theorem entryRegs_spec {S : SState} (h : entryRegs S = true) :
    S.reg .rbp = some (.un .trunc .W32 (.reg .rdx)) ∧ S.reg .r12 = some (.ptr 1 0) ∧ S.reg .r13 = some anon32 ∧
      S.reg .r14 = some (.reg .rdi) ∧ S.reg .r15 = some (.lit 12) ∧ S.reg .rbx = some (.reg .rbx) := by
  simp only [entryRegs, same, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem frameOk_spec {S : SState} (h : frameOk S = true) :
    loadSym S.mem 0 8 8 = .reg .rcx ∧ loadSym S.mem 0 16 8 = .reg .rbx ∧ loadSym S.mem 0 24 8 = .reg .r12 ∧
      loadSym S.mem 0 32 8 = .reg .r13 ∧ loadSym S.mem 0 40 8 = .reg .r14 ∧ loadSym S.mem 0 48 8 = .reg .r15 ∧
      loadSym S.mem 0 56 8 = .reg .rbp ∧ loadSym S.mem 0 64 8 = .load 0 64 8 := by
  simp only [frameOk, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

section
variable [AllocModel] [Host]

/-- At `out`'s writes (directive 48): the line in EAX. -/
structure At48 (k : Nat) (m : MachineData) (src L buf : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 48)
  rsp : rspOf st.data = R 64 m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = buf
  r15 : reg st.data .r15 = L
  rbp : reg st.data .rbp = pcB m
  r14 : reg st.data .r14 = outOf m
  cf : CallFrame m (R 64 m) (ws m) st.data
  name : Name m src L
  e0 : L = 0 → buf = 1 ∧ Same m.dmem st.data.dmem
  e1 : L ≠ 0 → Fresh m.dmem st.data.dmem buf L.toNat ∧ bytesOf st.data.dmem buf L.toNat = bytesOf m.dmem src L.toNat ∧
    Adds m.dmem st.data.dmem buf L.toNat
  frame : SameOutside m.dmem st.data.dmem (fun a => InRange buf L.toNat a ∨ InRange base size a ∨
    InRange (WR 64 m) (stack + 96) a ∨ InRange (Zc m) 40 a)
  rax : BitVec.ofNat 64 ((reg st.data .rax).toNat % 2 ^ 32) = lineOf m

/-- From directive 41 to 48 by a walk that keeps memory and the callee-saved registers. -/
theorem to48 {k : Nat} {m : MachineData} {src L buf : BitVec 64} {st st' : MachineState}
    (h : At41 k m src L buf st) (hpc : st'.pc = Host.addrOf (k + 48)) (hd : st'.data.dmem = st.data.dmem)
    (hdf : st'.data.df = st.data.df) (hcs : ∀ q, calleeSaved q = true → reg st'.data q = reg st.data q)
    (hsp : rspOf st'.data = R 64 m + BitVec.ofNat 64 8)
    (hax : BitVec.ofNat 64 ((reg st'.data .rax).toNat % 2 ^ 32) = lineOf m) : At48 k m src L buf st' :=
  ⟨hpc, hsp, (hcs .rbx rfl).trans h.rbx, (hcs .r15 rfl).trans h.r15, (hcs .rbp rfl).trans h.rbp,
    (hcs .r14 rfl).trans h.r14, ⟨by rw [hd]; exact h.cf.words, hdf.trans h.cf.df, by rw [hd]; exact h.cf.kept⟩,
    h.name, by rw [hd]; exact h.e0, by rw [hd]; exact h.e1, by rw [hd]; exact h.frame, hax⟩

/-- A source's bytes miss what the copy may have written. -/
theorem src41 {m : MachineData} (hpre : Pre m) {L buf : BitVec 64} {d : DataMem}
    (h41 : L ≠ 0 → Fresh m.dmem d buf L.toNat) {a : BitVec 64} {n : Nat} (hS : SrcOk m a n) :
    ∀ i < n, ¬(fun q => InRange buf L.toNat q ∨ InRange base size q ∨ InRange (WR 64 m) (stack + 96) q ∨
      InRange (Zc m) 40 q) (a + BitVec.ofNat 64 i) := by
  intro i hi hx
  rcases hx with hx | hx | hx | hx
  · by_cases hL : L = 0
    · rw [hL] at hx
      unfold InRange at hx
      simp at hx
    · exact RustAlloc.not_fresh (h41 hL) (hS.map i hi) hx
  · exact not_inRange_of_apart hS.g hS.nw base_nw hi hx
  · exact not_inRange_of_apart (hS.w.mono (Nat.le_refl _) (by omega)) hS.nw (hpre.stk.wNw.mono (by omega)) hi hx
  · exact not_inRange_of_apart (hS.z.mono (Nat.le_refl _) (by omega)) hS.nw (hpre.zNw.mono (by omega)) hi hx

/-- **`out`**: the name, the fault, `pc` and the line written; the return. -/
theorem fin {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {src L buf : BitVec 64}
    (st : MachineState) (h : At48 k m src L buf st) : Eventually (step1 Host.exe) (Ret m) st := by
  obtain ⟨hRm, hRn, hRG, aRp, aRo, aRc⟩ := hpre.geo
  have hk := h.cf.kept
  have hRm1 : Mapped st.data.dmem (R 64 m) 72 := hRm.of_kept hk
  have hom := hpre.out.map.of_kept hk
  have hcm := hpre.ctx.map.of_kept hk
  let E := Env.ofMachine st.data [(R 64 m, 72), (outOf m, 88), (ctxOf m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by
    have a1 := aRo
    have a2 := aRc
    have a3 := hpre.co
    unfold Apart at a1 a2 a3
    show (Env.ofMachine st.data [(R 64 m, 72), (outOf m, 88), (ctxOf m, 56)] (fun _ => 0) 0).WF
    exact Env.wf_of ⟨⟨hRm1, hRn⟩, ⟨hom, hpre.out.nw⟩, ⟨hcm, hpre.ctx.nw⟩, trivial⟩ (by pairwise_apart)
  have hm : Match E SF st.data := by
    have h0 : Match E (init [72, 88, 56] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨h.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlias ?_
    · show reg st.data .r14 = E.base 1 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := outOf m) (n := 88) rfl, h.r14, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
      exact (BitVec.add_zero _).symm
    · show E.load 0 8 8 = E.base 2 + BitVec.ofInt 64 0
      rw [load_eq (r := 0) rfl hRm1 (by decide), h.cf.word_at (o := 8) (v := ctxOf m) (by simp [ws]),
        Env.base_eq (b := ctxOf m) (n := 56) rfl, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
      exact (BitVec.add_zero _).symm
  ok_split wF_ok with hsp hpop hcw h0 h8 h16 h80 h84 hww hr
  refine walk_then hp wF hwf (by walk_ret) h.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hf : SameOutside st.data.dmem st'.data.dmem (InRange (outOf m) 88) := by
    have h' := hm'.sameOutside_range hwf hww (r := 1) (sz := 88) (lo := 0) (hi := 88) rfl hpre.out.nw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have hk' := hm'.kept hwf
  have hW : ∀ o, o + 8 ≤ 88 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) = (loadSym wF.S0.mem 1 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 1) (sz := 88) (by rw [hr]; rfl) rfl ho
  have hb8 : word st'.data.dmem (outOf m + BitVec.ofNat 64 8) = buf := by rw [hW 8 (by decide), h8]; exact h.rbx
  have hlv : ∀ a, live st'.data.dmem a = live st.data.dmem a := live_eq hf fun i hi hx =>
    not_inRange_of_apart hpre.out.g.symm base_nw hpre.out.nw hi hx
  have hcS : ∀ i < 56, ¬(fun q => InRange buf L.toNat q ∨ InRange base size q ∨ InRange (WR 64 m) (stack + 96) q ∨
      InRange (Zc m) 40 q) (ctxOf m + BitVec.ofNat 64 i) := src41 hpre (fun hL => (h.e1 hL).1) hpre.ctx
  refine ⟨exit_ret (r := 0) rfl hRm1 (o := 64) (by decide) (h.cf.word_at (by simp [ws])) hpc',
    exit_rsp hm' rfl hsp (k := 72) (by rw [← r_add 64 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
    ⟨src, L, h.name, ?_, by rw [hW 16 (by decide), h16]; exact h.r15, ?_, ?_, ?_⟩, fun j hj => ?_, ?_, ?_,
    exit_saved hm' rfl hRm1 hpop (fun p hp => ?_) (fun q hq hq' => ?_), hk.trans hk', hm'.df.trans h.cf.df⟩
  · have e := hW 0 (by decide)
    rw [BitVec.add_zero] at e
    rw [e, h0]
    exact h.r15
  · intro hL
    obtain ⟨hb, hs⟩ := h.e0 hL
    exact ⟨hb8.trans hb, fun a => (hlv a).trans (hs a)⟩
  · intro hL
    obtain ⟨hF, hby, hadd⟩ := h.e1 hL
    rw [hb8]
    refine ⟨⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk', hF.2.2.2⟩, ?_,
      ⟨by rw [hlv]; exact hadd.1, fun a ha => (hlv a).trans (hadd.2 a ha)⟩⟩
    rw [SameOutside.bytesOf hf fun i hi => not_inRange_of_apart
      (AllocZeroed.fresh_apart hF (by
        rcases Nat.eq_zero_or_pos L.toNat with h0 | h0
        · exact absurd (BitVec.eq_of_toNat_eq h0) hL
        · exact h0) hpre.out.map (by decide) hpre.out.nw) hF.1 hpre.out.nw hi, hby]
  · rw [hb8]
    refine (h.frame.trans hf).mono fun a ha => ?_
    rcases ha with (ha | ha | ha | ha) | ha
    · exact .inr (.inl ha)
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr (.inl ha)))
    · exact .inr (.inr (.inr (.inr ha)))
    · exact .inl ha
  · rw [hW (24 + 8 * j) (by omega), beq_iff_eq.mp (List.all_eq_true.mp hcw j (List.mem_range.mpr hj))]
    show E.load 2 (8 * j) 8 = _
    rw [load_eq (r := 2) rfl hcm (by omega)]
    exact h.frame.word fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcS _ (by omega)
  · rw [match_wordN hm' hwf (r := 1) (sz := 88) (by rw [hr]; rfl) rfl (o := 80) (w := 4) (by decide) (by decide),
      h80]
    show UnOp.apply .trunc .W32 (reg st.data .rbp) = _
    rw [h.rbp]
    apply BitVec.eq_of_toNat_eq
    rw [trunc32, pcB, trunc32, BitVec.toNat_ofNat]
    unfold pcOf
    omega
  · rw [match_wordN hm' hwf (r := 1) (sz := 88) (by rw [hr]; rfl) rfl (o := 84) (w := 4) (by decide) (by decide),
      h84, ← h.rax]
    show UnOp.apply .trunc .W32 (reg st.data .rax) = _
    apply BitVec.eq_of_toNat_eq
    rw [trunc32, BitVec.toNat_ofNat]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, h.cf.word_at (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp) hq'

/-- **The source line** and `out`: from directive 41. -/
theorem tail41 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {src L buf : BitVec 64}
    (st : MachineState) (h : At41 k m src L buf st) : Eventually (step1 Host.exe) (Ret m) st := by
  obtain ⟨hRm, hRn, hRG, aRp, aRo, aRc⟩ := hpre.geo
  have hk := h.cf.kept
  have hRm1 : Mapped st.data.dmem (R 64 m) 72 := hRm.of_kept hk
  have hpm := hpre.prog.map.of_kept hk
  let E := Env.ofMachine st.data [(R 64 m, 72), (progOf m, 96)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hRm1, hRn⟩, ⟨hpm, hpre.prog.nw⟩, trivial⟩ (List.pairwise_pair.mpr aRp)
  have hm : Match E SD st.data := by
    have h0 : Match E (init [72, 96] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show reg st.data .r12 = E.base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := progOf m) (n := 96) rfl, h.r12, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm
  have hE1 : L ≠ 0 → Fresh m.dmem st.data.dmem buf L.toNat := fun hL => (h.e1 hL).1
  have hP : ∀ o, o + 8 ≤ 96 → (Sym.load 1 o 8).eval E = word m.dmem (progOf m + BitVec.ofNat 64 o) := fun o ho =>
    (load_eq (r := 1) rfl hpm ho).trans (h.frame.word fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact src41 hpre hE1 hpre.prog _ (by omega))
  have hpcN : (UnOp.apply .trunc .W32 (reg st.data .rbp)).toNat = pcOf m := by
    rw [trunc32, h.rbp, pcB, trunc32]
    unfold pcOf
    omega
  ok_split wD_ok with hax hcx hsp hcs hmem
  have hc0 : ∀ b, (SBool.or (.cmp .ult .W64 (.load 1 88 8) (.un .trunc .W32 (.reg .rbp)))
      (.cmp .eq .W64 (.load 1 88 8) (.un .trunc .W32 (.reg .rbp)))).eval E = b → (b = true ↔ slOf m ≤ pcOf m) :=
    fun b hb => by
      rw [← hb]
      show (CmpOp.apply .ult .W64 ((Sym.load 1 88 8).eval E) (UnOp.apply .trunc .W32 (reg st.data .rbp)) ||
        CmpOp.apply .eq .W64 ((Sym.load 1 88 8).eval E) (UnOp.apply .trunc .W32 (reg st.data .rbp))) = true ↔ _
      rw [hP 88 (by decide)]
      simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
        ← BitVec.toNat_inj, hpcN]
      unfold slOf
      omega
  refine walk_then hp wD hwf (by walk_ret) h.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => ?_, fun st' ⟨hm', hc, hpc'⟩ => ?_,
    trivial⟩
  · -- Past `src_lines`: the line 0.
    have hle := (hc0 _ hc.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
    refine fin hp hpre st' (to48 h hpc' hd hm'.df (hm'.calleeSaved hcs) ((hm'.regs .rsp _ hsp).trans
      (eval_ptr rfl 8)) ?_)
    rw [show reg st'.data .rax = _ from hm'.regs .rax _ hax]
    unfold lineOf
    split
    · omega
    · rfl
  · -- The line `src_lines[pc]`.
    have hlt : pcOf m < slOf m := by
      have := hc0 _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    obtain ⟨hL, hLp⟩ := hpre.line hlt
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
    have hcs' := hm'.calleeSaved hcs
    have hk' : Kept m.dmem st'.data.dmem := by rw [hd]; exact hk
    have hLm := hL.map.of_kept hk'
    have aRL := hL.frame hpre
    let E2 := Env.ofMachine st'.data [(R 64 m, 72), (progOf m, 96), (lineA m, 4)] (fun _ => 0) 0
    have hwf2 : E2.WF := by
      have a1 := aRp
      have a2 := aRL
      have a3 := hLp
      unfold Apart at a1 a2 a3
      show (Env.ofMachine st'.data [(R 64 m, 72), (progOf m, 96), (lineA m, 4)] (fun _ => 0) 0).WF
      exact Env.wf_of ⟨⟨hRm.of_kept hk', hRn⟩, ⟨hpre.prog.map.of_kept hk', hpre.prog.nw⟩, ⟨hLm, hL.nw⟩, trivial⟩
        (by pairwise_apart)
    have hr12 : reg st'.data .r12 = progOf m := (hcs' .r12 rfl).trans h.r12
    have hrcx : reg st'.data .rcx = UnOp.apply .trunc .W32 (reg st.data .rbp) := hm'.regs .rcx _ hcx
    have hm2 : Match E2 SE st'.data := by
      have h0 : Match E2 (init [72, 96, 4] [(.rsp, .ptr 0 8)]) st'.data :=
        match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨(hm'.regs .rsp _ hsp).trans ((eval_ptr rfl 8).trans
          (eval_ptr rfl 8).symm), trivial⟩ trivial trivial trivial
      refine (h0.withAlias ?_).withAlias ?_
      · show reg st'.data .r12 = E2.base 1 + BitVec.ofInt 64 0
        rw [Env.base_eq (b := progOf m) (n := 96) rfl, hr12, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
        exact (BitVec.add_zero _).symm
      · show BinOp.apply .add .W64 (E2.load 1 80 8) (BinOp.apply .mul .W64 (reg st'.data .rcx) (BitVec.ofNat 64 4)) =
          E2.base 2 + BitVec.ofInt 64 0
        have e80 : E2.load 1 80 8 = spOf m := by
          rw [load_eq (r := 1) rfl (hpre.prog.map.of_kept hk') (by decide), hd]
          exact (hP 80 (by decide)).symm.trans (load_eq (r := 1) rfl hpm (by decide)) |>.symm.trans rfl
        rw [e80, hrcx, Env.base_eq (b := lineA m) (n := 4) rfl, show (BitVec.ofInt 64 0 : BitVec 64) = 0#64 by decide,
          BitVec.add_zero]
        simp only [BinOp.apply, low_W64, ext_W64]
        unfold lineA
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hpcN, Width.bits]
        have := hL.nw
        unfold NoWrap lineA at this
        omega
    ok_split wE_ok with hax2 hsp2 hcs2 hmem2
    refine walk_then hp wE hwf2 (by walk_ret) hpc' hm2 ⟨fun st'' ⟨hm'', _, hpc''⟩ => ?_, trivial⟩
    have hd2 : st''.data.dmem = st'.data.dmem := Match.dmem_eq hm'' hwf2 hmem2
    have hcs'' := hm''.calleeSaved hcs2
    refine fin hp hpre st'' (to48 h hpc'' (hd2.trans hd) (hm''.df.trans hm'.df) (fun q hq => (hcs'' q hq).trans
      (hcs' q hq)) ((hm''.regs .rsp _ hsp2).trans (eval_ptr rfl 8)) ?_)
    rw [show reg st''.data .rax = _ from hm''.regs .rax _ hax2]
    show BitVec.ofNat 64 ((E2.load 2 0 4).toNat % 2 ^ 32) = _
    rw [load_eqN (r := 2) rfl hLm (by decide), BitVec.add_zero, hd,
      h.frame.wordN fun i hi => src41 hpre hE1 hL i hi]
    unfold lineOf
    split
    · rfl
    · contradiction

/-- **The contract**: placed anywhere, `ExecError::new` returns the error with its function's name copied. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  obtain ⟨hRm, hRn, hRG, aRp, aRo, aRc⟩ := hpre.geo
  let EA := Env.ofMachine m [(R 64 m, 72), (progOf m, 96)] (fun _ => 0) (Host.addrOf (k + 34)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨hRm, hRn⟩, ⟨hpre.prog.map, hpre.prog.nw⟩, trivial⟩ (List.pairwise_pair.mpr aRp)
  have hm : Match EA SA m := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨((eval_ptr rfl 64).trans (r_add 64 m)).symm, (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split wA_ok with h0di h0si h0sp h0er h0fr h0ww h0r h1ax h1cx h1sp h1er h1fr h1ww h1r
  have hP : ∀ o, o + 8 ≤ 96 → (Sym.load 1 o 8).eval EA = word m.dmem (progOf m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 1) rfl hpre.prog.map ho
  have com : ∀ (S : SState) (st' : MachineState), Match EA S st'.data → entryRegs S = true → frameOk S = true →
      S.regions = [72, 96] → CallFrame m (R 64 m) (ws m) st'.data ∧ reg st'.data .rbp = pcB m ∧
        reg st'.data .r12 = progOf m ∧ reg st'.data .r13 = anonB ∧ reg st'.data .r14 = outOf m ∧
        reg st'.data .r15 = BitVec.ofNat 64 12 ∧ reg st'.data .rbx = reg m .rbx := by
    intro S st' hm' her hfr hr
    obtain ⟨hbp, h12, h13, h14, h15, hbx⟩ := entryRegs_spec her
    obtain ⟨w8, w16, w24, w32, w40, w48, w56, w64⟩ := frameOk_spec hfr
    have hW : ∀ o, o + 8 ≤ 72 → word st'.data.dmem (R 64 m + BitVec.ofNat 64 o) = (loadSym S.mem 0 o 8).eval EA :=
      fun o ho => hm'.word hwf (r := 0) (sz := 72) (by rw [hr]; rfl) rfl ho
    refine ⟨⟨fun p hp => ?_, hm'.df, hm'.kept hwf⟩, hm'.regs .rbp _ hbp, (hm'.regs .r12 _ h12).trans (ptr0 rfl),
      hm'.regs .r13 _ h13, hm'.regs .r14 _ h14, hm'.regs .r15 _ h15, hm'.regs .rbx _ hbx⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hW 8 (by decide)).trans (by rw [w8]; rfl)
    · exact (hW 16 (by decide)).trans (by rw [w16]; rfl)
    · exact (hW 24 (by decide)).trans (by rw [w24]; rfl)
    · exact (hW 32 (by decide)).trans (by rw [w32]; rfl)
    · exact (hW 40 (by decide)).trans (by rw [w40]; rfl)
    · exact (hW 48 (by decide)).trans (by rw [w48]; rfl)
    · exact (hW 56 (by decide)).trans (by rw [w56]; rfl)
    · refine (hW 64 (by decide)).trans ?_
      rw [w64]
      show EA.load 0 64 8 = word m.dmem (rspOf m)
      rw [load_eq (r := 0) rfl hRm (by decide), r_add]
  have hc0 : ∀ b, (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 64 8) (.load 1 64 8)) (.lit 0)).eval EA = b →
      (b = true ↔ cntOf m = 0) := fun b hb => by
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at hb
    rw [← hb, beq_iff_eq, show EA.load 1 64 8 = (Sym.load 1 64 8).eval EA from rfl, hP 64 (by decide)]
    exact ⟨fun h => by unfold cntOf; rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  have go : ∀ st, Mid k m st → Eventually (step1 Host.exe) (Ret m) st := fun st h =>
    h.elim (fun hC => Eventually.bind (allocPath hp hra hmc hpre st hC) fun st' ⟨_, _, _, h41⟩ =>
      tail41 hp hpre st' h41) fun ⟨_, _, _, h41⟩ => tail41 hp hpre st h41
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => go st1 (.inl ?_),
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · -- No entries: the default name.
    have hn := (hc0 _ hc.1).mp rfl
    obtain ⟨hcf, hbp, h12, h13, h14, h15, hbx⟩ := com _ st1 hm1 h0er h0fr h0r
    have hf : SameOutside m.dmem st1.data.dmem (InRange (R 64 m) 64) := by
      have h := hm1.sameOutside_range hwf h0ww (r := 0) (sz := 72) (lo := 0) (hi := 64) rfl (hRn.mono (by omega))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    exact ⟨hpc1.1, hpc1.2, anonB, BitVec.ofNat 64 12, .inr ⟨fun j hj => absurd hj (by omega), rfl, rfl⟩,
      by decide, (hm1.regs .rsp _ h0sp).trans (ptr0 rfl), hm1.regs .rdi _ h0di, hm1.regs .rsi _ h0si, h13, h15, hbp,
      h12, h14, hbx, hcf, hf⟩
  · -- The search.
    have hn : cntOf m ≠ 0 := fun h => absurd ((hc0 _ hc.1).mpr h) (by decide)
    obtain ⟨hcf, hbp, h12, h13, h14, h15, hbx⟩ := com _ st1 hm1 h1er h1fr h1r
    have hF := hpre.fns
    have fN := hF.nw
    unfold NoWrap at fN
    have hf : SameOutside m.dmem st1.data.dmem (InRange (R 64 m) 64) :=
      (hm1.sameOutside_range hwf h1ww (r := 0) (sz := 72) (lo := 8) (hi := 64) rfl (hRn.mono (by omega))
        (by decide)).mono fun a h => h.widen (by omega) (hRn.mono (by omega)) (by decide)
    have h0 : SHead k m 0 st1 := by
      refine ⟨hpc1, by omega, ?_, ?_, hbp, h12, h13, h14, h15, hbx, (hm1.regs .rsp _ h1sp).trans (eval_ptr rfl 8),
        hcf, hf, fun j hj => absurd hj (by omega)⟩
      · rw [show reg st1.data .rax = _ from hm1.regs .rax _ h1ax, hP 56 (by decide)]
        unfold entA fpOf
        rw [Nat.mul_zero, BitVec.add_zero]
      · rw [show reg st1.data .rcx = _ from hm1.regs .rcx _ h1cx]
        show BinOp.apply .shl .W64 ((Sym.load 1 64 8).eval EA) (BitVec.ofNat 64 5) = _
        rw [hP 64 (by decide)]
        apply BitVec.eq_of_toNat_eq
        simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 5) = 5 from rfl,
          BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
        unfold cntOf at fN ⊢
        omega
    exact Eventually.bind (Sym.loop (Q := Mid k m) (fun n st => ∃ t, n = cntOf m - t ∧ SHead k m t st)
      (fun _ st ⟨t, hn, hH⟩ => Eventually.mono (turn hp hpre st hH) fun st' h =>
        h.elim .inl fun hH' => .inr ⟨cntOf m - (t + 1), by have := hH.lt; omega, t + 1, rfl, hH'⟩)
      ⟨0, rfl, h0⟩) go

end

end

end X86.Pilot.ExecErrorNew
