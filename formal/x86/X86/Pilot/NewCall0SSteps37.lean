module

public import X86.Pilot.NewCall0SSteps36
public import X86.Pilot.NewCall0SSteps24
public import X86.Pilot.NewCall0SW782
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): the layers' head and the heights' sum

The heights' table read as known words (`envH`, `m782`, `m790`: the frame and the table, the layer and the loop's
registers literals, one walk per layer and index). `s782`: layer 0 goes to the sum's end (801, then `s801`), layers 1
and 2 to the sum (790). `s790`: the next height added, back to 790 or to the sum's end (801, then `s801`).
-/

namespace X86.Pilot.NewCall0SSteps37

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model X86.Pilot.ADCallees
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SKit8 X86.Pilot.NewCall0SW782
  X86.Pilot.NewCall0SSteps24 X86.Pilot.NewCall0SSteps36

@[expose] public section

theorem known782 : knownOk 1 PathRange.heightBytes hKn = true := by decide

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- The frame and the heights' table: the environment and the table's bytes. -/
theorem envH (hpre : Pre m) (hP : PS m) {st : MachineState} (hsb : SB m i d0 st) (ret : BitVec 64) :
    (Env.ofMachine st.data [(R m, 3392), ((Labels.label hLab).toBitVec, 24)] (fun _ => 0) ret).WF ∧
    BytesAt st.data.dmem (Labels.label hLab).toBitVec PathRange.heightBytes := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨hmR, hnR⟩ := mapR hpre hsb.cf.kept
  have hB : BytesAt st.data.dmem (Labels.label hLab).toBitVec PathRange.heightBytes :=
    name_walk hpre hP hsb (d := st.data.dmem) (fun _ _ => rfl) pr_size (by decide)
      (Loaded.bytesAt hP.img (by decide +kernel)) rfl
  have hmL : Mapped st.data.dmem (Labels.label hLab).toBitVec 24 := fun j hj => by
    rw [hB j (by simp only [PathRange.heightBytes, List.length_cons, List.length_nil]; omega)]
    rfl
  have hZ := ADEqT.apart_img pr_size (by decide) (by decide) hP.imgK (r := (Z m, stack + KS + 8))
    List.mem_cons_self hpre.kNw (by show 0 < stack + KS + 8; omega)
  unfold Apart at hZ
  dsimp only at hZ
  have hnw := hP.prNw
  unfold NoWrap at hnw
  refine ⟨Env.wf_of ⟨⟨hmR, hnR⟩, ⟨hmL, hP.prNw⟩, trivial⟩ (List.pairwise_pair.mpr ?_), hB⟩
  show Apart (R m) 3392 (Labels.label hLab).toBitVec 24
  unfold Apart hLab
  omega

/-- The layers' head's walks' environment at layer `v`. -/
theorem m782 (hpre : Pre m) (hP : PS m) {st : MachineState} (hsb : SB m i d0 st) {v : Nat}
    (r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216)
    (rbx : st.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 2240)
    (rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 v) (ret : BitVec 64) :
    (Env.ofMachine st.data [(R m, 3392), ((Labels.label hLab).toBitVec, 24)] (fun _ => 0) ret).WF ∧
    Match (Env.ofMachine st.data [(R m, 3392), ((Labels.label hLab).toBitVec, 24)] (fun _ => 0) ret) (S782k v)
      st.data := by
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  obtain ⟨hwf, hB⟩ := envH hpre hP hsb ret
  refine ⟨hwf, ?_⟩
  have h0 : Match (Env.ofMachine st.data [(R m, 3392), ((Labels.label hLab).toBitVec, 24)] (fun _ => 0) ret)
      (init [3392, 24] [(.r12, .ptr 0 1232), (.rbx, .ptr 0 2256), (.rsp, .ptr 0 16), (.rdi, .lit v)] [(hLab, 1)])
      st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨(r12.trans (sp_r m 1216)).trans (eval_ptr rfl 1232).symm,
      (rbx.trans (sp_r m 2240)).trans (eval_ptr rfl 2256).symm, hsb.rsp.trans (eval_ptr rfl 16).symm, rdi, trivial⟩
      ⟨Env.base_eq rfl, trivial⟩ trivial trivial
  exact (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5]))
    |>.withKnownTable (r := 1) (by rw [Env.base_eq (b := (Labels.label hLab).toBitVec) (n := 24) rfl]; exact hB)
      known782

/-- The heights' sum's walks' environment at layer `v`, index `q`. -/
theorem m790 (hpre : Pre m) (hP : PS m) {st : MachineState} (hsb : SB m i d0 st) {v q : Nat}
    (r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216)
    (r14 : st.data.regs.get64 .r14 = SP m + BitVec.ofNat 64 208)
    (rbx : st.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 2240)
    (rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 v) (rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 q)
    (rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (8 * q)) (ret : BitVec 64) :
    (Env.ofMachine st.data [(R m, 3392), ((Labels.label hLab).toBitVec, 24)] (fun _ => 0) ret).WF ∧
    Match (Env.ofMachine st.data [(R m, 3392), ((Labels.label hLab).toBitVec, 24)] (fun _ => 0) ret) (S790k v q)
      st.data := by
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  obtain ⟨hwf, hB⟩ := envH hpre hP hsb ret
  refine ⟨hwf, ?_⟩
  have h0 : Match (Env.ofMachine st.data [(R m, 3392), ((Labels.label hLab).toBitVec, 24)] (fun _ => 0) ret)
      (init [3392, 24] [(.r12, .ptr 0 1232), (.r14, .ptr 0 224), (.rbx, .ptr 0 2256), (.rsp, .ptr 0 16),
        (.rdi, .lit v), (.rdx, .lit q), (.rcx, .lit (8 * q))] [(hLab, 1)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨(r12.trans (sp_r m 1216)).trans (eval_ptr rfl 1232).symm,
      (r14.trans (sp_r m 208)).trans (eval_ptr rfl 224).symm,
      (rbx.trans (sp_r m 2240)).trans (eval_ptr rfl 2256).symm, hsb.rsp.trans (eval_ptr rfl 16).symm, rdi, rdx, rcx,
      trivial⟩ ⟨Env.base_eq rfl, trivial⟩ trivial trivial
  exact (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5]))
    |>.withKnownTable (r := 1) (by rw [Env.base_eq (b := (Labels.label hLab).toBitVec) (n := 24) rfl]; exact hB)
      known782

omit [AllocModel] in
/-- The index at 248. -/
theorem ix264 {l : Nat} {d : DataMem} (h : LF m i l d) :
    word d (R m + BitVec.ofNat 64 264) = BitVec.ofNat 64 (ixS m i) := by
  rw [show R m + BitVec.ofNat 64 264 = SP m + BitVec.ofNat 64 248 from (sp_r m 248).symm]
  exact h.ws (248, _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- **The layers' head** (782 to 831 through 801, or 790). -/
theorem s782 {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post) :
    S782 k := by
  intro m hpre hP i d0 l st hX
  have hl3 := hX.lf.lt
  obtain ⟨hmR, -⟩ := mapR hpre hX.sh.sb.cf.kept
  have h264 := ix264 hX.lf
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
  · obtain ⟨hwf, hm⟩ := m782 hpre hP hX.sh.sb hX.r12 hX.rbx hX.rdi 0
    ok_split w782a_ok with kp ax cx si di bx sp r12 r14 mem
    walk_open hp w782a hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem
    exact (s801 hp hms hpre hP ⟨hpc1, sh_dmem hX.sh he hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 16)),
      by rw [he]; exact hX.lf, reg_of hm1 cx, reg_of hm1 ax,
      (reg_of hm1 si).trans ((load_eq (r := 0) rfl hmR (by decide)).trans h264), reg_of hm1 di,
      (reg_of hm1 r14).trans ((eval_ptr rfl 224).trans (sp_r m 208).symm),
      (reg_all hm1 kp (q := .r15) (by simp)).trans hX.r15, (reg_all hm1 kp (q := .rbp) (by simp)).trans hX.rbp,
      (reg_of hm1 r12).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm),
      (reg_of hm1 bx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)⟩).mono fun _ h => .inl h
  · obtain ⟨hwf, hm⟩ := m782 hpre hP hX.sh.sb hX.r12 hX.rbx hX.rdi 0
    ok_split w782b_ok with kp ax cx dx si di bx sp r12 r14 mem
    walk_open hp w782b hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem
    exact .done _ (.inr ⟨hpc1, sh_dmem hX.sh he hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 16)),
      by rw [he]; exact hX.lf, by decide, reg_of hm1 cx, reg_of hm1 dx, reg_of hm1 ax,
      (reg_of hm1 si).trans ((load_eq (r := 0) rfl hmR (by decide)).trans h264), reg_of hm1 di,
      (reg_of hm1 r14).trans ((eval_ptr rfl 224).trans (sp_r m 208).symm),
      (reg_all hm1 kp (q := .r15) (by simp)).trans hX.r15, (reg_all hm1 kp (q := .rbp) (by simp)).trans hX.rbp,
      (reg_of hm1 r12).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm),
      (reg_of hm1 bx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)⟩)
  · obtain ⟨hwf, hm⟩ := m782 hpre hP hX.sh.sb hX.r12 hX.rbx hX.rdi 0
    ok_split w782c_ok with kp ax cx dx si di bx sp r12 r14 mem
    walk_open hp w782c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem
    exact .done _ (.inr ⟨hpc1, sh_dmem hX.sh he hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 16)),
      by rw [he]; exact hX.lf, by decide, reg_of hm1 cx, reg_of hm1 dx, reg_of hm1 ax,
      (reg_of hm1 si).trans ((load_eq (r := 0) rfl hmR (by decide)).trans h264), reg_of hm1 di,
      (reg_of hm1 r14).trans ((eval_ptr rfl 224).trans (sp_r m 208).symm),
      (reg_all hm1 kp (q := .r15) (by simp)).trans hX.r15, (reg_all hm1 kp (q := .rbp) (by simp)).trans hX.rbp,
      (reg_of hm1 r12).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm),
      (reg_of hm1 bx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)⟩)

/-- **The heights' sum** (790 to 790, or 831 through 801). -/
theorem s790 {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post) :
    S790 k := by
  intro m hpre hP i d0 ⟨l, q⟩ st hX
  dsimp only at hX ⊢
  have hl3 := hX.lf.lt
  have hq := hX.lt
  rcases (by omega : (l = 1 ∧ q = 0) ∨ (l = 2 ∧ q = 0) ∨ (l = 2 ∧ q = 1)) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨hwf, hm⟩ := m790 hpre hP hX.sh.sb hX.r12 hX.r14 hX.rbx hX.rdi hX.rdx hX.rcx 0
    ok_split w790a_ok with kp cx di bx sp r12 r14 mem
    walk_open hp w790a hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem
    exact (s801 hp hms hpre hP ⟨hpc1, sh_dmem hX.sh he hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 16)),
      by rw [he]; exact hX.lf, reg_of hm1 cx, (reg_all hm1 kp (q := .rax) (by simp)).trans hX.rax,
      (reg_all hm1 kp (q := .rsi) (by simp)).trans hX.rsi, reg_of hm1 di,
      (reg_of hm1 r14).trans ((eval_ptr rfl 224).trans (sp_r m 208).symm),
      (reg_all hm1 kp (q := .r15) (by simp)).trans hX.r15, (reg_all hm1 kp (q := .rbp) (by simp)).trans hX.rbp,
      (reg_of hm1 r12).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm),
      (reg_of hm1 bx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)⟩).mono fun _ h => .inr h
  · obtain ⟨hwf, hm⟩ := m790 hpre hP hX.sh.sb hX.r12 hX.r14 hX.rbx hX.rdi hX.rdx hX.rcx 0
    ok_split w790b_ok with kp cx dx di bx sp r12 r14 mem
    walk_open hp w790b hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem
    exact .done _ (.inl ⟨hpc1, sh_dmem hX.sh he hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 16)),
      by rw [he]; exact hX.lf, by decide, reg_of hm1 cx, reg_of hm1 dx,
      (reg_all hm1 kp (q := .rax) (by simp)).trans hX.rax, (reg_all hm1 kp (q := .rsi) (by simp)).trans hX.rsi,
      reg_of hm1 di, (reg_of hm1 r14).trans ((eval_ptr rfl 224).trans (sp_r m 208).symm),
      (reg_all hm1 kp (q := .r15) (by simp)).trans hX.r15, (reg_all hm1 kp (q := .rbp) (by simp)).trans hX.rbp,
      (reg_of hm1 r12).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm),
      (reg_of hm1 bx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)⟩)
  · obtain ⟨hwf, hm⟩ := m790 hpre hP hX.sh.sb hX.r12 hX.r14 hX.rbx hX.rdi hX.rdx hX.rcx 0
    ok_split w790c_ok with kp cx di bx sp r12 r14 mem
    walk_open hp w790c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem
    exact (s801 hp hms hpre hP ⟨hpc1, sh_dmem hX.sh he hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 16)),
      by rw [he]; exact hX.lf, reg_of hm1 cx, (reg_all hm1 kp (q := .rax) (by simp)).trans hX.rax,
      (reg_all hm1 kp (q := .rsi) (by simp)).trans hX.rsi, reg_of hm1 di,
      (reg_of hm1 r14).trans ((eval_ptr rfl 224).trans (sp_r m 208).symm),
      (reg_all hm1 kp (q := .r15) (by simp)).trans hX.r15, (reg_all hm1 kp (q := .rbp) (by simp)).trans hX.rbp,
      (reg_of hm1 r12).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm),
      (reg_of hm1 bx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)⟩).mono fun _ h => .inr h

end

end X86.Pilot.NewCall0SSteps37
