module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35BodyPre9
public import X86.Cfg.SpecWNC35BodyPre2
public import X86.Cfg.SpecWNC35BodyPre4
public import X86.Cfg.SpecWNC35BodyPre5
public import X86.Cfg.SpecWNC35BodyPre6
public import X86.Cfg.SpecWNC35BodyPre8
public import X86.Cfg.SpecWNC35BodyTask
public import X86.Cfg.SpecWFromElemF128
import all X86.Pilot.NC35BodyWalks

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35BodyPre9`

`step121`, `iloop`, `preludeOk`, `taskOk` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35BodyPre9

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre4 X86.Pilot.NC35BodyPre5
open X86.Pilot.NC35BodyPre6 X86.Pilot.NC35BodyPre7 X86.Pilot.NC35BodyPre8 X86.Pilot.NC35BodyTask
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **To the `h` loop's head**: the range nonempty (`BP.ne`). -/
theorem step121W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t : Nat}
    {d0 : DataMem} {A : Alc} (st : MachineState) (hA : A121 k m t d0 A st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (At134 k m t (bS m t) d0 A) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hF := hA.fx
  have hk := hF.k0.trans hF.kp
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  let E := Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hF.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
  have hne := hP.ne t hF.lo hF.hi
  have hbe : bE m t < 2 ^ 64 := by have := (nbW m).isLt; unfold bE; omega_only [this]
  walk_openWX hp w121 hwf (allWithin_box w121 w121_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hA.pc
      hm [hA.r12, hA.r14] [hne, hbe] as st1 hm1 hc1 hpc1
  ok_split w121_ok with hr8 hsp hkp w200 w344 w64 w56 w120 w88 hww hrg
  have hf1 := frR hm1 hwf hww (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hin : ∀ q : BitVec 64, (∃ p ∈ [(0, 56, 72), (0, 88, 96), (0, 120, 128), (0, 200, 208), (0, 344, 352)],
      (F m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F m).toNat + p.2.2) →
      (F m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat := fun q h => by
    have := inLim (lo := 56) (hi := 352) (by decide) h; omega_only [this, f2]
  have hw : ∀ q : BitVec 64, (∃ p ∈ [(0, 56, 72), (0, 88, 96), (0, 120, 128), (0, 200, 208), (0, 344, 352)],
      (F m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F m).toNat + p.2.2) →
      (∃ w ∈ [(24, 40), (56, 64), (88, 96), (168, 176), (312, 320)], (G m).toNat + w.1 ≤ q.toNat ∧
        q.toNat < (G m).toNat + w.2) ∨ q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat := by
    intro q ⟨p, hp, a, b⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact .inl ⟨(24, 40), by simp, by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩
    · exact .inl ⟨(56, 64), by simp, by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩
    · exact .inl ⟨(88, 96), by simp, by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩
    · exact .inl ⟨(168, 176), by simp, by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩
    · exact .inl ⟨(312, 320), by simp, by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩
  have hXs : ∀ q : BitVec 64, (∃ p ∈ [(0, 56, 72), (0, 88, 96), (0, 120, 128), (0, 200, 208), (0, 344, 352)],
      (F m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F m).toNat + p.2.2) →
      (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat := fun q h => by
    have := hin q h; exact ⟨by omega_only [this, f1], this.2⟩
  have hF1 := fx_walk hpre hF hf1 hin _ hw (by decide) hk1 hm1.df ((reg_of hm1 hsp).trans
    ((eval_ptr rfl 32).trans (f32 m))) ((reg_all hm1 hkp (q := .rbp) (.tail _ (.head _))).trans hF.rbp)
    ((reg_all hm1 hkp (q := .r13) (.tail _ (.tail _ (.tail _ (.head _))))).trans hF.r13)
    ((reg_all hm1 hkp (q := .r15) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))).trans hF.r15)
  have hq1 := qh_stk hpre hf1 hXs hF.k0 hA.qh hk1
  have hh1 := heap_stk hpre hf1 hXs hA.heap hk1
  have hi1 := init_stk hpre hf1 hXs hF.k0 hA.heap (Nat.le_refl _) hA.init
  have ht1 := ws_keep hpre hA.ws hf1 _ hw [64, 72, 80, 336, 368, 1112, 1120, 1128, 1136, 1144, 1152, 1160, 1168,
    1176, 592] rfl (by decide)
  have hws := hA.ws
  have hld : ∀ o, o + 8 ≤ 5888 → E.load 0 (o + 32) 8 = fwd m st.data.dmem o := fun o ho => by
    unfold fwd; rw [load_eq (r := 0) rfl hmF (by omega_only [ho]), f_g]
  have hwd : ∀ o, o + 8 ≤ 5920 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym w121.S1.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 5920) (by rw [hrg]; rfl) rfl ho
  have hmem : ∀ p ∈ t121 m t A, word st1.data.dmem (G m + BitVec.ofNat 64 p.1) = p.2 := ht1
  have hnew : WordsAt st1.data.dmem (G m) [(24, A.rp), (32, ew m (tmP m) 64), (56, A.qp),
      (88, BitVec.ofNat 64 (nq m t)), (312, m.regs.get64 .rdx), (168, 0)] := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · show word _ (G m + BitVec.ofNat 64 24) = _
      rw [← f_g m 24, hwd _ (by decide), show 24 + 32 = 56 from rfl, w56]
      exact (hld 1144 (by decide)).trans (hws (1144, A.rp) (by simp [t121]))
    · show word _ (G m + BitVec.ofNat 64 32) = _
      rw [← f_g m 32, hwd _ (by decide), show 32 + 32 = 64 from rfl, w64]
      exact (hld 1152 (by decide)).trans (hws (1152, ew m (tmP m) 64) (by simp [t121]))
    · show word _ (G m + BitVec.ofNat 64 56) = _
      rw [← f_g m 56, hwd _ (by decide), show 56 + 32 = 88 from rfl, w88]
      exact (hld 1120 (by decide)).trans (hws (1120, A.qp) (by simp [t121, t61]))
    · show word _ (G m + BitVec.ofNat 64 88) = _
      rw [← f_g m 88, hwd _ (by decide), show 88 + 32 = 120 from rfl, w120]
      exact (hld 1128 (by decide)).trans (hws (1128, BitVec.ofNat 64 (nq m t)) (by simp [t121, t61]))
    · show word _ (G m + BitVec.ofNat 64 312) = _
      rw [← f_g m 312, hwd _ (by decide), show 312 + 32 = 344 from rfl, w344]
      exact hF.r13
    · show word _ (G m + BitVec.ofNat 64 168) = _
      rw [← f_g m 168, hwd _ (by decide), show 168 + 32 = 200 from rfl, w200]; rfl
  have hr12 : st1.data.regs.get64 .r12 = BitVec.ofNat 64 (bS m t) :=
    (reg_all hm1 hkp (q := .r12) (.tail _ (.tail _ (.head _)))).trans hA.r12
  refine .done _ ⟨hpc1, ⟨hF1.lo, hF1.hi, hF1.r15, hF1.rsp, hF1.rbp, hF1.cf, hF1.cst, fun p hp => ?_, hh1, hF1.fr,
    hF1.kp, hF1.lv, hF1.k0, hF1.h0⟩, Nat.le_refl _, hne, hr12, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [tbl, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · exact hnew _ (by simp)
    · exact hnew _ (by simp)
    · exact hnew _ (by simp)
    · exact hmem _ (by simp [t121, t61])
    · exact hmem _ (by simp [t121, t61])
    · exact hmem _ (by simp [t121, t61])
    · exact hnew _ (by simp)
    · exact hnew _ (by simp)
    · exact hmem _ (by simp [t121, t61])
    · exact hmem _ (by simp [t121, t61])
    · exact hmem _ (by simp [t121, t61])
    · exact hmem _ (by simp [t121, t61])
    · exact hmem _ (by simp [t121, t61])
    · exact hmem _ (by simp [t121, t61])
    · exact hmem _ (by simp [t121, t61])
    · exact hmem _ (by simp [t121, t61])
    · exact hmem _ (by simp [t121, t61])
    · exact hmem _ (by simp [t121, t61])
    · exact hmem _ (by simp [t121, t61])
  · rw [reg_of hm1 hr8]; simp [Sym.eval]
  · have := hnew (168, 0) (by simp)
    simp only [Nat.lt_irrefl, ↓reduceIte]
    exact this
  · exact hmem (592, 0) (by simp [t121])
  · rw [Nat.sub_self]
    refine ⟨fun i hi => hq1.qz i hi, fun r hr => (hi1 r hr).1, fun _ _ h => absurd h Bool.false_ne_true,
      fun r hr i hi => ?_, fun r hr i hi => (hi1 r hr).2 i (by omega_only [hi])⟩
    have := (hi1 r hr).2 (256 + i) (by omega_only [hi])
    rwa [show 1056 + 8 * (256 + i) = 3104 + 8 * i by omega_only []] at this
  · intro l h
    rw [Nat.sub_self] at h
    exact absurd h (by simp [psAt, PSt.init])

/-- **The initialization loop**: from run `r`'s head, every run, to 104. -/
theorem iloopW {k : Nat} (hp : Placed code k) (hms : SpecWX Alloc.Reg (Labels.label "memset") Memset.Pre
    Memset.Wt Memset.Post)
    {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {A : Alc} {r : Nat} (st : MachineState)
    (hL : L91 k m t d0 A r st) : Eventually (wstepX Alloc.Reg (Wt m)) (C104 k m t d0 A) st :=
  Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := C104 k m t d0 A) (fun n st => ∃ r, n = rgN m - r ∧ L91 k m t d0 A r st)
    (fun _ st ⟨r, hn, hL⟩ => Eventually.monoWX (lturnW hp hms hpre st hL) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := hL.lt; have := h'.lt; omega, r + 1, rfl, h'⟩) .inl)
    ⟨r, rfl, hL⟩

/-- **The prelude** (32 to 134), given `from_elem` (with the registry kept), `posix_memalign` and `memset`. -/
theorem preludeOkW {k : Nat} (hp : Placed code k) (hfe : SpecWX Alloc.Reg (Labels.label feL) FromElemF128.Pre
    FromElemF128.Wt FeLv)
    (hpm : SpecWX Alloc.Reg (Labels.label "posix_memalign") PosixMemalignPre Alloc.PmWin RustAllocNN.PmOk)
    (hms : SpecWX Alloc.Reg (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post) : PreludeOkW k := by
  intro m hpre hP t st hH
  refine Eventually.bindWX (step32W hp hfe hpre hP st hH) fun st1 ⟨qc, qp, h1⟩ => ?_
  refine Eventually.bindWX (step61W hp hpm hpre hP st1 h1) fun st2 h2 => ?_
  have hc : Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => ∃ A, C104 k m t st.data.dmem A st') st2 :=
    h2.elim (fun ⟨rp, h⟩ => Eventually.monoWX (Eventually.bindWX (step73W hp hpre st2 h) fun st3 h3 =>
      iloopW hp hms hpre st3 h3) fun st' h => ⟨_, h⟩) fun h => .done _ ⟨_, h⟩
  exact Eventually.bindWX hc fun st3 ⟨A, h3⟩ => Eventually.bindWX (step104W hp hms hpre st3 h3) fun st4 h4 =>
    Eventually.monoWX (step121W hp hpre hP st4 h4) fun st5 h5 => ⟨A, h5⟩

/-- **The body** (`TaskOk` for `BP` and `V35`), from the `h` loop's turn and `finish`. -/
theorem taskOkW {k : Nat} (hp : Placed code k) (hfe : SpecWX Alloc.Reg (Labels.label feL) FromElemF128.Pre
    FromElemF128.Wt FeLv)
    (hpm : SpecWX Alloc.Reg (Labels.label "posix_memalign") PosixMemalignPre Alloc.PmWin RustAllocNN.PmOk)
    (hms : SpecWX Alloc.Reg (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post) (ht : HTurnOkW k) (hf
        : FinishOkW k) :
    TaskOkW k BP V35 :=
  NC35BodyTask.taskOkW (preludeOkW hp hfe hpm hms) ht hf

end

end X86.Pilot.NC35BodyPre9

end
