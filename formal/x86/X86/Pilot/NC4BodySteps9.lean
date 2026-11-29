module

public import X86.Pilot.NC4BodyModel3
public import X86.Pilot.NC4BodyWalks3All
public import X86.Pilot.NC4BodySteps6
public import X86.Pilot.NC4Steps2

/-!
# `skip::sums`' fold body (`New_call_4`), stage 3: the weights' runs

From 190 (the runs done) to the weights' runs staged and `memcpy` of them to frame 288, back at 251 (`wstep`). One walk
per step (`wW r z`); its leaves with the loop's flag read zero after `movb $1` are refuted (`isFlagZ_false`).
-/

namespace X86.Pilot.NC4BodySteps9

open X86.Sym X86.Cfg X86.Code.F.New_call_4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4Steps2 X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyModel2 X86.Pilot.NC4BodyModel3
open X86.Pilot.NC4BodyWalks3 X86.Pilot.NC4BodySteps1 X86.Pilot.NC4BodySteps6

@[expose] public section

/-- `8 - z` less one. -/
theorem sub_one_z {z : Nat} (hz : z < 8) : BitVec.ofNat 64 (8 - z) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (7 - z) := by
  rw [show 8 - z = (7 - z) + 1 by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]

section
variable [Host]

/-- **The weights' runs**: from 190 to 251, the runs at frame 288. -/
theorem wstep {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {c : Cf}
    {m : MachineData} (hpre : Pre m) (hb : BP3 m) {i j r z : Nat} {ra : Nat → Nat → BitVec 64} (st : MachineState)
    (hH : H190 k c m i j r z ra st) : Eventually (step1 Host.exe) (H251 k c m i j r z ra) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hR := hH.rz
  have hI := hR.kz.bk.it
  have hle := Nat.le_of_lt hI.lt
  have hk := hI.fx.cf.kept
  have hr := hR.lr
  have hz := hR.lz
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmT : Mapped st.data.dmem (T0 m) 93896 := hpre.kMap.of_kept hk
  have hmW : Mapped st.data.dmem (wdP m) 25600 := hb.wMap.of_kept hk
  have wN := hb.wNw
  have wK := hb.wK
  rw [NoWrap] at hnF hnS wN
  unfold Apart at wK
  pre_facts hpre
  obtain ⟨lv, hlv, hall⟩ := wW_some hr hz
  let E := Env.ofMachine st.data [(F m, 92032), (SA m, 56), (wdP m, 25600)] (fun _ => 0)
    (Host.addrOf (k + 251)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E (SW r z) st.data := by
    have h0 : Match E (init [92032, 56, 25600] [(.rsp, .ptr 0 32), (.rbp, .ptr 1 40), (.r13, .ptr 2 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hI.rsp.trans (eval_ptr rfl 32).symm,
        hI.fx.rbp.trans (eval_ptr rfl 40).symm,
        hR.kz.r13.trans ((eval_ptr (r := 2) rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
        trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) (by apply align_nat rfl; omega)).withKnownWords fun w hw => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    have hx5 := List.mem_range.mp hx
    have hfo : (F m + BitVec.ofNat 64 (160 + 8 * x)).toNat = (F m).toNat + (160 + 8 * x) := f_add hpre (by omega)
    exact ⟨rfl, F m, 92032, rfl, mapped_sub hmF (by rw [NoWrap]; omega) (by rw [hfo]; omega) (by rw [hfo]; omega),
      hR.pos x hx5⟩
  refine walk_cases hp hlv hwf (fun lf hlf => by rw [(hall lf hlf).1]; rfl) hH.pc hm
    fun lf hlf st1 ⟨hm1, hc1, hpc1⟩ => ?_
  have hgood : wLeaf r z lf = true := by
    rcases (hall lf hlf).2 with hgood | ⟨p, hp', hp2, hpf⟩
    · exact hgood
    · have h1 := hc1.of_mem (c := p.1) (b := true) (by rw [← hp2]; exact hp')
      rw [isFlagZ_false E hpf] at h1
      exact absurd h1 Bool.false_ne_true
  rw [(hall lf hlf).1] at hpc1
  unfold wLeaf at hgood
  ok_split hgood with hstop hreg hcall hdi hsi hdx hbx hkp h13 hvals hww
  unfold callOk at hcall
  ok_split hcall with hsp hbp
  unfold kp at hkp
  have hf1 := frW hm1 hwf hww (m := m) (sz := 92032) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp := by
    rw [reg_of hm1 hbp, hI.fx.rbp]; exact eval_ptr rfl 40
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := by
    rw [← rsp_fold, reg_of hm1 hsp]; exact eval_ptr rfl 24
  have hF1 := fx_keep hpre hI.fx hf1 (fun p hp => ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) p hp⟩)
    hrbp1 hm1.df hk1
  have hdst : Memcpy.dst st1.data = F m + BitVec.ofNat 64 288 := by
    unfold Memcpy.dst reg; rw [reg_of hm1 hdi]; exact eval_ptr rfl 288
  have hsrc : Memcpy.src st1.data = F m + BitVec.ofNat 64 928 := by
    unfold Memcpy.src reg; rw [reg_of hm1 hsi]; exact eval_ptr rfl 928
  have hlen : Memcpy.len st1.data = 640 := by
    unfold Memcpy.len reg; rw [reg_of hm1 hdx]; rfl
  have hzone : Memcpy.zone st1.data = F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40 := by
    unfold Memcpy.zone; rw [hsp1]
  have hdf1 : st1.data.df = false := hm1.df.trans (hI.fx.cf.df.trans hpre.df)
  have hP : Memcpy.Pre st1.data := by
    have hz := zoneP hpre
    pre_auto hk1 [hdst, hsrc, hlen, hzone, hsp1]
    all_goals first
      | exact (mapped_sub hmT (by rw [NoWrap]; omega) (by rw [hz]; omega) (by rw [hz]; omega)).of_kept hk1
      | (rw [NoWrap, hz]; omega)
      | (rw [Apart, hz, f_add hpre (by decide)]; omega)
      | (rw [Apart, f_add hpre (by decide), f_add hpre (by decide)]; omega)
      | (rw [f_add hpre (by decide)]; omega)
  have hX : ∀ p, InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) p ∨ InRange (Memcpy.zone st1.data) 40 p →
      Lo m p ∧ Cs m p := fun p h => callX hpre (a := 288) (n := 640) (by decide) (by decide)
    (by rwa [hdst, hlen, hzone] at h)
  have hXn : ∀ p, InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) p ∨ InRange (Memcpy.zone st1.data) 40 p →
      (F m).toNat + 288 ≤ p.toNat ∧ p.toNat < (F m).toNat + 928 ∨
        (F m).toNat - 16 ≤ p.toNat ∧ p.toNat < (F m).toNat + 24 := fun p h => by
    have hz := zoneP hpre
    rw [hdst, hlen, hzone] at h
    rcases h with h | h
    · rw [inRange_iff (by rw [f_add hpre (by omega)]; omega), f_add hpre (by omega)] at h; omega
    · rw [inRange_iff (by rw [hz]; omega), hz] at h; omega
  refine CallFrame.step (env := E) hF1.cf hpc1 hmc hP (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩)
    (ws_avoid hpre fun p hp => (hX p hp).1) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  have hlim : ∀ p, limF m [(0, 24, 32), (0, 144, 160), (0, 224, 264), (0, 288, 416), (0, 928, 1568)] p →
      (F m).toNat + 24 ≤ p.toNat ∧ p.toNat < (F m).toNat + 32 ∨
        (F m).toNat + 144 ≤ p.toNat ∧ p.toNat < (F m).toNat + 160 ∨
        (F m).toNat + 224 ≤ p.toNat ∧ p.toNat < (F m).toNat + 264 ∨
        (F m).toNat + 288 ≤ p.toNat ∧ p.toNat < (F m).toNat + 1568 := by
    rintro p ⟨q, hq, a, b⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp only at a b <;> omega
  have hf2 : SameOutside st.data.dmem st2.data.dmem (fun p =>
      limF m [(0, 24, 32), (0, 144, 160), (0, 224, 264), (0, 288, 416), (0, 928, 1568)] p ∨
        (InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) p ∨ InRange (Memcpy.zone st1.data) 40 p)) :=
    (hf1.trans hq.2.2.1).mono fun _ h => h
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hq.2.2.2.2.1
  have hXa : ∀ p, (limF m [(0, 24, 32), (0, 144, 160), (0, 224, 264), (0, 288, 416), (0, 928, 1568)] p ∨
      (InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) p ∨ InRange (Memcpy.zone st1.data) 40 p)) →
      (F m).toNat - 16 ≤ p.toNat ∧ p.toNat < (F m).toNat + 32 ∨
        (F m).toNat + 144 ≤ p.toNat ∧ p.toNat < (F m).toNat + 160 ∨
        (F m).toNat + 224 ≤ p.toNat ∧ p.toNat < (F m).toNat + 264 ∨
        (F m).toNat + 288 ≤ p.toNat ∧ p.toNat < (F m).toNat + 1568 := fun p h => by
    rcases h with h | h
    · have := hlim p h; omega
    · have := hXn p h; omega
  have hR2 := rz_keep hpre hR hf2 (fun p hp => by have := hXa p hp; unfold Rw Kw Bw Lo Cs; omega)
    (rsp_back hsp1 hsp2) (by rw [hcs2 .r12 rfl, reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp hkp .r12
      List.mem_cons_self))]; exact hI.r12) (by rw [hcs2 .rbp rfl]; exact hrbp1)
    (hcf2.df.trans hI.fx.cf.df.symm) hk2 (by
      rw [hcs2 .r13 rfl, reg_of hm1 h13, hR.kz.r13]
      exact (eval_ptr (r := 2) rfl 0).trans (BitVec.add_zero _))
  have hS : Mapped st1.data.dmem (Memcpy.src st1.data) (Memcpy.len st1.data) := by
    rw [hsrc, hlen]; mapped_auto hk1
  have hD : Mapped st2.data.dmem (Memcpy.dst st1.data) (Memcpy.len st1.data) := by
    rw [hdst, hlen]; mapped_auto hk2
  refine ⟨hpc2, hR2, fun q hq n hn x hx => ?_, ?_, fun x hx h hh e he => ?_⟩
  · have htn : NC4BodyModel2.tern n ≤ 121 := by unfold NC4BodyModel2.tern; omega
    rw [fw_keep hpre hf2 (by omega) fun p hp => by have := hXa p hp; omega]
    exact hH.ext q hq n hn x hx
  · rw [hcs2 .rbx rfl, reg_of hm1 hbx]
    show BinOp.apply .sub .W64 (E.load 0 128 8) (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [load_eq rfl hmF (by decide)]
    rw [show word st.data.dmem (F m + BitVec.ofNat 64 128) = BitVec.ofNat 64 (8 - z) from hR.w128]
    exact sub_one_z hz
  · have ho : 128 * x + 64 * h + 8 * e + 8 ≤ 640 := by omega
    have h0 := word_of_bytesOf hq.1 hS hD (o := 128 * x + 64 * h + 8 * e) (by rw [hlen]; omega)
    rw [hdst, hsrc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at h0
    unfold fw
    rw [show 288 + 128 * x + 64 * h + 8 * e = 288 + (128 * x + 64 * h + 8 * e) by omega, h0,
      show 928 + (128 * x + 64 * h + 8 * e) = 928 + 128 * x + 64 * h + 8 * e by omega]
    rw [hm1.word hwf (r := 0) (sz := 92032) (by rw [hreg]; rfl) rfl (by omega),
      beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hvals x (List.mem_range.mpr hx)) h
        (List.mem_range.mpr hh)) e (List.mem_range.mpr he)),
      show (Sym.load 2 (8 * (jsN r z x + 1600 * h + e)) 8).eval E =
        E.load 2 (8 * (jsN r z x + 1600 * h + e)) 8 from rfl, load_eq rfl hmW (by unfold jsN; omega)]
    unfold wdW
    exact rdW hpre hle hI.dn.frame hb.wNw hb.wK hb.wO (by unfold jsN; omega)

end

end

end X86.Pilot.NC4BodySteps9
