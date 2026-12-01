module

public import X86.Pilot.TfBRgA
public import X86.Pilot.TfBKEntry

/-!
# `transform_block` keeping the registry's invariant: path A

`LeafRg`: the leaf hashes' closure's postcondition with the registry restored when the entry has `Alloc.RegInv`.
`tail33Rg`, `entryRg`: `tail33K`, `entryK` with `RS`, given `LeafRg`.
-/

namespace X86.Pilot.TfB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LeafHash X86.Code.F.Transform_block_d4d1c2fa
open X86.Cfg
open X86.Pilot.DispatchAlloc (RegKept)

@[expose] public section

section
variable [AllocModel]

/-- `LeafHashShim.Post`, and the registry as at the entry when the entry has `RegInv`. -/
def LeafRg (m m' : MachineData) : Prop := LeafHashShim.Post m m' ∧ RS m m'

end

section
variable [AllocModel] [XHostV]

/-- **Path A's tail**, with `RegKept` and `RS`. -/
theorem tail33Rg {k : Nat} (hp : Placed code k) (hdn : Spec (Labels.label clL) LeafHashShim.Pre LeafRg)
    {m : MachineData} (hpre : Pre m) {st : MachineState} (hA : At33 k m st) : Eventually (stepX) (RetRg m) st := by
  have g := hpre.geo
  have gs := g.sp
  have gb := g.b
  have gw := g.w
  have gws := g.ws
  have gt := g.top
  obtain ⟨rM, rN, rG, rB, rO⟩ := hpre.win (b := Bm m) (k := 216) (by omega) (by unfold wN; omega)
  have hvB : Apart (Bm m) 216 (vtOf m) 48 :=
    SpecExtend.apart_in hpre.vt.w.symm (by omega) (by unfold wN; omega)
  have hwf : (E2 m st.data).WF := Env.wf_of ⟨⟨rM.of_kept hA.k, rN⟩, ⟨hpre.vt.map.of_kept hA.k, hpre.vt.nw⟩, trivial⟩
    (List.Pairwise.cons (fun a ha => by rw [List.mem_singleton] at ha; subst ha; exact hvB)
      (List.pairwise_singleton _ _))
  have hbytes : ∀ i < 8, st.data.dmem.get? (vtOf m + BitVec.ofNat 64 (40 + i)) =
      some (byteOf (Labels.label clL).toBitVec i) := by
    intro i hi
    have hmv : Mapped m.dmem (vtOf m + 40#64) 8 := fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hpre.vt.map _ (by omega)
    have hb := byteOf_word hmv hpre.vcl hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hb
    rw [hpre.vt.bytes hpre hA.f (40 + i) (by omega)]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hpre.vt.map (40 + i) (by omega))
    rw [hx] at hb ⊢
    simp only [Option.getD_some] at hb
    rw [hb]
    unfold byteOf
    rw [Nat.pow_mul]
  have hm0 : Match (E2 m st.data) (init [216, 48] [(.rsp, .ptr 0 40)] [] [] [(.load 0 104 8, 1, 0)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial
      ⟨(load_eq rfl (rM.of_kept hA.k) (by omega)).trans (hA.w104.trans (by
        rw [Env.base_eq (b := vtOf m) (n := 48) rfl]; exact (BitVec.add_zero _).symm)), trivial⟩
  have hm : Match (E2 m st.data) S33 st.data := hm0.withKnownBytes (fun i hi => by
    rw [Env.base_eq (b := vtOf m) (n := 48) rfl]; exact hbytes i hi)
  ok_split w33_c with e1 e2 e3 e4 e5 e6 epop emem
  refine walk_then hp w33 hwf (by walk_ret) hA.pc hm ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  have hd3 : st3.data.dmem = st.data.dmem := Match.dmem_eq hm3 hwf emem
  have hsp3 : rspOf st3.data = rspOf m :=
    (hm3.regs .rsp _ e6).trans ((eval_ptr rfl 176).trans (bm_add m 0 176 rfl |>.trans (BitVec.add_zero _)))
  have hdf3 : st3.data.df = m.df := hm3.df.trans hA.df
  have hf3 : SameOutside m.dmem st3.data.dmem (Fr m) := hd3 ▸ hA.f
  have hk3 : Kept m.dmem st3.data.dmem := hd3 ▸ hA.k
  have hdi : st3.data.regs.get64 .rdi = cloOf m := (hm3.regs _ _ e1).trans hA.r12
  have hsi : st3.data.regs.get64 .rsi = blkOf m := (hm3.regs _ _ e2).trans hA.r14
  have hdx : st3.data.regs.get64 .rdx = m.regs.get64 .rdx := (hm3.regs _ _ e3).trans hA.r13
  have hcx : st3.data.regs.get64 .rcx = outOf m := (hm3.regs _ _ e4).trans hA.rbx
  have h8 : st3.data.regs.get64 .r8 = m.regs.get64 .r8 := (hm3.regs _ _ e5).trans hA.rbp
  have hpreD := donePre hpre hf3 hk3 hdf3 hdi hsi hdx hcx h8 hsp3
  have hcs : ∀ q, calleeSaved q = true → st3.data.regs.get64 q = m.regs.get64 q :=
    exit_saved hm3 rfl (rM.of_kept hA.k) epop (fun p hp => ⟨by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide, hA.wpop p hp⟩) fun q hq hn => by
      exfalso
      apply hn
      have h := calleeSaved_mem hq
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hret : retOf st3.data = retOf m := by
    show Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt st3.data.dmem (rspOf st3.data) 8).getD 0)) =
      Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt m.dmem (rspOf m) 8).getD 0))
    have h := hA.ret
    rw [bm_add m 0 176 rfl, BitVec.add_zero] at h
    unfold X86.word at h
    rw [hsp3, hd3, h]
  refine Eventually.mono (Spec.apply hdn hpc3 hpreD) fun st4 ⟨hpc4, hsp4, ⟨hpost, hsv⟩, hrs4⟩ => ?_
  have hs3 : X86.word st3.data.dmem (st3.data.regs.get64 .rdi) = hsOf m := by
    rw [hdi, hd3]; exact hpre.clo.word0 hpre hA.f (by omega)
  unfold PostV rwOf otOf nOf at hpost
  rw [hs3, hsi, hcx, h8, hsp3, hd3] at hpost
  obtain ⟨hdig, hfr, p, hpf, hplv⟩ := hpost
  have hn : (m.regs.get64 .r8).toNat = 2 ^ rOf m := hpre.ol
  have hoN : 32 * (m.regs.get64 .r8).toNat = oN m := by rw [hn]; rfl
  rw [hoN] at hfr
  have hK : (KOf (rspOf m)).toNat = (rspOf m).toNat - (stack + 3152) := by
    unfold KOf; exact toNat_below (by omega)
  have hKn : NoWrap (KOf (rspOf m)) (stack + 3152) := by unfold NoWrap; omega
  have hKW : ∀ {a : BitVec 64} {n : Nat}, Apart a n (W m) (wN m) → Apart a n (KOf (rspOf m)) (stack + 3152) :=
    fun h => (SpecExtend.apart_in h.symm (by omega) (by unfold wN; omega)).symm
  have notX : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → Apart a n (outOf m) (oN m) → Apart a n (W m) (wN m) →
      Apart a n base size → ∀ i < n, ¬(InRange (outOf m) (oN m) (a + BitVec.ofNat 64 i) ∨
        InRange (KOf (rspOf m)) (stack + 3152) (a + BitVec.ofNat 64 i) ∨ InRange base size (a + BitVec.ofNat 64 i)) :=
    fun ha h1 h2 h3 i hi h => by
      rcases h with h | h | h
      · exact not_inRange_of_apart h1 ha hpre.oNw hi h
      · exact not_inRange_of_apart (hKW h2) ha hKn hi h
      · exact not_inRange_of_apart h3 ha base_nw hi h
  have nB := notX hpre.bNw hpre.bo hpre.bW hpre.bG
  have nH := notX hpre.hs.nw hpre.hs.o hpre.hs.w hpre.hs.g
  have hrb : rbOf st.data.dmem (hsOf m) = 8 * nnOf m := by
    unfold rbOf; rw [hpre.hs.word hpre hA.f (o := 200) (by omega)]; exact hpre.rb
  have him : imOf st.data.dmem (hsOf m) = imOf m.dmem (hsOf m) := by
    unfold imOf; rw [hpre.hs.word hpre hA.f (o := 208) (by omega)]
  have hsh := hpre.shape
  have hnn := hpre.nn1
  have hrbI := hpre.rbI
  have hrb0 := hpre.rb
  have hrk : RegKept m st4.data := fun q hq => by
    have hlv : live st.data.dmem = live m.dmem := AllocModel.live_congr hA.reg
    have hne : q ≠ p := by
      rintro rfl
      have h0 := hpf 0 (by rw [him, hn]; have := Nat.two_pow_pos (rOf m); exact Nat.mul_pos (by omega) this)
      rw [BitVec.add_zero] at h0
      have := hA.k q hq
      rw [h0] at this
      exact absurd this (by decide)
    exact (hplv q hne).trans (by rw [hlv])
  refine ⟨⟨⟨hpc4.trans hret, hsp4.trans (by rw [hsp3]), fun i hi => ?_, fun i hi j hj => ?_, ?_,
    fun q hq => .inl (hrk q hq), fun q hq => (hsv.1 q hq).trans (hcs q hq), hk3.trans hsv.2.1,
    hsv.2.2.trans hdf3⟩, hrk⟩, ?rs⟩
  case rs =>
    intro r q
    have hlv : live st.data.dmem = live m.dmem := AllocModel.live_congr hA.reg
    have h3 : RegInv st3.data.dmem := by
      rw [hd3]; exact Reg0Alloc.regInv_same r (fun x => by rw [hlv]) hA.k
    rw [hrs4 h3 q, hd3, hlv]
  · rw [hfr.word fun j hj => by unfold blkAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact nB _ (by omega)]
    exact hA.blk i hi
  · rw [hdig i (by rw [hn]; exact hi) j hj]
    refine congrArg (fun h => (X86.Model.Keccak.lane h j).toBitVec) (leafH_congr hfr (fun o ho => nH o ho)
      fun o ho => ?_).symm
    rw [hrb] at ho ⊢
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h1 : nnOf m * (i + 1) ≤ nnOf m * 2 ^ rOf m := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_succ] at h1
    rw [Nat.mul_assoc]
    exact nB _ (by omega)
  · refine (hA.f.trans hfr).mono fun q h => h.elim id fun h => ?_
    rcases h with h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (inR_sub (hpre.wNw.mono (by unfold wN; omega)) hKn (by omega) (by omega) h)))
    · exact .inr (.inr (.inr (.inl h)))


/-- **The entry**, with `RegKept` and `RS` on path A. -/
theorem entryRg {k : Nat} (hp : Placed code k)
    (htic : Spec (Labels.label ticL) TransformCache.Pre TransformCache.Post)
    (hdn : Spec (Labels.label clL) LeafHashShim.Pre LeafRg) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => RetRg m st ∨ At65 k m st) ⟨m, Host.addrOf k⟩ := by
  have g := hpre.geo
  have gs := g.sp
  have gb := g.b
  have gw := g.w
  have gws := g.ws
  have gt := g.top
  obtain ⟨rM, rN, -, -, -⟩ := hpre.win (b := Bm m) (k := 216) (by omega) (by unfold wN; omega)
  have hwf : (E0 k m).WF := Env.wf_of ⟨⟨rM, rN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (E0 k m) S0 m := match_ofMachine ⟨rfl, trivial⟩
    ⟨((eval_ptr rfl 176).trans ((bm_add m 0 176 rfl).trans (BitVec.add_zero _))).symm, trivial⟩ trivial trivial
    trivial
  have hnn := hpre.nn1
  have hsh := hpre.shape
  have hnn' : nnOf m = (m.regs.get64 .r9).toNat := rfl
  have hlen' : lenOf m = (m.regs.get64 .rdx).toNat := rfl
  have hnz : (m.regs.get64 .r9).toNat ≠ 0 := by omega
  ok_split w0_ok with hdx0 h150
  refine walk_then hp w0 hwf (by walk_ret) rfl hm ⟨fun _ ⟨_, hc, _⟩ => ?_, fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_,
    trivial⟩
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (m.regs.get64 .r9) (m.regs.get64 .r9))
        (BitVec.ofNat 64 0) = true := hc.1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
    exact hnz (by rw [h]; rfl)
  simp only [Stop.Ok] at hpc1
  subst hpc1
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp w0_d
  have hdp : (divD .W64 .r15 :: code.drop 22).IsInfixAt Host.prog (k + 21) :=
    List.IsInfixAt.trans (show (divD .W64 .r15 :: code.drop 22).IsInfixAt code 21 from ⟨[], by rfl⟩) hp.1
      (List.cons_ne_nil _ _)
  refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => ?_
  · rw [get_low, low_W64, hm1.regs _ _ hdx0]; rfl
  · rw [get_low, low_W64, hm1.regs _ _ h150]; exact hnz
  have hst : (divState .W64 .r15 (leafState (run code jumps cuts 0 S0) 1 S0)).getD S0 = S' := by
    rw [w0_l1, hS']; rfl
  refine walk_then hp w22 hwf (by walk_ret) hpc2 (hst ▸ hm2) ⟨fun _ ⟨_, hc, _⟩ => ?_,
    fun st3 ⟨hm3, hc, hpc3⟩ => .done _ (.inr ⟨hpc3, ?_, ?_, hm3⟩),
    fun st3 ⟨hm3, _, hpc3⟩ => Eventually.mono (Eventually.bind (tic33 htic hpre hm3 hpc3) fun _ h4 =>
      tail33Rg hp hdn hpre h4) fun _ h => .inl h, trivial⟩
  · exfalso
    have h : gtC.eval (E0 k m) = true := hc.1
    rw [gtC_eval] at h
    have h1 := gt_nat h
    have h2 : nnOf m * 1 ≤ nnOf m * 2 ^ rOf m := Nat.mul_le_mul_left _ (Nat.two_pow_pos _)
    change lenOf m < nnOf m at h1
    omega
  · have h : bigC.eval (E0 k m) = true := hc.2.1
    rw [bigC_eval] at h
    exact (big_nat h).2
  · have h : bigC.eval (E0 k m) = true := hc.2.1
    rw [bigC_eval] at h
    have h1 := (big_nat h).1
    change lenOf m / nnOf m ≠ 1 at h1
    refine Nat.pos_of_ne_zero fun h0 => h1 ?_
    rw [hsh, h0, Nat.pow_zero, Nat.mul_one, Nat.div_self (by omega)]

end

end

end X86.Pilot.TfB
