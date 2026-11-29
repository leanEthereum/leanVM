module

public import X86.Pilot.NC4Steps1
public import X86.Pilot.Memset
public import X86.Pilot.Block

/-!
# `skip::sums`' pool task (`New_call_4`): an item's head

From an item's head through `memset` of the accumulator (`mstep`) and `block(i, n_tasks, blocks)` (`kstep`) to the
first task's head or, for an empty block, the fold's end (`bstep`).
-/

namespace X86.Pilot.NC4Steps2

open X86.Sym X86.Cfg X86.Code.F.New_call_4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.EndRun (mapped_sub)

@[expose] public section

/-- A zero-filled range reads as zero words. -/
theorem word_zero_of {d : DataMem} {a : BitVec 64} {n : Nat} (h : bytesOf d a n = List.replicate n 0)
    (hm : Mapped d a n) {o : Nat} (ho : o + 8 ≤ n) : word d (a + BitVec.ofNat 64 o) = 0 := by
  have hget : ∀ i < 8, d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = some ((fun _ => (0 : UInt8)) i) :=
    fun i hi => by
      rw [← add_ofNat_add]
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm (o + i) (by omega))
      have hb := congrArg (fun l => l[o + i]?) h
      simp only [bytesOf, List.getElem?_map, List.getElem?_range (show o + i < n by omega), Option.map_some, hy,
        Option.getD_some, List.getElem?_replicate, show o + i < n by omega, ↓reduceIte] at hb
      rw [hy, hb]
  unfold word
  rw [loadInt_of_get? _ _ 8 _ hget]
  rfl

/-- What writes below the aligned area miss: the caller's words. -/
theorem ws_avoid {m : MachineData} (hpre : Pre m) {X : BitVec 64 → Prop} (hX : ∀ p, X p → Lo m p) :
    ∀ p ∈ ws m, ∀ j < 8, ¬X (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := gp hpre
  intro p hp j hj h
  have hx := hX _ h
  unfold Lo at hx
  have hp8 : p.1 + 8 ≤ 56 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hx
  omega

/-- The callees' red zone, 40 bytes below their return address at frame offset 24. -/
theorem zoneP {m : MachineData} (hpre : Pre m) :
    (F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40).toNat = (F m).toNat - 16 := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := gp hpre
  rw [BitVec.toNat_sub, f_add hpre (by decide), BitVec.toNat_ofNat]; omega

/-- A `memset` or `memcpy` called with RSP at frame offset 32, writing frame bytes `[a, a + n)`: its frame below the
aligned area, missing the constants. -/
theorem callX {m : MachineData} (hpre : Pre m) {a n : Nat} (ha : 104 ≤ a) (han : a + n ≤ 92032) {p : BitVec 64}
    (h : InRange (F m + BitVec.ofNat 64 a) n p ∨ InRange (F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40) 40 p) :
    Lo m p ∧ Cs m p := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := gp hpre
  have hz := zoneP hpre
  unfold Lo Cs
  rcases h with h | h
  · rw [inRange_iff (by rw [f_add hpre (by omega)]; omega), f_add hpre (by omega)] at h; omega
  · rw [inRange_iff (by rw [hz]; omega), hz] at h; omega

section
variable [Host]

/-- **An item's head**: the accumulator zeroed by `memset`. -/
theorem mstep {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post) {c : Cf}
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hH : H32 k c m i st) :
    Eventually (step1 Host.exe) (A37 k c m i) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hH.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmT : Mapped st.data.dmem (T0 m) 93896 := hpre.kMap.of_kept hk
  rw [NoWrap] at hnF hnS
  pre_facts hpre
  let E := Env.ofMachine st.data [(F m, 92032), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 37)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SI st.data := by match_auto using [SI, fr] [hI.rsp, hI.fx.rbp]
  ok_split wI_ok with hc hdi hsi hdx hkp hww hrg
  unfold kp at hkp
  walk_leaves hp wI hwf hH.pc hm [] as st1 hm1 hc1 hpc1
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww rfl (by decide)
  have hk1 := hm1.kept hwf
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp := by reg_auto [hI.fx.rbp]
  have hF1 := fx_keep hpre hI.fx hf1 (fun p hp => ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) p hp⟩)
    hrbp1 hm1.df hk1
  have hD1 := dn_keep hpre (Nat.le_of_lt hI.lt) hI.dn hf1 (limF_lo g1 (by decide))
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := by reg_auto []
  have hrdi : st1.data.regs.get64 .rdi = F m + BitVec.ofNat 64 1568 := by reg_auto [hH.r13]
  have hdst : Memset.dst st1.data = F m + BitVec.ofNat 64 1568 := hrdi
  have hlen : Memset.len st1.data = 5184 := by
    unfold Memset.len reg; rw [reg_of hm1 hdx]; rfl
  have hzone : Memset.zone st1.data = F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40 := by
    unfold Memset.zone; rw [hsp1]
  have hdf1 : st1.data.df = false := hm1.df.trans (hI.fx.cf.df.trans hpre.df)
  have hP : Memset.Pre st1.data := by
    have hz := zoneP hpre
    pre_auto hk1 [hdst, hlen, hzone, hsp1]
    all_goals first
      | exact (mapped_sub hmT (by rw [NoWrap]; omega) (by rw [hz]; omega) (by rw [hz]; omega)).of_kept hk1
      | (rw [NoWrap, hz]; omega)
      | (rw [Apart, hz, f_add hpre (by decide)]; omega)
      | (rw [f_add hpre (by decide)]; omega)
  have hX : ∀ p, InRange (Memset.dst st1.data) (Memset.len st1.data) p ∨ InRange (Memset.zone st1.data) 40 p →
      Lo m p ∧ Cs m p := fun p h => callX hpre (a := 1568) (n := 5184) (by decide) (by decide)
    (by rwa [hdst, hlen, hzone] at h)
  refine CallFrame.step (env := E) hF1.cf hpc1 hms hP (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩)
    (ws_avoid hpre fun p hp => (hX p hp).1) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  have hF2 := fx_keep hpre hF1 hq.2.2.1 hX (hcs2 .rbp rfl) (hcf2.df.trans hF1.cf.df.symm) hq.2.2.2.2.1
  refine ⟨hpc2, ⟨hI.ge, hI.lt, by rw [rsp_back hsp1 hsp2], by rw [hcs2 .r12 rfl]; reg_auto [hI.r12], hF2,
    dn_keep hpre (Nat.le_of_lt hI.lt) hD1 hq.2.2.1 fun p h => (hX p h).1⟩, by rw [hcs2 .rbx rfl]; reg_auto [hH.rbx],
    by rw [hcs2 .r14 rfl]; reg_auto [hH.r14], by rw [hcs2 .r15 rfl]; reg_auto [hH.r15], fun w hw => ?_⟩
  have hmA : Mapped st2.data.dmem (Memset.dst st1.data) (Memset.len st1.data) := by
    rw [hdst, hlen]; mapped_auto (hk1.trans hq.2.2.2.2.1)
  have hb : Memset.byte st1.data = 0 := by
    unfold Memset.byte reg; rw [reg_of hm1 hsi, show (Sym.lit 0).eval E = 0 from rfl]; decide
  have hz := hq.1
  rw [hb] at hz
  have h0 := word_zero_of (o := 8 * w) hz hmA (by rw [hlen]; omega)
  rw [hdst, BitVec.add_assoc, ← BitVec.ofNat_add] at h0
  exact h0

/-- **Back from `memset`**: `block(i, n_tasks, blocks)`. -/
theorem kstep {k : Nat} (hp : Placed code k) (hbl : Spec (Labels.label blockL) Block.Pre Block.Post) {c : Cf}
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hA : A37 k c m i st) :
    Eventually (step1 Host.exe) (A41 k c m i) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hA.it
  have hle := Nat.le_of_lt hI.lt
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmT : Mapped st.data.dmem (T0 m) 93896 := hpre.kMap.of_kept hk
  have hmN := hpre.nMap.of_kept hk
  have hmB := hpre.bMap.of_kept hk
  rw [NoWrap] at hnF hnS
  pre_facts hpre
  have nK := hpre.nK
  have bK := hpre.bK
  have nb := hpre.nb
  rw [Apart] at nK bK nb
  let E := Env.ofMachine st.data [(F m, 92032), (SA m, 56), (nP m, 8), (bP m, 8)] (fun _ => 0)
    (Host.addrOf (k + 41)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SM st.data := by match_auto using [SM, fr] [hI.rsp, hI.fx.rbp, hA.r14, hA.r15]
  ok_split wM_ok with hc hdi hsi hdx hkp hww hrg
  unfold kp at hkp
  walk_leaves hp wM hwf hA.pc hm [] as st1 hm1 hc1 hpc1
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww rfl (by decide)
  have hk1 := hm1.kept hwf
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp := by reg_auto [hI.fx.rbp]
  have hF1 := fx_keep hpre hI.fx hf1 (fun p hp => ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) p hp⟩)
    hrbp1 hm1.df hk1
  have hD1 := dn_keep hpre hle hI.dn hf1 (limF_lo g1 (by decide))
  have hA1 := acc_keep hpre hA.acc hf1 fun p ⟨q, hq, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; simp only at h2; omega
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := by reg_auto []
  have hnw := rdW hpre hle hI.dn.frame hpre.nNw hpre.nK hpre.nO (o := 0) (by decide)
  have hbw := rdW hpre hle hI.dn.frame hpre.bNw hpre.bK hpre.bO (o := 0) (by decide)
  rw [BitVec.add_zero] at hnw hbw
  have hrsi : st1.data.regs.get64 .rsi = nV m := by
    rw [reg_of hm1 hsi, show (Sym.load 2 0 8).eval E = E.load 2 0 8 from rfl, load_eq rfl hmN (by decide),
      BitVec.add_zero, hnw]; rfl
  have hrdx : st1.data.regs.get64 .rdx = bV m := by
    rw [reg_of hm1 hdx, show (Sym.load 3 0 8).eval E = E.load 3 0 8 from rfl, load_eq rfl hmB (by decide),
      BitVec.add_zero, hbw]; rfl
  have hrdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 i := by reg_auto [hA.rbx]
  have hP : Block.Pre st1.data := by
    refine ⟨by rw [hrdx]; exact hpre.bPos, ?_, ?_⟩
    · rw [hsp1]; mapped_auto hk1
    · rw [NoWrap, hsp1, f_add hpre (by decide)]; omega
  refine CallFrame.step (env := E) hF1.cf hpc1 hbl hP (X := fun _ => False)
    (fun d' hq => ⟨fun p _ => by rw [hq.2.2.1], hq.2.2.2⟩) (fun _ _ _ _ h => h)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hdx2, hd2, -⟩ := hq
  have hf2 : SameOutside st1.data.dmem st2.data.dmem (fun _ => False) := fun p _ => by rw [hd2]
  refine ⟨hpc2, ⟨hI.ge, hI.lt, by rw [rsp_back hsp1 hsp2], by rw [hcs2 .r12 rfl]; reg_auto [hI.r12],
    fx_keep hpre hF1 hf2 (fun _ h => h.elim) (hcs2 .rbp rfl) (hcf2.df.trans hF1.cf.df.symm)
      (by rw [hd2]; exact Kept.refl _), dn_keep hpre hle hD1 hf2 (fun _ h => h.elim)⟩,
    by rw [hax, hrsi, hrdi, hrdx]; rfl,
    by rw [hdx2, hrsi, hrdi, hrdx]; rfl, by rw [hcs2 .rbx rfl]; reg_auto [hA.rbx],
    by rw [hcs2 .r15 rfl]; reg_auto [hA.r15], acc_keep hpre hA1 hf2 (fun _ h => h.elim)⟩

/-- **Back from `block`**: the first task's head, or the fold's end for an empty block. -/
theorem bstep {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hA : A41 k c m i st) :
    Eventually (step1 Host.exe) (fun st' => T48 k c m i (loN m i) st' ∨ A495 k c m i st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hA.it
  have hle := Nat.le_of_lt hI.lt
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  pre_facts hpre
  let E := Env.ofMachine st.data [(F m, 92032), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SB st.data := by match_auto using [SB, fr] [hI.rsp, hI.fx.rbp]
  ok_split wB_ok with f0 r140 kp0 ww0 f1 r81 r141 kp1 s40 s48 s56 ww1 rg0 rg1
  unfold kp at kp0 kp1
  walk_leaves hp wB hwf hA.pc hm []
  · have hge : hiN m i ≤ loN m i := by unfold loN hiN; leaf_nat hc [hA.rax, hA.rdx]
    have hf1 := frW hm' hwf ww0 rfl (by decide)
    unfold frOk at f0
    ok_split f0 with hsp hbp
    have hrbp1 : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp := by reg_auto [hI.fx.rbp]
    refine .done _ (.inr ⟨hpc', ⟨hI.ge, hI.lt, by reg_auto [hI.rsp], by reg_auto [hI.r12],
      fx_keep hpre hI.fx hf1 (fun p hp => ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) p hp⟩)
        hrbp1 hm'.df (hm'.kept hwf), dn_keep hpre hle hI.dn hf1 (limF_lo g1 (by decide))⟩, by reg_auto [hA.rbx],
      by reg_auto [hA.r15], ?_⟩)
    rw [Nat.sub_eq_zero_of_le hge]
    exact acc_keep hpre hA.acc hf1 fun p ⟨q, hq, _⟩ => by simp at hq
  · have hlt : loN m i < hiN m i := by unfold loN hiN; leaf_nat hc [hA.rax, hA.rdx]
    have hf1 := frW hm' hwf ww1 rfl (by decide)
    unfold frOk at f1
    ok_split f1 with hsp hbp
    have hrbp1 : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp := by reg_auto [hI.fx.rbp]
    have hW : ∀ o, o + 8 ≤ 92032 → fw m st'.data.dmem o = (loadSym wB.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 92032) (by rw [rg1]; rfl) rfl ho
    refine .done _ (.inl ⟨hpc', ⟨hI.ge, hI.lt, by reg_auto [hI.rsp], by reg_auto [hI.r12],
      fx_keep hpre hI.fx hf1 (fun p hp => ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) p hp⟩)
        hrbp1 hm'.df (hm'.kept hwf), dn_keep hpre hle hI.dn hf1 (limF_lo g1 (by decide))⟩, Nat.le_refl _, hlt,
      ?_, by rw [hW 40 (by decide), s40]; exact hA.rdx, by rw [hW 48 (by decide), s48]; exact hA.r15,
      by rw [hW 56 (by decide), s56]; exact hA.rbx, ?_⟩)
    · rw [reg_of hm' r81, show (Sym.reg .rax).eval E = _ from hA.rax]
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (loV m i).isLt).symm)
    · rw [Nat.sub_self]
      exact acc_keep hpre hA.acc hf1 fun p ⟨q, hq, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; simp only at h2; omega

end

end

end X86.Pilot.NC4Steps2
