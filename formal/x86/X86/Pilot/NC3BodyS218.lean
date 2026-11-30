module

public import X86.Pilot.NC3BodyS218T
public import X86.Pilot.NC3BodyIface

/-!
# `product::polynomial`'s pool task (`New_call_3`): the pack turn (`S218`)

Pack `q` of run `x` (218): `chi` to 241 (`stepA`), then `transpose_bits`, the store and the exits (`stepB`, `pB`'s
five leaves through `out_of` and the cuts' lemmas, the inner loop's five spurious leaves refuted by its flag).
`s218` needs `transpose_bits`' tables (`Tab`) from the body's `BP`.
-/

namespace X86.Pilot.NC3BodyS218

open X86.Sym X86.Cfg X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model X86.Pilot.NC3Kit
open X86.Pilot.NC3BodyModel X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit2 X86.Pilot.NC3BodyIface
open X86.Pilot.NC3BodyS218Defs X86.Pilot.NC3BodyS218Ln X86.Pilot.NC3BodyS218W X86.Pilot.NC3BodyS218A
open X86.Pilot.NC3BodyS218Kit X86.Pilot.NC3BodyS218Out X86.Pilot.NC3BodyS218T

@[expose] public section

theorem addN' (a b : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.ofNat_add]

theorem okB_mem {S S' : SState} (h : S'.mem = S.mem) {a b : Nat} : okB S' a b = okB S a b := by
  unfold okB
  rw [h]

variable [AllocModel] [XHost]

/-- **`transpose_bits`, the store and the exits**: from 241 to the next cut. -/
theorem stepB {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) (hT : Tab m) {i j : Nat}
    {d0 : DataMem} {sp bp : BitVec 64} {r z x q : Nat} {st st1 : MachineState}
    (hH : H218 k c m i j d0 sp bp r z x q st) (hP : P241 k m j r z x q st st1) :
    Eventually stepX (fun st' => H218 k c m i j d0 sp bp r z x (q + 1) st' ∨
      (q = 31 ∧ (H186 k c m i j d0 sp bp r z (x + 1) st' ∨
        (x = 4 ∧ (H152 k c m i j d0 sp bp r (z + 1) st' ∨
          (z = 7 ∧ (H145 k c m i j d0 sp bp (r + 1) st' ∨ (r = 4 ∧ H298 k c m i j d0 sp bp 0 st')))))))) st1 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hH.kz.kr.kt.bk
  have hI := hB.it
  have hk1 : Kept m.dmem st1.data.dmem := hI.fx.cf.kept.trans hP.kd
  obtain ⟨hmF, hnF⟩ := mapF hpre hk1
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk1
  have hba := bits_apart hpre hB
  have hbn := hB.bnb.nw
  have hlr := hH.kz.lr
  have hlz := hH.kz.lz
  have hlx := hH.lx
  have hlq := hH.lq
  have hct := chunkOf_lt (40 * r + 5 * z + x) (by omega)
  unfold NoWrap at hbn
  have hcA : (cA bp r z x q).toNat = bp.toNat + (1536 * chunkOf (40 * r + 5 * z + x) + 48 * q) :=
    toNat_add_ofNat _ _ (by omega)
  have hmC : Mapped st1.data.dmem (cA bp r z x q) 48 :=
    mapped_sub (hB.bnb.map.of_kept hP.kd) hB.bnb.nw (by rw [hcA]; omega) (by rw [hcA]; omega)
  have hnC : NoWrap (cA bp r z x q) 48 := by unfold NoWrap; rw [hcA]; omega
  rw [NoWrap] at hnF hnS hnC
  unfold Apart KN at hba
  let E := Env.ofMachine st1.data [(F m, 35584), (SA m, 56), (cA bp r z x q, 48)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have rg : ∀ g ∈ keptA, st1.data.regs.get64 g = st.data.regs.get64 g := hP.regs
  have hrsp1 : st1.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := (rg .rsp (by simp [keptA])).trans hI.rsp
  have hrbp1 : st1.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 := (rg .rbp (by simp [keptA])).trans hI.fx.rbp
  have hrbx1 : st1.data.regs.get64 .rbx = F m + BitVec.ofNat 64 480 := (rg .rbx (by simp [keptA])).trans hI.fx.rbx
  have hr131 : st1.data.regs.get64 .r13 = F m + BitVec.ofNat 64 544 := (rg .r13 (by simp [keptA])).trans hI.fx.r13
  have hr141 : st1.data.regs.get64 .r14 = F m + BitVec.ofNat 64 512 := (rg .r14 (by simp [keptA])).trans hI.fx.r14
  have hr91 : st1.data.regs.get64 .r9 = BitVec.ofNat 64 (48 * q) := (rg .r9 (by simp [keptA])).trans hH.r9
  have hax1 : st1.data.regs.get64 .rax = BitVec.ofNat 64 (x + 1) := (rg .rax (by simp [keptA])).trans hH.rax
  have hmb : Match E (fr [48] [(.rbx, .ptr 0 480), (.r13, .ptr 0 544), (.r14, .ptr 0 512)]) st1.data := by
    match_auto using [fr] [hrsp1, hrbp1, hrbx1, hr131, hr141]
  have hal : stS.eval E = E.base 2 + BitVec.ofInt 64 0 := by
    show BinOp.apply .add .W64 (st1.data.regs.get64 .rcx) (st1.data.regs.get64 .r9) = cA bp r z x q + _
    rw [ofInt_natLit, add_ofNat_zero, hr91, rg .rcx (by simp [keptA]), hH.rcx]
    simp only [BinOp.apply, low_W64, ext_W64]
    unfold cA
    rw [add_ofNat_add]
  have hvk := vk_eval hT E
  have hm : Match E SB0 st1.data := by
    delta SB0 SBb vkS
    exact ((((Match.withAlias hmb hal).withVReg .mm9 ((hP.vk .mm9 (by simp)).trans (hH.vr.y9.trans hvk.1))).withVReg
      .mm10 ((hP.vk .mm10 (by simp)).trans (hH.vr.y10.trans hvk.2.1))).withVReg .mm11
      ((hP.vk .mm11 (by simp)).trans (hH.vr.y11.trans hvk.2.2.1))).withVReg .mm12
      ((hP.vk .mm12 (by simp)).trans (hH.vr.y12.trans hvk.2.2.2))
  have lE : ∀ o, o + 8 ≤ 35584 → E.load 0 o 8 = fw m st.data.dmem o := fun o ho => by
    rw [load_eq (r := 0) rfl hmF ho]
    exact hP.fr.word fun _ _ h => h
  have l104 : E.load 0 104 8 = BitVec.ofNat 64 (7 - z) := (lE 104 (by decide)).trans hH.w104
  have l192 : E.load 0 192 8 = BitVec.ofNat 64 (r + 1) := (lE 192 (by decide)).trans hH.kz.w192
  have kE : ∀ g ∈ keptA, E.regs g = st.data.regs.get64 g := rg
  walk_open hp pB hwf hP.pc hm [hr91, hax1, l104, l192] [hlq, hlx, hlz, hlr] as st2 hm2 hc2 hpc2
  · have hq1 : q + 1 < 32 := by leaf_only hc2 [hr91, hax1, l104, l192] [hlq, hlx, hlz, hlr]
    ok_split pB_0 with c0 h8 h9 hkp0
    unfold kp at hkp0
    have kk : ∀ g ∈ [Reg64.rax, .rcx, .rdx, .rsi, .rdi], st2.data.regs.get64 g = st.data.regs.get64 g :=
      fun g hg => (reg_all hm2 hkp0 hg).trans (rg g (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp [keptA]))
    refine .done _ (.inl (t218 hH (out_of hpre hT hH hP hm2 hwf c0 pB_bits) hpc2 hq1 ?_ ?_ (kk .rcx (by simp))
      (kk .rsi (by simp)) (kk .rdi (by simp)) (kk .rdx (by simp)) (kk .rax (by simp))))
    · rw [reg_of hm2 h8]
      show BinOp.apply .add .W64 (st1.data.regs.get64 .r8) (BitVec.ofNat 64 1) = _
      rw [rg .r8 (by simp [keptA]), hH.r8, add1]
    · rw [reg_of hm2 h9]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 48) (st1.data.regs.get64 .r9) = _
      rw [hr91, addN', show 48 + 48 * q = 48 * (q + 1) by omega]
  · have hq31 : q = 31 := by leaf_only hc2 [hr91, hax1, l104, l192] [hlq, hlx, hlz, hlr]
    have hx1 : x + 1 < 5 := by leaf_only hc2 [hr91, hax1, l104, l192] [hlq, hlx, hlz, hlr]
    ok_split pB_1 with c1 hdx hkp1 hmem
    refine .done _ (.inr ⟨hq31, .inl (t186 hH (out_of hpre hT hH hP hm2 hwf c1 ((okB_mem hmem).trans pB_bits))
      hpc2 hq31 hx1 ((reg_of hm2 hdx).trans hax1))⟩)
  · have hq31 : q = 31 := by leaf_only hc2 [hr91, hax1, l104, l192] [hlq, hlx, hlz, hlr]
    have hx4 : x = 4 := by leaf_only hc2 [hr91, hax1, l104, l192] [hlq, hlx, hlz, hlr]
    have hz1 : z + 1 < 8 := by leaf_only hc2 [hr91, hax1, l104, l192] [hlq, hlx, hlz, hlr]
    ok_split pB_2 with c2 hax h12 hkp2 hmem
    refine .done _ (.inr ⟨hq31, .inr ⟨hx4, .inl (t152 hH (out_of hpre hT hH hP hm2 hwf c2
      ((okB_mem hmem).trans pB_bits)) hpc2 hq31 hx4 hz1 ?_ ((reg_of hm2 h12).trans (eval_ptr rfl 736)))⟩⟩)
    rw [reg_of hm2 hax]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (E.load 0 208 8) = _
    rw [lE 208 (by decide), hH.kz.w208, addN']
    unfold jsN
    rw [show 8 + (320 * r + 8 * z + 64 * 0) = 320 * r + 8 * (z + 1) + 64 * 0 by omega]
  · have hq31 : q = 31 := by leaf_only hc2 [hr91, hax1, l104, l192] [hlq, hlx, hlz, hlr]
    have hx4 : x = 4 := by leaf_only hc2 [hr91, hax1, l104, l192] [hlq, hlx, hlz, hlr]
    have hz7 : z = 7 := by leaf_only hc2 [hr91, hax1, l104, l192] [hlq, hlx, hlz, hlr]
    have hr1 : r + 1 < 5 := by leaf_only hc2 [hr91, hax1, l104, l192] [hlq, hlx, hlz, hlr]
    ok_split pB_3 with c3 hax hcx h12 hmem
    refine .done _ (.inr ⟨hq31, .inr ⟨hx4, .inr ⟨hz7, .inl (t145 hH (out_of hpre hT hH hP hm2 hwf c3
      ((okB_mem hmem).trans pB_bits)) hpc2 hq31 hx4 hz7 hr1 ((reg_of hm2 hcx).trans l192) ?_
      ((reg_of hm2 h12).trans (eval_ptr rfl 736)))⟩⟩⟩)
    rw [reg_of hm2 hax]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 320) (E.load 0 200 8) = _
    rw [lE 200 (by decide), hH.kz.w200, addN', show 320 + 320 * r = 320 * (r + 1) by omega]
  · have hq31 : q = 31 := by leaf_only hc2 [hr91, hax1, l104, l192] [hlq, hlx, hlz, hlr]
    have hx4 : x = 4 := by leaf_only hc2 [hr91, hax1, l104, l192] [hlq, hlx, hlz, hlr]
    have hz7 : z = 7 := by leaf_only hc2 [hr91, hax1, l104, l192] [hlq, hlx, hlz, hlr]
    have hr4 : r = 4 := by leaf_only hc2 [hr91, hax1, l104, l192] [hlq, hlx, hlz, hlr]
    ok_split pB_4 with c4 hdx hcx h12 hmem
    refine .done _ (.inr ⟨hq31, .inr ⟨hx4, .inr ⟨hz7, .inr ⟨hr4, t298 hH (out_of hpre hT hH hP hm2 hwf c4
      ((okB_mem hmem).trans pB_bits)) hpc2 hq31 hx4 hz7 hr4 ?_ ((reg_of hm2 hdx).trans ((lE 56 (by decide)).trans
      hB.w56)) (reg_of hm2 h12)⟩⟩⟩⟩)
    rw [reg_of hm2 hcx]
    exact (lE 168 (by decide)).trans hH.kz.kr.kt.w168
  all_goals
    exfalso
    first
    | (have h : flagC.eval E = false := hc2.2.1
       rw [flag_set] at h
       exact absurd h (by decide))
    | (have h : flagC.eval E = false := hc2.2.2.1
       rw [flag_set] at h
       exact absurd h (by decide))
    | (have h : flagC.eval E = false := hc2.2.2.2.1
       rw [flag_set] at h
       exact absurd h (by decide))
    | (have h : flagC.eval E = false := hc2.2.2.2.2.1
       rw [flag_set] at h
       exact absurd h (by decide))

/-- **The pack turn**, given `transpose_bits`' tables. -/
theorem s218 {k : Nat} (hp : Placed code k) {BP : MachineData → Prop} (hTab : ∀ m, BP m → Tab m) : S218 k BP :=
  fun m hpre hbp _ _ _ _ _ _ _ _ _ st hH =>
    Eventually.bind (NC3BodyS218A.stepA hp hpre st hH) fun _ hP => stepB hp hpre (hTab m hbp) hH hP

end

end X86.Pilot.NC3BodyS218
