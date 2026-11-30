module

public import X86.Pilot.NewCall0CSteps44
public import X86.Pilot.NewCall0CSd3
public import X86.Pilot.NewCall0CDf
public import X86.Pilot.NewCall0CRa
public import X86.Pilot.NewCall0W8
import all X86.Pilot.NewCall0W8
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: `gen_verify`'s capacity check (1957)

`s1957`: `proof.stream.len() > STREAM_CAP` (the stream's length through `children[i]` at frame 40) or a side's `mu >
MU_CAP` (frame `2280 + 32 t`, the model's by `side_eq`) fails the slot (`gv_none`): to the sides' frees (1969) with
R14 8. Else `Hints::default()` at frame 160 and `__rust_alloc(131072, 8)` for the stream's hint, to 2044 with the
bounds.
-/

namespace X86.Pilot.NewCall0CSteps45

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0W8 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.PushKit
  X86.Pilot.NewCall0CSteps44

@[expose] public section

/-- The stream length's check. -/
def jaS : SBool :=
  .and (.not (.cmp .ult .W64 (.load 1 128 8) (.lit 8192))) (.not (.cmp .eq .W64 (.load 1 128 8) (.lit 8192)))
/-- A side's `mu` check at frame word `o`. -/
def jbeS (o : Nat) : SBool := .or (.cmp .ult .W64 (.load 0 o 8) (.lit 40)) (.cmp .eq .W64 (.load 0 o 8) (.lit 40))

theorem jaS_eval [Labels] {E : Env} : jaS.eval E = decide (8192 < ((Sym.load 1 128 8).eval E).toNat) :=
  ja0_eval (by decide)

theorem jbeS_eval [Labels] {E : Env} {o : Nat} : (jbeS o).eval E = decide (((Sym.load 0 o 8).eval E).toNat ≤ 40) :=
  jbe0_eval (by decide)

variable [AllocModel] [XHost]

/-- To the sides' frees with the slot failed: the memory and RBX, R12, R15 as at 1957, R14 8. -/
theorem x1969_of {k : Nat} {m : MachineData} {i : Nat} {d0 : DataMem} {st st1 : MachineState}
    (hX : X1957 k m i d0 st) (hpc : st1.pc = Host.addrOf (k + 1969)) (hB : CB m i d0 st1)
    (he : st1.data.dmem = st.data.dmem) (h14 : st1.data.regs.get64 .r14 = BitVec.ofNat 64 8)
    (hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (h12 : st1.data.regs.get64 .r12 = st.data.regs.get64 .r12)
    (h15 : st1.data.regs.get64 .r15 = st.data.regs.get64 .r15) (hnr : chRes m i = none) :
    X1969 k m i d0 0 st1 := by
  obtain ⟨pt, c, m1, d1, m2, hG, hV, h15', hLo, hP, hLK, hQ, hk2, hbx', h12', hlay, hap, hmb⟩ := hX.lo
  exact ⟨hpc, hB, by decide, by decide, h14, hnr, pt, c, m1, d1, m2, by rw [he]; exact hG, by rw [he]; exact hV,
    h15.trans h15', hLo, hP, by rw [he]; exact hLK, hQ, hk2, hbx.trans hbx', h12.trans h12',
    fun t ht _ => by rw [he]; exact hlay t ht, by rw [he]; exact hap, by rw [he]; exact hmb⟩

/-- **`gen_verify`'s capacity check** (1957 to 1969 or 2044). -/
theorem s1957 {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label "_RNvCseLJZi906U4A_7___rustc12___rust_alloc") RustAlloc.Pre
      (MallocKit.NonNull RustAlloc.Post)) : S1957 k := by
  intro m hpre hc i d0 _ st h0 hX
  obtain ⟨g0, -, g2, g3, -, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨hmR, hnR⟩ := mapR hpre hX.cb.cf.kept
  obtain ⟨pt, c, m1, d1, m2, hG, hV, h15, hLo, hP, hLK, hQ, hk2, hbx, h12, hlay, hap, hmb⟩ := hX.lo
  have hch := hc.chE i hX.cb.rng
  have hkm : Kept m.dmem st.data.dmem := hX.cb.k0.trans hX.cb.kp
  have hchM : Mapped st.data.dmem (chA m i) 136 := fun j hj => hch.M.of_kept hkm j (by omega)
  have hchN : NoWrap (chA m i) 136 := by
    have := hch.N
    unfold NoWrap at this ⊢
    omega
  have hpK := hch.K (by decide)
  unfold Apart at hpK
  have hpR : (R m).toNat + 3392 ≤ (chA m i).toNat ∨ (chA m i).toNat + 136 ≤ (R m).toNat := by
    omega_only [hpK, g0, g2, g3, hK]
  let E := Env.ofMachine st.data [(R m, 3392), (chA m i, 136)] (fun _ => 0) (Host.addrOf (k + 2044)).toBitVec
  have hwf : E.WF := by env_with [⟨hmR, hnR⟩, ⟨hchM, hchN⟩] [hpR]
  have hm : Match E S1957 st.data := by
    have h0' : Match E (init [3392, 136] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (h0'.withAlign (r := 0) (k := 4)
      (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withAlias (r := 1) (o := 0) ?_
    show E.load 0 40 8 = _
    rw [load_eq (r := 0) rfl hmR (by decide), Env.base_eq (b := chA m i) (n := 136) rfl,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hG.w40
  have hLn : ((Sym.load 1 128 8).eval E).toNat = (cIn m i).z.L := by
    show (E.load 1 128 8).toNat = _
    rw [load_eq (r := 1) rfl hchM (by decide), rc_word hpre hX.cb.fr h0.2 h0.1 hch (o := 128) (by decide)]
    show _ = (word m.dmem (prA m i + BitVec.ofNat 64 16)).toNat
    unfold prA
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmu : ∀ t < 3, ((Sym.load 0 (2280 + 32 * t) 8).eval E).toNat =
      (Mso.log2Ceil (sideL ((sidesL m.dmem (kbcOf m) (smOf m i pt)).getD t [])).tot).toNat := fun t ht => by
    show (E.load 0 (2280 + 32 * t) 8).toNat = _
    rw [load_eq (r := 0) rfl hmR (by omega)]
    have h24 := (hlay t ht).1.2.2.1
    rw [side_eq hpre hX.cb hLo hP hQ ht, vA_add, vA_add] at h24
    rw [show 2280 + 32 * t = 2256 + 32 * t + 24 by omega]
    exact congrArg BitVec.toNat h24
  have hm0 : ((Sym.load 0 2280 8).eval E).toNat = _ := hmu 0 (by decide)
  have hm1' : ((Sym.load 0 2312 8).eval E).toNat = _ := hmu 1 (by decide)
  have hm2 : ((Sym.load 0 2344 8).eval E).toNat = _ := hmu 2 (by decide)
  ok_split w1957_ok with kp0 ax0 sp0 r140 mem0 rg0 cs1 kp1 ax1 si1 di1 sp1 ra1 l176 l168 l160 ww1 rg1 kp2 ax2 sp2
    r142 mem2 rg2 kp3 ax3 sp3 r143 mem3 rg3 kp4 ax4 sp4 r144 mem4 rg4
  walk_open hp w1957 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- the stream past 8192 scalars
    have h : jaS.eval E = true := hc1.1
    rw [jaS_eval, hLn] at h
    have he := hm1.dmem_eq hwf mem0
    exact .done _ (.inl (x1969_of hX hpc1 (cb_dmem hX.cb he hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 16))) he
      ((reg_of hm1 r140).trans rfl) (reg_all hm1 kp0 (q := .rbx) (by simp)) (reg_all hm1 kp0 (q := .r12) (by simp))
      (reg_all hm1 kp0 (q := .r15) (by simp)) (gv_none hG.rp (.inl (of_decide_eq_true h)))))
  · -- every check passed: `Hints::default()`, `__rust_alloc(131072, 8)`
    have c2 : (jbeS 2344).eval E = true := hc1.1
    have c1 : (jbeS 2312).eval E = true := hc1.2.1
    have c0 : (jbeS 2280).eval E = true := hc1.2.2.1
    have cL : jaS.eval E = false := hc1.2.2.2.1
    rw [jbeS_eval, hm2] at c2
    rw [jbeS_eval, hm1'] at c1
    rw [jbeS_eval, hm0] at c0
    rw [jaS_eval, hLn] at cL
    have hL8 : (cIn m i).z.L ≤ 8192 := by simpa using cL
    have hmu40 : ∀ t < 3,
        (Mso.log2Ceil (sideL ((sidesL m.dmem (kbcOf m) (smOf m i pt)).getD t [])).tot).toNat ≤ 40 := by
      intro t ht
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact of_decide_eq_true c0
      · exact of_decide_eq_true c1
      · exact of_decide_eq_true c2
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    have hY1 : ∀ q : BitVec 64, (∃ x ∈ [((0 : Nat), (8 : Nat), (16 : Nat)), ((0 : Nat), (160 : Nat), (184 : Nat))],
        (R m).toNat + x.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + x.2.2) →
        (R m).toNat + 8 ≤ q.toNat ∧ q.toNat < (R m).toNat + 16 ∨
          (R m).toNat + 160 ≤ q.toNat ∧ q.toNat < (R m).toNat + 184 := fun q ⟨x, hx, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> dsimp only at h1 h2 <;> omega
    have hlv1 : live st1.data.dmem = live st.data.dmem := live_congr fun j hj => hf1 _ fun hw => by
      have := hY1 _ hw
      exact r_not_reg hpre (q := base + BitVec.ofNat 64 j) (by omega) (by omega) j hj rfl
    have hZ1 : ∀ q : BitVec 64, (R m).toNat + 8 ≤ q.toNat → (Z m).toNat ≤ q.toNat := fun q hq => by
      omega_only [hq, g0, g2, g3, hK]
    have hG1 := hG.keep hpre hf1 (fun q hq => gmok_of hpre hX.cb.k0 hkm hG (by
      have := hY1 q hq
      have := hZ1 q (by omega)
      exact .inr (.inr ⟨by omega, by omega, by omega, by omega⟩))) hk1 (fun q _ => congrFun hlv1 q)
    have hV1 := hV.keep hpre hf1 (fun q hq => cvok_of hpre hX.cb hmR hV (by
      have := hY1 q hq
      have := hZ1 q (by omega)
      exact .inr (.inr ⟨by omega, by omega, by omega, by omega⟩))) hk1 (fun q _ => congrFun hlv1 q)
    have hlay1 : ∀ t < 3, TryMap.LayAt m2 st1.data.dmem (vA m 2256 + BitVec.ofNat 64 (32 * t)) t ∧
        TryMapLv.LvL m2 st1.data.dmem (vA m 2256 + BitVec.ofNat 64 (32 * t)) t := fun t ht =>
      lay_fresh hpre hX.cb hk2 hmR hf1 hk1 (fun q _ => congrFun hlv1 q) (fun q hq => by
        have := hY1 q hq
        have := hZ1 q (by omega)
        exact .inr (.inr ⟨by omega, by omega, by omega⟩)) ht (hlay t ht)
    have hap1 := lap_keep hpre hf1 (fun q hq => by have := hY1 q hq; omega) hap
    have hmb1 := hmb.keep hpre hf1 (fun q hq => by have := hY1 q hq; exact ⟨by omega, by omega⟩)
    have hLK1 : SameOutside d1.dmem st1.data.dmem (LoX m d1.dmem) := (hLK.trans hf1).mono fun q hq =>
      hq.elim id fun h => by
        have := hY1 q h
        have := hZ1 q (by omega)
        exact .inl ⟨by omega, by omega⟩
    have hmR1 : Mapped st1.data.dmem (R m) 3392 := hmR.of_kept hk1
    have hkm1 : Kept m.dmem st1.data.dmem := hkm.trans hk1
    have hr1 : w1957.S1.regions[0]? = some 3392 := by rw [rg1]; rfl
    refine ra_call hra hpre hX.cb (lim := [(0, 8, 16), (0, 160, 184)]) (by decide) hf1 hk1 hm1.df
      ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) (n := 131072) (by decide) (by decide)
      ((reg_of hm1 di1).trans (by rfl)) ((reg_of hm1 si1).trans (by rfl)) hpc1
      fun st2 hpc2 hB2 hcs hFB2 hnz2 hfa hlv2 hk2' hfine hco => .done _ (.inr ?_)
    have hlvA : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q :=
      fun q hq => hlv2 q fun e => by
        have h3 := hfa 0 (by omega)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← e] at h3
        rw [h3] at hq
        exact absurd hq (by decide)
    have hYA : ∀ q, (InRange (reg st2.data .rax) 131072 q ∨ InRange base size q ∨
        (R m).toNat + 8 - (stack + 32) ≤ q.toNat ∧ q.toNat < (R m).toNat + 8) →
        st1.data.dmem.get? q = none ∨ InRange base size q ∨
          ((Z m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 3392 ∧ q.toNat < (R m).toNat + 8) := fun q hq => by
      rcases hq with hq | hq | hq
      · exact .inl (fresh_at hfa hq)
      · exact .inr (.inl hq)
      · exact .inr (.inr ⟨by omega_only [hq, g0, g2, g3, hK], by omega, hq.2⟩)
    have hYB : ∀ q, (InRange (reg st2.data .rax) 131072 q ∨ InRange base size q ∨
        (R m).toNat + 8 - (stack + 32) ≤ q.toNat ∧ q.toNat < (R m).toNat + 8) →
        q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 3392 ≤ q.toNat := fun q hq => by
      rcases hYA q hq with h | h | h
      · have := nin_fr hpre hmR1 (.inr h)
        omega
      · have := nin_fr hpre hmR1 (.inl h)
        omega
      · exact .inl (by omega)
    have k2 : ∀ o, 16 ≤ o → o + 8 ≤ 3392 → word st2.data.dmem (vA m o) = word st1.data.dmem (vA m o) :=
      fun o h1 h2 => fw_keep hpre hco h2 fun q hq => by omega
    have wd : ∀ o, o + 8 ≤ 3392 → word st1.data.dmem (R m + BitVec.ofNat 64 o) =
        (loadSym w1957.S1.mem 0 o 8).eval E := fun o ho => Sym.Match.word hm1 hwf hr1 rfl ho
    refine ⟨hpc2, hB2, ⟨pt, c, m1, d1, m2,
      hG1.keep hpre hfine (fun q hq => gmok_of hpre hX.cb.k0 hkm1 hG1 (by
        rcases hYA q hq with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨h.1, h.2.1, by omega, by omega⟩))) hk2' hlvA,
      hV1.keep hpre hfine (fun q hq => cvok_of hpre hX.cb hmR1 hV1 (by
        rcases hYA q hq with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨h.1, h.2.1, by omega, by omega⟩))) hk2' hlvA,
      (hcs .r15 rfl).trans ((reg_cs hm1 cs1 (q := .r15) rfl).trans h15), hLo, hP,
      (hLK1.trans hfine).mono fun q hq => hq.elim id fun h => by
        by_cases hx : LoX m d1.dmem q
        · exact hx
        · exfalso
          rcases hYA q h with h | h | h
          · rw [hLK1 q hx] at h
            exact hx (.inr (.inr (.inr h)))
          · exact hx (.inr (.inr (.inl h)))
          · exact hx (.inl ⟨h.1, by omega⟩),
      hQ, hk2, (hcs .rbx rfl).trans ((reg_cs hm1 cs1 (q := .rbx) rfl).trans hbx),
      (hcs .r12 rfl).trans ((reg_cs hm1 cs1 (q := .r12) rfl).trans h12),
      fun t ht => lay_fresh hpre hX.cb hk2 hmR1 hfine hk2' hlvA (fun q hq => by
        rcases hYA q hq with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨h.1, h.2.1, by omega⟩)) ht (hlay1 t ht),
      lap_keep hpre hfine (fun q hq => by have := hYB q hq; omega) hap1,
      hmb1.keep hpre hfine (fun q hq => by have := hYB q hq; exact ⟨by omega, by omega⟩), hL8, hmu40⟩, ?_, ?_, ?_,
      hFB2, hnz2⟩
    · rw [k2 160 (by decide) (by decide)]
      exact (wd 160 (by decide)).trans (by rw [l160]; rfl)
    · rw [k2 168 (by decide) (by decide)]
      exact (wd 168 (by decide)).trans (by rw [l168]; rfl)
    · rw [k2 176 (by decide) (by decide)]
      exact (wd 176 (by decide)).trans (by rw [l176]; rfl)
  · -- side 2's `mu` past 40
    have h : (jbeS 2344).eval E = false := hc1.1
    rw [jbeS_eval, hm2] at h
    have he := hm1.dmem_eq hwf mem2
    exact .done _ (.inl (x1969_of hX hpc1 (cb_dmem hX.cb he hm1.df ((reg_of hm1 sp2).trans (eval_ptr rfl 16))) he
      ((reg_of hm1 r142).trans rfl) (reg_all hm1 kp2 (q := .rbx) (by simp)) (reg_all hm1 kp2 (q := .r12) (by simp))
      (reg_all hm1 kp2 (q := .r15) (by simp))
      (gv_none hG.rp (.inr ⟨2, by decide, by simpa using h⟩))))
  · -- side 1's `mu` past 40
    have h : (jbeS 2312).eval E = false := hc1.1
    rw [jbeS_eval, hm1'] at h
    have he := hm1.dmem_eq hwf mem3
    exact .done _ (.inl (x1969_of hX hpc1 (cb_dmem hX.cb he hm1.df ((reg_of hm1 sp3).trans (eval_ptr rfl 16))) he
      ((reg_of hm1 r143).trans rfl) (reg_all hm1 kp3 (q := .rbx) (by simp)) (reg_all hm1 kp3 (q := .r12) (by simp))
      (reg_all hm1 kp3 (q := .r15) (by simp))
      (gv_none hG.rp (.inr ⟨1, by decide, by simpa using h⟩))))
  · -- side 0's `mu` past 40
    have h : (jbeS 2280).eval E = false := hc1.1
    rw [jbeS_eval, hm0] at h
    have he := hm1.dmem_eq hwf mem4
    exact .done _ (.inl (x1969_of hX hpc1 (cb_dmem hX.cb he hm1.df ((reg_of hm1 sp4).trans (eval_ptr rfl 16))) he
      ((reg_of hm1 r144).trans rfl) (reg_all hm1 kp4 (q := .rbx) (by simp)) (reg_all hm1 kp4 (q := .r12) (by simp))
      (reg_all hm1 kp4 (q := .r15) (by simp))
      (gv_none hG.rp (.inr ⟨0, by decide, by simpa using h⟩))))

end

end X86.Pilot.NewCall0CSteps45
