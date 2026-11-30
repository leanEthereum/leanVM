module

public import X86.Pilot.NewCall0XChSteps7
public import X86.Pilot.NewCall0XChKit5
import all X86.Pilot.NewCall0XChW

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop, the round's end

`t401`: the next round (frame 48 below 3), or after round 2 the ends' copy to 2240 (`memcpy`, `fmc_call`), the ends
then `chEnd` of each chain (`chAt_three`).
-/

namespace X86.Pilot.NewCall0XChSteps8

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0XChModel X86.Pilot.NewCall0XChCuts
  X86.Pilot.NewCall0XChComp X86.Pilot.NewCall0XChKit X86.Pilot.NewCall0XChW X86.Pilot.NewCall0XChAl
  X86.Pilot.NewCall0XChKit3 X86.Pilot.NewCall0XChKit4 X86.Pilot.PushKit X86.Pilot.STHPush
  X86.Pilot.NewCall0XChSteps5 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XChKit5

@[expose] public section

theorem bytesOf_sub {d d' : DataMem} {a a' : BitVec 64} {n : Nat} (h : bytesOf d a n = bytesOf d' a' n) {o l : Nat}
    (ho : o + l ≤ n) : bytesOf d (a + BitVec.ofNat 64 o) l = bytesOf d' (a' + BitVec.ofNat 64 o) l := by
  refine List.ext_getElem (by simp [bytesOf]) fun t h1 h2 => ?_
  have h1' : t < l := by simpa [bytesOf] using h1
  have := congrArg (fun L => L[o + t]?) h
  simp only [bytesOf, List.getElem?_map, List.getElem?_range (show o + t < n by omega), Option.map_some,
    Option.some.injEq] at this
  simp only [bytesOf, List.getElem_map, List.getElem_range]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact this

variable [AllocModel] [XHost]

omit [XHost] in
/-- The frame kept outside `[a, b)` from 16, as a change. -/
theorem so_gap {m : MachineData} (hpre : Pre m) {d d' : DataMem} {a b : Nat}
    (h : ∀ o, 16 ≤ o → o < 3392 → (o < a ∨ b ≤ o) →
      d'.get? (R m + BitVec.ofNat 64 o) = d.get? (R m + BitVec.ofNat 64 o)) :
    SameOutside d d' fun q => q.toNat < (R m).toNat + 16 ∨ ((R m).toNat + a ≤ q.toNat ∧ q.toNat < (R m).toNat + b) ∨
      (R m).toNat + 3392 ≤ q.toNat := fun q hq => by
  have e : q = R m + BitVec.ofNat 64 (q.toNat - (R m).toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [r_off hpre (by omega)]
    omega
  rw [e]
  exact h _ (by omega) (by omega) (by omega)

omit [AllocModel] [XHost] in
theorem kf_gap {m : MachineData} {a b o n : Nat} (h : 16 + o + n ≤ a) (h' : 16 + o + n ≤ 3392) :
    KF m (fun q => q.toNat < (R m).toNat + 16 ∨ ((R m).toNat + a ≤ q.toNat ∧ q.toNat < (R m).toNat + b) ∨
      (R m).toNat + 3392 ≤ q.toNat) o n :=
  ⟨h', fun q hq => by omega⟩

/-- **The round's end** (401 to 242 or 1334). -/
theorem t401 {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) :
    T401 k := by
  intro m hpre _ i d0 f st _ hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hB := hX.yb.xh.xb
  obtain ⟨hmR, -⟩ := mapR hpre hB.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1334)).toBitVec
  have hwf : E.WF := env0 hpre hB.cf.kept _
  have hm : Match E F0 st.data := by
    have h0 : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  have hlt := hX.yb.lt
  have h64 : E.load 0 64 8 = BitVec.ofNat 64 (f + 1) := by
    rw [load_eq (r := 0) rfl hmR (by decide), ← sp_r m 48]
    exact hX.f48
  ok_split w401_ok with kp0 bx0 sp0 mem0 rg0 kp1 bx1 di1 si1 dx1 sp1 ra1 ww1 rg1
  walk_open0 hp w401 hwf hX.pc hm as st1 hm1 hc1 hpc1
  · walk_conds at hc1
    rw [h64] at hc1
    have hf3 : f + 1 < 3 := by
      have : f + 1 ≠ 3 := fun e => hc1 (by rw [e])
      omega
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    have hyb := yb_dmem hX.yb he hm1.df hsp
    exact .done _ (.inl ⟨hpc1, { hyb with lt := hf3 }, by rw [he]; exact hX.ends,
      (reg_of hm1 bx0).trans h64⟩)
  · walk_conds at hc1
    rw [h64] at hc1
    have hf3 : f = 2 := by
      have := congrArg BitVec.toNat hc1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      omega
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    have hsv : ∀ q ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 kp1 hq
    refine fmc_call hmc hpre hB hX.yb.xh.h (lim := [(0, 8, 16)]) hf1 (by decide) (by decide) hk1 hm1.df
      ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) (od := 2240) (os := 1216) (n := 928) (by decide) (by decide)
      (by decide) (by decide) ((reg_of hm1 di1).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm))
      ((reg_of hm1 si1).trans hX.r12) ((congrArg BitVec.toNat (reg_of hm1 dx1)).trans rfl) hpc1
      fun st2 hpc2 hB2 hH2 hcs hkf hb => ?_
    have hf2 := so_gap hpre (a := 16 + 2240) (b := 16 + 2240 + 928) hkf
    have hg : ∀ {o n : Nat}, 16 + o + n ≤ 16 + 2240 → KF m (fun q => q.toNat < (R m).toNat + 16 ∨
        ((R m).toNat + (16 + 2240) ≤ q.toNat ∧ q.toNat < (R m).toNat + (16 + 2240 + 928)) ∨
        (R m).toNat + 3392 ≤ q.toNat) o n := fun h => kf_gap h (by omega)
    have hyk : YK m _ := yk_or (yk_walk (m := m) (lim := [(0, 8, 16)]) (by decide))
      ⟨hg (by decide), hg (by decide), hg (by decide), hg (by decide), hg (by decide), hg (by decide),
        hg (by decide)⟩
    have hyb := yb_chg hpre hX.yb hB2 hH2 (hf1.trans hf2) hyk hX.yb.lt
    have hsrc : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 1216) 928 =
        bytesOf st.data.dmem (SP m + BitVec.ofNat 64 1216) 928 :=
      kf_bytes hpre hf1 (kf_walk (m := m) (lim := [(0, 8, 16)]) (by decide))
    refine .done _ (.inr ⟨hpc2, hyb.xh, hyb.ws, hyb.ok, hyb.tag, hyb.cw1, fun c hc => ?_,
      (hcs .r12 rfl).trans ((hsv .r12 (by simp)).trans hX.r12),
      (hcs .rbx rfl).trans ((reg_of hm1 bx1).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)),
      (hcs .r13 rfl).trans ((hsv .r13 (by simp)).trans hX.r13)⟩)
    have h1 := bytesOf_sub (hb.trans hsrc) (o := 16 * c) (l := 16) (by omega)
    rw [h1, hX.ends c hc, hf3]
    rfl

end

end X86.Pilot.NewCall0XChSteps8
