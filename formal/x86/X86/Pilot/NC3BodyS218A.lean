module

public import X86.Pilot.NC3BodyKit2
public import X86.Pilot.NC3BodyS218Ln
public import X86.Pilot.NC3BodyS218W

/-!
# `New_call_3`'s pack turn: `chi` (218 to 241)

From pack `q`'s head (`H218`), `pA` leaves `chi`'s eight lanes in YMM0 and YMM1 (`P241`): R10 and YMM2 to YMM7 changed,
nothing written.
-/

namespace X86.Pilot.NC3BodyS218A

open X86.Sym X86.Cfg X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model X86.Pilot.NC3Kit
open X86.Pilot.NC3BodyModel X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyS218Defs X86.Pilot.NC3BodyS218Ln
open X86.Pilot.NC3BodyS218W

@[expose] public section

section
variable [Labels]

/-- `chi`'s lane from the packs' words. -/
theorem chi_of {m : MachineData} {j r z x q : Nat} {E : Env} (hx : x < 5) (h8 : ∀ e < 4, ln E (.reg .mm8) e = onesV)
    (hL : ∀ i < 3, ∀ l < 8, E.load i (8 * l) 8 = embL m j (jsN r z ((x + i) % 5)) q l) {h e : Nat} (hh : h < 2)
    (he : e < 4) : ln E (chiT h) e = chiL m j r z x q (4 * h + e) := by
  have h0 := hL 0 (by decide) (4 * h + e) (by omega)
  simp only [Nat.add_zero, Nat.mod_eq_of_lt hx] at h0
  rw [chi_lane E h he, h8 e he, show 32 * h + 8 * e = 8 * (4 * h + e) by omega, h0,
    hL 1 (by decide) _ (by omega), hL 2 (by decide) _ (by omega)]
  unfold chiL
  rw [BitVec.xor_comm (embL m j (jsN r z ((x + 2) % 5)) q (4 * h + e)), BitVec.xor_comm]

omit [Labels] in
theorem shl6 (q : Nat) : BitVec.ofNat 64 q <<< 6 = BitVec.ofNat 64 (64 * q) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- The pack's address from the walk's alias. -/
theorem pk_eval (E : Env) (g : Reg64) {a : BitVec 64} {q : Nat} (ha : E.regs g = a)
    (h8 : E.regs .r8 = BitVec.ofNat 64 q) : (pkS g).eval E = a + BitVec.ofNat 64 (64 * q) := by
  simp only [pkS, Sym.eval, BinOp.apply, low_W64, ext_W64, ha, h8,
    show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl]
  congr 1
  exact shl6 q

end

variable [AllocModel] [XHost]

/-- Pack `q` of slot `c` of `e`. -/
def pkA (m : MachineData) (c q : Nat) : BitVec 64 := F m + BitVec.ofNat 64 (736 + 2048 * c + 64 * q)

/-- At 241: `st` but R10 and YMM0 to YMM7, `chi`'s lanes in YMM0 (0 to 3) and YMM1 (4 to 7). -/
structure P241 (k : Nat) (m : MachineData) (j r z x q : Nat) (st st1 : MachineState) : Prop where
  pc : st1.pc = Host.addrOf (k + 241)
  fr : SameOutside st.data.dmem st1.data.dmem fun _ => False
  kd : Kept st.data.dmem st1.data.dmem
  regs : ∀ g ∈ keptA, st1.data.regs.get64 g = st.data.regs.get64 g
  df : st1.data.df = st.data.df
  vk : ∀ v ∈ [RegMm.mm8, .mm9, .mm10, .mm11, .mm12], st1.data.zmms.get512 v = st.data.zmms.get512 v
  chi : ∀ l < 8, (st1.data.zmms.get512 (if l < 4 then .mm0 else .mm1)).extractLsb' (64 * (l % 4)) 64 =
    chiL m j r z x q l

theorem pk_add {m : MachineData} (hpre : Pre m) {c q o : Nat} (hc : c < 5) (hq : q < 32) (ho : o ≤ 64) :
    (pkA m c q + BitVec.ofNat 64 o).toNat = (F m).toNat + (736 + 2048 * c + 64 * q + o) := by
  unfold pkA
  rw [← add_ofNat_add]
  exact f_add hpre (by omega)

/-- **`chi`**: from pack `q`'s head to 241. -/
theorem stepA {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) {i j : Nat} {d0 : DataMem}
    {sp bp : BitVec 64} {r z x q : Nat} (st : MachineState) (hH : H218 k c m i j d0 sp bp r z x q st) :
    Eventually stepX (P241 k m j r z x q st) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hH.kz.kr.kt.bk.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have hx := hH.lx
  have hq := hH.lq
  have e0 := pk_add (o := 0) hpre hx hq (by decide)
  have e1 := pk_add (c := (x + 1) % 5) (o := 0) hpre (Nat.mod_lt _ (by decide)) hq (by decide)
  have e2 := pk_add (c := (x + 2) % 5) (o := 0) hpre (Nat.mod_lt _ (by decide)) hq (by decide)
  rw [BitVec.add_zero] at e0 e1 e2
  have hsub : ∀ c' < 5, Mapped st.data.dmem (pkA m c' q) 64 := fun c' hc' => by
    have e := pk_add (c := c') (o := 0) hpre hc' hq (by decide)
    rw [BitVec.add_zero] at e
    exact mapped_sub hmF hnF (by rw [e]; omega) (by rw [e]; omega)
  have m0 := hsub x hx
  have m1 := hsub ((x + 1) % 5) (Nat.mod_lt _ (by decide))
  have m2 := hsub ((x + 2) % 5) (Nat.mod_lt _ (by decide))
  rw [NoWrap] at hnF
  let E := Env.ofMachine st.data [(pkA m x q, 64), (pkA m ((x + 1) % 5) q, 64), (pkA m ((x + 2) % 5) q, 64)]
    (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have h8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 q := hH.r8
  have a0 : (pkS .rsi).eval E = E.base 0 + BitVec.ofInt 64 0 := by
    rw [pk_eval E .rsi hH.rsi h8, ofInt_natLit, add_ofNat_zero]
    show _ = pkA m x q
    unfold pkA
    rw [← add_ofNat_add]
  have a1 : (pkS .rdi).eval E = E.base 1 + BitVec.ofInt 64 0 := by
    rw [pk_eval E .rdi hH.rdi h8, ofInt_natLit, add_ofNat_zero]
    show _ = pkA m ((x + 1) % 5) q
    unfold pkA
    rw [← add_ofNat_add]
  have a2 : (pkS .rdx).eval E = E.base 2 + BitVec.ofInt 64 0 := by
    rw [pk_eval E .rdx hH.rdx h8, ofInt_natLit, add_ofNat_zero]
    show _ = pkA m ((x + 2) % 5) q
    unfold pkA
    rw [← add_ofNat_add]
  have hm : Match E SA0 st.data := by
    delta SA0
    refine Match.withAlias (Match.withAlias (Match.withAlias (match_ofMachine ?_ ?_ ?_ ?_ ?_) a0) a1) a2
    all_goals first
      | exact trivial
      | (show RegionsOk _ _; repeat (first | exact trivial | refine ⟨rfl, ?_⟩))
  ok_split pA_ok with h0 h1 hkp hvk hww hrg
  unfold kp at hkp
  unfold vkept at hvk
  walk_leaves hp pA hwf hH.pc hm [] as st1 hm1 hc1 hpc1
  have hf : SameOutside st.data.dmem st1.data.dmem fun _ => False :=
    (hm1.sameOutside_within hwf hww).mono fun _ ⟨_, hp, _⟩ => absurd hp (List.not_mem_nil)
  have hL : ∀ i < 3, ∀ l < 8, E.load i (8 * l) 8 = embL m j (jsN r z ((x + i) % 5)) q l := by
    intro i hi l hl
    have hext := hH.ext ((x + i) % 5) (Nat.mod_lt _ (by decide)) q hq l hl
    unfold fw at hext
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · rw [load_eq (r := 0) rfl m0 (by omega), pkA, ← add_ofNat_add, ← hext, Nat.add_zero, Nat.mod_eq_of_lt hx]
    · rw [load_eq (r := 1) rfl m1 (by omega), pkA, ← add_ofNat_add, ← hext]
    · rw [load_eq (r := 2) rfl m2 (by omega), pkA, ← add_ofNat_add, ← hext]
  have h8v : ∀ e < 4, ln E (.reg .mm8) e = onesV := fun e he => by
    show (st.data.zmms.get512 .mm8).extractLsb' (64 * e) 64 = onesV
    rw [hH.vr.y8, V4_lane _ _ _ _ he]
    obtain rfl | rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
    all_goals rfl
  have hv : ∀ v ∈ [RegMm.mm8, .mm9, .mm10, .mm11, .mm12], st1.data.zmms.get512 v = st.data.zmms.get512 v :=
    fun v hv' => hm1.vregs v (.reg v) (beq_iff_eq.mp (List.all_eq_true.mp hvk v hv'))
  refine .done _ ⟨hpc1, hf, hm1.kept hwf, fun g hg => reg_all hm1 hkp hg, hm1.df, hv,
    fun l hl => ?_⟩
  by_cases hl4 : l < 4
  · simp only [hl4, ↓reduceIte]
    rw [hm1.vregs .mm0 _ h0, Nat.mod_eq_of_lt hl4]
    have := chi_of (h := 0) (e := l) hx h8v hL (by decide) hl4
    rw [Nat.mul_zero, Nat.zero_add] at this
    exact this
  · simp only [hl4, ↓reduceIte]
    rw [hm1.vregs .mm1 _ h1]
    have := chi_of (h := 1) (e := l % 4) hx h8v hL (by decide) (Nat.mod_lt _ (by decide))
    rw [show 4 * 1 + l % 4 = l by omega] at this
    exact this

end

end X86.Pilot.NC3BodyS218A
